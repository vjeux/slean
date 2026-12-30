//! Who makes objects that are never freed, and hasn't closed them yet (spec 003 FR33).
//!
//! What threads build of a file they put into tables that they share, so that each row is built once, and whoever builds the next one takes it from there: it can be written then, until the thread
//! that made it is done ([`crate::alloc::close`]). So nobody else may have it by then, and nothing that it's in. Whoever is about to hand out what he found or made of a file calls
//! [`closed_of`]: he closes what he made himself, and waits until all who were making something of that file at that moment have closed it.
//!
//! **Why that's enough:** a thread is on the file's list before it makes anything of it. All that an object of a file holds is of the same file and was made before it, and it was found before anybody
//! looks at the list. So whoever made a part of it has closed that by then, or is on the list with a number that isn't higher than the last one, and is waited for.
//!
//! **Nor does anybody store into a row's place any more that's handed out.** Two threads may make one row at once: the first one's object stays, and the other one's store changes nothing. But who has
//! a reference into the table reads that place as he reads any other memory. A thread looks whether a row is there and stores it while it's on the list. So one that found none before the row was
//! handed out has stored it by then, or is waited for; and one that comes to the list later finds the row (for that the two fences here). So who's asked for one thing by itself, once an import is
//! done, is on the list as well ([`makes`]), though nobody can write into what he makes from the moment on when it has its address ([`crate::for_good`]).
//!
//! **Why nobody waits for ever:** a thread is on a list in [`makes`] and in a [`Making`] alone. There it calls nobody who waits here, and doesn't wait for anybody who does. And
//! a thread that would stay where it is for good while it's on a list ends the process (`stop`).

use crate::alloc::{close, thread_id};
use slean_base::sync::{Condvar, Holding, Mutex, MutexGuard, comes_soon, holding, wait_until};
use std::cell::Cell;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::SeqCst, fence};

/// Those who make something of one file.
struct Makers {
    /// Each by a number that nobody had here before, the lowest first, and which thread it is.
    all: Mutex<Vec<(u64, usize)>>,
    /// The last number that somebody got, and the lowest one that's on the list.
    last: AtomicU64,
    first: AtomicU64,
    /// How many threads wait for some of them.
    waiting: AtomicUsize,
    one_is_done: Condvar,
}

const NOBODY: u64 = u64::MAX;

impl Makers {
    const fn new() -> Makers {
        Makers {
            all: Mutex::new(Vec::new()),
            last: AtomicU64::new(0),
            first: AtomicU64::new(NOBODY),
            waiting: AtomicUsize::new(0),
            one_is_done: Condvar::new(),
        }
    }

    fn all(&self) -> MutexGuard<'_, Vec<(u64, usize)>> {
        self.all.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Says who's the first of `all`.
    fn note_first(&self, all: &[(u64, usize)]) {
        self.first
            .store(all.first().map_or(NOBODY, |its| its.0), SeqCst);
    }

    fn enter(&self) {
        knows_of_forks();
        let mut all = self.all();
        let mine = self.last.load(SeqCst) + 1;
        slean_base::mem::with_room(&mut *all).push((mine, thread_id()));
        // (on the list before the number is told: whoever sees that finds this one there)
        self.note_first(&all);
        self.last.store(mine, SeqCst);
        // (who hands out something without waiting for this one had put it there before: it's seen from here on)
        fence(SeqCst);
    }

    fn leave(&self) {
        let (mut all, me) = (self.all(), thread_id());
        all.retain(|its| its.1 != me);
        self.note_first(&all);
        drop(all);
        if self.waiting.load(SeqCst) != 0 {
            self.one_is_done.notify_all();
        }
    }

    /// Waits until all who are on the list now have closed what they made, and stored it.
    fn are_done(&self) {
        // (who comes to the list after this look sees all that's there now)
        fence(SeqCst);
        let last = self.last.load(SeqCst);
        let are_done = || self.first.load(SeqCst) > last;
        if are_done() {
            return;
        }
        self.waiting.fetch_add(1, SeqCst);
        if !comes_soon(are_done) {
            drop(wait_until(&self.one_is_done, self.all(), |_| are_done()));
        }
        self.waiting.fetch_sub(1, SeqCst);
    }
}

/// How many lists there are: the first one for what's of no file, the others for the files, by their keys. (Two files may have one list. Then somebody waits who needn't, and no answer depends on it.)
const MANY: usize = 256;
static MAKERS: [Makers; MANY] = [const { Makers::new() }; MANY];

/// Of which file something is made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Of(u8);

impl Of {
    /// Of none.
    pub const NO_FILE: Of = Of(0);

    /// The file with the key `key`: any number that it has as long as the process runs, all of whose bits are as good as chance.
    pub fn file(key: u64) -> Of {
        // fits: below `MANY`
        Of((1 + key % (MANY as u64 - 1)) as u8)
    }

    fn makers(self) -> &'static Makers {
        &MAKERS[usize::from(self.0)]
    }
}

/// Some of the lists, a bit for each.
type Lists = [u64; MANY / 64];

thread_local! {
    /// The lists that the calling thread is on.
    static ON: Cell<Lists> = const { Cell::new([0; MANY / 64]) };
    /// In how many calls of `persistent` it is, and in how many [`Making`]s.
    static CALLS: Cell<u32> = const { Cell::new(0) };
    static SCOPES: Cell<u32> = const { Cell::new(0) };
}

fn each_of(lists: Lists) -> impl Iterator<Item = &'static Makers> {
    lists.into_iter().enumerate().flat_map(|(at, mut word)| {
        std::iter::from_fn(move || {
            let bit = (word != 0).then(|| word.trailing_zeros() as usize)?;
            word &= word - 1;
            Some(&MAKERS[64 * at + bit])
        })
    })
}

/// The calling thread is about to make something of `of`.
fn begins(of: Of) {
    let (mut on, (at, bit)) = (ON.get(), (usize::from(of.0) / 64, 1 << (of.0 % 64)));
    if on[at] & bit == 0 {
        of.makers().enter();
        on[at] |= bit;
        ON.set(on);
    }
}

/// The calling thread has closed all that it made.
pub(crate) fn is_done() {
    if makes_here() {
        each_of(ON.replace(Lists::default())).for_each(Makers::leave);
    }
}

/// Whether the calling thread makes something, or has something that isn't closed: whoever hands out what's of the same file waits for it. For a signal's handler, too.
pub(crate) fn makes_here() -> bool {
    ON.try_with(|on| on.get() != Lists::default())
        .unwrap_or(false)
}

/// The calling thread is about to store something where other threads find it. (A debug build ends where it's on no list for that.)
#[inline]
pub fn stores() {
    debug_assert!(
        makes_here(),
        "it's stored where threads find it, and whoever hands it out doesn't wait for that (spec 003 FR33)"
    );
}

/// Whether somebody waits for something that the calling thread has made.
fn is_waited_for() -> bool {
    each_of(ON.get()).any(|its| its.waiting.load(SeqCst) != 0)
}

/// A call of [`makes`]. What the outermost one made is closed when it ends, or with the [`Making`] that it's in, if nobody waits for it.
struct Call(#[allow(dead_code)] Holding);

impl Call {
    fn new(of: Of) -> Call {
        begins(of);
        CALLS.set(CALLS.get() + 1);
        Call(holding())
    }
}

impl Drop for Call {
    fn drop(&mut self) {
        CALLS.set(CALLS.get() - 1);
        if CALLS.get() == 0 && (SCOPES.get() == 0 || is_waited_for()) {
            close();
        }
    }
}

/// `f`, which makes objects of `of` that are never freed, and stores them where other threads find them. They lie in [`crate::alloc::persistent`], which calls this, or each goes by itself to where nobody can
/// write ([`crate::for_good`]): whoever hands out what's of `of` waits until it's stored.
pub fn makes<R>(of: Of, f: impl FnOnce() -> R) -> R {
    let _call = Call::new(of);
    f()
}

/// The calling thread makes many things one after the other: they're closed together when this is dropped, or as soon as somebody waits for them. (Each time costs a call of the system's and what's
/// left of a page.)
#[must_use = "what's made is closed when this is dropped"]
pub struct Making(#[allow(dead_code)] Holding);

pub fn making() -> Making {
    SCOPES.set(SCOPES.get() + 1);
    Making(holding())
}

/// Between two things that the calling thread makes, where much else may lie between them: what it has made is closed now, if somebody waits for that.
#[inline]
pub fn breathes() {
    if CALLS.get() == 0 && is_waited_for() {
        close();
    }
}

impl Default for Making {
    fn default() -> Making {
        making()
    }
}

impl Drop for Making {
    fn drop(&mut self) {
        SCOPES.set(SCOPES.get() - 1);
        if SCOPES.get() == 0 && CALLS.get() == 0 {
            close();
        }
    }
}

/// Nobody can write any more into what threads had made of `of` when this was called: what the caller found of it by then, or made, may be handed out.
pub fn closed_of(of: Of) {
    assert!(CALLS.get() == 0, "in the middle of making something");
    close();
    of.makers().are_done();
}

/// The same of all of these.
pub fn closed_of_each(these: impl Iterator<Item = Of>) {
    assert!(CALLS.get() == 0, "in the middle of making something");
    close();
    let mut lists = Lists::default();
    these.for_each(|of| lists[usize::from(of.0) / 64] |= 1 << (of.0 % 64));
    each_of(lists).for_each(Makers::are_done);
}

/// The lists stay as they are while the process forks: they're locked. In the one that comes out of it there's nobody but the thread that forked: it doesn't wait for the others, who'd never be done.
/// (Before anybody is on a list.)
fn knows_of_forks() {
    type Locked = Vec<MutexGuard<'static, Vec<(u64, usize)>>>;
    thread_local! {
        static LOCKED: std::cell::RefCell<Locked> = const { std::cell::RefCell::new(Vec::new()) };
    }
    // (each may be called twice, one after the other: two threads that begin at once both ask for them)
    extern "C" fn before() {
        if LOCKED.with_borrow(Vec::is_empty) {
            LOCKED.set(MAKERS.iter().map(Makers::all).collect());
        }
    }
    extern "C" fn after() {
        LOCKED.take();
    }
    extern "C" fn in_the_new_process() {
        let me = thread_id();
        for (its, mut all) in MAKERS.iter().zip(LOCKED.take()) {
            all.retain(|its| its.1 == me);
            its.note_first(&all);
            its.waiting.store(0, SeqCst);
        }
    }
    // (no `Once`: a process that comes out of this one while another thread is in there would wait for that one for ever)
    static ARE_CALLED: AtomicBool = AtomicBool::new(false);
    if !ARE_CALLED.load(SeqCst) && slean_os::fork::around(before, after, in_the_new_process) {
        ARE_CALLED.store(true, SeqCst);
    }
}
