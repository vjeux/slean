//! Objects that an import makes and that get what they hold when somebody first reads them (spec 003 FR33, spec 017 FR59, FR101): the arrays of a module's constants and of its entries, and the maps
//! of an import's constants.
//!
//! They're never freed, and what they say is what's gone by from then on, as with everything else that an import makes. So nobody can write there, before they have it as little as after. They lie by
//! themselves, in memory that the process has twice ([`slean_os::twice`]): their addresses are those where it's read, and who gives them something writes it at the other place, which nobody else
//! knows of. (To open a page for him and close it again takes two calls for each array, for which all of the process's threads wait: with that a build of Mathlib took twice as long.)

use crate::lean::{
    LeanArray, LeanExternal, lean_array_cptr, lean_array_object, lean_ctor_obj_cptr,
    lean_external_class, lean_external_object, lean_object, lean_set_st_header, lean_to_array,
    lean_to_external,
};
use slean_base::sync::{Mutex, MutexGuard};
use slean_os::twice::Twice;
use std::sync::atomic::Ordering::{AcqRel, Acquire, Release, SeqCst};
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU32, AtomicUsize};

/// How much of some memory is given out: the first bytes, each part behind the one before, to whoever asks next and without a lock. (proofs/KnownToANewProcess.lean)
pub(crate) struct Taken {
    len: usize,
    /// So many bytes were asked for. (More than there are, once somebody has found no room.)
    asked: AtomicUsize,
}

impl Taken {
    /// Nothing of `len` bytes.
    pub(crate) fn none_of(len: usize) -> Taken {
        Taken {
            len,
            asked: AtomicUsize::new(0),
        }
    }

    /// Where the next `size` bytes are, nobody else's. `None` where there's no room.
    pub(crate) fn next(&self, size: usize) -> Option<usize> {
        // (looked at first, so that what's asked for stays a small number)
        if self.len - self.bytes() < size {
            return None;
        }
        let at = self.asked.fetch_add(size, AcqRel);
        (at + size <= self.len).then_some(at)
    }

    /// Of how many.
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// How many are given out.
    pub(crate) fn bytes(&self) -> usize {
        self.asked.load(Acquire).min(self.len)
    }
}

/// Memory for objects one behind the other.
struct Stretch {
    /// Where it lies ([`Twice`]). (In a process that came out of another one the second place may be the first one: [`Forks`].)
    reads: usize,
    writes: AtomicUsize,
    taken: Taken,
    /// So many of its bytes were let rest ([`Twice::rests`]).
    resting: AtomicUsize,
    /// The process whose it is. (One that comes out of it by a `fork` gets its own: [`Forks`].)
    whose: AtomicU32,
    /// The one that was there before it.
    before: Option<&'static Stretch>,
}

/// The last one, where the next objects go. None ever goes. Whoever finds room there needs no lock: an import makes some arrays for each module, on all threads, and with a lock for each of them 176
/// threads stood in line for half of the time that `import Lean` took them (Dec 30, 2026).
static LAST: AtomicPtr<Stretch> = AtomicPtr::new(std::ptr::null_mut());

/// What a process that comes out of this one gets of each stretch, while this one forks.
type Copies = Vec<Option<slean_os::twice::Copied>>;

/// Whoever has this makes a new stretch, gives an object what it holds, or forks the process: one at a time.
static ONE_AT_A_TIME: Mutex<Copies> = Mutex::new(Vec::new());

/// Whether the process forks now.
static FORKING: AtomicBool = AtomicBool::new(false);

/// Whether something was made since [`close`].
static NEW: AtomicBool = AtomicBool::new(false);

/// How much is asked of the system at once, if no object needs more.
pub(crate) const STRETCH: usize = 4 << 20;

fn last() -> Option<&'static Stretch> {
    // SAFETY: null, or a stretch that never goes ([`take`]).
    unsafe { LAST.load(Acquire).as_ref() }
}

/// All of them, the last one first.
fn all() -> impl Iterator<Item = &'static Stretch> {
    std::iter::successors(last(), |its| its.before)
}

fn one_at_a_time() -> MutexGuard<'static, Copies> {
    ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner())
}

impl Stretch {
    /// One with room for `size` bytes at least.
    fn new(size: usize) -> Stretch {
        let len = size.max(STRETCH).next_multiple_of(slean_os::page_size());
        // (where the system refuses that it stays writable, as all that can't be closed: spec 003 FR33)
        let its = slean_os::twice::twice(len).unwrap_or_else(|| {
            let at = crate::alloc::os_pages(len);
            Twice {
                reads: at,
                writes: at,
            }
        });
        Stretch {
            reads: its.reads,
            writes: AtomicUsize::new(its.writes),
            taken: Taken::none_of(len),
            resting: AtomicUsize::new(0),
            whose: AtomicU32::new(std::process::id()),
            before: last(),
        }
    }

    fn twice(&self) -> Twice {
        Twice {
            reads: self.reads,
            writes: self.writes.load(Acquire),
        }
    }

    /// Whether it's the calling process's. (The system is asked each time: a process can come out of another one by a call of the system's, too, of which the C library says nothing to anybody.)
    fn is_own(&self) -> bool {
        self.whose.load(Acquire) == std::process::id()
    }

    /// Its next `size` bytes, nobody else's. `None` where there's no room, or it's another process's.
    fn part(&self, size: usize) -> Option<Twice> {
        let at = self.is_own().then(|| self.taken.next(size))??;
        let its = self.twice();
        Some(Twice {
            reads: its.reads + at,
            writes: its.writes + at,
        })
    }
}

/// While the process forks nobody gives an object what it holds. The new process gets the bytes that are there then, for itself: else what one of the two wrote later would be the other's as well, with
/// objects in it that this one hasn't got. And it has all objects that anybody knew of when it began: who has made some meanwhile says so to nobody before that's over ([`make`]). (What other threads
/// were making at that moment is nobody's in the new process, and stays writable there.)
type Forks = MutexGuard<'static, Copies>;

thread_local! {
    static FORKS: std::cell::RefCell<Option<Forks>> = const { std::cell::RefCell::new(None) };
}

extern "C" fn before_a_fork() {
    // (each of the three may be called twice, one after the other: two threads that begin at once both ask for them)
    if FORKS.with_borrow(Option::is_some) {
        return;
    }
    let mut copies = one_at_a_time();
    FORKING.store(true, SeqCst);
    // (whoever found that it isn't so has said by then that his objects are there: all that he wrote is there from here on)
    NEW.load(SeqCst);
    for (its, copied) in all().zip(copies.iter_mut()) {
        *copied = its.twice().copied(its.taken.len(), its.taken.bytes());
    }
    FORKS.set(Some(copies));
}

extern "C" fn after_a_fork() {
    if let Some(mut copies) = FORKS.take() {
        copies.fill_with(|| None);
        FORKING.store(false, SeqCst);
    }
}

extern "C" fn in_the_new_process() {
    let Some(mut copies) = FORKS.take() else {
        return;
    };
    for (stretch, copied) in all().zip(copies.iter_mut()) {
        let mut its = stretch.twice();
        let is_its_own = its.writes == its.reads;
        // SAFETY: a copy of this memory, and there's no other thread.
        let is_copied = |copied| unsafe { its.is_copied(&copied) };
        if is_its_own || copied.take().is_some_and(is_copied) {
            stretch.writes.store(its.writes, Release);
            stretch.whose.store(std::process::id(), Release);
        }
    }
    FORKING.store(false, SeqCst);
}

/// Until this is dropped nobody else makes a new stretch, here or in [`crate::for_good`], and the process doesn't fork.
pub(crate) fn alone() -> MutexGuard<'static, Copies> {
    knows_of_forks();
    one_at_a_time()
}

/// Has the three called around each `fork` from now on.
fn knows_of_forks() {
    // (no `Once`: a process that comes out of this one while another thread is in there would wait for that one for ever)
    static ARE_CALLED: AtomicBool = AtomicBool::new(false);
    if !ARE_CALLED.load(SeqCst)
        && slean_os::fork::around(before_a_fork, after_a_fork, in_the_new_process)
    {
        ARE_CALLED.store(true, SeqCst);
    }
}

/// `size` new bytes, a multiple of 8, zeros at a multiple of 8, both where they're read and where they're written.
fn take(size: usize) -> Twice {
    knows_of_forks();
    let of_the_last = || last().and_then(|its| its.part(size));
    if let Some(its) = of_the_last() {
        return its;
    }
    let mut copies = one_at_a_time();
    // (another thread may have made one meanwhile)
    if let Some(its) = of_the_last() {
        return its;
    }
    // (a place for it: whoever forks allocates nothing)
    copies.push(None);
    let new = Box::leak(Box::new(Stretch::new(size)));
    // (before anybody else can take of it)
    let its = new.part(size).expect("room for as much");
    LAST.store(new, Release);
    its
}

/// Where the object `o`, which was made here, is written.
fn writes(o: *mut lean_object) -> *mut lean_object {
    let its = all().find_map(|its| {
        let at = o
            .addr()
            .checked_sub(its.reads)
            .filter(|&at| at < its.taken.bytes())?;
        assert!(
            its.is_own(),
            "an object of the process that this one was forked from"
        );
        Some(its.twice().writes + at)
    });
    its.expect("an object that was made here") as *mut lean_object
}

/// New objects of so many bytes each, none of which is ever freed: `init` writes the first words of each at the second address that it's given, a header with the count 0 among them. The first one is
/// the object's.
fn make(sizes: &[usize], mut init: impl FnMut(usize, *mut lean_object, *mut lean_object)) {
    let room = |size: &usize| size.next_multiple_of(8);
    let mut at = take(sizes.iter().map(room).sum());
    for (i, size) in sizes.iter().enumerate() {
        init(
            i,
            at.reads as *mut lean_object,
            at.writes as *mut lean_object,
        );
        // SAFETY: a header at least, which `init` has written.
        assert!(
            unsafe { (*(at.reads as *mut lean_object)).m_rc } == 0,
            "an object that's never freed"
        );
        (at.reads, at.writes) = (at.reads + room(size), at.writes + room(size));
    }
    // (said first, then asked; `before_a_fork` does it the other way round: so either the new process gets all of this, or this waits until it's there. proofs/KnownToANewProcess.lean)
    NEW.swap(true, SeqCst);
    if FORKING.load(SeqCst) {
        drop(one_at_a_time());
    }
}

/// Arrays that have room for so many elements each and none by now.
pub fn arrays(room: &[usize]) -> Vec<*mut lean_object> {
    let mut made = Vec::with_capacity(room.len());
    let sizes: Vec<usize> = room.iter().map(|n| array_size(*n)).collect();
    make(&sizes, |i, o, at| {
        // SAFETY: as many zeros as such an array needs, which nobody else has.
        unsafe {
            lean_set_st_header(at, LeanArray.into(), 0);
            (*at).m_rc = 0;
            (*lean_to_array(at)).m_capacity = room[i];
        }
        made.push(o);
    });
    made
}

fn array_size(room: usize) -> usize {
    size_of::<lean_array_object>() + room * size_of::<*mut lean_object>()
}

/// The elements of the array `o`, none of which is counted: written once, the size last. Whether it had none.
///
/// # Safety
/// `o` is one of [`arrays`]', with room for as many. The elements are live objects that are never freed.
pub unsafe fn fill(
    o: *mut lean_object,
    elements: impl ExactSizeIterator<Item = *mut lean_object>,
) -> bool {
    let _alone = one_at_a_time();
    let (n, at) = (elements.len(), writes(o));
    // SAFETY: the function's contract. Nobody reads a slot before the size says that it's there, and nobody else writes here.
    unsafe {
        let size = AtomicUsize::from_ptr(&raw mut (*lean_to_array(at)).m_size);
        if size.load(Acquire) != 0 {
            return false;
        }
        assert!((*lean_to_array(o)).m_capacity == n, "not an array to fill");
        let slots = lean_array_cptr(at);
        elements.enumerate().for_each(|(i, x)| *slots.add(i) = x);
        size.store(n, Release);
    }
    true
}

/// An object with the constructor's number `tag` and three fields: the first two as they are, neither of which is counted, and the third one an external object of the class `class` over `data`. It
/// stays for good, and so does that. ([`fill_two`] gives the first two their contents.)
///
/// # Safety
/// The fields are live objects that are never freed, or numbers, and `data` is what `class` goes by.
pub unsafe fn three(
    tag: u8,
    fields: [*mut lean_object; 2],
    class: *mut lean_external_class,
    data: *mut core::ffi::c_void,
) -> *mut lean_object {
    let mut last = std::ptr::null_mut();
    let sizes = [
        size_of::<lean_external_object>(),
        size_of::<lean_object>() + 3 * size_of::<*mut lean_object>(),
    ];
    make(&sizes, |i, o, at| {
        // SAFETY: as many zeros as such an object needs, which nobody else has.
        unsafe {
            // fits: some bytes (a small object says how long it is)
            (*at).m_cs_sz = sizes[i] as u16;
            match i {
                0 => {
                    lean_set_st_header(at, LeanExternal.into(), 0);
                    (*lean_to_external(at)).m_class = class;
                    (*lean_to_external(at)).m_data = data;
                }
                _ => {
                    lean_set_st_header(at, tag.into(), 3);
                    let slots = lean_ctor_obj_cptr(at);
                    let all = [fields[0], fields[1], last];
                    all.into_iter()
                        .enumerate()
                        .for_each(|(i, x)| *slots.add(i) = x);
                }
            }
            (*at).m_rc = 0;
        }
        last = o;
    });
    last
}

/// The first two fields of `o`, once.
///
/// # Safety
/// `o` is one of [`three`]'s, the first two of whose fields are numbers. What it gets are live objects that are never freed, or numbers. Whoever reads them meanwhile reads with
/// [`AtomicPtr`], and finds what was there or this.
pub unsafe fn fill_two(o: *mut lean_object, fields: [*mut lean_object; 2]) {
    let _alone = one_at_a_time();
    // SAFETY: the function's contract.
    unsafe {
        let slots = lean_ctor_obj_cptr(writes(o));
        for (i, x) in fields.into_iter().enumerate() {
            AtomicPtr::from_ptr(slots.add(i)).store(x, Release);
        }
    }
}

/// Whoever has made some is done with them for now. (`alloc::close` comes by here.) Nothing depends on that but how much memory the system counts: what was written is counted once from now on, not
/// at both places.
pub(crate) fn close() {
    if !NEW.swap(false, SeqCst) {
        return;
    }
    for its in all() {
        let to = its.taken.bytes() / slean_os::page_size() * slean_os::page_size();
        if its.resting.load(Acquire) >= to || !its.is_own() {
            continue;
        }
        // (another thread may have come as far meanwhile, or further)
        let from = its.resting.fetch_max(to, AcqRel);
        if from < to {
            // SAFETY: whole pages below what's taken of it. (Memory in no file, which the process has where the system refused the other, has one place.) Who writes there at this moment
            // writes into the file.
            unsafe { its.twice().rests(from, to) };
        }
    }
}
