//! Memory whose bytes are made when somebody first reads there (spec 017 FR83): where it lies, and whom a signal handler asks about an
//! address in it. Who makes the bytes is above this crate (`slean-pages`), and so is the handler (the runtime's); each says here
//! what it is.

use super::objects::Kept;
#[cfg(any(test, feature = "testing"))]
pub use bytes::can_be_read;
pub use bytes::{Bytes, Parts, least};
use std::collections::HashSet;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed, Ordering::SeqCst};

mod bytes;

/// Where the process has such memory, and how much ([`Room`]), in one word: it begins with a page, so that the bits below one are free for the
/// exponent of its size. All of it is the process's own from the moment it's asked for. No address is as far up as the word that's here
/// first, so that nothing is in it before.
static ROOM: AtomicUsize = AtomicUsize::new(NOWHERE);
const NOWHERE: usize = 1 << 63;
const BELOW_A_PAGE: usize = 0xFFF;

/// How many bytes of addresses are asked for, as powers of two: a hundred times what the terms of Lean's library and of Mathlib take, and where the
/// system gives no such stretch, three times that (`valgrind` gives a program at most 2^35 in one piece).
const SIZES: [u32; 2] = [40, 35];

/// A stretch of addresses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Room {
    pub at: usize,
    pub len: usize,
}

impl Room {
    #[inline(always)]
    fn of(word: usize) -> Room {
        Room {
            at: word & !BELOW_A_PAGE,
            len: 1 << (word & BELOW_A_PAGE & 63),
        }
    }

    #[inline(always)]
    fn has(self, addr: usize) -> bool {
        addr.wrapping_sub(self.at) < self.len
    }
}

/// Whether `addr` is an address in that memory: a comparison, for whoever goes over all objects and mustn't read these.
#[inline(always)]
pub fn is_late(addr: usize) -> bool {
    Room::of(ROOM.load(Relaxed)).has(addr)
}

/// Where that memory is, reserved now if it isn't yet: nobody can read there, and the system gives none of it to anybody else.
/// `None` where it has no room for it, or the process a limit.
pub fn room() -> Option<Room> {
    static LIMITED: Kept<bool> = Kept::new();
    if *LIMITED.get(|| super::address_space_left().is_some()) {
        return None;
    }
    let there = |word: usize| (word != NOWHERE).then(|| Room::of(word));
    if let Some(room) = there(ROOM.load(SeqCst)) {
        return Some(room);
    }
    let mine = SIZES.into_iter().find_map(reserve)?;
    match ROOM.compare_exchange(NOWHERE, mine, SeqCst, SeqCst) {
        Ok(_) => there(mine),
        Err(first) => {
            let Room { at, len } = Room::of(mine);
            // SAFETY: the addresses reserved above, which nobody else knows of.
            unsafe { super::pages::free(at, len) };
            there(first)
        }
    }
}

/// 2^`size` new addresses, as [`ROOM`] has them.
fn reserve(size: u32) -> Option<usize> {
    #[cfg(unix)]
    let at = super::pages::reserve(1 << size)?;
    // (a file's parts go into them there, one by one)
    #[cfg(windows)]
    let at = super::places::take(0, 1 << size)?;
    super::pages::is_in_no_dump(at, 1 << size);
    Some(at | size as usize)
}

/// What becomes of a read at an address that can't be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    /// It's nobody's here.
    NotOurs,
    /// It can be read now: the reader goes on where it was.
    Ready,
    /// Its bytes can't be made: of which file they would be, and why not. The process says so, and ends.
    Ends(&'static str, &'static str),
}

/// Who makes the bytes.
pub struct Maker {
    /// Asked by a signal handler, with other signals blocked: it takes no lock and gets no memory from the heap.
    pub read: fn(usize) -> Answer,
    /// Makes now what may be read later, all of it.
    pub all_now: fn(),
}

static MAKER: Kept<Maker> = Kept::new();

/// `maker` makes the bytes from now on. (There's one.)
pub fn made_by(maker: Maker) {
    MAKER.get(|| maker);
}

/// Somebody read at `addr`, where nothing can be read.
pub fn read(addr: usize) -> Answer {
    match MAKER.there() {
        Some(maker) if is_late(addr) => answering(|| (maker.read)(addr)),
        _ => Answer::NotOurs,
    }
}

thread_local! {
    /// Whether the calling thread is in a signal's handler that makes what it was about to read ([`answers`]). (It's a word of the thread's own memory: a handler may
    /// ask for it.)
    static ANSWERS: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// Whether this is a signal's handler that makes what the thread was about to read: it may wait for nobody, since the thread itself may have begun with what it needs.
pub fn answers() -> bool {
    ANSWERS.with(core::cell::Cell::get)
}

/// `f`, as such a handler.
pub(crate) fn answering<T>(f: impl FnOnce() -> T) -> T {
    let before = ANSWERS.with(|answers| answers.replace(true));
    let its = f();
    ANSWERS.with(|answers| answers.set(before));
    its
}

/// The process's handler for such reads, which asks [`read`]: said by the runtime, which has it.
pub struct Handler {
    /// Whether it's the one that the system calls where the calling thread reads.
    pub in_place: fn() -> bool,
    /// Puts it in front of the one that a library has put in its place, which gets all that isn't for it.
    pub take_back: fn(),
}

static HANDLER: Kept<Handler> = Kept::new();

/// Set once nothing is left to be made later any more.
static NO_MORE: AtomicBool = AtomicBool::new(false);
/// Set once all that had been left is made: nobody reads what isn't there.
static ALL_MADE: AtomicBool = AtomicBool::new(false);

/// `handler` is the process's from now on. (There's one.)
pub fn handled_by(handler: Handler) {
    HANDLER.get(|| handler);
}

/// Set by slean's own programs: nothing else is in the process than what slean has put there, until it loads a library.
static OURS: AtomicBool = AtomicBool::new(false);

/// This process runs one of slean's own programs. (In a user's program, which runs on slean's libraries, nobody can tell a signal
/// handler of its own from the runtime's by what the program asks for: nothing is left for later there.)
pub fn in_sleans_own_program() {
    let there = super::objects::objects();
    let came = super::objects::came_with_this(&there);
    let here = in_sleans_own_program as *const () as usize;
    // (what `LD_PRELOAD` has added, and what that needs)
    let others = there
        .iter()
        .zip(came)
        .filter(|(o, came)| !came && !o.has(here));
    let in_the_way = may_handle(others.map(|(o, _)| o.path()));
    OURS.store(!in_the_way, SeqCst);
}

/// Whether something may be left to be made when it's read, as far as the process goes.
pub fn may_begin() -> bool {
    OURS.load(SeqCst) && goes_on() && HANDLER.there().is_some_and(|h| (h.in_place)())
}

/// Whether one more thing may be left, by whoever has asked [`may_begin`] before.
pub fn goes_on() -> bool {
    !NO_MORE.load(SeqCst)
}

/// Nothing is left for later any more: what may still be read is made first, before somebody else takes the handler. (Who comes while another thread is at it does it as well: that
/// one may never be through, where its session has ended.)
pub fn no_more() {
    NO_MORE.store(true, SeqCst);
    // (whoever has just made room for more sees it, or its room is seen here)
    std::sync::atomic::fence(SeqCst);
    if !ALL_MADE.load(SeqCst) {
        if let Some(maker) = MAKER.there() {
            (maker.all_now)();
        }
        ALL_MADE.store(true, SeqCst);
    }
}

/// The names by which a program changes how the system calls signals' handlers, or on which threads, and those by which it gets at one of these, or at a library that has one, without that name. So they stand in
/// its table of names, where a name may be the end of another one.
const HANDLERS: [&[u8]; 21] = [
    b"sigaction\0",
    b"signal\0",
    b"sigset\0",
    b"signal_handler\0",
    b"sigaltstack\0",
    b"sigprocmask\0",
    b"pthread_sigmask\0",
    b"pthread_attr_setsigmask_np\0",
    b"siginterrupt\0",
    // (System V's and BSD's, which the C library still has)
    b"sighold\0",
    b"sigignore\0",
    b"sigblock\0",
    b"sigsetmask\0",
    b"sigvec\0",
    b"sigstack\0",
    b"dlopen\0",
    b"dlmopen\0",
    b"dlsym\0",
    b"dlvsym\0",
    // (the C library's own two, which a program could call up to 2.33)
    b"__libc_dlopen_mode\0",
    b"__libc_dlsym\0",
];

/// Whether one of [`HANDLERS`] is among `names`, a library's table.
fn has_one(names: &[u8]) -> bool {
    // (a NUL follows each name, and none of them has 32 letters: a look back from each)
    let ends = names.iter().enumerate().filter(|(_, b)| **b == 0);
    ends.map(|(i, _)| &names[i.saturating_sub(31)..=i])
        .any(|end| HANDLERS.iter().any(|name| end.ends_with(name)))
}

/// Whether a library in one of `files` may change them: it asks for one of [`HANDLERS`], or nobody can say what it asks for.
#[cfg(target_os = "linux")]
fn may_handle(files: impl IntoIterator<Item = PathBuf>) -> bool {
    let of = |file: PathBuf| super::objects::names_in(&file).is_none_or(|names| has_one(&names));
    files.into_iter().any(of)
}

#[cfg(not(target_os = "linux"))]
fn may_handle(files: impl IntoIterator<Item = PathBuf>) -> bool {
    files.into_iter().next().is_some()
}

/// Which objects the process had before a library was loaded, where that matters: something may still be read that isn't made.
pub(crate) struct Watch(Option<HashSet<usize>>);

fn watches() -> bool {
    OURS.load(SeqCst) && !ALL_MADE.load(SeqCst)
}

/// The library `path` is about to be loaded. One that has signals' handlers of its own, or blocks signals, may be in the way of a
/// read that waits for its bytes. All of these are made first, and none is left from then on. (One without a directory in
/// its name is looked for by the loader, and looked at afterwards.)
#[cfg(target_os = "linux")]
pub(crate) fn loading(path: &core::ffi::CStr) -> Watch {
    let file = path
        .to_str()
        .ok()
        .filter(|p| p.contains('/'))
        .map(PathBuf::from);
    // (where there's no such file there will be no library)
    if watches() && may_handle(file.filter(|f| f.exists())) {
        no_more();
    }
    Watch(watches().then(super::objects::bases))
}

#[cfg(not(target_os = "linux"))]
pub(crate) fn loading(_: &core::ffi::CStr) -> Watch {
    Watch(None)
}

/// The library is loaded, or isn't; what it does as it's loaded is done.
#[cfg_attr(not(target_os = "linux"), expect(unused_variables))]
pub(crate) fn loaded(watch: Watch) {
    #[cfg(target_os = "linux")]
    if let Some(before) = watch.0 {
        // (with those that it needs)
        look(|| may_handle(super::objects::files_but(&before)));
    }
}

/// Code of a library's own has run that may have taken a signal's handler: its modules' initializers.
pub fn ran() {
    look(|| false);
}

/// Nothing is left for later from now on where a library has taken the handler, which slean's goes in front of then, or is `in_the_way`.
fn look(in_the_way: impl FnOnce() -> bool) {
    if !watches() {
        return;
    }
    let taken = HANDLER.there().filter(|h| !(h.in_place)());
    if let Some(handler) = taken {
        (handler.take_back)();
    }
    if taken.is_some() || in_the_way() {
        no_more();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR83: a library that asks for a signal's handler is known by its table of names, where a name can be the end of
    /// another one, as linkers write them.
    #[test]
    fn a_name_is_found_as_a_linker_writes_it() {
        assert!(has_one(b"\0lean_inc\0my_sigaction\0"));
        assert!(has_one(b"\0signal\0") && has_one(b"\0pthread_sigmask\0"));
        assert!(has_one(b"\0sighold\0") && has_one(b"\0sigsetmask\0"));
        assert!(has_one(b"\0dlopen\0") && has_one(b"\0dlsym\0"));
        assert!(!has_one(b"\0signals\0lean_inc\0sigactions\0\0"));
        assert!(!has_one(b"") && !has_one(b"signal") && !has_one(&[0; 100]));
    }

    /// The names of a library are read from its file: the C library has these functions, the compiler's own has none of them. A file that
    /// is no library says nothing.
    #[test]
    #[cfg(target_os = "linux")]
    fn a_librarys_names_are_read_from_its_file() {
        let there = super::super::objects::objects();
        let of = |name: &str| {
            let is = |p: &PathBuf| {
                p.file_name()
                    .is_some_and(|f| f.to_string_lossy().starts_with(name))
            };
            there.iter().map(|o| o.path()).find(is).unwrap()
        };
        assert!(may_handle([of("libc.so")]) && !may_handle([of("libgcc_s.so")]));
        assert!(may_handle([of("libgcc_s.so"), of("libc.so")]) && !may_handle([]));
        assert!(
            may_handle(["/proc/self/status".into()]),
            "nobody can say it"
        );
    }

    /// The program that says so is slean's own, whatever name the loader has for it.
    #[test]
    fn this_program_is_not_in_its_own_way() {
        in_sleans_own_program();
        assert!(OURS.load(SeqCst));
    }

    /// Each size that's asked for is what the stretch has, wherever the system puts it.
    #[test]
    fn a_stretch_knows_its_size() {
        for size in SIZES {
            let room = Room::of(reserve(size).expect("addresses"));
            assert_eq!((room.len, room.at % 4096), (1 << size, 0));
            let (last, behind) = (room.at + room.len - 1, room.at + room.len);
            assert!(room.has(room.at) && room.has(last));
            assert!(!room.has(room.at - 1) && !room.has(behind));
            // SAFETY: new addresses of the test's own.
            unsafe { super::super::pages::free(room.at, room.len) };
        }
        let nowhere = Room::of(NOWHERE);
        assert!(
            [0, 1, 4096, 1 << 47, usize::MAX]
                .iter()
                .all(|&a| !nowhere.has(a))
        );
    }

    /// Nothing is late before the process has such memory, and then that alone.
    #[test]
    fn only_its_own_room_is_late() {
        let here = 0u8;
        let here = (&raw const here).addr();
        assert!(!is_late(here) && !is_late(0) && !is_late(usize::MAX) && !is_late(1));
        #[cfg(target_os = "linux")]
        {
            let Room { at, len } = room().expect("addresses");
            assert!(is_late(at) && is_late(at + len - 1) && at % 4096 == 0);
            assert!(!is_late(at - 1) && !is_late(at + len) && !is_late(here));
            assert_eq!(room(), Some(Room { at, len }), "once");
            // SAFETY: new memory of the test's own, given back.
            let other = unsafe {
                let flags = libc::MAP_PRIVATE | libc::MAP_ANONYMOUS;
                let p = libc::mmap(core::ptr::null_mut(), 4096, libc::PROT_READ, flags, -1, 0);
                libc::munmap(p, 4096);
                p as usize
            };
            assert!(!is_late(other), "nobody else is given it");
        }
        assert_eq!(read(here), Answer::NotOurs);
    }
}
