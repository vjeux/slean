//! Memory whose bytes are made when somebody first reads there (spec 017 FR83): where it lies, and whom a signal handler asks about an
//! address in it. Who makes the bytes is above this crate (`slean-pages`), and so is the handler (the runtime's); each says here
//! what it is.

use super::objects::{Kept, Object};
#[cfg(any(test, feature = "testing"))]
pub use bytes::can_be_read;
pub use bytes::{Bytes, Parts, least};
use std::collections::HashSet;
use std::path::Path;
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

/// Set where nothing in the process can be in the way of a read that waits for its bytes, until it loads a library.
static OURS: AtomicBool = AtomicBool::new(false);

/// Looks whether something is in the way, before one of slean's own programs has imported anything: what somebody has put into the process.
pub fn look_around() {
    OURS.store(!may_handle(super::objects::beside_sleans(), &[]), SeqCst);
}

/// The same in a program that a user has compiled, which has slean's library as a library of its own (spec 035 FR10). The program's code, and that of its other libraries, is in files of their own, and each of these says by
/// what it asks for whether it can change who's told of such a read. And nothing is left for later where somebody watches the process: it's the user's own program that's in a debugger then, or in Valgrind, and it
/// shouldn't stop at its import, or be told of errors that are none.
///
/// (Nobody can say what its C code asks for where slean's code is linked into the program itself, spec 035 FR51: the runtime asks for a handler in the same file. There nothing is left for later.)
pub fn look_around_in_a_users_program() {
    if !super::fault::is_watched() {
        let others = super::objects::beside_sleans();
        OURS.store(!may_handle(others, AT_ANY_MOMENT), SeqCst);
    }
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

/// The names by which a program changes how the system calls signals' handlers, or on which threads, and those by which it gets at one of these, or at a library that has one, without that name: each without the `_` in
/// front of it, which the C library's other names of the same functions have, and all of macOS' names.
#[cfg(unix)]
const HANDLERS: [&[u8]; 28] = [
    b"sigaction",
    b"libc_sigaction",
    b"signal",
    b"bsd_signal",
    b"sysv_signal",
    b"ssignal",
    b"sigset",
    b"sigaltstack",
    b"sigprocmask",
    b"pthread_sigmask",
    b"pthread_attr_setsigmask_np",
    b"siginterrupt",
    // (System V's and BSD's, which the C library still has)
    b"sighold",
    b"sigignore",
    b"sigblock",
    b"sigsetmask",
    b"sigvec",
    b"sigstack",
    b"dlopen",
    b"dlmopen",
    b"dlsym",
    b"dlvsym",
    // (the C library's own two, which a program could call up to 2.33)
    b"libc_dlopen_mode",
    b"libc_dlsym",
    // (macOS': who has such a port is asked before any signal's handler, [`super::fault::is_asked_before_signals`])
    b"task_set_exception_ports",
    b"task_swap_exception_ports",
    b"thread_set_exception_ports",
    b"thread_swap_exception_ports",
];

/// And those by which it can be asked of an exception before slean is, on Windows. (Whoever is asked after slean hears nothing of what that answers.)
#[cfg(windows)]
const HANDLERS: [&[u8]; 12] = [
    b"AddVectoredExceptionHandler",
    b"RtlAddVectoredExceptionHandler",
    b"GetProcAddress",
    b"GetProcAddressForCaller",
    b"LdrGetProcedureAddress",
    b"LdrGetProcedureAddressEx",
    b"LdrGetProcedureAddressForCaller",
    b"LoadLibraryA",
    b"LoadLibraryW",
    b"LoadLibraryExA",
    b"LoadLibraryExW",
    b"LdrLoadDll",
];

/// And those by which a program's own code can be in the way besides, of which nobody knows when it does what: a handler set by the number of the system call (after each library that it loads slean asks the system whose the handler is), and a limit of the
/// process's addresses, of which this memory has far more than it ever uses. And a thread's stack that it chooses itself: whoever reads first on a small one has no room for the handler there.
const AT_ANY_MOMENT: &[&[u8]] = &[
    b"syscall",
    b"setrlimit",
    b"setrlimit64",
    b"prlimit",
    b"prlimit64",
    b"pthread_attr_setstacksize",
    b"pthread_attr_setstack",
    b"pthread_attr_setstackaddr",
    b"pthread_setattr_default_np",
    b"makecontext",
    b"clone",
    // (libuv's, which Lean's library has)
    b"uv_thread_create_ex",
    // (Windows': there whoever starts a thread says how large its stack is)
    b"CreateThread",
    b"CreateRemoteThread",
    b"CreateRemoteThreadEx",
    b"beginthread",
    b"beginthreadex",
    b"CreateFiber",
    b"CreateFiberEx",
    b"SetThreadpoolStackInformation",
];

/// Whether one of [`HANDLERS`], or of `more`, is among `names`, what a library asks for, each ended by a NUL. (As a whole: `pthread_cond_signal`, which ends as `signal` does, only wakes a thread.)
fn has_one(names: &[u8], more: &[&[u8]]) -> bool {
    let in_front = |name: &[u8]| name.iter().take_while(|b| **b == b'_').count();
    let mut all = names.split(|b| *b == 0);
    all.any(|name| {
        let name = &name[in_front(name)..];
        HANDLERS.contains(&name) || more.contains(&name)
    })
}

/// Whether a library that asks for these `names` may be in the way: for one of [`HANDLERS`] or of `more`, or nobody can say for what.
fn asks_for_one(names: Option<Vec<u8>>, more: &[&[u8]]) -> bool {
    names.is_none_or(|names| has_one(&names, more))
}

/// Whether one of `objects`, which are loaded, may be. (What came with the system may ask for anything, and leaves these as they are.)
fn may_handle(objects: impl IntoIterator<Item = Object>, more: &[&[u8]]) -> bool {
    let mut others = objects.into_iter().filter(|o| !o.came_with_the_system());
    others.any(|o| asks_for_one(o.asks_for(), more))
}

/// Which objects the process had before a library was loaded, where that matters: something may still be read that isn't made.
pub(crate) struct Watch(Option<HashSet<usize>>);

fn watches() -> bool {
    OURS.load(SeqCst) && !ALL_MADE.load(SeqCst)
}

/// The library `path` is about to be loaded. One that has signals' handlers of its own, or blocks signals, may be in the way of a
/// read that waits for its bytes. All of these are made first, and none is left from then on. (One without a directory in
/// its name is looked for by the loader, and looked at afterwards.)
pub(crate) fn loading(path: &core::ffi::CStr) -> Watch {
    let path = path.to_str().ok().map(Path::new);
    let file = path.filter(|p| p.components().nth(1).is_some());
    // (where there's no such file there will be no library, or the loader finds another one)
    let file = file.filter(|f| watches() && f.exists());
    if file.is_some_and(|f| asks_for_one(super::objects::names_in(f), &[])) {
        no_more();
    }
    Watch(watches().then(super::objects::bases))
}

/// The library is loaded, or isn't; what it does as it's loaded is done.
pub(crate) fn loaded(watch: Watch) {
    if let Some(before) = watch.0 {
        // (with those that it needs)
        let all = || super::objects::objects().into_iter();
        look(|| may_handle(all().filter(|o| !before.contains(&o.base)), &[]));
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

    /// spec 017 FR83: a library that asks for a signal's handler is known by the names that it asks for, each of them whole: what ends like one of them is another function.
    #[test]
    #[cfg(unix)]
    fn a_library_is_known_by_whole_names() {
        // (those that the C library has of the same functions, and macOS' `_` in front of each)
        for name in [
            "sigaction",
            "_sigaction",
            "__sigaction",
            "__libc_sigaction",
            "signal",
            "bsd_signal",
            "__sysv_signal",
            "sighold",
            "pthread_sigmask",
            "dlopen",
            "__libc_dlopen_mode",
            "_task_set_exception_ports",
        ] {
            assert!(
                has_one(format!("lean_inc\0{name}\0").as_bytes(), &[]),
                "{name}"
            );
        }
        // (that wake a thread, send a signal or say its name, and a program's own)
        for name in [
            "pthread_cond_signal",
            "cnd_signal",
            "_pthread_cond_signal",
            "strsignal",
            "gsignal",
            "psignal",
            "g_cond_signal",
            "my_sigaction",
            "signals",
            "sigactions",
            "_",
            "",
        ] {
            assert!(
                !has_one(format!("lean_inc\0{name}\0").as_bytes(), &[]),
                "{name}"
            );
        }
        assert!(!has_one(b"", &[]) && !has_one(&[0; 100], &[]));
        // (a program's own code is asked for more)
        for name in [
            "syscall",
            "setrlimit",
            "__prlimit64",
            "pthread_attr_setstacksize",
            "_beginthreadex",
        ] {
            let names = format!("lean_inc\0{name}\0");
            assert!(!has_one(names.as_bytes(), &[]) && has_one(names.as_bytes(), AT_ANY_MOMENT));
        }
    }

    /// spec 017 FR83: whoever has an exception port on macOS, the process's or the calling thread's, is known; and the process has as many rights as before, however often it's asked.
    #[test]
    #[cfg(target_vendor = "apple")]
    #[allow(deprecated, reason = "libc's own binding")]
    fn whoever_is_asked_before_signals_is_known() {
        use crate::fault::is_asked_before_signals;
        use libc::{kern_return_t, mach_port_t, mach_task_self};
        unsafe extern "C" {
            fn mach_port_allocate(
                of: mach_port_t,
                right: u32,
                port: *mut mach_port_t,
            ) -> kern_return_t;
            fn mach_port_insert_right(
                of: mach_port_t,
                name: mach_port_t,
                port: mach_port_t,
                how: u32,
            ) -> kern_return_t;

            fn mach_port_get_refs(
                of: mach_port_t,
                name: mach_port_t,
                right: u32,
                refs: *mut u32,
            ) -> kern_return_t;
            fn task_set_exception_ports(
                of: mach_port_t,
                kinds: u32,
                port: mach_port_t,
                how: i32,
                state: i32,
            ) -> kern_return_t;
            fn thread_set_exception_ports(
                of: mach_port_t,
                kinds: u32,
                port: mach_port_t,
                how: i32,
                state: i32,
            ) -> kern_return_t;
        }
        // (`MACH_PORT_RIGHT_SEND` and `_RECEIVE`, `MACH_MSG_TYPE_MAKE_SEND`, `EXCEPTION_DEFAULT`; the kinds: a bad access, and an arithmetic one)
        const SEND: u32 = 0;
        const RECEIVE: u32 = 1;
        const MAKE: u32 = 20;
        const DEFAULT: i32 = 1;
        const ACCESS: u32 = 1 << 1;
        const ARITHMETIC: u32 = 1 << 3;
        // (other tests read where nobody can)
        if !crate::tests::goes_on_alone("late::tests::whoever_is_asked_before_signals_is_known") {
            return;
        }
        // SAFETY: a port of the test's own, set for this process and this thread alone, and taken away again.
        unsafe {
            let (me, mut port) = (mach_task_self(), 0);
            assert!(!is_asked_before_signals(), "nobody has set one");
            assert_eq!(mach_port_allocate(me, RECEIVE, &mut port), 0);
            assert_eq!(mach_port_insert_right(me, port, port, MAKE), 0);
            let rights = || {
                let mut n = 0;
                assert_eq!(mach_port_get_refs(me, port, SEND, &mut n), 0);
                n
            };
            let thread = libc::pthread_mach_thread_np(libc::pthread_self());
            let task = |kinds, port| task_set_exception_ports(me, kinds, port, DEFAULT, 0);
            let its = |kinds, port| thread_set_exception_ports(thread, kinds, port, DEFAULT, 0);
            assert_eq!(task(ARITHMETIC, port), 0);
            assert!(!is_asked_before_signals(), "one for something else");
            for set in [&task as &dyn Fn(u32, mach_port_t) -> i32, &its] {
                assert_eq!(set(ACCESS, port), 0);
                let before = rights();
                assert!((0..100).all(|_| is_asked_before_signals()));
                assert_eq!(rights(), before, "what it was given goes back");
                assert_eq!(set(ACCESS, 0), 0);
                assert!(!is_asked_before_signals(), "it's taken away again");
            }
            // (another thread's is that one's)
            assert_eq!(its(ACCESS, port), 0);
            std::thread::spawn(|| assert!(!is_asked_before_signals()))
                .join()
                .unwrap();
            assert_eq!(its(ACCESS, 0), 0);
        }
    }

    /// What a library asks for is read from its file, and it's the same that it says once it's loaded. A Rust program has a handler for a stack that has run over, so this one asks for some of these names; and what came
    /// with it or with the system isn't in the way, whatever it asks for. A file that is no library says nothing.
    #[test]
    fn what_a_library_asks_for_is_read_from_its_file() {
        use super::super::objects::{names_in, objects};
        // (other tests load libraries)
        let test = "late::tests::what_a_library_asks_for_is_read_from_its_file";
        if !crate::tests::goes_on_alone(test) {
            return;
        }
        let here = has_one as *const () as usize;
        let program = std::env::current_exe().unwrap();
        let loaded = objects().iter().find(|o| o.has(here)).unwrap().asks_for();
        let all_of = |names: Option<Vec<u8>>| {
            let names = names.expect("its tables say it");
            let each = names.split(|b| *b == 0).map(<[u8]>::to_vec);
            each.collect::<HashSet<_>>()
        };
        assert!(asks_for_one(names_in(&program), &[]) && asks_for_one(loaded.clone(), &[]));
        assert_eq!(all_of(names_in(&program)), all_of(loaded));
        let (own, others): (Vec<_>, Vec<_>) = objects().into_iter().partition(|o| o.has(here));
        assert!(may_handle(own, &[]) && !others.is_empty() && !may_handle(None, &[]));

        // (the C library is one of these: it has all of them, and asks nobody for one)
        assert!(!may_handle(others, &[]));
        assert!(!may_handle(super::super::objects::beside_sleans(), &[]));
        let none = program.with_extension("no-library");
        for text in [
            &b""[..],
            b"MZ",
            b"text that's no library, and longer than any head of one is",
            &[0; 4096],
        ] {
            std::fs::write(&none, text).unwrap();
            assert_eq!(names_in(&none), None, "nobody can say it");
        }
        std::fs::remove_file(&none).unwrap();
        assert_eq!(names_in(&none), None, "no file");
    }

    /// A file that's cut short, or has other numbers in its head, is no library or says some names, and never anything else.
    #[test]
    fn a_damaged_file_is_read_to_its_end() {
        use super::super::objects::names_in;
        let program = std::env::current_exe().unwrap();
        let bytes = std::fs::read(&program).unwrap();
        let damaged = program.with_extension("damaged");
        let says = |bytes: &[u8]| {
            std::fs::write(&damaged, bytes).unwrap();
            names_in(&damaged)
        };
        for length in [1, 60, 64, 100, 400, 4096, 70_000] {
            assert_eq!(says(&bytes[..length]), None, "{length} bytes");
        }
        for at in 0..600 {
            for to in [0, 0x7f, 0xff] {
                let mut head = bytes[..1 << 16].to_vec();
                head[at] = to;
                let _ = says(&head);
            }
        }
        std::fs::remove_file(&damaged).unwrap();
    }

    /// The program that says so is slean's own, whatever name the loader has for it.
    #[test]
    fn this_program_is_not_in_its_own_way() {
        look_around();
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
        let Room { at, len } = room().expect("addresses");
        assert!(is_late(at) && is_late(at + len - 1) && at % 4096 == 0);
        assert!(!is_late(at - 1) && !is_late(at + len) && !is_late(here));
        assert_eq!(room(), Some(Room { at, len }), "once");
        let other = super::super::pages::new(4096).expect("memory");
        assert!(!is_late(other), "nobody else is given it");
        // SAFETY: new memory of the test's own.
        unsafe { super::super::pages::free(other, 4096) };
        assert_eq!(read(here), Answer::NotOurs);
    }
}
