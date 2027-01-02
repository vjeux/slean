//! A readable error on stack overflow: a SIGSEGV/SIGBUS handler on Unix (running on an alternate
//! signal stack) and a vectored exception handler (`EXCEPTION_STACK_OVERFLOW`) on Windows that
//! aborts with "Stack overflow detected. Aborting.". Ported from `src/runtime/stack_overflow.cpp`
//! (Lean 4, Apache 2.0), itself a port of Rust's `std::sys::pal::*::stack_overflow`.

#[cfg(unix)]
use core::ffi::c_void;
use slean_base::sync::OnceLock;
#[cfg(unix)]
use slean_os::fault::{may_not, stopped_at};

/// The stack that a thread runs on, for the end of a run on it.
#[derive(Clone, Copy)]
pub(crate) struct Stack {
    /// Its lowest address, 0 when not noted.
    pub(crate) low: usize,
    /// Whether the system said that, or whoever made the stack.
    pub(crate) said: bool,
    /// An address near the first frame on it.
    pub(crate) first: usize,
}

#[cfg(unix)]
thread_local! {
    static STACK: core::cell::Cell<Stack> = const {
        core::cell::Cell::new(Stack { low: 0, said: false, first: 0 })
    };
}

/// Notes where the calling thread's stack ends, which the handler then reads instead of asking the
/// C library, whose answer allocates: a stack can overflow in the allocator. Called as the thread
/// starts.
#[cfg(unix)]
pub(crate) fn note_stack() {
    STACK.set(Stack {
        low: slean_base::stack::end(),
        said: slean_base::stack::noted_end().is_some(),
        first: slean_base::stack::here().max(STACK.get().first),
    });
}

/// What was noted of the calling thread's stack while it ran on that, by [`note_stack`] or by whoever started the thread. For a signal handler, which
/// runs on a stack of its own: nothing here goes by where that one is.
#[cfg(unix)]
fn known_stack() -> Option<Stack> {
    let noted = STACK.try_with(core::cell::Cell::get).ok()?;
    if noted.low != 0 {
        return Some(noted);
    }
    Some(Stack {
        low: slean_base::stack::noted_end()?,
        said: true,
        first: slean_base::stack::noted_first()?,
    })
}

/// As on the others. (The thread's own record says it, for a handler, too, which runs on the same stack: there's nothing of the thread's own above its first frame.)
#[cfg(windows)]
fn known_stack() -> Option<Stack> {
    let (low, size) = slean_os::stack()?;
    let first = low + size;
    let said = true;
    Some(Stack { low, said, first })
}

/// The stack that the calling thread runs on. (Not for a signal handler: [`known_stack`].)
#[cfg(unix)]
pub(crate) fn noted_stack() -> Stack {
    if STACK.get().low == 0 {
        note_stack();
    }
    STACK.get()
}

/// The calling thread goes on on `stack` ([`crate::second_stack`]).
#[cfg(unix)]
pub(crate) fn set_noted_stack(stack: Stack) {
    STACK.set(stack);
}

/// spec 010 FR103: what Lean's interpreter says where a recursion has used up the stack, and which code Lean would interpret. slean
/// compiles that code just in time, and such code doesn't look at how much is left: the handler finds it at the stack's end.
struct DeepRecursion {
    /// Whether an address is in it. (Asked in a signal handler.)
    interprets: fn(usize) -> bool,
    /// The error, as an exception's that nothing catches is said.
    uncaught: String,
    /// How long what stands before the error itself is there.
    before: usize,
}

static DEEP_RECURSION: OnceLock<DeepRecursion> = OnceLock::new();

/// See [`DeepRecursion`]: set as a process starts that runs Lean code just in time.
pub fn on_deep_recursion(interprets: fn(usize) -> bool, says: &str) {
    let uncaught = slean_base::panic::uncaught_says("lean::throwable", says);
    let _ = DEEP_RECURSION.set(DeepRecursion {
        interprets,
        before: uncaught.len() - says.len(),
        uncaught,
    });
}

impl DeepRecursion {
    /// The error without what's said before it where nothing catches it.
    fn itself(&self) -> &[u8] {
        &self.uncaught.as_bytes()[self.before..]
    }

    /// The recursion that has used up the stack whose lowest address is `low`, if it's one that Lean would interpret: if such
    /// code has a call in the last [`slean_base::stack::MARGIN`] bytes, which Lean's interpreter leaves free. (A return address that an
    /// earlier call left in a frame counts too: then a recursion of Lean's own is taken for the user's.)
    ///
    /// # Safety
    /// The calling thread's stack can be read from `low` up to `top`.
    unsafe fn at(low: usize, top: usize) -> Option<&'static DeepRecursion> {
        let deep = DEEP_RECURSION.get()?;
        let word = size_of::<usize>();
        let last = low.next_multiple_of(word)..top.min(low + slean_base::stack::MARGIN);
        // SAFETY: the caller's contract; any bytes are a word.
        let returns_to = |at: usize| (deep.interprets)(unsafe { *(at as *const usize) });
        last.step_by(word).any(returns_to).then_some(deep)
    }
}

/// spec 010 FR112: the end of the process after a deep recursion on the thread of Lean's shell, which takes that error: in the handler, `says` it
/// first. What a program has written goes out, to its files too. Another thread may hold a stream for good, so nobody waits longer than two
/// seconds.
fn end_shell(says: &[u8]) -> ! {
    slean_os::says(says);
    // SAFETY: a handler and a thread that only end the process; with no stream named, all that are open are written.
    unsafe {
        #[cfg(unix)]
        {
            extern "C" fn end(_: i32) {
                crate::ending::force_exit(1)
            }
            libc::signal(libc::SIGALRM, end as *const () as usize);
            libc::alarm(2);
        }
        #[cfg(windows)]
        {
            use windows_sys::Win32::System::Threading::{CreateThread, Sleep};
            unsafe extern "system" fn end(_: *mut core::ffi::c_void) -> u32 {
                // SAFETY: it has no preconditions.
                unsafe { Sleep(2000) };
                crate::ending::force_exit(1)
            }
            let none = core::ptr::null();
            CreateThread(none, 0, Some(end), none.cast(), 0, core::ptr::null_mut());
        }
        libc::fflush(core::ptr::null_mut());
    }
    crate::ending::force_exit(1)
}

/// What's said of a stack overflow that isn't an interpreted recursion's.
const OVERFLOW: &str = "\nStack overflow detected. Aborting.\n";

/// The calling thread's stack has run over, in the recursion `deep` if it's one of those: spec 044 FR10: only its session ends, if it's in one that `ends_alone`; else the process, or its build goes on in another.
/// For a handler.
fn ran_over(deep: Option<&'static DeepRecursion>, ends_alone: bool) -> ! {
    if let Some(says) = deep.filter(|_| slean_base::panic::runs_shell()) {
        let says = says.itself();
        if ends_alone {
            crate::stop::stop(crate::stop::Stop::Exit(1), says);
        }
        end_shell(says)
    }
    slean_base::crash::note("stack overflow", b"");
    let says = deep.map_or(OVERFLOW, |deep| &deep.uncaught).as_bytes();
    if ends_alone {
        crate::stop::stop(crate::stop::ABORTED, says);
    }
    slean_os::says(says);
    crate::runs::fatal(slean_os::fault::ABORT, true);
    // SAFETY: the process's end.
    unsafe { libc::abort() }
}

/// How much of a thread's stack stays beside what's needed of it: frames whose size is not
/// known to the byte.
const KEPT: usize = 64 * 1024;

/// The stack that the calling thread runs on, and down to where others may read it: the frames from its innermost scope up ([`slean_base::sync::scope`]), and the thread's own data above its first frame.
fn kept_of_stack() -> Option<(Stack, usize)> {
    let on = known_stack().filter(|on| on.said)?;
    let lent = slean_base::sync::lent_above();
    Some((on, lent.map_or(on.first, |lent| lent.min(on.first))))
}

/// spec 044 FR58: gives back the memory that the calling thread's stack has below where it is, a deep recursion's 1 GiB, but for what others may read. Usable
/// in a signal handler.
pub(crate) fn give_back_stack() {
    let Some((Stack { low, first, .. }, kept)) = kept_of_stack() else {
        return;
    };
    let here = slean_base::stack::here();
    // (a stack overflow's handler runs on a stack of its own on Linux and macOS)
    let kept = match (low..first).contains(&here) {
        true => kept.min(here),
        false => kept,
    };
    let end = kept.saturating_sub(KEPT) & !(slean_os::page_size() - 1);
    if end > low {
        // SAFETY: whole pages of the calling thread's own stack, below every frame that is used
        // again or read by another thread.
        unsafe { slean_os::give_back_stack(low, end) };
    }
}

/// spec 044 FR10: the calling thread never runs again. It sleeps for good, and before that it gives back the memory of its stack ([`give_back_stack`]), a runaway recursion's 1 GiB: it goes up for that as far as it can, as it may be anywhere on it. Usable in a signal handler.
pub(crate) fn leave() -> ! {
    extern "C" fn sleeps() -> ! {
        give_back_stack();
        slean_os::sleeps_for_good()
    }
    if let Some((Stack { low, first, .. }, kept)) = kept_of_stack() {
        let here = slean_base::stack::here();
        let top = kept.saturating_sub(KEPT);
        let is_below = here < top || !(low..first).contains(&here);
        if is_below && top > low + 2 * KEPT {
            // SAFETY: an address on the thread's own stack, below which nobody reads anything; it has been further down, or has memory there as it comes; and this thread, stopped anywhere, drops nothing any more.
            unsafe { slean_os::goes_on_at(top, sleeps) }
        }
    }
    sleeps()
}

/// The lowest address of the calling thread's stack, if `addr` is one of its guard's: the stack has run over.
#[cfg(unix)]
fn stack_that_ends_at(addr: usize) -> Option<usize> {
    let noted = STACK.try_with(core::cell::Cell::get);
    let (low, said) = match noted {
        Ok(on) if on.low != 0 => (on.low, on.said),
        // (a thread that nobody noted: asked for it now, the system may allocate, and it is all there is)
        _ => {
            let low = slean_base::stack::end();
            (low, slean_base::stack::noted_end().is_some())
        }
    };
    // (Where nobody said it, the end is some frames above what is taken for it, and nothing but the guard faults between
    // the two.)
    let above = if said { 0 } else { slean_base::stack::MARGIN };
    // close enough; the actual guard might be bigger, but it's unlikely a Lean function will
    // have stack frames that big. The stack guard is *below* the stack.
    // SAFETY: `sysconf` has no preconditions.
    let guard = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize;
    let is = low.wrapping_sub(guard) <= addr && addr < low + above;
    // (else it begins with the page above the one that was touched)
    is.then(|| {
        if said {
            low
        } else {
            (addr / guard + 1) * guard
        }
    })
}

/// spec 017 FR83: whether somebody at `pc` read at `addr`, where an object is made at the first look at it, and it's there now. Where it can't be made the
/// process ends, with the name of the file that it would be made from. For a handler.
fn made_now(addr: usize, pc: usize) -> bool {
    use slean_os::late::{self, Answer};
    match late::read(addr) {
        Answer::Ready => true,
        Answer::NotOurs => false,
        Answer::Ends(file, what) => {
            // (a long path loses its end)
            let (mut message, mut n) = ([0u8; 1024], 0);
            for part in ["error: failed to read '", file, "': ", what, "\n"] {
                let room = &mut message[n..1024 - 100 * usize::from(part == file)];
                let len = part.len().min(room.len());
                room[..len].copy_from_slice(&part.as_bytes()[..len]);
                n += len;
            }
            // spec 044 FR10: in a session, only the session ends
            if !crate::stop::in_system_code(pc) {
                crate::stop::stop(crate::stop::Stop::Exit(1), &message[..n]);
            }
            slean_os::says(&message[..n]);
            crate::runs::fatal(slean_os::fault::ABORT, true);
            crate::ending::force_exit(1)
        }
    }
}

/// [`made_now`], of a signal.
///
/// # Safety
/// What the kernel gave the handler of `signum`.
#[cfg(unix)]
unsafe fn signal_made_now(signum: i32, info: *mut libc::siginfo_t, context: *mut c_void) -> bool {
    // SAFETY: the caller's contract. `errno`'s place is the calling thread's to use in a handler.
    unsafe {
        let wanted = slean_os::fault::wanted(signum, info);
        let Some(addr) = wanted.filter(|&addr| slean_os::late::is_late(addr)) else {
            return false;
        };
        // (the read may be between a system call and the question for its error)
        let errno = *crate::os::errno_location();
        let made = made_now(addr, stopped_at(context));
        *crate::os::errno_location() = errno;
        made
    }
}

#[cfg(unix)]
extern "C" fn segv_handler(signum: i32, info: *mut libc::siginfo_t, context: *mut c_void) {
    // SAFETY: what the kernel gave this handler.
    if unsafe { signal_made_now(signum, info, context) } {
        return;
    }
    crashed(signum, info, context)
}

/// The end of the process, or of its session, at the signal `signum`.
#[cfg(unix)]
fn crashed(signum: i32, info: *mut libc::siginfo_t, context: *mut c_void) {
    // SAFETY: the kernel calls this handler (installed with SA_SIGINFO) with a valid `info` and
    // context; `write`, `abort` and `sigaction` are async-signal-safe; an all-zero `sigaction`
    // (integers, a signal mask, a handler address) is a valid value.
    unsafe {
        if let Some(low) = stack_that_ends_at((*info).si_addr().addr()) {
            // (where nobody noted the stack nobody can say how far up it may be read)
            let deep = DeepRecursion::at(low, known_stack().map_or(low, |on| on.first));
            ran_over(deep, !crate::stop::in_system_code(stopped_at(context)))
        } else {
            // spec 003 FR32
            if may_not(signum, info, context) {
                slean_os::says(slean_os::fault::NOT_ALLOWED);
            }
            slean_base::crash::note_signal(signum);
            crate::runs::fatal(signum, true);
            // reset the signal handler and return: the fault happens again with the default action
            let mut action: libc::sigaction = core::mem::zeroed();
            action.sa_sigaction = libc::SIG_DFL;
            libc::sigaction(signum, &action, core::ptr::null_mut());
        }
    }
}

/// Whether the calling thread's stack has room for what makes a page. An exception's handler runs on the thread's own stack there, and a stack that ended while it's at that would leave what it has
/// begun half done: so it has run over before that. (A signal's has one of its own, [`slean_os::SignalStack`].)
#[cfg(windows)]
fn has_room_for_a_handler() -> bool {
    /// More than is ever needed (slean-pages' `a_handler_has_room_for_it`), optimized or not.
    const NEEDS: usize = 40_000;
    /// The pages that the system takes to say that the stack has run over.
    const ENDS: usize = 3 * 4096;
    /// What it keeps below them in each thread of slean's ([`slean_os::SignalStack`]).
    const IN_SLEANS: usize = 64 << 10;
    // (Code of Lean's that looks at how much is left leaves this free. What's between that and all of these is for what's called after that look, and for what Windows itself puts on the stack for the exception.)
    const _: () = assert!(slean_base::stack::MARGIN >= IN_SLEANS + ENDS + NEEDS + (12 << 10));
    let here = slean_os::stack_pointer();
    // (A thread that C code has started may have 64 KiB in all, and nothing is kept there: so the thread is asked.)
    let ends = |low| low + slean_os::kept_at_the_stacks_end() + ENDS;
    slean_os::stack().is_none_or(|(low, _)| here > ends(low) + NEEDS)
}

#[cfg(windows)]
unsafe extern "system" fn veh_handler(
    info: *mut windows_sys::Win32::System::Diagnostics::Debug::EXCEPTION_POINTERS,
) -> i32 {
    use windows_sys::Win32::Foundation::{EXCEPTION_STACK_OVERFLOW, GetLastError, SetLastError};
    use windows_sys::Win32::System::Diagnostics::Debug::{
        EXCEPTION_CONTINUE_EXECUTION, EXCEPTION_CONTINUE_SEARCH,
    };
    // SAFETY: Windows invokes the vectored handler with valid `info`, `ExceptionRecord` and `ContextRecord`; on stack overflow
    // the stack is read above the pointer that the thread had.
    unsafe {
        let (number, at) = {
            let its = &*(*info).ExceptionRecord;
            (its.ExceptionCode, its.ExceptionAddress as usize)
        };
        // (before anything else is asked: a system's library that reads there gets its bytes, too)
        let late = slean_os::fault::wanted(info).filter(|&addr| slean_os::late::is_late(addr));
        let has_run_over = late.is_some() && !has_room_for_a_handler();
        if let Some(addr) = late.filter(|_| !has_run_over) {
            // (the read may be between a system call and the question for its error)
            let (error, errno) = (GetLastError(), *crate::os::errno_location());
            let made = made_now(addr, at);
            *crate::os::errno_location() = errno;
            SetLastError(error);
            if made {
                return EXCEPTION_CONTINUE_EXECUTION;
            }
        }
        // (one of them may have been loaded since)
        let is_the_system_s = || slean_os::objects::is_the_system_s(at);
        let in_system_code = crate::stop::in_system_code(at);
        if number == EXCEPTION_STACK_OVERFLOW || has_run_over {
            let in_system_code = in_system_code || is_the_system_s();
            let low = (*(*info).ContextRecord).Rsp as usize;
            let top = slean_os::stack().map_or(low, |(low, size)| low + size);
            ran_over(DeepRecursion::at(low, top), !in_system_code)
        }
        // (Windows' own libraries take some of what they do themselves. What nobody takes comes to `slean_os::fault::before_the_end`.)
        let takes = slean_os::fault::ends_the_process(number) && !in_system_code;
        if takes && !is_the_system_s() {
            // spec 003 FR32
            if slean_os::fault::may_not(info) {
                slean_os::says(slean_os::fault::NOT_ALLOWED);
            }
            slean_base::crash::note_signal(number);
            crate::runs::fatal(number, true);
        }
    }
    EXCEPTION_CONTINUE_SEARCH
}

/// The handler is there before a program's `main`. Rust's standard library looks for one as a Rust program starts, and with
/// none there it installs its own, whose message is another ("thread ... has overflowed its stack") and which ends the
/// process where only a session should end (spec 044 FR10). It also gives each thread a signal stack for it then: two of
/// the mappings of which a system may allow a process 65,530 (spec 010 FR93).
#[cfg(unix)]
#[used]
#[cfg_attr(target_os = "linux", unsafe(link_section = ".init_array"))]
#[cfg_attr(target_os = "macos", unsafe(link_section = "__DATA,__mod_init_func"))]
static BEFORE_MAIN: extern "C" fn() = {
    extern "C" fn before_main() {
        install();
    }
    before_main
};

/// What runs on a thread while it's in one of these handlers: no other one (an object's page is made there, spec 017 FR83), but for what a mistake in the handler itself brings. That's a crash as any other then. (With
/// the signal blocked Linux ends the process and says nothing, and macOS has the thread make the same mistake again for good.)
///
/// # Safety
/// None: fills plain structures.
#[cfg(unix)]
unsafe fn is_alone(action: &mut libc::sigaction) {
    action.sa_flags |= libc::SA_NODEFER;
    // SAFETY: as said.
    unsafe {
        libc::sigfillset(&mut action.sa_mask);
        for signum in [libc::SIGSEGV, libc::SIGBUS] {
            libc::sigdelset(&mut action.sa_mask, signum);
        }
    }
}

/// Installs the handler, unless there's one already.
#[cfg(unix)]
fn install() {
    for signum in [libc::SIGSEGV, libc::SIGBUS] {
        // SAFETY: `sigaction` reads the current action into a zeroed (valid) struct, then installs
        // `segv_handler`, an `extern "C"` function of the SA_SIGINFO handler's signature.
        unsafe {
            let mut action: libc::sigaction = core::mem::zeroed();
            libc::sigaction(signum, core::ptr::null(), &mut action);
            if action.sa_sigaction == libc::SIG_DFL {
                action.sa_flags = libc::SA_SIGINFO | libc::SA_ONSTACK;
                action.sa_sigaction = segv_handler as *const () as usize;
                is_alone(&mut action);
                libc::sigaction(signum, &action, core::ptr::null_mut());
            }
        }
    }
    slean_os::late::handled_by(slean_os::late::Handler {
        in_place: others::is_ours_in_place,
        take_back: others::take_back,
    });
}

/// spec 017 FR83: a library's handler for a read where nobody can in the place of slean's ([`CLOSED`]). slean's goes in front of it, and gives it all that isn't for slean:
/// to the library it's as if slean's weren't there.
#[cfg(unix)]
mod others {
    use core::ffi::c_void;
    use slean_base::sync::OnceLock;
    use slean_os::fault::CLOSED;

    static THEIRS: OnceLock<libc::sigaction> = OnceLock::new();

    fn now() -> Option<libc::sigaction> {
        // SAFETY: `sigaction` fills in the plain structure that it's given.
        unsafe {
            let mut action: libc::sigaction = core::mem::zeroed();
            (libc::sigaction(CLOSED, core::ptr::null(), &mut action) == 0).then_some(action)
        }
    }

    fn is_ours(action: &libc::sigaction) -> bool {
        let ours = [super::segv_handler, in_front];
        ours.iter()
            .any(|h| action.sa_sigaction == *h as *const () as usize)
    }

    pub(super) fn is_ours_in_place() -> bool {
        now().is_some_and(|action| is_ours(&action))
            && !is_blocked()
            && !slean_os::fault::is_asked_before_signals()
    }

    /// Whether the calling thread has the signal blocked, and with it each one that it starts: a read that needs the handler ends the process
    /// then. Whoever starts a program can have done so.
    fn is_blocked() -> bool {
        // SAFETY: `pthread_sigmask` only fills in the plain set that it's given, and that's what is looked at.
        unsafe {
            let mut mask: libc::sigset_t = core::mem::zeroed();
            libc::pthread_sigmask(libc::SIG_SETMASK, core::ptr::null(), &mut mask) != 0
                || libc::sigismember(&mask, CLOSED) != 0
        }
    }

    /// slean's handler in front of a library's. (One of its own: a library that hands on what it doesn't know has the address of
    /// the one that was there before it, which must not hand it back.)
    extern "C" fn in_front(signum: i32, info: *mut libc::siginfo_t, context: *mut c_void) {
        // SAFETY: what the kernel gave this handler.
        unsafe {
            if !super::signal_made_now(signum, info, context) && !pass_on(signum, info, context) {
                super::crashed(signum, info, context);
            }
        }
    }

    pub(super) fn take_back() {
        let Some(theirs) = now().filter(|action| !is_ours(action)) else {
            return;
        };
        if THEIRS.set(theirs).is_err() {
            return;
        }
        let mut ours = theirs;
        ours.sa_sigaction = in_front as *const () as usize;
        ours.sa_flags |= libc::SA_SIGINFO | libc::SA_ONSTACK;
        ours.sa_flags &= !libc::SA_RESETHAND;
        // SAFETY: fills the plain structure that it's given; then a handler of the `SA_SIGINFO` form.
        unsafe {
            super::is_alone(&mut ours);
            libc::sigaction(CLOSED, &ours, core::ptr::null_mut());
        }
    }

    /// Whether a library's handler was given the signal.
    ///
    /// # Safety
    /// What the kernel gave slean's handler of `signum`.
    pub(super) unsafe fn pass_on(
        signum: i32,
        info: *mut libc::siginfo_t,
        context: *mut c_void,
    ) -> bool {
        let theirs = THEIRS.get().filter(|_| signum == CLOSED);
        let Some(theirs) =
            theirs.filter(|t| t.sa_sigaction != libc::SIG_DFL && t.sa_sigaction != libc::SIG_IGN)
        else {
            return false;
        };
        // SAFETY: the library's own handler, of the form that its flags say, called as the kernel would, with those signals
        // blocked that were, and those that it asked for.
        unsafe {
            let mut mask = (*(context as *const libc::ucontext_t)).uc_sigmask;
            for signal in 1..=64 {
                let its_own = signal == signum && theirs.sa_flags & libc::SA_NODEFER == 0;
                if its_own || libc::sigismember(&theirs.sa_mask, signal) == 1 {
                    libc::sigaddset(&mut mask, signal);
                }
            }
            libc::pthread_sigmask(libc::SIG_SETMASK, &mask, core::ptr::null_mut());
            if theirs.sa_flags & libc::SA_SIGINFO != 0 {
                let handler: extern "C" fn(i32, *mut libc::siginfo_t, *mut c_void) =
                    core::mem::transmute(theirs.sa_sigaction);
                handler(signum, info, context);
            } else {
                let handler: extern "C" fn(i32) = core::mem::transmute(theirs.sa_sigaction);
                handler(signum);
            }
        }
        true
    }
}

/// Installs the handler (unless one is already set), with room for it on the main thread.
pub fn initialize_stack_overflow() {
    // The main thread's signal stack lives for the whole process.
    core::mem::forget(slean_os::SignalStack::new());
    #[cfg(unix)]
    {
        note_stack();
        install();
    }
    #[cfg(windows)]
    // SAFETY: registers `veh_handler` as a process-wide vectored exception handler: in front of the one that Rust's standard library has there since before `main`, which says of a stack that has
    // run over what no `lean` says, and after which nobody comes to this one. (On Unix there's none of its: `BEFORE_MAIN`.)
    unsafe {
        windows_sys::Win32::System::Diagnostics::Debug::AddVectoredExceptionHandler(
            1,
            Some(veh_handler),
        );
    }
    // spec 017 FR83: whoever else wants to be asked there is asked before this one from then on: nobody sees that, and so nothing is left for later once a library is loaded that could (`late.rs`, `HANDLERS`).
    #[cfg(windows)]
    slean_os::late::handled_by(slean_os::late::Handler {
        in_place: || true,
        take_back: || (),
    });
}
