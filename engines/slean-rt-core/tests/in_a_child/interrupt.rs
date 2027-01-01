//! A thread that does something else at any moment, wherever it is in this program's code, and then goes on.

/// The calling thread, for [`interrupts`].
pub struct Me(imp::Thread);

/// The calling thread. It stays there while somebody [`interrupts`] it.
pub fn me() -> Me {
    Me(imp::me())
}

/// Each thread that's interrupted from now on does `f`, which takes no lock and no memory. Once in a process.
pub fn does(f: fn()) {
    imp::does(f);
}

/// The thread `who` does that now, and goes on after it; or it doesn't, where it's in the system's code just now, or does it already.
pub fn interrupts(who: &Me) {
    imp::interrupts(&who.0);
}

/// The thread `who` stands still for [`A_WHILE`] from about now on. It waits for somebody, and holds no lock.
pub fn holds_up(who: &Me) {
    imp::holds_up(&who.0);
}

const A_WHILE: std::time::Duration = std::time::Duration::from_millis(10);

#[cfg(unix)]
mod imp {
    use std::ffi::c_void;
    use std::ops::Range;
    use std::sync::OnceLock;

    pub type Thread = libc::pthread_t;

    /// What it does, and where this program's code lies.
    static DOES: OnceLock<(fn(), Vec<Range<usize>>)> = OnceLock::new();

    pub fn me() -> Thread {
        // SAFETY: a question about the calling thread.
        unsafe { libc::pthread_self() }
    }

    pub fn does(f: fn()) {
        extern "C" fn there(_: i32, _: *mut libc::siginfo_t, context: *mut c_void) {
            // SAFETY: what the kernel gave this handler.
            let at = unsafe { slean_os::fault::stopped_at(context) };
            let (does, own) = DOES.get().unwrap();
            if own.iter().any(|part| part.contains(&at)) {
                does();
            }
        }
        let own = slean_os::objects::objects().swap_remove(0).code;
        DOES.set((f, own)).unwrap();
        // SAFETY: a handler that does no more than it may.
        unsafe {
            let mut action: libc::sigaction = std::mem::zeroed();
            action.sa_sigaction = there as *const () as usize;
            action.sa_flags = libc::SA_SIGINFO | libc::SA_RESTART;
            assert_eq!(
                libc::sigaction(libc::SIGUSR1, &action, std::ptr::null_mut()),
                0
            );
        }
    }

    pub fn interrupts(who: &Thread) {
        // SAFETY: a thread that's still there (`me`).
        unsafe { libc::pthread_kill(*who, libc::SIGUSR1) };
    }

    pub fn holds_up(who: &Thread) {
        extern "C" fn there(_: i32) {
            std::thread::sleep(super::A_WHILE);
        }
        // SAFETY: a handler that only sleeps; and a thread that's still there (`me`).
        unsafe {
            libc::signal(libc::SIGUSR2, there as *const () as usize);
            libc::pthread_kill(*who, libc::SIGUSR2);
        }
    }
}

/// Windows has no signals: the thread is stopped, its registers are noted, and it goes on with others.
#[cfg(windows)]
mod imp {
    use std::os::windows::io::{AsRawHandle as _, FromRawHandle as _, OwnedHandle};
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicBool, AtomicPtr, Ordering};
    use windows_sys::Win32::Foundation::{DUPLICATE_SAME_ACCESS, DuplicateHandle, GetLastError};
    use windows_sys::Win32::System::Diagnostics::Debug as debug;
    use windows_sys::Win32::System::LibraryLoader::GetModuleHandleW;
    use windows_sys::Win32::System::Threading as threads;

    /// The thread, and whether it does it just now: then nobody interrupts it, as a signal waits while its handler runs.
    pub struct Thread {
        handle: OwnedHandle,
        does: &'static AtomicBool,
    }

    thread_local! {
        static DOES_IT: &'static AtomicBool = Box::leak(Box::new(AtomicBool::new(false)));
    }

    static DOES: std::sync::OnceLock<(fn(), std::ops::Range<usize>)> = std::sync::OnceLock::new();

    /// The registers that the thread goes on with, once it has done it.
    static WAS: AtomicPtr<debug::CONTEXT> = AtomicPtr::new(std::ptr::null_mut());

    /// One interrupts at a time.
    static ONE: Mutex<()> = Mutex::new(());

    pub fn me() -> Thread {
        // SAFETY: one more handle for the calling thread, in place of the word for whoever's asking.
        unsafe {
            let (all, mut own) = (threads::GetCurrentProcess(), std::ptr::null_mut());
            let me = threads::GetCurrentThread();
            let is = DuplicateHandle(all, me, all, &mut own, 0, 0, DUPLICATE_SAME_ACCESS);
            assert_ne!(is, 0);
            Thread {
                handle: OwnedHandle::from_raw_handle(own),
                does: DOES_IT.with(|does| *does),
            }
        }
    }

    pub fn does(f: fn()) {
        // SAFETY: this program's own header: where its second part lies, and there how long the program is in memory.
        let own = unsafe {
            let at = GetModuleHandleW(std::ptr::null()) as *const u8;
            let more = at.add(0x3c).cast::<u32>().read() as usize;
            let len = at.add(more + 0x50).cast::<u32>().read() as usize;
            at.addr()..at.addr() + len
        };
        DOES.set((f, own)).unwrap();
    }

    /// What it goes on with.
    unsafe extern "system" fn there() {
        let was = WAS.swap(std::ptr::null_mut(), Ordering::AcqRel);
        DOES.get().unwrap().0();
        DOES_IT.with(|does| does.store(false, Ordering::Release));
        // SAFETY: the registers that this thread had.
        unsafe { debug::RtlRestoreContext(was, std::ptr::null()) }
    }

    pub fn interrupts(who: &Thread) {
        let _one = ONE.lock().unwrap();
        // (nothing here takes memory while the other thread stands still: it may be the one that has the lock for that. And what's noted stays: the thread reads it as it goes on)
        let was = Box::leak(Box::new(Aligned(unsafe { std::mem::zeroed() })));
        let does = who.does;
        let who = who.handle.as_raw_handle();
        let own = &DOES.get().unwrap().1;
        // SAFETY: a thread that's still there (`me`), which has nothing in the 256 bytes below its frames, and goes on as in a call: 8 bytes beside a multiple of 16.
        unsafe {
            if threads::SuspendThread(who) == u32::MAX {
                return;
            }
            was.0.ContextFlags = debug::CONTEXT_FULL_AMD64;
            let is_free = WAS.load(Ordering::Acquire).is_null() && !does.load(Ordering::Acquire);
            let is = is_free && debug::GetThreadContext(who, &mut was.0) != 0;
            if is && own.contains(&(was.0.Rip as usize)) {
                WAS.store(&mut was.0, Ordering::Release);
                does.store(true, Ordering::Release);
                let mut to = Aligned(was.0);
                to.0.Rip = there as *const () as u64;
                to.0.Rsp = ((was.0.Rsp - 256) & !15) - 8;
                let is_set = debug::SetThreadContext(who, &to.0) != 0;
                let why = GetLastError();
                threads::ResumeThread(who);
                // (else the test would wait for good for what never comes)
                assert!(is_set, "the thread's registers can't be set: error {why}");
                return;
            }
            threads::ResumeThread(who);
        }
    }

    pub fn holds_up(who: &Thread) {
        let who = who.handle.as_raw_handle();
        // SAFETY: a thread that's still there (`me`), and goes on in the end.
        unsafe {
            threads::SuspendThread(who);
            std::thread::sleep(super::A_WHILE);
            threads::ResumeThread(who);
        }
    }

    /// At a multiple of 16: Windows refuses registers that lie elsewhere (error 998), and wine takes them.
    #[repr(align(16))]
    struct Aligned(debug::CONTEXT);
}
