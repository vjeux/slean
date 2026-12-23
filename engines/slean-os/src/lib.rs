//! What only the operating system can say, as plain numbers. slean-base, slean-ir and the runtime all ask, and the
//! first two hold no such call: so this crate is below them, and one of SAFETY.md's tier 1. What slean makes of the
//! numbers is above it, in one place each: `slean_base::stack` calls [`stack`] and [`has_room_for`].
//!
//! Every function has an arm for Linux, macOS and Windows. On a system without one it does not compile.

/// Whether the environment has `name`, looked up where the C library keeps it: `slean_base::env` asks for a process
/// that has no memory to read it into.
pub fn has_variable(name: &core::ffi::CStr) -> bool {
    // SAFETY: a NUL-terminated name.
    !unsafe { libc::getenv(name.as_ptr()) }.is_null()
}

/// The calling thread's stack: its lowest address, and its size in bytes. `None` where the system fails to say (glibc
/// reads a file for a process's first thread, and allocates).
pub fn stack() -> Option<(usize, usize)> {
    #[cfg(all(unix, not(target_vendor = "apple")))]
    // SAFETY: the calling thread's own attributes, into locals: `pthread_getattr_np` initializes `attr`, which is
    // destroyed once.
    unsafe {
        let mut attr: libc::pthread_attr_t = core::mem::zeroed();
        if libc::pthread_getattr_np(libc::pthread_self(), &mut attr) != 0 {
            return None;
        }
        let (mut low, mut size) = (core::ptr::null_mut(), 0);
        let got = libc::pthread_attr_getstack(&attr, &mut low, &mut size) == 0;
        libc::pthread_attr_destroy(&mut attr);
        got.then_some((low.addr(), size))
    }
    #[cfg(target_vendor = "apple")]
    // SAFETY: queries of the calling thread. Darwin's pthreads give the stack's top (Lean's stackinfo.cpp).
    unsafe {
        let me = libc::pthread_self();
        let size = libc::pthread_get_stacksize_np(me);
        let top = libc::pthread_get_stackaddr_np(me).addr();
        Some((top.checked_sub(size)?, size))
    }
    #[cfg(windows)]
    // SAFETY: two locals, written by the call.
    unsafe {
        let (mut low, mut high) = (0, 0);
        windows_sys::Win32::System::Threading::GetCurrentThreadStackLimits(&mut low, &mut high);
        (low != 0).then_some((low, high.saturating_sub(low)))
    }
}

/// Whether the process gets `size` more bytes for the stack of a thread now. Nothing of it is used: what refuses it is
/// a limit on the address space, or a system that promises no more memory than it has (so it is asked for as a
/// stack is, to be written).
pub fn has_room_for(size: usize) -> bool {
    #[cfg(unix)]
    // SAFETY: a mapping of its own, where the system likes, and gone again.
    unsafe {
        let (use_, flags) = (
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANON,
        );
        let at = libc::mmap(core::ptr::null_mut(), size, use_, flags, -1, 0);
        at != libc::MAP_FAILED && libc::munmap(at, size) == 0
    }
    #[cfg(windows)]
    // SAFETY: a reservation of its own, where the system likes, and gone again.
    unsafe {
        use windows_sys::Win32::System::Memory::{
            MEM_RELEASE, MEM_RESERVE, PAGE_NOACCESS, VirtualAlloc, VirtualFree,
        };
        let at = VirtualAlloc(core::ptr::null(), size, MEM_RESERVE, PAGE_NOACCESS);
        !at.is_null() && VirtualFree(at, 0, MEM_RELEASE) != 0
    }
}

/// The machine's processors that are online, whichever of them this process may use. `None` where the system fails to
/// say.
pub fn processors_online() -> Option<usize> {
    #[cfg(unix)]
    // SAFETY: `sysconf` has no preconditions.
    let n = unsafe { libc::sysconf(libc::_SC_NPROCESSORS_ONLN) };
    #[cfg(windows)]
    // SAFETY: `SYSTEM_INFO` is a plain C struct, which `GetSystemInfo` fills in.
    let n = unsafe {
        use windows_sys::Win32::System::SystemInformation::{GetSystemInfo, SYSTEM_INFO};
        let mut info: SYSTEM_INFO = core::mem::zeroed();
        GetSystemInfo(&mut info);
        info.dwNumberOfProcessors
    };
    usize::try_from(n).ok().filter(|&n| n > 0)
}

#[cfg(test)]
mod tests {
    /// spec 010 FR65: a thread's stack holds its locals, has at least the size that was asked for, and is another one
    /// on each of the threads alive at once.
    #[test]
    fn a_thread_is_on_the_stack_that_the_system_names() {
        let asked = 3 << 20;
        let all_there = std::sync::Arc::new(std::sync::Barrier::new(4));
        let threads = [(); 4].map(|()| {
            let all_there = all_there.clone();
            let run = move || {
                let here = 0u8;
                let (low, size) = super::stack().expect("its stack");
                assert!((low..low + size).contains(&(&raw const here).addr()));
                assert!(size >= asked, "{size}");
                all_there.wait();
                low
            };
            let thread = std::thread::Builder::new().stack_size(asked);
            thread.spawn(run).unwrap()
        });
        let mut lows = threads.map(|t| t.join().unwrap()).to_vec();
        lows.sort();
        lows.dedup();
        assert_eq!(lows.len(), 4);
    }

    /// spec 010 FR58: the machine has all the processors that this process may use.
    #[test]
    fn a_process_uses_some_of_the_machines_processors() {
        let used = std::thread::available_parallelism().unwrap().get();
        assert!(super::processors_online().expect("a number") >= used);
    }

    /// spec 010 FR21: there is room for a stack of Lean's, and for no more than an address can name.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn there_is_room_for_what_fits() {
        assert!(super::has_room_for(1 << 30));
        assert!(!super::has_room_for(1 << 62));
    }
}
