//! Other processes, by their numbers, as the system has them.

/// Whether the process `id` runs. (One that has ended stays there until its parent has asked for it, which can take its time in a container: Linux says so of it.)
pub fn runs(id: u32) -> bool {
    if cfg!(target_os = "linux") {
        let stat = std::fs::read_to_string(format!("/proc/{id}/stat")).unwrap_or_default();
        let state = stat.rsplit_once(") ").and_then(|(_, s)| s.chars().next());
        return state.is_some_and(|s| s != 'Z' && s != 'X');
    }
    // SAFETY: asks whether there's such a process, and sends nothing.
    #[cfg(unix)]
    return unsafe { libc::kill(id as i32, 0) } == 0;
    #[cfg(windows)]
    windows::by(id, threads::PROCESS_SYNCHRONIZE, |its| {
        // SAFETY: a question about an open process.
        unsafe { threads::WaitForSingleObject(its, 0) == f::WAIT_TIMEOUT }
    })
    .unwrap_or(false)
}

/// Ends the process `id`, whatever it's at.
pub fn kill(id: u32) {
    // SAFETY: a signal to a process of the test's own.
    #[cfg(unix)]
    unsafe {
        libc::kill(id as i32, libc::SIGKILL)
    };
    // SAFETY: a process of the test's own.
    #[cfg(windows)]
    windows::by(id, threads::PROCESS_TERMINATE, |its| unsafe {
        threads::TerminateProcess(its, 1)
    });
}

/// The priority of the process `id`, as `osGetPriority` says one.
pub fn priority(id: u32) -> i32 {
    // SAFETY: a question to the system.
    #[cfg(unix)]
    return unsafe { libc::getpriority(libc::PRIO_PROCESS, id as libc::id_t) };
    #[cfg(windows)]
    {
        let asks = threads::PROCESS_QUERY_LIMITED_INFORMATION;
        // SAFETY: as above.
        match windows::by(id, asks, |its| unsafe { threads::GetPriorityClass(its) }) {
            Some(threads::IDLE_PRIORITY_CLASS) => 19,
            Some(threads::BELOW_NORMAL_PRIORITY_CLASS) => 10,
            Some(threads::NORMAL_PRIORITY_CLASS) => 0,
            other => panic!("{id}: {other:?}"),
        }
    }
}

/// How much lower a priority can be that a test asks for and is told again: three of them. (Windows has six in all, and those above need a right that a test hasn't.)
pub const LOWER: [i32; 3] = match cfg!(windows) {
    true => [10, 19, 10],
    false => [3, 5, 7],
};

#[cfg(windows)]
use windows_sys::Win32::{Foundation as f, System::Threading as threads};

#[cfg(windows)]
mod windows {
    use super::{f, threads};

    /// What `f` says of the process `id`, open for `what`; `None` where there's no such process any more.
    pub fn by<T>(id: u32, what: u32, f: impl FnOnce(f::HANDLE) -> T) -> Option<T> {
        // SAFETY: an open handle, closed here.
        unsafe {
            let its = threads::OpenProcess(what, 0, id);
            if its.is_null() {
                return None;
            }
            let says = f(its);
            f::CloseHandle(its);
            Some(says)
        }
    }
}
