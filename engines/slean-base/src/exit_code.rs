//! The exit code that stands for how a process ended, said once (spec 010 FR79).

/// The exit code for a process that the signal `signal` ended: bash's convention, and what Lean's
/// `IO.Process.Child.wait` returns.
pub const fn of_signal(signal: i32) -> i32 {
    128 + signal
}

/// The exit code of a process that ended with `status`.
pub fn of(status: &std::process::ExitStatus) -> i32 {
    #[cfg(unix)]
    if let Some(signal) = std::os::unix::process::ExitStatusExt::signal(status) {
        return of_signal(signal);
    }
    // (on Unix a process that no signal ended has a code; on Windows every one has)
    status.code().unwrap_or(1)
}

/// Runs `cmd` in this process's place: on Unix this process becomes it, so that what its parent sends and waits for is
/// `cmd`'s and nothing of this one stays in memory; on Windows, which has no such call, `cmd`'s exit code once it has
/// ended. The error is why it didn't start.
pub fn in_place(mut cmd: std::process::Command) -> std::io::Result<i32> {
    #[cfg(unix)]
    {
        Err(std::os::unix::process::CommandExt::exec(&mut cmd))
    }
    #[cfg(not(unix))]
    {
        cmd.status().map(|s| of(&s))
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::process::Command;

    /// spec 010 FR79: a process that exits has its code, one that a signal ends what bash says for it.
    #[test]
    fn a_signal_reads_as_in_a_shell() {
        let ended = |script: &str| of(&Command::new("sh").args(["-c", script]).status().unwrap());
        assert_eq!((ended("exit 0"), ended("exit 3")), (0, 3));
        // `128+n`, as bash's manual has it: SIGKILL is 9, SIGABRT 6
        assert_eq!((ended("kill -9 $$"), ended("kill -6 $$")), (137, 134));
        // and as the shell itself says it for a process it started
        let shell = |script: &str| ended(&format!("(sh -c '{script}'); exit $?"));
        assert_eq!((shell("kill -9 $$"), shell("exit 3")), (137, 3));
    }
}
