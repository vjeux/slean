//! The exit code that stands for how a process ended, said once (spec 010 FR79).

/// The exit code for a process that the signal `signal` ended: bash's convention, and what Lean's
/// `IO.Process.Child.wait` returns. On Windows an exception ends it, whose number that is and the exit code, too.
pub const fn of_signal(signal: i32) -> i32 {
    match cfg!(windows) {
        true => signal,
        false => 128 + signal,
    }
}

/// The exit code of a process that ended itself by `std::process::abort`: on Unix by `SIGABRT`; Windows has a number of its own for it
/// (`STATUS_STACK_BUFFER_OVERRUN`, whatever was wrong).
pub const ABORTED: i32 = of_signal(slean_os::fault::ABORT);

/// spec 043 FR39: a module's `lean` was given what the module's commands had left when it was built last, and in the end the kernel refuses something of that, or it can't be done again. What the run
/// wrote and said is nothing then: it has taken that out of the file, by which Lake knows it (a program of the module's can end it with any number, too), and Lake has it run once more.
pub const NOTHING_IS_GIVEN: i32 = 75;

/// The same, but nothing was wrong with what it was given: a linter that hadn't kept anything in a reference cell does now, and ran out of the commands' order; or something outside Lean was about to be
/// changed, which nobody may do twice.
pub const BEGINS_ANEW: i32 = 76;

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
        slean_os::start::with_its_limit_back(&mut cmd);
        Err(std::os::unix::process::CommandExt::exec(&mut cmd))
    }
    #[cfg(not(unix))]
    {
        crate::starts::status(&mut cmd).map(|s| of(&s))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;

    /// spec 010 FR79: a process that exits has its code, one that a signal ends what bash says for it.
    #[cfg(unix)]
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

    /// spec 031 FR144: a process that ended itself is known by its exit code, on each system.
    #[test]
    fn an_abort_has_an_exit_code_of_its_own() {
        const ABORTS: &str = "SLEAN_TEST_ABORTS";
        if std::env::var_os(ABORTS).is_some() {
            std::process::abort();
        }
        let test = "exit_code::tests::an_abort_has_an_exit_code_of_its_own";
        let mut child = Command::new(std::env::current_exe().unwrap());
        let ended = child
            .args(["--exact", test])
            .env(ABORTS, "1")
            .output()
            .unwrap();
        assert_eq!(of(&ended.status), ABORTED);
    }
}
