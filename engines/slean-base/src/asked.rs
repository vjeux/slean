//! What another program answers that slean asks something: which compiler it is, where git has its settings, whether it links.

use std::process::{Command, Output};

/// What the program of `command` answers: its exit code and what it writes. An error where it can't be started or a signal ends it, as on a
/// machine that has no memory left: that's no answer, neither a "no" nor a "none" (spec 031 FR141).
pub fn answer(command: &mut Command) -> Result<Output, String> {
    let ran = crate::thread::with_room(|| command.output());
    let program = command.get_program().to_string_lossy();
    let out = ran.map_err(|e| {
        let why = crate::os_error::text(&e);
        format!("failed to execute '{program}': {why}")
    })?;
    if out.status.code().is_none() {
        let code = crate::exit_code::of(&out.status);
        return Err(format!(
            "'{program}' was ended by a signal (exit code {code})"
        ));
    }
    Ok(out)
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    /// spec 031 FR141: a program that ends has answered, whatever its exit code; one that isn't there, or that a signal ends, hasn't.
    #[test]
    fn a_program_that_does_not_run_to_its_end_answers_nothing() {
        let asked = |script: &str| answer(Command::new("sh").args(["-c", script]));
        let said = asked("echo no; exit 1").unwrap();
        assert_eq!(
            (said.status.code(), &said.stdout[..]),
            (Some(1), &b"no\n"[..])
        );
        let killed = asked("echo clang; kill -9 $$").unwrap_err();
        assert_eq!(killed, "'sh' was ended by a signal (exit code 137)");
        let none = answer(&mut Command::new("no-such-program-of-anybodys")).unwrap_err();
        assert_eq!(
            none,
            "failed to execute 'no-such-program-of-anybodys': No such file or directory"
        );
    }
}
