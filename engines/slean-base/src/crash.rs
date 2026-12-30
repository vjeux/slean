//! spec 004 FR86: who starts a process may miss that it crashed: a check that wants a file refused may take any end but a good
//! one for that. So a process of slean's that crashes leaves a line in the file that `SLEAN_INTERNAL_CRASHES` names, which
//! `cargo xtask full-check` reads after each check: a Rust panic, Lean's internal panic, a check of slean's own that
//! failed, a stack that's overflown, a signal that ends it. A run that ends so in a process that it shares counts too.
//! So does one that goes to its end, but with another toolchain's library ([`crate::toolchain::note_another_s_module`]).

#![forbid(unsafe_code)]

use crate::sync::OnceLock;
use std::io::Write;

/// The file, and what a line begins with: the process's number, where it was started, and its command line.
static TO: OnceLock<Option<(std::fs::File, String)>> = OnceLock::new();

/// Opens the file, where there's to be one, for [`note`]. (slean's programs, first thing: a handler of signals can't.)
pub(crate) fn look() {
    TO.get_or_init(|| {
        let file = crate::env::SLEAN_INTERNAL_CRASHES.get()?;
        let mut open = std::fs::OpenOptions::new();
        let file = open.create(true).append(true).open(file).ok()?;
        let args: Vec<String> = std::env::args_os()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        let command: String = args.join(" ").chars().take(300).collect();
        let at = std::env::current_dir().unwrap_or_default();
        let at = at.to_string_lossy();
        // (the end of a long path says which of a check's workspaces it is)
        let at: String = at
            .chars()
            .skip(at.chars().count().saturating_sub(120))
            .collect();
        Some((file, format!("{} in {at}: {command}", std::process::id())))
    });
}

/// Leaves the line: `how` the process ends, and what it `said`. One write, of memory on the stack: a handler of signals calls
/// it, on a thread stopped anywhere.
pub fn note(how: &str, said: &[u8]) {
    let Some(Some((file, who))) = TO.get() else {
        return;
    };
    let mut line = [0u8; 1024];
    let text = [who.as_bytes(), b": ", how.as_bytes(), b": ", said].into_iter();
    let mut len = 0;
    for (to, b) in line[..1023].iter_mut().zip(text.flatten()) {
        *to = if *b == b'\n' { b' ' } else { *b };
        len += 1;
    }
    line[len] = b'\n';
    let mut file = file;
    let _ = file.write(&line[..=len]);
}

/// Whether anybody reads such lines.
pub(crate) fn is_read() -> bool {
    matches!(TO.get(), Some(Some(_)))
}

/// [`note`], of a signal that ends the process.
pub fn note_signal(signal: i32) {
    // (their numbers on Linux and macOS, but for a bus error's on Linux)
    let said: &[u8] = match signal {
        4 => b"an illegal instruction",
        5 => b"a trap",
        6 => b"SIGABRT",
        8 => b"a division by zero",
        11 => b"a segmentation fault",
        _ => b"a bus error",
    };
    note("ended by a signal", said);
}
