//! spec 040 FR45 / spec 001 DEC-9: `diff` on slean's side of Lean's script tests. Their own
//! comparisons (`tests/util.sh`'s `check_out_file`: `diff -au --strip-trailing-cr --color=always
//! -- expected produced`) run inside the script, where the oracle's comparison of produced outputs
//! never sees them. On slean's side `PATH` finds this `diff` first ([`crate::tools`]): it exits 0,
//! printing nothing, when the two files compare equal up to the kernel's wording at the same
//! rejections (FR45) or up to the generated IDs' numbers (DEC-9), and otherwise runs the real
//! `diff` with the same arguments and input, so its output and exit code are untouched.

use crate::normalize::{KernelComparison, kernel_comparison};
use std::ffi::{OsStr, OsString};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};

/// The name the shim is linked as, which makes the oracle's binary act as it ([`run_if_invoked`]).
pub const NAME: &str = "diff";

/// Bumped when what the shim exempts changes: script runs cached with another are run again.
pub const VERSION: u64 = 1;

/// Acts as the shim when the process was started under its name: called first in `main`
/// ([`crate::process::exec_helper_if_requested`]). Returns when the process is not the shim.
pub fn run_if_invoked(args: &[OsString]) {
    if args
        .first()
        .and_then(|a| Path::new(a).file_name())
        .is_none_or(|n| n != OsStr::new(NAME))
    {
        return;
    }
    std::process::exit(run(&args[1..]));
}

/// The shim on `diff`'s arguments: its exit code.
fn run(args: &[OsString]) -> i32 {
    let mut stdin: Option<Vec<u8>> = None;
    if let Some((a, b)) = operands(args) {
        let mut read = |p: &OsStr| -> Option<Vec<u8>> {
            if p == OsStr::new("-") {
                let mut buf = Vec::new();
                std::io::stdin().read_to_end(&mut buf).ok()?;
                stdin = Some(buf.clone());
                Some(buf)
            } else {
                std::fs::read(p).ok()
            }
        };
        if let (Some(x), Some(y)) = (read(a), read(b))
            && exempt(&String::from_utf8_lossy(&x), &String::from_utf8_lossy(&y))
        {
            return 0;
        }
    }
    real_diff(args, stdin)
}

/// The two files `diff`'s arguments compare: its operands after its options (all of them after
/// `--`), when there are exactly two. `-` is the standard input.
fn operands(args: &[OsString]) -> Option<(&OsStr, &OsStr)> {
    let mut ops = Vec::new();
    let mut options = true;
    for a in args {
        let s = a.to_string_lossy();
        if options && s == "--" {
            options = false;
        } else if options && s.starts_with('-') && s != "-" {
            continue;
        } else {
            ops.push(a.as_os_str());
        }
    }
    match ops[..] {
        [a, b] => Some((a, b)),
        _ => None,
    }
}

/// Whether two outputs differ only as FR45 and DEC-9 allow: equal up to the generated IDs'
/// numbers and a carriage return at a line's end, or up to the kernel's wording at the same
/// rejections. The kernel's deterministic timeouts are not exempt here.
pub fn exempt(expected: &str, produced: &str) -> bool {
    matches!(
        kernel_comparison(expected, produced),
        KernelComparison::Same | KernelComparison::KernelCounters | KernelComparison::KernelWording
    )
}

/// The first `diff` on `PATH` that is not this shim.
fn real_diff_path() -> Option<PathBuf> {
    let me = crate::process::self_exe()
        .ok()
        .and_then(|p| p.canonicalize().ok());
    let path = std::env::var_os("PATH")?;
    std::env::split_paths(&path)
        .map(|d| d.join(NAME))
        .filter(|p| p.is_file())
        .find(|p| p.canonicalize().ok() != me)
}

/// Runs the real `diff` with `args`, given the standard input the shim read (`None`: the
/// shim's own, untouched). Its exit code.
fn real_diff(args: &[OsString], stdin: Option<Vec<u8>>) -> i32 {
    let Some(diff) = real_diff_path() else {
        eprintln!("slean-oracle diff: no diff on PATH");
        return 2;
    };
    let mut cmd = std::process::Command::new(diff);
    cmd.args(args);
    match stdin {
        None => {
            #[cfg(unix)]
            {
                use std::os::unix::process::CommandExt;
                let e = cmd.exec();
                eprintln!("slean-oracle diff: {e}");
                2
            }
            #[cfg(not(unix))]
            match cmd.status() {
                Ok(s) => s.code().unwrap_or(2),
                Err(e) => {
                    eprintln!("slean-oracle diff: {e}");
                    2
                }
            }
        }
        Some(input) => {
            cmd.stdin(std::process::Stdio::piped());
            let mut child = match cmd.spawn() {
                Ok(c) => c,
                Err(e) => {
                    eprintln!("slean-oracle diff: {e}");
                    return 2;
                }
            };
            if let Some(mut w) = child.stdin.take() {
                let _ = w.write_all(&input);
            }
            match child.wait() {
                Ok(s) => s.code().unwrap_or(2),
                Err(e) => {
                    eprintln!("slean-oracle diff: {e}");
                    2
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(a: &[&str]) -> Vec<OsString> {
        a.iter().map(OsString::from).collect()
    }

    /// spec 040 FR45: the shim compares the two files `check_out_file` gives it (`-` is the
    /// standard input) and leaves every other use of `diff` to the real one.
    #[test]
    fn the_diff_shim_reads_the_operands_of_check_out_file() {
        let lean = args(&[
            "-au",
            "--strip-trailing-cr",
            "--color=always",
            "--",
            "a",
            "b",
        ]);
        assert_eq!(operands(&lean), Some((OsStr::new("a"), OsStr::new("b"))));
        let piped = args(&["-au", "--", "-", "b"]);
        assert_eq!(operands(&piped), Some((OsStr::new("-"), OsStr::new("b"))));
        assert_eq!(
            operands(&args(&["-u", "x", "y"])),
            Some((OsStr::new("x"), OsStr::new("y")))
        );
        assert_eq!(
            operands(&args(&["--", "-u", "y"])),
            Some((OsStr::new("-u"), OsStr::new("y")))
        );
        assert_eq!(operands(&args(&["-u", "x"])), None);
        assert_eq!(operands(&args(&["x", "y", "z"])), None);
    }

    /// spec 040 FR45 and spec 001 DEC-9: what the shim exempts. Lean's leanchecker report against
    /// slean's (the kernel's wording) and a renumbered metavariable are exempt. Positive controls:
    /// another kernel kind, a kernel rejection on one side only, and any other difference are not.
    #[test]
    fn the_diff_shim_exempts_kernel_wording_and_renumbering_alone() {
        let head = "leanchecker found a problem in T.AddFalse\nuncaught exception: while replaying declaration 'false':\n";
        let lean = format!(
            "{head}(kernel) declaration type mismatch, 'false' has type\n  Prop\nbut it is expected to have type\n  False\n"
        );
        let slean = format!("{head}(kernel) declaration type mismatch, 'false'\n");
        assert!(exempt(&lean, &slean));
        assert!(exempt(&lean, &lean));
        assert!(exempt("x : ?m.12\n", "x : ?m.7\n"));
        assert!(!exempt(
            &lean,
            &format!("{head}(kernel) application type mismatch\n  f x\n")
        ));
        assert!(!exempt(
            &lean,
            &format!("{head}No such constructor False.intro\n")
        ));
        assert!(!exempt("x : Nat\n", "x : Int\n"));
        // A deterministic timeout on one side is not exempt here.
        let timeout = "a.lean:1:0: error: (kernel) deterministic timeout\n";
        assert!(!exempt("", timeout));
    }
}
