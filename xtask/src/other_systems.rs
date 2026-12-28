//! spec 004 FR57: `cargo xtask other-systems`: the workspace type-checked for Windows, macOS and ARM's Linux on a Linux
//! machine, so that what only one system has fails here and not in a release's build, after 80 minutes (Dec 19: sixteen such errors
//! had reached Windows between two releases; Dec 23: two of 1.10.0's builds failed so).

use std::path::Path;
use std::process::Command;

/// The targets that releases are built for and that this machine isn't.
const TARGETS: [&str; 3] = [
    "x86_64-pc-windows-gnullvm",
    "aarch64-apple-darwin",
    "aarch64-unknown-linux-gnu",
];

pub const USAGE: &str = "  other-systems
      Every target of the workspace type-checked for Windows, macOS and ARM's Linux on a Linux machine (spec 004 FR57),
      with no C compiler for them: nothing is linked, so what a build script compiles is left out. It needs Rust's
      libraries for each (`rustup target add x86_64-pc-windows-gnullvm aarch64-apple-darwin aarch64-unknown-linux-gnu`;
      without a way to the net, the archives
      rust-std-<version>-<target>.tar.xz of static.rust-lang.org, their lib/rustlib copied into that of `rustc --print
      sysroot`).
";

pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    if let Some(a) = args.next() {
        return Err(format!("unknown argument {a}\n{USAGE}"));
    }
    check(&crate::util::repo_root())?;
    println!("other-systems: ok: {}", TARGETS.join(", "));
    Ok(())
}

/// An error that names what doesn't compile for each of [`TARGETS`], and where.
pub(crate) fn check(root: &Path) -> Result<(), String> {
    let rustc = |args: &[&str]| {
        let out = Command::new("rustc").args(args).current_dir(root).output();
        let out = out.map_err(|e| format!("rustc: {e}"))?;
        Ok::<_, String>(String::from_utf8_lossy(&out.stdout).trim().to_string())
    };
    let libraries = Path::new(&rustc(&["--print", "sysroot"])?).join("lib/rustlib");
    // (each in a directory of its own: in one, cargo asks them one after the other)
    let of = |target: &&str| errors_for(root, &libraries, target);
    let room = slean_oracle::room::take(8 * slean_oracle::room::GIB, TARGETS.len());
    let wrong = crate::util::par_map(&TARGETS, room.at_once, of);
    let wrong: Vec<String> = wrong.into_iter().collect::<Result<Vec<_>, _>>()?.concat();
    if wrong.is_empty() {
        return Ok(());
    }
    Err(format!(
        "other-systems: {} error(s):\n  {}",
        wrong.len(),
        wrong.join("\n  ")
    ))
}

/// What doesn't compile for `target`, and where.
fn errors_for(root: &Path, libraries: &Path, target: &str) -> Result<Vec<String>, String> {
    if !libraries.join(target).join("lib").is_dir() {
        return Ok(vec![format!(
            "{target}: Rust's library for it isn't in {}\n{USAGE}",
            libraries.display()
        )]);
    }
    let of = target.replace('-', "_");
    let mut c = Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into()));
    c.args(["check", "--workspace", "--all-targets", "--keep-going"])
        .args(["--target", target])
        .env(
            "CARGO_TARGET_DIR",
            root.join("target/other-systems").join(target),
        )
        .current_dir(root);
    for tool in ["CC", "CXX", "AR"] {
        c.env(format!("{tool}_{of}"), "true");
    }
    let out = c.output().map_err(|e| format!("cargo check: {e}"))?;
    let text = String::from_utf8_lossy(&out.stderr);
    let mut errors = cargo_errors(&text);
    if errors.is_empty() && !out.status.success() {
        errors = text.lines().rev().take(8).map(str::to_string).collect();
        errors.reverse();
    }
    Ok(errors.iter().map(|e| format!("{target}: {e}")).collect())
}

/// Whether a line of code that a commit adds or takes away can be right on one system and wrong on another. (What has none
/// of these words can be, too: the full check asks always.)
pub(crate) fn depends_on_the_system(line: &str) -> bool {
    const WORDS: [&str; 8] = [
        "cfg(",
        "cfg!(",
        "cfg_attr(",
        "std::os::",
        "libc",
        "windows_sys",
        "nix::",
        "extern \"C\"",
    ];
    WORDS.iter().any(|w| line.contains(w))
}

/// A `cargo check` run's errors, each with the location cargo prints under it: its lines starting
/// with `error`, less cargo's own summaries of them.
fn cargo_errors(text: &str) -> Vec<String> {
    let lines: Vec<&str> = text.lines().collect();
    let mut out = Vec::new();
    for (i, l) in lines.iter().enumerate() {
        if !l.starts_with("error")
            || l.starts_with("error: could not compile")
            || l.starts_with("error: aborting")
            || l.starts_with("error: build failed")
        {
            continue;
        }
        let at = lines[i + 1..]
            .iter()
            .take(3)
            .find_map(|n| n.trim_start().strip_prefix("--> "));
        out.push(match at {
            Some(at) => format!("{l} ({at})"),
            None => l.to_string(),
        });
    }
    out
}

#[cfg(test)]
mod tests {
    /// spec 004 FR57: the check's errors are cargo's `error` lines with their locations; warnings and cargo's summaries are
    /// not errors, and a clean run has none (positive control).
    #[test]
    fn the_errors_for_another_system_are_cargos() {
        let run = "warning: unused variable: `x`\n  --> a/src/lib.rs:3:9\nerror[E0425]: cannot find function `mmap` in crate `libc`\n    --> engines/slean-olean-abi/src/reader.rs:1517:27\n     |\nerror: could not compile `slean-olean-abi` (lib test) due to 1 previous error\nerror: build failed\n";
        assert_eq!(
            super::cargo_errors(run),
            vec!["error[E0425]: cannot find function `mmap` in crate `libc` (engines/slean-olean-abi/src/reader.rs:1517:27)".to_string()]
        );
        assert!(super::cargo_errors("warning: unused\n    Finished `dev` profile\n").is_empty());
    }

    /// spec 004 FR57: the lines that send a push's commits to the check.
    #[test]
    fn a_line_that_one_system_has_is_known() {
        for line in [
            "+#[cfg(unix)]",
            "-    if cfg!(windows) {",
            "+use std::os::fd::AsRawFd as _;",
            "+    unsafe { libc::getenv(name.as_ptr()) }",
        ] {
            assert!(super::depends_on_the_system(line), "{line}");
        }
        assert!(!super::depends_on_the_system("+    let n = names.len();"));
    }
}
