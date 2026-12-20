//! `cargo xtask alloc-stress` (spec 003 FR23): slean-rt-core's allocator stress test
//! (`tests/alloc_stress.rs`: threads allocating, freeing each other's blocks, sweeping, exiting
//! and adopting heaps) run for longer than `cargo test` does, plain, under AddressSanitizer (with
//! memcheck's poisoned quarantine: the `asan` feature, spec 003 FR10) and under ThreadSanitizer.
//! The sanitizers are unstable compiler flags (RUSTC_BOOTSTRAP for these builds only, each in a
//! target directory of its own); the standard library is not rebuilt with ThreadSanitizer, so its
//! own synchronization (once-cells, the test harness's channel) is unseen by it and suppressed.

use std::path::Path;
use std::process::Command;

pub const USAGE: &str = "  alloc-stress [--ms N] [--sanitizer none|address|thread|all]
      spec 003 FR23: slean-rt-core's allocator stress test (tests/alloc_stress.rs) for N ms
      (default 20000) plain, under AddressSanitizer (the asan feature: freed blocks poisoned and
      quarantined) and under ThreadSanitizer (default: all three); fails on any report.
";

/// What ThreadSanitizer cannot see synchronize in the uninstrumented standard library.
const TSAN_SUPPRESSIONS: &str = "race:std::sync::once_lock
race:std::sys::sync::once
race:std::sync::mpmc
race:std::sync::poison
";

#[derive(Clone, Copy, PartialEq, Debug)]
enum Sanitizer {
    None,
    Address,
    Thread,
}

pub fn run_cmd(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut ms: u64 = 20_000;
    let mut which = vec![Sanitizer::None, Sanitizer::Address, Sanitizer::Thread];
    while let Some(a) = args.next() {
        match a.as_str() {
            "--ms" => {
                ms = args
                    .next()
                    .and_then(|v| v.parse().ok())
                    .ok_or("--ms: a number of milliseconds")?
            }
            "--sanitizer" => {
                which = match args.next().as_deref() {
                    Some("none") => vec![Sanitizer::None],
                    Some("address") => vec![Sanitizer::Address],
                    Some("thread") => vec![Sanitizer::Thread],
                    Some("all") => vec![Sanitizer::None, Sanitizer::Address, Sanitizer::Thread],
                    _ => {
                        return Err(format!(
                            "--sanitizer: none, address, thread or all\n{USAGE}"
                        ));
                    }
                }
            }
            other => return Err(format!("alloc-stress: unknown argument {other}\n{USAGE}")),
        }
    }
    let root = crate::util::repo_root();
    let mut failed = Vec::new();
    for s in which {
        eprintln!("alloc-stress: {s:?}, {ms} ms");
        if let Err(e) = stress(&root, s, ms) {
            eprintln!("alloc-stress: {s:?}: {e}");
            failed.push(s);
        }
    }
    if failed.is_empty() {
        eprintln!("alloc-stress: ok");
        Ok(())
    } else {
        Err(format!("alloc-stress: failed under {failed:?}"))
    }
}

/// The stress test under `s` for `ms` milliseconds.
fn stress(root: &Path, s: Sanitizer, ms: u64) -> Result<(), String> {
    let mut cmd = Command::new(std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into()));
    cmd.current_dir(root)
        .args(["test", "-p", "slean-rt-core", "--test", "alloc_stress"])
        .env("SLEAN_ALLOC_STRESS_MS", ms.to_string());
    let flags = crate::util::base_rustflags();
    match s {
        Sanitizer::None => {
            cmd.arg("--release");
        }
        Sanitizer::Address => {
            cmd.args(["--features", "asan", "--target", crate::stdlib::HOST_TARGET])
                .env("RUSTC_BOOTSTRAP", "1")
                .env("RUSTFLAGS", format!("{flags} -Zsanitizer=address").trim())
                .env("CARGO_TARGET_DIR", root.join("target/alloc-stress-asan"));
        }
        Sanitizer::Thread => {
            let dir = root.join("target/alloc-stress-tsan");
            std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            let supp = dir.join("suppressions.txt");
            std::fs::write(&supp, TSAN_SUPPRESSIONS)
                .map_err(|e| format!("{}: {e}", supp.display()))?;
            cmd.args(["--target", crate::stdlib::HOST_TARGET])
                .env("RUSTC_BOOTSTRAP", "1")
                .env(
                    "RUSTFLAGS",
                    format!("{flags} -Zsanitizer=thread -Cunsafe-allow-abi-mismatch=sanitizer")
                        .trim(),
                )
                .env("CARGO_TARGET_DIR", &dir)
                .env(
                    "TSAN_OPTIONS",
                    format!("suppressions={} halt_on_error=1", supp.display()),
                );
        }
    }
    let status = cmd.status().map_err(|e| format!("cargo: {e}"))?;
    if status.success() {
        Ok(())
    } else {
        Err(format!("cargo test: {status}"))
    }
}

#[cfg(test)]
mod tests {
    /// spec 003 FR23: the suppressions name only the standard library's synchronization.
    #[test]
    fn suppressions_name_only_the_standard_library() {
        for line in super::TSAN_SUPPRESSIONS.lines() {
            assert!(line.starts_with("race:std::"), "{line}");
        }
    }
}
