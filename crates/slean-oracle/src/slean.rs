//! How the oracle runs slean.
//!
//! The oracle relies on these commands of the `slean` binary (each track implements its own):
//!
//! - `slean check <export.ndjson>`: type checks every declaration of a lean4export file.
//!   Exit code 0 accepts, 1 rejects, 2 declines (the Lean Kernel Arena's protocol).
//! - `slean lean <lean arguments…>`: behaves like Lean v4.36.0's `lean` with the same
//!   arguments: the same messages on stdout and stderr, the same exit code, the same files
//!   written (`-o`, `-i`, `--c`, …).
//! - `slean export <modules…> [-- <constants…>]`: like the toolchain's `leanexport` (the
//!   modules are found through `LEAN_PATH`), the lean4export NDJSON of those constants and
//!   their dependencies, read from the `.olean` files.
//!
//! Any command may decline an input it cannot handle yet: it prints a line
//! `slean: unsupported: <reason>` on stderr and exits with code 2. The oracle reports such
//! runs as declined, grouped by reason, instead of as failures. Today's `slean` declines
//! everything (it prints that it implements nothing and exits with code 2).

use crate::hash::{self, H};
use std::path::{Path, PathBuf};

#[derive(Clone, Debug)]
pub struct Slean {
    pub bin: PathBuf,
    /// Hash of the binary and of `env`: results cached for one binary and environment are
    /// reused only for them.
    pub id: H,
    /// Extra environment of every slean process (`--slean-env`, e.g. a mode switch).
    pub env: Vec<(String, String)>,
}

/// Exit code of a declined run.
pub const DECLINED: i32 = 2;

impl Slean {
    pub fn new(bin: &Path) -> Result<Slean, String> {
        Slean::with_env(bin, vec![])
    }

    pub fn with_env(bin: &Path, env: Vec<(String, String)>) -> Result<Slean, String> {
        let bin = bin
            .canonicalize()
            .map_err(|e| format!("{}: {e}", bin.display()))?;
        let mut k = hash::KeyBuilder::new("slean");
        k.hash(hash::file(&bin)?);
        for (key, v) in &env {
            k.str(key).str(v);
        }
        Ok(Slean {
            bin,
            id: k.finish(),
            env,
        })
    }

    /// `spec` with slean's extra environment.
    pub fn apply(&self, mut spec: crate::process::Spec) -> crate::process::Spec {
        for (k, v) in &self.env {
            spec = spec.env(k, v);
        }
        spec
    }
}

/// Whether a run declined, and why: exit code 2 and the text after `slean: unsupported:` on
/// the first line that has it. With `marker_required` (commands whose own exit code can be 2,
/// like `slean lean`), a run without that line did not decline; otherwise (`slean check`,
/// where 2 always means declined) the reason defaults to the first line of the output.
pub fn decline_reason(
    exit_code: Option<i32>,
    output: &str,
    marker_required: bool,
) -> Option<String> {
    if exit_code != Some(DECLINED) {
        return None;
    }
    for line in output.lines() {
        if let Some(r) = line.trim().strip_prefix("slean: unsupported:") {
            return Some(r.trim().to_string());
        }
    }
    if marker_required {
        return None;
    }
    let first = output.lines().next().unwrap_or("").trim();
    Some(if first.is_empty() {
        "exit code 2 without a reason".to_string()
    } else {
        format!("exit code 2: {}", truncate(first, 120))
    })
}

pub fn truncate(s: &str, n: usize) -> String {
    if s.len() <= n {
        return s.to_string();
    }
    let mut cut = n;
    while !s.is_char_boundary(cut) {
        cut -= 1;
    }
    format!("{}…", &s[..cut])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reasons() {
        assert_eq!(
            decline_reason(Some(2), "x\nslean: unsupported: olean v2\n", true).as_deref(),
            Some("olean v2")
        );
        assert_eq!(
            decline_reason(Some(1), "slean: unsupported: x", false),
            None
        );
        assert!(
            decline_reason(Some(2), "", false)
                .unwrap()
                .contains("without a reason")
        );
        assert_eq!(decline_reason(Some(2), "error: x", true), None);
    }
}
