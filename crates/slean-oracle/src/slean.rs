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
    /// Hash of the binary, of its sibling `lake` if any, and of `env`: results cached for one
    /// binary and environment are reused only for them.
    pub id: H,
    /// Extra environment of every slean process (`--slean-env`, e.g. a mode switch).
    pub env: Vec<(String, String)>,
    /// slean's own `lake`, when the binary has one next to it (`cargo xtask slean` puts both
    /// in `target/slean-toolchain/bin`): tests that run Lake then run it instead of the
    /// reference's.
    pub lake: Option<PathBuf>,
    /// Whether the binary is slean (it knows `--slean-version`) and so records its runs in
    /// `SLEAN_TRACE`. Another binary under test (a patched Lean build) does not: its tests
    /// count as running it.
    pub traces: bool,
}

/// Exit code of a declined run.
pub const DECLINED: i32 = 2;

/// The SLEAN_* variables of the oracle's own environment that configure slean: all of them
/// but the oracle's own (`SLEAN_ORACLE_DIR`) and the one it sets per process (`SLEAN_TRACE`).
pub fn inherited_slean_vars() -> Vec<(String, String)> {
    let mut v: Vec<(String, String)> = std::env::vars()
        .filter(|(k, _)| k.starts_with("SLEAN_") && k != "SLEAN_ORACLE_DIR" && k != "SLEAN_TRACE")
        .collect();
    v.sort();
    v
}

/// Selects slean's Rust ports of Lean's implementation: `all`, `none` or a comma-separated
/// list of module names (the oracle's `--rust`). Proposed in PORTING.md's terms; slean lists
/// its ports with `slean --slean-ported` (see `crate::porting`).
pub const RUST_ENV: &str = "SLEAN_RUST";

/// Cross-checks every Rust replacement against the original on every call; a difference
/// aborts (`slean_leanobj::crosscheck`).
pub const CROSSCHECK_ENV: &str = "SLEAN_CROSSCHECK";

/// Runs both the Lean original and the Rust port of the listed modules (`all`, or
/// comma-separated module names) at every call, appending one JSON line per mismatch
/// (`{"module","function","call","expected","actual"}`) to the file named by
/// [`RUST_CHECK_LOG_ENV`], without changing the output (PORTING.md).
pub const RUST_CHECK_ENV: &str = "SLEAN_RUST_CHECK";
pub const RUST_CHECK_LOG_ENV: &str = "SLEAN_RUST_CHECK_LOG";
/// With [`CROSSCHECK_ENV`], every slean process first appends `{"crosscheck": …}` to this file
/// (a C++ cross-check mismatch aborts the process instead of logging).
pub const CROSSCHECK_LOG_ENV: &str = "SLEAN_CROSSCHECK_LOG";

impl Slean {
    pub fn new(bin: &Path) -> Result<Slean, String> {
        Slean::with_env(bin, vec![])
    }

    pub fn with_env(bin: &Path, env: Vec<(String, String)>) -> Result<Slean, String> {
        let bin = bin
            .canonicalize()
            .map_err(|e| format!("{}: {e}", bin.display()))?;
        let lake = bin.parent().map(|d| d.join("lake")).filter(|p| p.is_file());
        // Every SLEAN_* variable of the oracle's own environment goes to slean explicitly,
        // and so into the key of its results (`toolchain::clean_env` removes the inherited
        // ones): a switch set in the shell must never reuse results computed without it.
        let mut env = env;
        for (k, v) in inherited_slean_vars() {
            if !env.iter().any(|(e, _)| *e == k) {
                env.push((k, v));
            }
        }
        env.sort();
        let mut k = hash::KeyBuilder::new("slean");
        k.hash(hash::file(&bin)?);
        if let Some(l) = &lake {
            k.str("lake").hash(hash::file(l)?);
        }
        for (key, v) in &env {
            k.str(key).str(v);
        }
        Ok(Slean {
            traces: std::process::Command::new(&bin)
                .arg("--slean-version")
                .stdout(std::process::Stdio::null())
                .stderr(std::process::Stdio::null())
                .status()
                .is_ok_and(|s| s.success()),
            bin,
            id: k.finish(),
            env,
            lake,
        })
    }

    /// What the results' cache key is made of, for reports.
    pub fn key_description(&self) -> String {
        let mut s = format!(
            "binary {} ({})",
            self.bin.display(),
            hash::file(&self.bin)
                .map(|h| h.hex()[..12].to_string())
                .unwrap_or_default()
        );
        if let Some(l) = &self.lake {
            s.push_str(&format!(
                ", lake {} ({})",
                l.display(),
                hash::file(l)
                    .map(|h| h.hex()[..12].to_string())
                    .unwrap_or_default()
            ));
        }
        if self.env.is_empty() {
            s.push_str(", no extra environment");
        } else {
            let env: Vec<String> = self.env.iter().map(|(k, v)| format!("{k}={v}")).collect();
            s.push_str(&format!(", environment {}", env.join(" ")));
        }
        s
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

/// The import-image cache a slean environment uses, when images are on: its directory, the
/// images it holds (count and bytes) and the import sets it has only marked as seen once (a
/// second miss saves an image). `None` when images are off or no directory is set.
pub fn image_cache_state(env: &[(String, String)]) -> Option<(PathBuf, usize, u64, usize)> {
    if env.iter().any(|(k, v)| k == "SLEAN_IMAGES" && v == "0") {
        return None;
    }
    let dir = PathBuf::from(&env.iter().find(|(k, _)| k == "SLEAN_IMAGE_DIR")?.1);
    let (mut images, mut bytes, mut seen) = (0, 0, 0);
    if let Ok(rd) = std::fs::read_dir(&dir) {
        for e in rd.flatten() {
            let name = e.file_name().to_string_lossy().to_string();
            if name.ends_with(".seen") {
                seen += 1;
            } else if let Ok(m) = e.metadata()
                && m.is_file()
            {
                images += 1;
                bytes += m.len();
            }
        }
    }
    Some((dir, images, bytes, seen))
}

/// One line describing an image cache's state.
pub fn image_cache_line(state: &(PathBuf, usize, u64, usize)) -> String {
    format!(
        "{} image(s), {:.1} GB, {} import set(s) seen once",
        state.1,
        state.2 as f64 / 1e9,
        state.3
    )
}
