//! Which release of Lean a workspace is built with (spec 031 FR11, FR84): what the `lean --version` of its toolchain
//! says, kept with the workspace's plan under the binary's identity.

use slean_base::toolchain::Toolchain;
use std::path::{Path, PathBuf};

/// The toolchain that Lake builds a workspace with, and the version and commit of Lean its `lean` says it is.
#[derive(Clone, Debug)]
pub struct Release {
    pub toolchain: Toolchain,
    pub version: String,
    pub githash: String,
}

impl Release {
    /// That of the workspace at `dir` ([`crate::config::install_path::lean_root`]; an elan proxy asked in `dir`
    /// picks its `lean-toolchain`'s). Its `lean --version` line is kept with the workspace's plan
    /// ([`version_cache_file`]).
    pub fn of_workspace(dir: &Path) -> Result<Release, String> {
        let toolchain = crate::config::install_path::lean_root(Some(dir))
            .ok_or("no Lean toolchain: none beside this program, in LEAN_SYSROOT or on PATH")?;
        // `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117b..., Release)`
        let v = lean_version_line(&toolchain.program("lean"), Some(&version_cache_file(dir)))?;
        let inner = v
            .trim()
            .strip_prefix("Lean (version ")
            .and_then(|s| s.strip_suffix(')'))
            .ok_or_else(|| format!("unexpected `lean --version` output: {v}"))?;
        let parts: Vec<&str> = inner.split(", ").collect();
        let commit = parts.iter().find_map(|p| p.strip_prefix("commit "));
        Ok(Release {
            version: parts.first().copied().unwrap_or("").to_string(),
            githash: commit.unwrap_or("").to_string(),
            toolchain,
        })
    }
}

/// spec 031 FR111: where the workspace at `dir` keeps its toolchain's `lean --version` line: with
/// its plan, in Lake's configuration directory (vjeux, Dec 18 2026: "fold `lean --version` caching
/// into `.lake/config/slean-plan`").
pub fn version_cache_file(dir: &Path) -> PathBuf {
    slean_base::layout::in_lake_dir(dir, "config").join("slean-plan.toolchain")
}

/// The identity [`lean_version_line`] keeps the binary at `lean`'s line under, so another binary at the same path is
/// asked again.
pub fn version_key(lean: &Path) -> Option<String> {
    slean_base::observe::file_id(lean).map(|id| id.to_string())
}

/// spec 031 FR11, FR111: `lean --version`'s line for the binary at `lean`, kept in the file
/// `cache` (when given) after the binary's identity ([`version_key`]), so that a replaced or
/// rebuilt `lean` is asked again. A cold `lake build` otherwise spent most of its no-op time
/// starting `lean` for it (78-88 ms of 0.10 s, perf-daemon's measurement of Dec 12). The file is
/// written only in a workspace Lake has used (its `.lake` exists: [`version_cache_file`]).
pub fn lean_version_line(lean: &Path, cache: Option<&Path>) -> Result<String, String> {
    let key = cache.and_then(|_| version_key(lean));
    if let (Some(c), Some(k)) = (cache, &key)
        && let Ok(text) = std::fs::read_to_string(c)
        && let Some(v) = text
            .strip_prefix(k.as_str())
            .and_then(|rest| rest.strip_prefix('\n'))
        && v.starts_with("Lean (version ")
    {
        return Ok(v.to_string());
    }
    let mut asked = std::process::Command::new(lean);
    asked.arg("--version");
    let out = slean_base::thread::with_room(|| asked.output())
        .map_err(|e| format!("running {} --version: {e}", lean.display()))?;
    let v = String::from_utf8_lossy(&out.stdout).to_string();
    if out.status.success()
        && v.starts_with("Lean (version ")
        && let (Some(c), Some(k)) = (cache, &key)
        && let Some(dir) = c.parent()
        && dir.parent().is_some_and(Path::is_dir)
    {
        // (kept to save time only: a run that cannot write it asks again)
        let _ = slean_base::replace::replace_file(c, format!("{k}\n{v}").as_bytes());
    }
    Ok(v)
}
