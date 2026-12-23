//! The Lean toolchain slean's tools run (spec 031 FR11, FR84): where it is installed, its `lean`
//! and `lake`, and `lean --version`'s line, kept in slean's cache under the binary's identity.

use std::path::{Path, PathBuf};

/// The reference Lean toolchain that runs the builds.
#[derive(Clone, Debug)]
pub struct Toolchain {
    pub sysroot: PathBuf,
    pub lean: PathBuf,
    pub lake: PathBuf,
    pub version: String,
    pub githash: String,
    pub target: String,
}

impl Toolchain {
    /// `LeanInstall.ar`: `LEAN_AR`, else the toolchain's `bin/llvm-ar`, else `AR`, else `ar`. (Stock Lake asks as it
    /// starts: what a lakefile's code sets later doesn't count.)
    pub fn ar(&self) -> PathBuf {
        use slean_base::env::{AR, LEAN_AR};
        if let Some(a) = LEAN_AR.in_the_process() {
            return PathBuf::from(a);
        }
        let bundled = self.sysroot.join("bin").join("llvm-ar");
        if bundled.exists() {
            return bundled;
        }
        PathBuf::from(AR.in_the_process().unwrap_or_else(|| "ar".into()))
    }

    /// The toolchain that Lake builds the workspace at `dir` with
    /// ([`crate::config::install_path::lean_root`]; an elan proxy asked in `dir` picks its
    /// `lean-toolchain`'s). Its `lean --version` line is kept with the workspace's plan
    /// ([`version_cache_file`]).
    pub fn detect(dir: &Path) -> Result<Toolchain, String> {
        let root = crate::config::install_path::lean_root(Some(dir))
            .ok_or("no Lean toolchain: none beside this program, in LEAN_SYSROOT or on PATH")?;
        Toolchain::at_sysroot(root, Some(&version_cache_file(dir)))
    }

    /// The toolchain installed at `sysroot` (its `bin/lean` asked for its version, the answer
    /// kept in the file `cache` when given: [`lean_version_line`]).
    pub fn at_sysroot(sysroot: PathBuf, cache: Option<&Path>) -> Result<Toolchain, String> {
        let lean = sysroot.join("bin").join("lean");
        let lake = sysroot.join("bin").join("lake");
        // `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117b..., Release)`
        let v = lean_version_line(&lean, cache)?;
        let inner = v
            .trim()
            .strip_prefix("Lean (version ")
            .and_then(|s| s.strip_suffix(')'))
            .ok_or_else(|| format!("unexpected `lean --version` output: {v}"))?;
        let parts: Vec<&str> = inner.split(", ").collect();
        let version = parts.first().copied().unwrap_or("").to_string();
        let target = parts.get(1).copied().unwrap_or("").to_string();
        let githash = parts
            .iter()
            .find_map(|p| p.strip_prefix("commit "))
            .unwrap_or("")
            .to_string();
        Ok(Toolchain {
            sysroot,
            lean,
            lake,
            version,
            githash,
            target,
        })
    }
}

/// spec 031 FR111: where the workspace at `dir` keeps its toolchain's `lean --version` line: with
/// its plan, in Lake's configuration directory (vjeux, Dec 18 2026: "fold `lean --version` caching
/// into `.lake/config/slean-plan`").
pub fn version_cache_file(dir: &Path) -> PathBuf {
    dir.join(".lake")
        .join("config")
        .join("slean-plan.toolchain")
}

/// The identity [`lean_version_line`] keeps the binary at `lean`'s line under: its device, inode,
/// size, modification and change times, so another binary at the same path is asked again.
pub fn version_key(lean: &Path) -> Option<String> {
    let m = slean_base::observe::metadata(lean).ok()?;
    let id = slean_olean::archive::FileId::of_metadata(&m);
    Some(format!(
        "{} {} {} {}.{} {}.{}",
        id.dev, id.ino, id.size, id.mtime, id.mtime_ns, id.ctime, id.ctime_ns
    ))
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
    let out = std::process::Command::new(lean)
        .arg("--version")
        .output()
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
