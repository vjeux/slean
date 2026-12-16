//! The Lean toolchain slean's tools run (spec 031 FR19, FR84): where it is installed, its `lean`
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
    /// `LeanInstall.ar`: `LEAN_AR`, else the toolchain's `bin/llvm-ar`, else `AR`, else `ar`.
    pub fn ar(&self) -> PathBuf {
        if let Some(a) = std::env::var_os("LEAN_AR") {
            return PathBuf::from(a);
        }
        let bundled = self.sysroot.join("bin").join("llvm-ar");
        if bundled.exists() {
            return bundled;
        }
        PathBuf::from(std::env::var_os("AR").unwrap_or_else(|| "ar".into()))
    }

    /// Finds the toolchain for the workspace at `dir`: `$LEAN_SYSROOT`, else the toolchain this
    /// executable is in (`<sysroot>/bin/<exe>` beside `<sysroot>/bin/lean`: elan starts the
    /// workspace's toolchain's `lake`), else the `lean` on `PATH` (an elan proxy picks the
    /// workspace's `lean-toolchain`) asked for its prefix.
    pub fn detect(dir: &Path) -> Result<Toolchain, String> {
        let own = std::env::current_exe()
            .ok()
            .and_then(|exe| exe.parent()?.parent().map(|r| r.to_path_buf()))
            .filter(|root| root.join("bin").join("lean").is_file());
        let sysroot = match std::env::var_os("LEAN_SYSROOT") {
            Some(s) => PathBuf::from(s),
            None if own.is_some() => own.unwrap_or_default(),
            None => {
                let out = std::process::Command::new("lean")
                    .arg("--print-prefix")
                    .current_dir(dir)
                    .output()
                    .map_err(|e| format!("running `lean --print-prefix`: {e}"))?;
                if !out.status.success() {
                    return Err(format!(
                        "`lean --print-prefix` failed: {}",
                        String::from_utf8_lossy(&out.stderr)
                    ));
                }
                PathBuf::from(String::from_utf8_lossy(&out.stdout).trim())
            }
        };
        Toolchain::at_sysroot(sysroot)
    }

    /// The toolchain installed at `sysroot` (its `bin/lean` asked for its version).
    pub fn at_sysroot(sysroot: PathBuf) -> Result<Toolchain, String> {
        let lean = sysroot.join("bin").join("lean");
        let lake = sysroot.join("bin").join("lake");
        // `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117b..., Release)`
        let v = lean_version_line(&lean, Some(&slean_cache_dir().join("lean-version")))?;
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

/// slean's cache root (spec 007 FR1: `$XDG_CACHE_HOME/slean`, else `~/.cache/slean`), else the
/// temporary directory's `slean`: where the lake path keeps what it must not write in the
/// workspace (spec 031 FR3).
fn slean_cache_dir() -> PathBuf {
    slean_config::cache_root().unwrap_or_else(|| std::env::temp_dir().join("slean"))
}

/// The file in `dir` that keeps `lean --version`'s line for the binary at `lean`: named by the
/// binary's identity, so another binary at the same path has another entry.
pub fn version_cache_entry(lean: &Path, dir: &Path) -> Option<PathBuf> {
    let m = std::fs::metadata(lean).ok()?;
    let id = slean_olean::archive::FileId::of_metadata(&m);
    Some(dir.join(format!(
        "lean-version-{}-{}-{}-{}.{}-{}.{}",
        id.dev, id.ino, id.size, id.mtime, id.mtime_ns, id.ctime, id.ctime_ns
    )))
}

/// spec 031 FR19: `lean --version`'s line for the binary at `lean`, kept in `cache` (when given)
/// under the binary's identity (device, inode, size, modification and change times), so that a
/// replaced or rebuilt `lean` is asked again. A cold `lake build` otherwise spent most of its
/// no-op time starting `lean` for it (78-88 ms of 0.10 s, perf-daemon's measurement of Dec 12).
pub fn lean_version_line(lean: &Path, cache: Option<&Path>) -> Result<String, String> {
    let entry = cache.and_then(|dir| version_cache_entry(lean, dir));
    if let Some(e) = &entry
        && let Ok(v) = std::fs::read_to_string(e)
        && v.starts_with("Lean (version ")
    {
        return Ok(v);
    }
    let out = std::process::Command::new(lean)
        .arg("--version")
        .output()
        .map_err(|e| format!("running {} --version: {e}", lean.display()))?;
    let v = String::from_utf8_lossy(&out.stdout).to_string();
    if out.status.success()
        && v.starts_with("Lean (version ")
        && let Some(e) = &entry
        && let Some(dir) = e.parent()
        && std::fs::create_dir_all(dir).is_ok()
    {
        // Written aside and renamed: a concurrent reader sees the whole line or none.
        let tmp = e.with_extension(format!("tmp{}", std::process::id()));
        if std::fs::write(&tmp, &v).is_ok() && std::fs::rename(&tmp, e).is_err() {
            let _ = std::fs::remove_file(&tmp);
        }
        // spec 007 FR9: a new answer keeps the directory under its budget, the oldest first
        slean_config::evict_lru(
            dir,
            slean_config::lru::lean_version_budget(),
            &[e.as_path()],
        );
    }
    Ok(v)
}
