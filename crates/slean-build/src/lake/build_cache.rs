//! spec 031 FR29: the build cache of a dependency without a build directory, fetched by the native
//! path as Lake's `extraDep` job fetches it before building the package
//! (`Package.maybeFetchBuildCache`, Lake/Build/Package.lean): its GitHub release under
//! `preferReleaseBuild`, else the Reservoir build of a package required with scope `leanprover`
//! or `leanprover-community`. The archive is downloaded with `curl` and unpacked with `tar` as
//! Lake runs them, then stripped of its native binaries and marked (FR18); the jobs are reported
//! as Lake's monitor reports them (`dep:optRelease` or `dep:optBarrel`, optional, then
//! `dep:extraDep`'s warning when the fetch failed). A fetch that fails builds the package from
//! source, natively.
//!
//! Without this the build went to Lake, which on a failed fetch builds a precompiled library's
//! shared libraries from C; their traces then sent every later build of the workspace to Lake
//! too (Aeneas's tests from source on 16 cores: 308 and 316 s through Lake, 137 s natively).

use super::exe::run_proc_quiet;
use super::hash::Hash;
use super::trace::{LogEntry, TraceFile};
use super::workspace::{Package, display_unescaped};
use std::path::{Path, PathBuf};

/// What the native path did for a package Lake would have fetched a build cache for.
#[derive(Clone, Debug)]
pub struct Fetched {
    /// The optional job's caption: `{pkg}:optRelease` or `{pkg}:optBarrel`.
    pub caption: String,
    /// A GitHub release (`preferReleaseBuild`), else a Reservoir build.
    pub release: bool,
    /// Whether the archive is unpacked into the build directory.
    pub ok: bool,
    /// The job's action (`JobAction`): `Fetched`, or `Unpacked` for an archive already downloaded.
    pub verb: &'static str,
    /// The download's milliseconds (Lake shows a job's build time), 0 when nothing was downloaded.
    pub ms: u64,
    /// The job's log.
    pub log: Vec<LogEntry>,
}

impl Fetched {
    /// `maybeFetchBuildCacheWithWarning`'s entry in the package's `extraDep` job when the fetch
    /// failed: a warning for a GitHub release, a trace for a Reservoir build (`logVerbose`).
    pub fn extra_dep_entry(&self, verbose: bool) -> Option<LogEntry> {
        if self.ok {
            return None;
        }
        let details = if verbose {
            format!(" (see '{}' for details)", self.caption)
        } else {
            " (run with '-v' for details)".to_string()
        };
        Some(if self.release {
            LogEntry {
                level: "warning".into(),
                message: format!("building from source; failed to fetch GitHub release{details}"),
            }
        } else {
            LogEntry {
                level: "trace".into(),
                message: format!("building from source; failed to fetch Reservoir build{details}"),
            }
        })
    }
}

/// `Package.maybeFetchBuildCache`'s condition: a dependency without a build directory that prefers
/// its GitHub release, or whose scope is Reservoir's while Lake's toolchain is known (never empty
/// for a release: `ELAN_TOOLCHAIN`, else `Lean.toolchain`); not when the cache is off
/// (`--no-cache`, `LAKE_NO_CACHE`).
pub fn should_fetch(p: &Package, no_cache: bool, toolchain: &str) -> bool {
    p.ws_idx != 0
        && !no_cache
        && !p.build_dir().exists()
        && (p.config.prefer_release_build
            || ((p.scope == "leanprover" || p.scope == "leanprover-community")
                && !toolchain.is_empty()))
}

/// Lake's toolchain (`Lake.Env.toolchain`): `ELAN_TOOLCHAIN`, else `Lean.toolchain`.
pub fn lake_toolchain(lean_toolchain: &str) -> String {
    std::env::var("ELAN_TOOLCHAIN").unwrap_or_else(|_| lean_toolchain.to_string())
}

/// `git <args>` in `dir`, its standard output trimmed (`captureGit?`): `None` when it fails.
fn capture_git(dir: &Path, args: &[&str]) -> Option<String> {
    let out = std::process::Command::new("git")
        .args(args)
        .current_dir(dir)
        .stdin(std::process::Stdio::null())
        .output()
        .ok()?;
    out.status
        .success()
        .then(|| String::from_utf8_lossy(&out.stdout).trim().to_string())
}

/// `Git.filterUrl?`: no SSH-style URL (`git@…`), and no `.git` suffix.
pub fn filter_url(url: &str) -> Option<String> {
    if url.starts_with("git") {
        None
    } else {
        Some(url.strip_suffix(".git").unwrap_or(url).to_string())
    }
}

/// `GitRepo.getHeadRevision?`.
fn head_revision(dir: &Path) -> Option<String> {
    capture_git(dir, &["rev-parse", "--verify", "--end-of-options", "HEAD"])
}

/// `Package.buildArchive`: `buildArchive`, else `{name}-{target}.tar.gz`.
pub fn build_archive(p: &Package, target: &str) -> String {
    p.config
        .build_archive
        .clone()
        .unwrap_or_else(|| format!("{}-{target}.tar.gz", display_unescaped(&p.base_name)))
}

/// `Package.lakeDir`: `.lake` in the package's directory.
fn lake_dir(p: &Package) -> PathBuf {
    p.dir.join(".lake")
}

/// `Package.getReleaseUrl`: the release repository (`releaseRepo`, else the URL the package was
/// cloned from, else its `origin` filtered), the tag at `HEAD`, the archive; `Err` is Lake's error.
pub fn release_url(p: &Package, target: &str) -> Result<String, String> {
    let repo_url = p
        .config
        .release_repo
        .clone()
        .or_else(|| (!p.remote_url.is_empty()).then(|| p.remote_url.clone()))
        .or_else(|| {
            capture_git(&p.dir, &["remote", "get-url", "origin"]).and_then(|u| filter_url(&u))
        })
        .ok_or("release repository URL not known; the package may need to set 'releaseRepo'")?;
    let Some(tag) = capture_git(&p.dir, &["describe", "--tags", "--exact-match", "HEAD"]) else {
        let rev = head_revision(&p.dir)
            .map(|r| format!(" '{r}'"))
            .unwrap_or_default();
        return Err(format!("no release tag found for revision{rev}"));
    };
    Ok(format!(
        "{repo_url}/releases/download/{tag}/{}",
        build_archive(p, target)
    ))
}

/// `uriEncode` (RFC 3986): every byte but ASCII letters, digits and `-_.~` escaped.
pub fn uri_encode(s: &str) -> String {
    let mut out = String::new();
    for b in s.bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~') {
            out.push(b as char);
        } else {
            out.push_str(&format!("%{b:02X}"));
        }
    }
    out
}

/// `Lake.Env.reservoirApiUrl`: `RESERVOIR_API_URL`, else `RESERVOIR_API_BASE_URL` (default
/// `https://reservoir.lean-lang.org/api`) with `/v1`, a trailing `/` dropped (`normalizeUrl`).
fn reservoir_api_url() -> String {
    let get = |var: &str| {
        std::env::var(var)
            .ok()
            .map(|u| u.strip_suffix('/').unwrap_or(&u).to_string())
    };
    get("RESERVOIR_API_URL").unwrap_or_else(|| {
        let base = get("RESERVOIR_API_BASE_URL")
            .unwrap_or_else(|| "https://reservoir.lean-lang.org/api".into());
        format!("{base}/v1")
    })
}

/// `Package.getBarrelUrl`: Reservoir's barrel of the package's `HEAD` for Lake's toolchain; `Err`
/// is Lake's error.
pub fn barrel_url(p: &Package, toolchain: &str) -> Result<String, String> {
    if p.scope.is_empty() {
        return Err("package has no Reservoir scope".into());
    }
    let rev = head_revision(&p.dir).ok_or("failed to resolve HEAD revision")?;
    if toolchain.is_empty() {
        return Err(
            "Lean toolchain not known; Reservoir only hosts builds for known toolchains".into(),
        );
    }
    Ok(format!(
        "{}/packages/{}/{}/barrel?rev={rev}&toolchain={}",
        reservoir_api_url(),
        uri_encode(&p.scope),
        uri_encode(&display_unescaped(&p.config.orig_name)),
        uri_encode(toolchain)
    ))
}

/// `Reservoir.lakeHeaders`.
const RESERVOIR_HEADERS: [&str; 2] = [
    "X-Reservoir-Api-Version:1.0.0",
    "X-Lake-Registry-Api-Version:0.1.0",
];

/// Whether a package's libraries are precompiled (`precompileModules`, `precompileLibrary`,
/// `precompileImports`): an archive of one leaves its build to Lake ("from a downloaded build
/// archive"), so the native path leaves its fetch to Lake too.
pub fn has_precompiled_libs(p: &Package) -> bool {
    p.config.precompile_modules
        || p.config.lean.precompile_imports
        || p.config
            .lean_libs
            .iter()
            .any(|l| l.precompile_modules || l.precompile_library || l.lean.precompile_imports)
}

/// The build cache fetch of package `p` (`Package.optGitHubRelease` or `optReservoirBarrel`), or
/// `None` to leave it to Lake: a package with precompiled libraries whose archive could be
/// downloaded (its URL resolves). `target` is `System.Platform.target`, `toolchain` Lake's.
pub fn fetch(p: &Package, target: &str, toolchain: &str) -> Option<Fetched> {
    let release = p.config.prefer_release_build;
    let caption = format!(
        "{}:{}",
        display_unescaped(&p.base_name),
        if release { "optRelease" } else { "optBarrel" }
    );
    let mut f = Fetched {
        caption,
        release,
        ok: false,
        // `catch _ => updateAction .fetch`.
        verb: "Fetched",
        ms: 0,
        log: Vec::new(),
    };
    let url = if release {
        release_url(p, target)
    } else {
        barrel_url(p, toolchain)
    };
    let url = match url {
        Ok(url) => url,
        Err(e) => {
            f.log.push(LogEntry {
                level: "error".into(),
                message: e,
            });
            return Some(f);
        }
    };
    if has_precompiled_libs(p) {
        return None;
    }
    let (archive, headers): (PathBuf, &[&str]) = if release {
        (lake_dir(p).join(build_archive(p, target)), &[])
    } else {
        (lake_dir(p).join("build.barrel"), &RESERVOIR_HEADERS)
    };
    f.ok = fetch_build_archive(p, &url, &archive, headers, &mut f);
    Some(f)
}

/// `Package.fetchBuildArchive`: the archive downloaded unless its `.trace` records this URL and it
/// exists (`buildUnlessUpToDate?`, the download's log replayed), then unpacked into the build
/// directory unless it was up to date and the directory exists, then stripped and marked (FR18).
fn fetch_build_archive(
    p: &Package,
    url: &str,
    archive: &Path,
    headers: &[&str],
    f: &mut Fetched,
) -> bool {
    let dep_hash = Hash::of_string(url);
    let trace_file = PathBuf::from(format!("{}.trace", archive.display()));
    let saved = TraceFile::read(&trace_file)
        .ok()
        .flatten()
        .and_then(Result::ok);
    let up_to_date = saved
        .as_ref()
        .is_some_and(|t| t.dep_hash == dep_hash && archive.exists());
    if let Some(t) = saved.filter(|_| up_to_date) {
        // `replayIfUpToDate`: its log replayed, the action `replay` (then `unpack`, below).
        f.log.extend(t.log);
        f.verb = "Unpacked";
    } else {
        // `download`: an old file removed first, else its directory created.
        if archive.exists() {
            let _ = std::fs::remove_file(archive);
        } else if let Some(d) = archive.parent() {
            let _ = std::fs::create_dir_all(d);
        }
        let curl = std::env::var("CURL").unwrap_or_else(|_| "curl".into());
        let mut args: Vec<String> = ["-s", "-S", "-f", "-o"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        args.push(archive.display().to_string());
        args.push("-L".into());
        args.push(url.to_string());
        for h in headers {
            args.push("-H".into());
            args.push(h.to_string());
        }
        let start = std::time::Instant::now();
        let (log, ok) = run_proc_quiet(Path::new(&curl), &args);
        f.ms = start.elapsed().as_millis() as u64;
        f.log.extend(log.iter().cloned());
        if !ok {
            return false;
        }
        let trace = TraceFile {
            dep_hash,
            inputs: serde_json::Value::Array(Vec::new()),
            outputs: None,
            log,
            synthetic: false,
        };
        let _ = trace.write(&trace_file);
    }
    let build = p.build_dir();
    if !(up_to_date && build.exists()) {
        let _ = std::fs::create_dir_all(&build);
        let args = vec![
            "-xvvz".to_string(),
            "-f".into(),
            archive.display().to_string(),
            "-C".into(),
            build.display().to_string(),
        ];
        let (log, ok) = run_proc_quiet(Path::new("tar"), &args);
        f.log.extend(log);
        if !ok {
            return false;
        }
    }
    // spec 031 FR18: the archive's native binaries removed, the directory marked.
    if let Err(e) = super::archive::mark_archive(&build, url) {
        f.log.push(LogEntry {
            level: "error".into(),
            message: format!("{}: {e}", build.display()),
        });
        return false;
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR29: Reservoir's URL components escape as Lake's `uriEncode` (RFC 3986: letters,
    /// digits and `-_.~` kept), and a remote is filtered as `Git.filterUrl?` filters it.
    #[test]
    fn urls_are_encoded_and_filtered_as_lakes() {
        assert_eq!(
            uri_encode("leanprover/lean4:v4.36.0"),
            "leanprover%2Flean4%3Av4.36.0"
        );
        assert_eq!(uri_encode("a b~c"), "a%20b~c");
        assert_eq!(uri_encode("é"), "%C3%A9");
        assert_eq!(
            filter_url("https://github.com/o/r.git").as_deref(),
            Some("https://github.com/o/r")
        );
        assert_eq!(filter_url("git@github.com:o/r.git"), None);
        assert_eq!(
            filter_url("https://github.com/o/r").as_deref(),
            Some("https://github.com/o/r")
        );
    }

    /// spec 031 FR29: the `extraDep` job's entry after a failed fetch, as
    /// `maybeFetchBuildCacheWithWarning` logs it: a warning for a GitHub release, a trace for a
    /// Reservoir build, its details naming the optional job when verbose; none after a success.
    #[test]
    fn a_failed_fetch_warns_in_extra_dep_as_lake() {
        let f = |release: bool, ok: bool| Fetched {
            caption: format!("dep:{}", if release { "optRelease" } else { "optBarrel" }),
            release,
            ok,
            verb: "Fetched",
            ms: 0,
            log: Vec::new(),
        };
        let e = f(true, false).extra_dep_entry(false).unwrap();
        assert_eq!(
            (e.level.as_str(), e.message.as_str()),
            (
                "warning",
                "building from source; failed to fetch GitHub release (run with '-v' for details)"
            )
        );
        let e = f(true, false).extra_dep_entry(true).unwrap();
        assert_eq!(
            e.message,
            "building from source; failed to fetch GitHub release (see 'dep:optRelease' for details)"
        );
        let e = f(false, false).extra_dep_entry(true).unwrap();
        assert_eq!(
            (e.level.as_str(), e.message.as_str()),
            (
                "trace",
                "building from source; failed to fetch Reservoir build (see 'dep:optBarrel' for details)"
            )
        );
        assert!(f(true, true).extra_dep_entry(true).is_none());
    }
}
