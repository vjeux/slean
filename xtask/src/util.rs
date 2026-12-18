//! Small helpers shared by the tasks.

use std::path::{Path, PathBuf};

/// Recursively collects the files under `dir` (no symlink following), unsorted.
pub fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for e in entries.flatten() {
        let Ok(ft) = e.file_type() else { continue };
        let p = e.path();
        if ft.is_dir() {
            walk(&p, out);
        } else if ft.is_file() {
            out.push(p);
        }
    }
}

/// Creates a symbolic link `dst -> src` on Unix, or a Windows file/directory link (falling back
/// to a directory junction or hard link/copy when unprivileged Windows refuses symlinks).
pub fn symlink_any(src: &Path, dst: &Path) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(src, dst)
    }
    #[cfg(windows)]
    {
        let resolved = if src.is_absolute() {
            src.to_path_buf()
        } else {
            dst.parent()
                .map(|p| p.join(src))
                .unwrap_or_else(|| src.to_path_buf())
        };
        let is_dir = resolved.is_dir();
        let res = if is_dir {
            std::os::windows::fs::symlink_dir(src, dst)
        } else {
            std::os::windows::fs::symlink_file(src, dst)
        };
        if res.is_ok() {
            return Ok(());
        }
        if is_dir {
            let dst_win = dst.to_string_lossy().replace('/', "\\");
            let res_win = resolved.to_string_lossy().replace('/', "\\");
            let mut cmd = std::process::Command::new("cmd");
            cmd.args(["/C", "mklink", "/J", &dst_win, &res_win]);
            if cmd.output().is_ok_and(|o| o.status.success()) {
                return Ok(());
            }
            return Err(res.unwrap_err());
        }
        std::fs::hard_link(&resolved, dst).or_else(|_| std::fs::copy(&resolved, dst).map(|_| ()))
    }
}

/// Places a child command in its own process group (`process_group(0)` on Unix,
/// `CREATE_NEW_PROCESS_GROUP` on Windows).
pub fn own_process_group(cmd: &mut std::process::Command) -> &mut std::process::Command {
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt as _;
        cmd.process_group(0);
    }
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt as _;
        cmd.creation_flags(0x0000_0200);
    }
    cmd
}

/// Whether a REPL/daemon socket file at `sock` is accepting connections (Unix domain socket on
/// Unix, loopback TCP address file on Windows).
pub fn socket_ready(sock: &Path) -> bool {
    #[cfg(unix)]
    {
        std::os::unix::net::UnixStream::connect(sock).is_ok()
    }
    #[cfg(windows)]
    {
        let Ok(addr) = std::fs::read_to_string(sock) else {
            return false;
        };
        std::net::TcpStream::connect(addr.trim()).is_ok()
    }
}

/// A crate's dependencies on workspace crates: the crate directory each `path = "../<dir>"`
/// names → the identifier the crate uses for it (the dependency key, `-` as `_`).
pub fn workspace_deps(cargo_toml: &str) -> std::collections::BTreeMap<String, String> {
    let mut out = std::collections::BTreeMap::new();
    let mut in_deps = false;
    for line in cargo_toml.lines() {
        let t = line.trim();
        if t.starts_with('[') {
            in_deps = t == "[dependencies]";
            continue;
        }
        if !in_deps || t.starts_with('#') {
            continue;
        }
        let Some((key, rest)) = t.split_once('=') else {
            continue;
        };
        let Some(p) = rest.split("path = \"../").nth(1) else {
            continue;
        };
        let dir: String = p.chars().take_while(|c| *c != '"').collect();
        out.insert(dir, key.trim().replace('-', "_"));
    }
    out
}

/// The repository root (the parent of `xtask/`).
pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .to_path_buf()
}

/// spec 004 FR35: the rustc flags `.cargo/config.toml` gives every cargo build without
/// `RUSTFLAGS` (`build.rustflags`): rustc's parallel front end (`-Zthreads`, which rustc 1.100
/// also takes as `--jobs-frontend` and rustc 1.98 only as `-Zthreads`), unstable on stable rustc
/// (so the configuration's `RUSTC_BOOTSTRAP`), with no unstable language feature allowed.
pub const CONFIG_RUSTFLAGS: &[&str] = &["-Zthreads=8", "-Zallow-features="];

/// spec 004 FR35: the flags a build that sets `RUSTFLAGS` starts from, which replace the
/// configuration's (cargo reads one or the other): `RUSTFLAGS` when set (`env`), else the
/// configuration's ([`CONFIG_RUSTFLAGS`]), so that such a build keeps the parallel front end.
pub fn base_rustflags_from(env: Option<String>) -> String {
    env.unwrap_or_else(|| CONFIG_RUSTFLAGS.join(" "))
}

/// [`base_rustflags_from`] this process's `RUSTFLAGS`.
pub fn base_rustflags() -> String {
    base_rustflags_from(std::env::var("RUSTFLAGS").ok())
}

/// The file in a slean toolchain that `cargo xtask slean` writes last, naming the sources it was
/// built from (spec 040 FR19): a failed build leaves none, and the oracle refuses a toolchain
/// without it or built from other sources.
pub const BUILD_STAMP: &str = "slean-build.json";

/// A fingerprint of the sources a slean build depends on in the tree at `root`: the committed
/// `crates/`, `Cargo.toml` and `Cargo.lock` (their git object ids, so a new
/// commit of the same contents keeps it), the uncommitted changes to them, and the untracked
/// files under `crates/`, except the crates slean doesn't link (the oracle's). Documentation, specs
/// and tools outside them don't change it.
pub fn source_key(root: &Path) -> Result<String, String> {
    let git = |args: &[&str]| -> Result<Vec<u8>, String> {
        let o = std::process::Command::new("git")
            .args(args)
            .current_dir(root)
            .output()
            .map_err(|e| format!("git {}: {e}", args.join(" ")))?;
        if !o.status.success() {
            return Err(format!(
                "git {}: {}",
                args.join(" "),
                String::from_utf8_lossy(&o.stderr).trim()
            ));
        }
        Ok(o.stdout)
    };
    // The oracle's harness is a crate under `crates/` that slean doesn't link: changing it must
    // not make the oracle refuse the toolchain it is about to test.
    const NOT_LINKED: &[&str] = &["engines/slean-oracle"];
    let mut bytes = vec![];
    for line in String::from_utf8_lossy(&git(&[
        "ls-tree", "HEAD", "--", "crates/", "engines/", "ports/",
    ])?)
    .lines()
    {
        if !NOT_LINKED.iter().any(|n| line.ends_with(&format!("\t{n}"))) {
            bytes.extend(line.as_bytes());
        }
    }
    for p in ["Cargo.toml", "Cargo.lock"] {
        // A path missing from HEAD contributes its name only.
        bytes.extend(git(&["rev-parse", &format!("HEAD:{p}")]).unwrap_or_else(|_| p.into()));
    }
    let excludes: Vec<String> = NOT_LINKED
        .iter()
        .map(|n| format!(":(exclude){n}"))
        .collect();
    let mut diff = vec![
        "diff",
        "HEAD",
        "--binary",
        "--",
        "crates",
        "engines",
        "ports",
        "Cargo.toml",
        "Cargo.lock",
    ];
    diff.extend(excludes.iter().map(|s| s.as_str()));
    bytes.extend(git(&diff)?);
    let mut others = vec![
        "ls-files",
        "--others",
        "--exclude-standard",
        "--",
        "crates",
        "engines",
        "ports",
    ];
    others.extend(excludes.iter().map(|s| s.as_str()));
    bytes.extend(git(&others)?);
    let h = slean_base::hash::fnv1a(slean_base::hash::FNV1A_OFFSET, &bytes);
    Ok(format!("{h:016x}"))
}

/// Refuses a toolchain at `dir` whose build stamp is missing (its last `cargo xtask slean`
/// failed, or predates the stamp) or names other sources than `current` (spec 040 FR19).
pub fn check_build_stamp(dir: &Path, current: &str) -> Result<(), String> {
    let text = std::fs::read_to_string(dir.join(BUILD_STAMP)).map_err(|_| {
        format!(
            "{} has no build stamp ({BUILD_STAMP}): its last `cargo xtask slean` failed or predates the stamp; rebuild it",
            dir.display()
        )
    })?;
    let v: serde_json::Value = serde_json::from_str(&text).unwrap_or_default();
    if v["source"].as_str() != Some(current) {
        return Err(format!(
            "{} was built from other sources (commit {}, source key {}) than the tree's (source key {current}): run `cargo xtask slean`",
            dir.display(),
            v["commit"].as_str().unwrap_or("?"),
            v["source"].as_str().unwrap_or("?")
        ));
    }
    Ok(())
}

/// Writes the build stamp of a toolchain just built from the tree at `root`, recording how its
/// binary was linked (`link`, spec 002 FR28): `all-rust` (`hybrid`, with the originals of the
/// ported Lean modules, or no field, is a toolchain from before `--hybrid` went), for the tools
/// that need those originals (the selftests' differential runs) to know whether they are there.
pub fn write_build_stamp(dir: &Path, root: &Path, link: &str) -> Result<(), String> {
    let commit = std::process::Command::new("git")
        .args(["rev-parse", "--short=12", "HEAD"])
        .current_dir(root)
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();
    let unix = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    let stamp = serde_json::json!({
        "source": source_key(root)?,
        "commit": commit,
        "built_unix": unix,
        "link": link,
    });
    std::fs::write(dir.join(BUILD_STAMP), stamp.to_string())
        .map_err(|e| format!("{}: {e}", dir.join(BUILD_STAMP).display()))
}

/// Minimal `--flag value` / `--flag=value` / positional argument parsing.
pub struct Args {
    pub flags: Vec<(String, Option<String>)>,
    pub positional: Vec<String>,
}

impl Args {
    pub fn parse(
        args: impl Iterator<Item = String>,
        flags_with_values: &[&str],
    ) -> Result<Args, String> {
        let mut out = Args {
            flags: Vec::new(),
            positional: Vec::new(),
        };
        let mut it = args.peekable();
        while let Some(a) = it.next() {
            if let Some(f) = a.strip_prefix("--") {
                if let Some((k, v)) = f.split_once('=') {
                    out.flags.push((k.to_string(), Some(v.to_string())));
                } else if flags_with_values.contains(&f) {
                    let v = it.next().ok_or_else(|| format!("--{f} needs a value"))?;
                    out.flags.push((f.to_string(), Some(v)));
                } else {
                    out.flags.push((f.to_string(), None));
                }
            } else {
                out.positional.push(a);
            }
        }
        Ok(out)
    }

    pub fn value(&self, name: &str) -> Option<&str> {
        self.flags
            .iter()
            .rev()
            .find(|(k, _)| k == name)
            .and_then(|(_, v)| v.as_deref())
    }

    pub fn has(&self, name: &str) -> bool {
        self.flags.iter().any(|(k, _)| k == name)
    }

    /// Fails on flags not in `known`.
    pub fn check(&self, known: &[&str]) -> Result<(), String> {
        for (k, _) in &self.flags {
            if !known.contains(&k.as_str()) {
                return Err(format!("unknown flag --{k} (known: {})", known.join(", ")));
            }
        }
        Ok(())
    }
}

/// Number of parallel jobs: `--jobs`, else the available parallelism.
pub fn jobs(args: &Args) -> usize {
    args.value("jobs")
        .and_then(|j| j.parse().ok())
        .unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(4)
        })
}

/// Runs `f` over `items` on `jobs` threads; returns results in input order.
pub fn par_map<T: Sync, R: Send>(items: &[T], jobs: usize, f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicUsize, Ordering};
    let next = AtomicUsize::new(0);
    let results: Mutex<Vec<Option<R>>> = Mutex::new((0..items.len()).map(|_| None).collect());
    std::thread::scope(|s| {
        for _ in 0..jobs.max(1) {
            s.spawn(|| {
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= items.len() {
                        break;
                    }
                    let r = f(&items[i]);
                    results.lock().unwrap()[i] = Some(r);
                }
            });
        }
    });
    results
        .into_inner()
        .unwrap()
        .into_iter()
        .map(|r| r.unwrap())
        .collect()
}

/// Leaves `SLEAN_LOG`'s `area` out of the environment `cmd` runs with (spec 007 FR4), the caller's
/// other areas kept: a check that reads what a run logs there keeps the user's own setting out.
pub fn without_log_area(cmd: &mut std::process::Command, area: &str) {
    match std::env::var_os("SLEAN_LOG")
        .and_then(|v| slean_base::env::retain_items(&v, |n| n != area))
    {
        Some(v) => cmd.env("SLEAN_LOG", v),
        None => cmd.env_remove("SLEAN_LOG"),
    };
}

#[cfg(test)]
mod build_stamp_tests {
    use super::*;

    /// spec 040 FR19: the source key follows what slean is built from (not commits of the same
    /// contents, documentation or the oracle's crate), and the oracle refuses a toolchain with no
    /// stamp (its build failed) or a stamp of other sources.
    #[test]
    fn a_stale_or_failed_toolchain_is_refused() {
        let dir = std::env::temp_dir().join(format!("slean-stamp-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let run = |args: &[&str]| {
            let o = std::process::Command::new("git")
                .args(args)
                .current_dir(&dir)
                .output()
                .unwrap();
            assert!(o.status.success(), "git {args:?}");
        };
        std::fs::create_dir_all(dir.join("crates/a")).unwrap();
        std::fs::create_dir_all(dir.join("engines/slean-oracle")).unwrap();
        std::fs::write(dir.join("crates/a/x.rs"), "1").unwrap();
        std::fs::write(dir.join("engines/slean-oracle/y.rs"), "1").unwrap();
        std::fs::write(dir.join("Cargo.toml"), "[workspace]").unwrap();
        std::fs::write(dir.join("README.md"), "r").unwrap();
        run(&["init", "-q"]);
        run(&["-c", "user.name=t", "-c", "user.email=t@e", "add", "-A"]);
        run(&[
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@e",
            "commit",
            "-q",
            "-m",
            "one",
        ]);
        let k1 = source_key(&dir).unwrap();
        // The same contents committed again, a README change, an oracle change: same key.
        std::fs::write(dir.join("README.md"), "changed").unwrap();
        std::fs::write(dir.join("engines/slean-oracle/y.rs"), "2").unwrap();
        run(&[
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@e",
            "commit",
            "-q",
            "-am",
            "two",
        ]);
        assert_eq!(source_key(&dir).unwrap(), k1);
        // A source change, committed or not: another key.
        std::fs::write(dir.join("crates/a/x.rs"), "2").unwrap();
        let k2 = source_key(&dir).unwrap();
        assert_ne!(k2, k1);
        // The stamp: none (a failed build), another source key, then this one.
        let tc = dir.join("tc");
        std::fs::create_dir_all(&tc).unwrap();
        assert!(check_build_stamp(&tc, &k2).unwrap_err().contains("failed"));
        std::fs::write(
            tc.join(BUILD_STAMP),
            serde_json::json!({"source": k1, "commit": "abc"}).to_string(),
        )
        .unwrap();
        assert!(
            check_build_stamp(&tc, &k2)
                .unwrap_err()
                .contains("other sources")
        );
        write_build_stamp(&tc, &dir, "all-rust").unwrap();
        assert!(check_build_stamp(&tc, &k2).is_ok());
        // spec 002 FR28: the stamp names how the binary was linked.
        for link in ["all-rust", "hybrid"] {
            write_build_stamp(&tc, &dir, link).unwrap();
            let v: serde_json::Value =
                serde_json::from_str(&std::fs::read_to_string(tc.join(BUILD_STAMP)).unwrap())
                    .unwrap();
            assert_eq!(v["link"].as_str(), Some(link));
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 004 FR35: the repository's cargo configuration gives every build the parallel front
    /// end ([`CONFIG_RUSTFLAGS`], unstable, so `RUSTC_BOOTSTRAP`, with no unstable feature
    /// allowed), and a build that sets `RUSTFLAGS` starts from those flags unless `RUSTFLAGS` is
    /// set already (positive control: a set `RUSTFLAGS` is kept as it is).
    #[test]
    fn every_build_gets_the_parallel_front_end() {
        let config = std::fs::read_to_string(repo_root().join(".cargo/config.toml")).unwrap();
        let listed = CONFIG_RUSTFLAGS
            .iter()
            .map(|f| format!("{f:?}"))
            .collect::<Vec<_>>()
            .join(", ");
        assert!(
            config
                .lines()
                .any(|l| l.trim() == format!("rustflags = [{listed}]")),
            "build.rustflags is not [{listed}]"
        );
        assert!(
            config
                .lines()
                .any(|l| l.trim() == "RUSTC_BOOTSTRAP = \"1\"")
        );
        assert_eq!(base_rustflags_from(None), "-Zthreads=8 -Zallow-features=");
        assert_eq!(base_rustflags_from(Some("-Cfoo".into())), "-Cfoo");
    }
}

/// spec 007 FR1: a cache home (`XDG_CACHE_HOME`) at `home` for a run that keeps some of slean's
/// caches to itself: the caches named in `own` (`images` for an oracle pass) are its own, and
/// every other entry, of the user's cache home and of its `slean` directory, is a link to the
/// user's, so that the run shares the rest (region and proof caches, other tools' caches) as it
/// did when only the image directory was its own. Returns `home`.
pub fn cache_home_owning(home: &Path, own: &[&str]) -> Result<PathBuf, String> {
    let user = std::env::var_os("XDG_CACHE_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".cache")));
    cache_home_owning_from(home, own, user)
}

/// [`cache_home_owning`] with the user's cache home `user`.
fn cache_home_owning_from(
    home: &Path,
    own: &[&str],
    user: Option<PathBuf>,
) -> Result<PathBuf, String> {
    let slean = home.join("slean");
    std::fs::create_dir_all(&slean).map_err(|e| format!("{}: {e}", slean.display()))?;
    if let Some(user) = user
        && user != home
    {
        link_entries(&user, home, &["slean"])?;
        link_entries(&user.join("slean"), &slean, own)?;
    }
    Ok(home.to_path_buf())
}

/// Links each entry of `from` but those named in `except` into `to`, where no entry of that name
/// exists yet.
fn link_entries(from: &Path, to: &Path, except: &[&str]) -> Result<(), String> {
    let Ok(rd) = std::fs::read_dir(from) else {
        return Ok(());
    };
    for e in rd.flatten() {
        let name = e.file_name();
        if except.iter().any(|x| name == std::ffi::OsStr::new(x)) {
            continue;
        }
        let dst = to.join(&name);
        if dst.symlink_metadata().is_ok() {
            continue;
        }
        #[cfg(unix)]
        std::os::unix::fs::symlink(e.path(), &dst)
            .map_err(|e| format!("{}: {e}", dst.display()))?;
        #[cfg(not(unix))]
        let _ = dst;
    }
    Ok(())
}

#[cfg(all(test, unix))]
mod cache_home_tests {
    /// spec 040 FR17: a run's cache home keeps the caches it owns (an oracle pass's images) to
    /// itself and links every other entry, slean's and other tools', to the user's.
    #[test]
    fn a_cache_home_owns_its_caches_and_links_the_rest() {
        let t = std::env::temp_dir().join(format!("slean-cache-home-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&t);
        let user = t.join("user");
        for d in ["slean/regions", "slean/images", "other-tool"] {
            std::fs::create_dir_all(user.join(d)).unwrap();
        }
        let home = t.join("home");
        super::cache_home_owning_from(&home, &["images"], Some(user.clone())).unwrap();
        let link = |p: &str| std::fs::read_link(home.join(p)).ok();
        assert_eq!(link("slean/regions"), Some(user.join("slean/regions")));
        assert_eq!(link("other-tool"), Some(user.join("other-tool")));
        assert!(home.join("slean/images").symlink_metadata().is_err());
        assert!(
            link("slean").is_none(),
            "slean's directory is the run's own"
        );
        let _ = std::fs::remove_dir_all(&t);
    }
}

/// The toolchain of the branch's Lean release (`slean_base::lean_release`), the reference the
/// checks compare against: `$LEAN_SYSROOT`, else elan's copy.
pub fn reference_sysroot() -> Result<std::path::PathBuf, String> {
    if let Some(p) = std::env::var_os("LEAN_SYSROOT") {
        return Ok(std::path::PathBuf::from(p));
    }
    let p = crate::stdlib::official_toolchain_path().ok_or("set LEAN_SYSROOT")?;
    if p.join("lib").join("lean").is_dir() {
        Ok(p)
    } else {
        Err(format!(
            "Lean {} not found at {} (set LEAN_SYSROOT)",
            slean_base::lean_release::TAG,
            p.display()
        ))
    }
}

/// The toolchain of the branch's Lean release, the reference the tools compare against:
/// `LEAN_SYSROOT`, else elan's install of it.
pub fn lean_sysroot() -> Result<PathBuf, String> {
    std::env::var_os("LEAN_SYSROOT")
        .map(PathBuf::from)
        .or_else(crate::stdlib::official_toolchain_path)
        .filter(|p| p.is_dir())
        .ok_or_else(|| {
            format!(
                "set LEAN_SYSROOT to Lean {}'s toolchain",
                slean_base::lean_release::TAG
            )
        })
}
/// The directories holding workspace crates: `crates/` before the Dec 2026 consolidation,
/// `engines/` and `ports/` after it (whichever exist), relative to the repository root.
pub const CRATE_ROOTS: [&str; 3] = ["crates", "engines", "ports"];

/// The existing crate root directories under `root`.
pub fn crate_roots(root: &Path) -> Vec<PathBuf> {
    CRATE_ROOTS
        .iter()
        .map(|d| root.join(d))
        .filter(|p| p.is_dir())
        .collect()
}

/// Every entry of the crate root directories, as `std::fs::read_dir` gives them (so callers keep
/// their `flatten()` or `?`); an error only when no crate root exists.
pub fn read_crate_dirs(
    root: &Path,
) -> std::io::Result<std::vec::IntoIter<std::io::Result<std::fs::DirEntry>>> {
    let roots = crate_roots(root);
    if roots.is_empty() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::NotFound,
            format!("{}: no crates/, engines/ or ports/", root.display()),
        ));
    }
    let mut out = vec![];
    for r in roots {
        out.extend(std::fs::read_dir(r)?);
    }
    Ok(out.into_iter())
}

/// The directory of the workspace crate `name` (`crates/x`, `engines/x` or `ports/x`; `crates/x`
/// when none exists).
pub fn crate_dir(root: &Path, name: impl AsRef<Path>) -> PathBuf {
    let name = name.as_ref();
    for r in crate_roots(root) {
        let d = r.join(name);
        if d.exists() {
            return d;
        }
    }
    root.join("crates").join(name)
}

/// [`walk`] over every crate root.
pub fn walk_crates(root: &Path, out: &mut Vec<PathBuf>) {
    for r in crate_roots(root) {
        walk(&r, out);
    }
}

/// A repository path with its crate root (`crates/`, `engines/` or `ports/`) taken off.
pub fn strip_crate_root(p: &str) -> Option<&str> {
    CRATE_ROOTS
        .iter()
        .find_map(|r| p.strip_prefix(r).and_then(|x| x.strip_prefix('/')))
}
