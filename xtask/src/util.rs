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

/// A checkout of `root`'s HEAD at `tree`, a worktree, whatever was there (uncommitted changes are not in it),
/// for a check that builds slean another way: with the Lean sources a build reads (`target/lean4`), `root`'s
/// own.
pub fn worktree_of_head(root: &Path, tree: &Path) -> Result<(), String> {
    let git = |args: &[&str]| -> Result<String, String> {
        let o = std::process::Command::new("git")
            .args(args)
            .current_dir(root)
            .stderr(std::process::Stdio::inherit())
            .output()
            .map_err(|e| format!("git {}: {e}", args.join(" ")))?;
        if o.status.success() {
            Ok(String::from_utf8_lossy(&o.stdout).trim().to_string())
        } else {
            Err(format!("git {} failed ({})", args.join(" "), o.status))
        }
    };
    let t = tree.to_string_lossy();
    if tree.exists() {
        let head = git(&["rev-parse", "HEAD"])?;
        git(&[
            "-C", &t, "checkout", "--quiet", "--detach", "--force", &head,
        ])?;
    } else {
        git(&["worktree", "add", "--quiet", "--detach", &t, "HEAD"])?;
    }
    let (lean4, linked) = (root.join("target/lean4"), tree.join("target/lean4"));
    if lean4.exists() && !linked.exists() {
        let failed = |e: std::io::Error| format!("{}: {e}", linked.display());
        std::fs::create_dir_all(tree.join("target")).map_err(failed)?;
        symlink_any(&lean4, &linked).map_err(failed)?;
    }
    Ok(())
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

/// Ends the child of [`own_process_group`], and on Unix what it started.
pub fn kill_process_group(child: &mut std::process::Child) {
    #[cfg(unix)]
    {
        // fits: a process's id
        let group = nix::unistd::Pid::from_raw(child.id() as i32);
        let _ = nix::sys::signal::killpg(group, nix::sys::signal::Signal::SIGKILL);
    }
    let _ = child.kill();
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

pub use slean_test_env::{
    BUILD_STAMP, check_build_stamp, is_built_with, key_without, source_key, source_key_of,
};

/// The build stamp's field for whether the toolchain's core library is its own compiler's.
pub(crate) const CORE_IS_ITS_OWN: &str = "core_is_its_own";

/// Its field for the key of the sources that the profile was trained on with which the binaries were optimized: empty where
/// the profile doesn't say, null without one (spec 004 FR21).
pub(crate) const TRAINED_ON: &str = "trained_on";

/// Writes the build stamp of a toolchain just built from the tree at `root`, recording how its
/// binary was linked (`link`, spec 002 FR28): `all-rust` (`hybrid`, with the originals of the
/// ported Lean modules, or no field, is a toolchain from before `--hybrid` went), for the tools
/// that need those originals (the selftests' differential runs) to know whether they are there. And
/// whether the core in it is of this compiler's making (spec 004 FR81), not another's standing in.
pub fn write_build_stamp(
    dir: &Path,
    root: &Path,
    link: &str,
    trained_on: Option<String>,
) -> Result<(), String> {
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
        CORE_IS_ITS_OWN: crate::dev_core::stood_in(dir).is_none(),
        TRAINED_ON: trained_on,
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

/// `what`, the names there are that hold the text given by `--filter`: sorted, and an error where there's none, since a check that asks nothing
/// isn't right (spec 040 FR42).
pub fn filtered(args: &Args, what: &str, names: Vec<String>) -> Result<Vec<String>, String> {
    let filter = args.value("filter").unwrap_or("");
    let mut names: Vec<String> = names.into_iter().filter(|n| n.contains(filter)).collect();
    names.sort();
    match names.is_empty() {
        true => Err(format!(
            "no {what} has `{filter}` in its name: nothing was checked"
        )),
        false => Ok(names),
    }
}

/// How many run at once until this process ends: `--jobs`, else as many as there are processors, where the memory has room for so many that
/// hold about `each` bytes (spec 040 FR118).
pub fn jobs(args: &Args, each: u64) -> usize {
    let asked = args.value("jobs").and_then(|j| j.parse().ok());
    asked.unwrap_or_else(|| slean_oracle::room::at_once(each, usize::MAX))
}

/// The stack of a thread that reads a module's compiled code or a crate's sources, which is done by recursion over what's in them: 1,800 calls deep over
/// the cases of one function of Lean's. Only what's used of it costs anything.
const DEEP: usize = 256 << 20;

/// `f`, in which rayon's work is done by threads with a deep stack ([`DEEP`]): its own have 2 MiB, and one that needs more ends the process without a word.
/// (Dec 27: `abi-verify` read its modules by rayon's, which was enough in an optimized build alone.)
pub fn deep<R: Send>(f: impl FnOnce() -> R + Send) -> R {
    static POOL: std::sync::OnceLock<rayon::ThreadPool> = std::sync::OnceLock::new();
    let pool = || rayon::ThreadPoolBuilder::new().stack_size(DEEP).build();
    POOL.get_or_init(|| pool().expect("threads")).install(f)
}

/// Runs `f` over `items` on `jobs` threads; returns results in input order. (Each with a deep stack: two modules' compiled code is compared as deep
/// as it goes.)
pub fn par_map<T: Sync, R: Send>(items: &[T], jobs: usize, f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicUsize, Ordering};
    let next = AtomicUsize::new(0);
    let results: Mutex<Vec<Option<R>>> = Mutex::new((0..items.len()).map(|_| None).collect());
    slean_base::sync::scope(|s| {
        for _ in 0..jobs.max(1) {
            let work = || {
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= items.len() {
                        break;
                    }
                    let r = f(&items[i]);
                    results.lock().unwrap()[i] = Some(r);
                }
            };
            let thread = slean_base::thread::Builder::new().stack_size(DEEP);
            thread.spawn_scoped(s, work).expect("a thread");
        }
    });
    results
        .into_inner()
        .unwrap()
        .into_iter()
        .map(|r| r.unwrap())
        .collect()
}

/// Runs `c` in a process group of its own, which is killed when it outlives `limit`: how it ended, or that it was killed.
pub fn wait_with_budget(
    c: &mut std::process::Command,
    limit: std::time::Duration,
) -> Result<std::process::ExitStatus, String> {
    let mut child = own_process_group(c).spawn().map_err(|e| e.to_string())?;
    match in_time(&mut child, limit).map_err(|e| e.to_string())? {
        (status, true) => Ok(status),
        (_, false) => Err(format!("killed after {} s", limit.as_secs())),
    }
}

/// [`wait_with_budget`], and the most that the program and all that it started held at once, in bytes, asked every second (spec 040 FR118).
pub(crate) fn wait_and_weigh(
    c: &mut std::process::Command,
    limit: std::time::Duration,
    held: &std::cell::Cell<u64>,
) -> Result<std::process::ExitStatus, String> {
    let mut child = own_process_group(c).spawn().map_err(|e| e.to_string())?;
    let pid = child.id();
    let ended = std::sync::atomic::AtomicBool::new(false);
    let (status, most) = std::thread::scope(|s| {
        let weighs = s.spawn(|| {
            let mut most = 0;
            while !ended.load(std::sync::atomic::Ordering::SeqCst) {
                most = most.max(slean_oracle::room::held_by_all_of(pid));
                std::thread::park_timeout(std::time::Duration::from_secs(1));
            }
            most
        });
        let status = in_time(&mut child, limit);
        ended.store(true, std::sync::atomic::Ordering::SeqCst);
        weighs.thread().unpark();
        (status, weighs.join().unwrap_or(0))
    });
    held.set(most);
    match status.map_err(|e| e.to_string())? {
        (status, true) => Ok(status),
        (_, false) => Err(format!("killed after {} s", limit.as_secs())),
    }
}

/// [`wait_with_budget`], with what it wrote: that, and whether it ended in time.
pub(crate) fn run_with_budget(
    c: &mut std::process::Command,
    limit: std::time::Duration,
) -> std::io::Result<(std::process::Output, bool)> {
    use std::process::Stdio;
    let c = own_process_group(c);
    let mut child = c.stdout(Stdio::piped()).stderr(Stdio::piped()).spawn()?;
    let all = |mut from: Box<dyn std::io::Read + Send>| {
        slean_base::thread::spawn(move || {
            let mut text = vec![];
            let _ = from.read_to_end(&mut text);
            text
        })
    };
    let out = all(Box::new(child.stdout.take().expect("piped")));
    let err = all(Box::new(child.stderr.take().expect("piped")));
    let (status, ended) = in_time(&mut child, limit)?;
    let output = std::process::Output {
        status,
        stdout: out.join().unwrap_or_default(),
        stderr: err.join().unwrap_or_default(),
    };
    Ok((output, ended))
}

/// How `child`, of a process group of its own, ends within `limit`, and whether it did; its group is killed then.
fn in_time(
    child: &mut std::process::Child,
    limit: std::time::Duration,
) -> std::io::Result<(std::process::ExitStatus, bool)> {
    let start = std::time::Instant::now();
    loop {
        if let Some(status) = child.try_wait()? {
            return Ok((status, true));
        }
        if start.elapsed() > limit {
            kill_process_group(child);
            return Ok((child.wait()?, false));
        }
        std::thread::sleep(std::time::Duration::from_millis(200));
    }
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
        // A crate's own tests, committed or not: same key.
        std::fs::create_dir_all(dir.join("crates/a/tests")).unwrap();
        std::fs::write(dir.join("crates/a/tests/t.rs"), "1").unwrap();
        assert_eq!(source_key(&dir).unwrap(), k1);
        run(&["add", "-A"]);
        assert_eq!(source_key(&dir).unwrap(), k1);
        std::fs::write(dir.join("crates/a/tests/t.rs"), "2").unwrap();
        assert_eq!(source_key(&dir).unwrap(), k1);
        // A new file, and what's in it: another key each time. So is a change of Lean's own sources.
        let is = |file: &str, text: &str| {
            std::fs::create_dir_all(dir.join(file).parent().unwrap()).unwrap();
            std::fs::write(dir.join(file), text).unwrap();
            source_key(&dir).unwrap()
        };
        let new = [is("crates/a/new.rs", "1"), is("crates/a/new.rs", "2")];
        assert!(new[0] != k1 && new[1] != k1 && new[0] != new[1]);
        std::fs::remove_file(dir.join("crates/a/new.rs")).unwrap();
        assert_ne!(is("stdlib/src/Init/Prelude.lean", "1"), k1);
        std::fs::remove_dir_all(dir.join("stdlib")).unwrap();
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
        write_build_stamp(&tc, &dir, "all-rust", None).unwrap();
        assert!(check_build_stamp(&tc, &k2).is_ok());
        // spec 002 FR28: the stamp names how the binary was linked.
        for link in ["all-rust", "hybrid"] {
            write_build_stamp(&tc, &dir, link, None).unwrap();
            let v: serde_json::Value =
                serde_json::from_str(&std::fs::read_to_string(tc.join(BUILD_STAMP)).unwrap())
                    .unwrap();
            assert_eq!(v["link"].as_str(), Some(link));
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 004 FR64: `dev` and `release` (which the other profiles are built on) build procedural
    /// macros and build scripts optimized, and no profile overrides that.
    #[test]
    fn procedural_macros_are_built_optimized() {
        let manifest = std::fs::read_to_string(repo_root().join("Cargo.toml")).unwrap();
        for profile in ["dev", "release"] {
            let header = format!("[profile.{profile}.build-override]");
            let mut section = manifest.lines().skip_while(|l| l.trim() != header);
            assert!(section.next().is_some(), "Cargo.toml has no {header}");
            assert!(
                section
                    .take_while(|l| !l.trim_start().starts_with('['))
                    .any(|l| l.trim() == "opt-level = 3"),
                "{header} does not set `opt-level = 3`"
            );
        }
        for l in manifest.lines().map(str::trim) {
            if l.starts_with("[profile.") && l.ends_with(".build-override]") {
                assert!(
                    l == "[profile.dev.build-override]" || l == "[profile.release.build-override]",
                    "{l} overrides spec 004 FR64's optimized macros"
                );
            }
        }
    }

    /// spec 004 FR35: the repository's cargo configuration gives every build the parallel front
    /// end ([`CONFIG_RUSTFLAGS`], unstable, so `RUSTC_BOOTSTRAP`, with no unstable feature
    /// allowed), and a build that sets `RUSTFLAGS` starts from those flags unless `RUSTFLAGS` is
    /// set already (positive control: a set `RUSTFLAGS` is kept as it is). spec 035 FR12: neither
    /// the configuration nor the release's Linux step turns on TLS descriptors.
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
        // spec 035 FR12: no TLS descriptors, for the builds here or the release's own flags
        let release =
            std::fs::read_to_string(repo_root().join(".github/workflows/release.yml")).unwrap();
        for (file, text) in [(".cargo/config.toml", &config), ("release.yml", &release)] {
            assert!(
                !text.contains("enable-tlsdesc"),
                "{file} turns on TLS descriptors"
            );
        }
        assert_eq!(base_rustflags_from(Some("-Cfoo".into())), "-Cfoo");
    }
}

/// Stock Lean's toolchain, which the checks compare with (never slean's: spec 004 FR71), and the
/// `lean-toolchain` file of the workspaces they write.
pub use slean_base::lean_release::TOOLCHAIN_FILE;
pub use slean_test_env::stock_toolchain as lean_sysroot;

/// The stock program `name` that a check compares with: `given` (`--reference`), else the stock toolchain's.
/// Refused when it's another version's or slean's (spec 004 FR71).
pub fn stock_program(given: Option<&str>, name: &str) -> Result<PathBuf, String> {
    match given {
        Some(program) => slean_test_env::stock_program(Path::new(program)),
        None => Ok(lean_sysroot()?.join("bin").join(name)),
    }
}

/// `--stock`'s toolchain of the release `lean`, once it says that it is stock Lean's of that release (spec 004
/// FR71): `None` without the option.
pub fn stock_option(args: &Args, lean: &str) -> Result<Option<PathBuf>, String> {
    let dir = args.value("stock").map(PathBuf::from);
    if let Some(dir) = &dir {
        slean_test_env::is_stock_of(dir, lean)?;
    }
    Ok(dir)
}

/// The stock toolchain that a check compares with: `given` (`--stock`), else [`lean_sysroot`]'s; refused as
/// [`stock_program`] is.
pub fn stock_dir(given: Option<&str>) -> Result<PathBuf, String> {
    match given {
        Some(dir) => slean_test_env::is_stock(Path::new(dir)).map(|()| PathBuf::from(dir)),
        None => lean_sysroot(),
    }
}

#[cfg(all(test, unix))]
mod stock_option_tests {
    use super::{Args, stock_option};
    use std::path::Path;

    /// spec 004 FR71: the release's `--stock` is asked too, for the release it is built for: a toolchain of
    /// another version and slean's are refused, the right one is taken (positive control), and without the
    /// option there is none.
    #[test]
    fn a_releases_stock_lean_is_asked_too() {
        let dir = std::env::temp_dir().join(format!("slean-stock-option-{}", std::process::id()));
        let toolchain = |name: &str, version: &str, unknown: &str| {
            let bin = dir.join(name).join("bin");
            std::fs::create_dir_all(&bin).unwrap();
            let text = format!(
                "#!/bin/sh\ncase $1 in --version) echo 'Lean (version {version}, x, Release)';; --print-prefix) dirname $(dirname $0);; *) {unknown};; esac\n"
            );
            slean_test_env::script(&bin.join("lean"), &text);
            dir.join(name)
        };
        let no = "echo 'Unknown command line option' >&2; exit 1";
        // (of a release that isn't this tree's, whose commit nothing here knows)
        let asked = |stock: Option<&Path>| {
            let given = stock.map(|d| format!("--stock={}", d.display()));
            let args = Args::parse(given.into_iter(), &[]).unwrap();
            stock_option(&args, "4.1.0")
        };
        let stock = toolchain("stock", "4.1.0", no);
        assert_eq!(asked(Some(&stock)), Ok(Some(stock)));
        assert_eq!(asked(None), Ok(None));
        let other = asked(Some(&toolchain("other", "4.2.0", no))).unwrap_err();
        assert!(other.contains("stock Lean 4.1.0's is wanted"), "{other}");
        let slean = asked(Some(&toolchain("slean", "4.1.0", "echo slean 1.0"))).unwrap_err();
        assert!(slean.contains("is slean's (slean 1.0)"), "{slean}");
        std::fs::remove_dir_all(&dir).unwrap();
    }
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

/// `from` copied to `to` (files, directories and symbolic links).
pub fn copy_tree(from: &Path, to: &Path) -> Result<(), String> {
    std::fs::create_dir_all(to).map_err(|e| format!("{}: {e}", to.display()))?;
    for e in std::fs::read_dir(from).map_err(|e| format!("{}: {e}", from.display()))? {
        let e = e.map_err(|e| e.to_string())?;
        let (src, dst) = (e.path(), to.join(e.file_name()));
        let t = e.file_type().map_err(|e| e.to_string())?;
        if t.is_dir() {
            copy_tree(&src, &dst)?;
        } else if t.is_symlink() {
            let target = std::fs::read_link(&src).map_err(|e| e.to_string())?;
            #[cfg(unix)]
            std::os::unix::fs::symlink(&target, &dst)
                .map_err(|e| format!("{}: {e}", dst.display()))?;
            #[cfg(not(unix))]
            std::fs::copy(&src, &dst)
                .map_err(|e| format!("{}: {e}", dst.display()))
                .map(|_| ())?;
            let _ = target;
        } else {
            std::fs::copy(&src, &dst).map_err(|e| format!("{}: {e}", dst.display()))?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod deep_tests {
    /// spec 016: what's read by recursion has the stack for it wherever rayon does the work, in a build that isn't optimized, too: each piece here takes 32 MiB
    /// of it, and so does work that a piece shares out again.
    #[test]
    fn rayons_work_has_a_deep_stack() {
        use rayon::prelude::*;
        fn down(n: usize) -> usize {
            let here = std::hint::black_box([n as u8; 1024]);
            match n {
                0 => 0,
                n => down(n - 1) + usize::from(here[n % 1024] == n as u8),
            }
        }
        let sums = super::deep(|| {
            let inner = |_: i32| {
                (0..4)
                    .into_par_iter()
                    .map(|_| down(32 << 10))
                    .sum::<usize>()
            };
            (0..8).into_par_iter().map(inner).collect::<Vec<_>>()
        });
        assert_eq!(sums, vec![4 * (32 << 10); 8]);
        assert_eq!(
            super::par_map(&[(), ()], 2, |()| down(32 << 10)),
            [32 << 10; 2]
        );
    }
}

#[cfg(test)]
mod filter_tests {
    use super::{Args, filtered};

    /// spec 040 FR42: a check's `--filter` that no name holds is an error, and not a check of nothing that's right.
    #[test]
    fn a_filter_that_no_name_holds_is_an_error() {
        let names = || ["b_two", "a_one", "a_two"].map(String::from).to_vec();
        let of = |args: &[&str]| {
            let args = args.iter().map(|a| a.to_string());
            filtered(&Args::parse(args, &["filter"]).unwrap(), "program", names())
        };
        assert_eq!(
            of(&["--filter", "two"]),
            Ok(vec!["a_two".into(), "b_two".into()])
        );
        assert_eq!(of(&[]).unwrap().len(), 3);
        let e = of(&["--filter", "three"]).unwrap_err();
        assert!(e.contains("no program has `three`"), "{e}");
    }
}
