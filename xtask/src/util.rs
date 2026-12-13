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

/// The repository root (the parent of `xtask/`).
pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .to_path_buf()
}

/// The file in a slean toolchain that `cargo xtask slean` writes last, naming the sources it was
/// built from (spec 040 FR19): a failed build leaves none, and the oracle refuses a toolchain
/// without it or built from other sources.
pub const BUILD_STAMP: &str = "slean-build.json";

/// A fingerprint of the sources a slean build depends on in the tree at `root`: the committed
/// `crates/`, `Cargo.toml`, `Cargo.lock` and `lean-patches/` (their git object ids, so a new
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
    const NOT_LINKED: &[&str] = &["crates/slean-oracle"];
    let mut bytes = vec![];
    for line in String::from_utf8_lossy(&git(&["ls-tree", "HEAD", "--", "crates/"])?).lines() {
        if !NOT_LINKED.iter().any(|n| line.ends_with(&format!("\t{n}"))) {
            bytes.extend(line.as_bytes());
        }
    }
    for p in ["Cargo.toml", "Cargo.lock", "lean-patches"] {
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
        "Cargo.toml",
        "Cargo.lock",
        "lean-patches",
    ];
    diff.extend(excludes.iter().map(|s| s.as_str()));
    bytes.extend(git(&diff)?);
    let mut others = vec!["ls-files", "--others", "--exclude-standard", "--", "crates"];
    others.extend(excludes.iter().map(|s| s.as_str()));
    bytes.extend(git(&others)?);
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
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

/// Refuses a toolchain whose ports have no check mode (spec 004 FR27: `cargo xtask slean`'s
/// default), for a run that sets `SLEAN_RUST_CHECK` (`what`), which such a toolchain ignores.
pub fn require_crosscheck(dir: &Path, what: &str) -> Result<(), String> {
    let text = std::fs::read_to_string(dir.join(BUILD_STAMP)).unwrap_or_default();
    let v: serde_json::Value = serde_json::from_str(&text).unwrap_or_default();
    if v["crosscheck"].as_bool() == Some(false) {
        return Err(format!(
            "{what} needs check mode (SLEAN_RUST_CHECK), which {} was built without (spec 004 FR27): rebuild it with `cargo xtask slean --crosscheck`",
            dir.display()
        ));
    }
    Ok(())
}

/// Writes the build stamp of a toolchain just built from the tree at `root`, recording whether its
/// ports have check mode (`crosscheck`, spec 004 FR27: `cargo xtask slean --crosscheck`) and how
/// its binary was linked (`link`, spec 002 FR28): `all-rust`, or `hybrid` (with the originals of
/// the ported Lean modules, `--hybrid`), for the tools that need those originals (the selftests'
/// differential runs) to know whether they are there.
pub fn write_build_stamp(
    dir: &Path,
    root: &Path,
    crosscheck: bool,
    link: &str,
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
        "crosscheck": crosscheck,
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
        std::fs::create_dir_all(dir.join("crates/slean-oracle")).unwrap();
        std::fs::write(dir.join("crates/a/x.rs"), "1").unwrap();
        std::fs::write(dir.join("crates/slean-oracle/y.rs"), "1").unwrap();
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
        std::fs::write(dir.join("crates/slean-oracle/y.rs"), "2").unwrap();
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
        write_build_stamp(&tc, &dir, false, "all-rust").unwrap();
        assert!(check_build_stamp(&tc, &k2).is_ok());
        // spec 002 FR28: the stamp names how the binary was linked.
        for link in ["all-rust", "hybrid"] {
            write_build_stamp(&tc, &dir, false, link).unwrap();
            let v: serde_json::Value =
                serde_json::from_str(&std::fs::read_to_string(tc.join(BUILD_STAMP)).unwrap())
                    .unwrap();
            assert_eq!(v["link"].as_str(), Some(link));
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}
