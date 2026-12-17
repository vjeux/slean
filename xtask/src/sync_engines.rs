//! `cargo xtask sync-engines` (spec 036 FR8): propagate commits touching only shared engine crates
//! from `main` (or `--from <ref>`) onto a `lean-<minor>` release branch (`--to <branch>`),
//! failing loudly if any commit mixes engine and port crates.

use crate::util::Args;
use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

pub const USAGE: &str = "  sync-engines --to <branch> [--from <ref>] [--dry-run]
      spec 036 FR8: propagate commits touching only shared engine crates from --from
      (default origin/main) onto a lean-<minor> release branch (--to). Fails loudly if
      any unpropagated commit modifies both an engine crate and a port crate.
";

/// spec 036 FR3, FR8: shared version-independent engine crates propagated verbatim across
/// `lean-<minor>` release branches.
pub const ENGINE_CRATES: &[&str] = &[
    "lean-containers",
    "lean-derive",
    "lean-export-abi",
    "lean-layout",
    "lean-obj",
    "lean-obj-macros",
    "slean-cadical",
    "slean-cdn",
    "slean-cli",
    "slean-config",
    "slean-coverage",
    "slean-db",
    "slean-driver",
    "slean-hash",
    "slean-image",
    "slean-ir",
    "slean-kcheck",
    "slean-kernel",
    "slean-leanc",
    "slean-leantar",
    "slean-ndjson",
    "slean-olean",
    "slean-omega",
    "slean-panic",
    "slean-record",
    "slean-rt",
    "slean-rt-core",
    "slean-rt-macros",
    "slean-rt-static",
    "slean-rt-std",
    "slean-sat",
    "slean-snapshot-client",
    "slean-term",
    "slean-version",
];

/// spec 036 FR3, FR4, FR8: Lean-version-pinned port and bridge crates edited in place on each
/// `lean-<minor>` branch (never synced across minors by `sync-engines`).
pub const PORT_CRATES: &[&str] = &[
    "lean-calls",
    "lean-glue",
    "lean-types",
    "slean-lean",
    "slean-frontend",
    "slean-init",
    "slean-kernel-lean",
    "slean-lake",
    "slean-leanchecker",
    "slean-leanexport",
    "slean-leanir",
    "slean-leanobj",
    "slean-olean-abi",
    "slean-sat-lean",
];

/// Non-compiler workspace tooling / oracle / fuzz / installer crates.
pub const TOOL_CRATES: &[&str] = &[
    "lean-abi-gen",
    "slean-fuzz",
    "slean-install",
    "slean-oracle",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CrateLayer {
    Engine,
    Port,
    Tool,
}

pub fn classify_crate(name: &str) -> Option<CrateLayer> {
    if ENGINE_CRATES.contains(&name) {
        Some(CrateLayer::Engine)
    } else if PORT_CRATES.contains(&name) {
        Some(CrateLayer::Port)
    } else if TOOL_CRATES.contains(&name) {
        Some(CrateLayer::Tool)
    } else {
        None
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CommitKind {
    /// Touches >= 1 engine crate and 0 port crates (eligible for `sync-engines`).
    EngineOnly { engine_crates: Vec<String> },
    /// Touches >= 1 port crate and 0 engine crates (skipped cleanly).
    PortOnly { port_crates: Vec<String> },
    /// Touches neither engine nor port crates (docs, specs, tooling — skipped cleanly).
    Other,
    /// Touches BOTH an engine crate and a port crate (refused loudly, spec 036 FR8).
    Mixed {
        engine_crates: Vec<String>,
        port_crates: Vec<String>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommitPlan {
    pub sha: String,
    pub subject: String,
    pub kind: CommitKind,
}

/// Classify a commit's changed repository-relative file paths against [`ENGINE_CRATES`] and
/// [`PORT_CRATES`]. Fails if any file lies under an unclassified `crates/<name>/` directory.
pub fn classify_paths<S: AsRef<str>>(paths: &[S]) -> Result<CommitKind, String> {
    let mut engine = BTreeSet::new();
    let mut port = BTreeSet::new();
    for p in paths {
        let p = p.as_ref().replace('\\', "/");
        // spec 036 FR8: vendored Lean stdlib sources (`stdlib/`) and their per-version digest
        // (`xtask/src/lean_src.rs`) are version-layer content, never synced across `lean-<minor>`
        // branches as engine code.
        if p.starts_with("stdlib/") || p == "xtask/src/lean_src.rs" {
            port.insert(if p.starts_with("stdlib/") {
                "stdlib".to_string()
            } else {
                p
            });
            continue;
        }
        let Some(rest) = p.strip_prefix("crates/") else {
            continue;
        };
        let Some((krate, _)) = rest.split_once('/') else {
            continue;
        };
        match classify_crate(krate) {
            Some(CrateLayer::Engine) => {
                engine.insert(krate.to_string());
            }
            Some(CrateLayer::Port) => {
                port.insert(krate.to_string());
            }
            Some(CrateLayer::Tool) => {}
            None => {
                return Err(format!(
                    "sync-engines: unclassified crate `{krate}` (add it to ENGINE_CRATES, PORT_CRATES, or TOOL_CRATES in xtask/src/sync_engines.rs)"
                ));
            }
        }
    }
    Ok(match (engine.is_empty(), port.is_empty()) {
        (false, true) => CommitKind::EngineOnly {
            engine_crates: engine.into_iter().collect(),
        },
        (true, false) => CommitKind::PortOnly {
            port_crates: port.into_iter().collect(),
        },
        (true, true) => CommitKind::Other,
        (false, false) => CommitKind::Mixed {
            engine_crates: engine.into_iter().collect(),
            port_crates: port.into_iter().collect(),
        },
    })
}

fn git_out(repo: &Path, args: &[&str]) -> Result<String, String> {
    let o = Command::new("git")
        .args(args)
        .current_dir(repo)
        .output()
        .map_err(|e| format!("git {}: {e}", args.join(" ")))?;
    if !o.status.success() {
        return Err(format!(
            "git {} failed:\n{}",
            args.join(" "),
            String::from_utf8_lossy(&o.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&o.stdout).into_owned())
}

/// Inspect commits in `<to>...<from>` (right-only, cherry-pick deduplicated, chronological order)
/// and classify every commit.
pub fn plan_sync(repo: &Path, from: &str, to: &str) -> Result<Vec<CommitPlan>, String> {
    let range = format!("{to}...{from}");
    let log = git_out(
        repo,
        &[
            "log",
            "--reverse",
            "--cherry-pick",
            "--right-only",
            "--no-merges",
            "--format=%H\t%s",
            &range,
        ],
    )?;
    let mut plans = Vec::new();
    for line in log.lines() {
        if line.trim().is_empty() {
            continue;
        }
        let (sha, subject) = line
            .split_once('\t')
            .ok_or_else(|| format!("malformed git log line: {line}"))?;
        let files_out = git_out(
            repo,
            &["diff-tree", "--no-commit-id", "--name-only", "-r", sha],
        )?;
        let files: Vec<&str> = files_out
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty())
            .collect();
        let kind = classify_paths(&files)?;
        plans.push(CommitPlan {
            sha: sha.to_string(),
            subject: subject.to_string(),
            kind,
        });
    }
    Ok(plans)
}

/// Execute `sync-engines` inside `repo`: refuses loudly if any commit in `to...from` mixes engine
/// and port crates; when `dry_run` is false, checks out `to` and cherry-picks all `EngineOnly`
/// commits in chronological order.
pub fn sync_repo(
    repo: &Path,
    from: &str,
    to: &str,
    dry_run: bool,
) -> Result<Vec<CommitPlan>, String> {
    let plans = plan_sync(repo, from, to)?;
    let mixed: Vec<&CommitPlan> = plans
        .iter()
        .filter(|p| matches!(p.kind, CommitKind::Mixed { .. }))
        .collect();
    if !mixed.is_empty() {
        let mut msg = format!(
            "sync-engines refused: {} commit(s) mix engine and port crates (spec 036 FR4, FR8):",
            mixed.len()
        );
        for p in mixed {
            if let CommitKind::Mixed {
                engine_crates,
                port_crates,
            } = &p.kind
            {
                let short = &p.sha[..p.sha.len().min(9)];
                msg.push_str(&format!(
                    "\n  - {short} {} (engine: [{}], port: [{}])",
                    p.subject,
                    engine_crates.join(", "),
                    port_crates.join(", ")
                ));
            }
        }
        return Err(msg);
    }

    let eligible: Vec<&CommitPlan> = plans
        .iter()
        .filter(|p| matches!(p.kind, CommitKind::EngineOnly { .. }))
        .collect();
    if dry_run || eligible.is_empty() {
        return Ok(plans);
    }

    let dirty = git_out(repo, &["status", "--porcelain"])?;
    if !dirty.trim().is_empty() {
        return Err("sync-engines: working tree has uncommitted changes".into());
    }
    let _ = git_out(repo, &["checkout", to])?;
    for p in eligible {
        let out = Command::new("git")
            .args(["cherry-pick", "-x", &p.sha])
            .current_dir(repo)
            .output()
            .map_err(|e| format!("git cherry-pick {}: {e}", p.sha))?;
        if !out.status.success() {
            let _ = Command::new("git")
                .args(["cherry-pick", "--abort"])
                .current_dir(repo)
                .status();
            return Err(format!(
                "sync-engines: cherry-pick conflict on {} ({}):\n{}",
                &p.sha[..p.sha.len().min(9)],
                p.subject,
                String::from_utf8_lossy(&out.stderr).trim()
            ));
        }
    }
    Ok(plans)
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let flags = ["to", "from"];
    let args = Args::parse(args, &flags)?;
    args.check(&["to", "from", "dry-run"])?;
    let to = args
        .value("to")
        .ok_or_else(|| format!("sync-engines: --to <branch> is required\n\n{USAGE}"))?;
    let from = args.value("from").unwrap_or("origin/main");
    let dry_run = args.has("dry-run");
    let repo = crate::util::repo_root();
    let plans = sync_repo(&repo, from, to, dry_run)?;
    let mut eligible = 0usize;
    let mut skipped_port = 0usize;
    let mut skipped_other = 0usize;
    for p in &plans {
        let short = &p.sha[..p.sha.len().min(9)];
        match &p.kind {
            CommitKind::EngineOnly { engine_crates } => {
                eligible += 1;
                println!(
                    "{} {short} [{}] {}",
                    if dry_run { "would-pick" } else { "picked" },
                    engine_crates.join(","),
                    p.subject
                );
            }
            CommitKind::PortOnly { .. } => skipped_port += 1,
            CommitKind::Other => skipped_other += 1,
            CommitKind::Mixed { .. } => unreachable!("refused above"),
        }
    }
    eprintln!(
        "sync-engines ({from} -> {to}{}): {eligible} engine-only {}, {skipped_port} port-only skipped, {skipped_other} non-crate skipped",
        if dry_run { ", dry-run" } else { "" },
        if dry_run { "eligible" } else { "propagated" }
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 036 FR8: every crate under `crates/` belongs to exactly one of ENGINE_CRATES,
    /// PORT_CRATES, or TOOL_CRATES so no crate is ever silently missed or double-classified.
    #[test]
    fn every_workspace_crate_is_classified() {
        let root = crate::util::repo_root().join("crates");
        let mut seen = BTreeSet::new();
        for group in [ENGINE_CRATES, PORT_CRATES, TOOL_CRATES] {
            for &c in group {
                assert!(
                    seen.insert(c),
                    "duplicate crate `{c}` across classification lists"
                );
            }
        }
        let mut missing = Vec::new();
        for entry in std::fs::read_dir(&root).expect("crates dir") {
            let entry = entry.expect("entry");
            if !entry.path().join("Cargo.toml").is_file() {
                continue;
            }
            let name = entry.file_name().to_string_lossy().into_owned();
            if classify_crate(&name).is_none() {
                missing.push(name);
            }
        }
        assert!(
            missing.is_empty(),
            "unclassified workspace crate(s): {missing:?}"
        );
    }

    /// spec 036 FR8: commit classification distinguishes engine-only, port-only, non-crate, and
    /// mixed engine+port commits (which must be refused).
    #[test]
    fn classifies_engine_only_port_only_and_mixed_commits() {
        assert_eq!(
            classify_paths(&[
                "crates/slean-kernel/src/whnf.rs",
                "specs/014-fast-kernel/spec.md"
            ])
            .unwrap(),
            CommitKind::EngineOnly {
                engine_crates: vec!["slean-kernel".into()],
            }
        );
        assert_eq!(
            classify_paths(&["crates/slean-lean/src/elab/term/main.rs"]).unwrap(),
            CommitKind::PortOnly {
                port_crates: vec!["slean-lean".into()],
            }
        );
        assert_eq!(
            classify_paths(&["README.md", "xtask/src/sync_engines.rs"]).unwrap(),
            CommitKind::Other
        );
        assert_eq!(
            classify_paths(&[
                "crates/slean-kernel/src/whnf.rs",
                "crates/slean-lean/src/elab/command.rs"
            ])
            .unwrap(),
            CommitKind::Mixed {
                engine_crates: vec!["slean-kernel".into()],
                port_crates: vec!["slean-lean".into()],
            }
        );
        assert_eq!(
            classify_paths(&["stdlib/src/Init/Prelude.lean"]).unwrap(),
            CommitKind::PortOnly {
                port_crates: vec!["stdlib".into()],
            }
        );
        assert_eq!(
            classify_paths(&["crates/slean-kernel/src/whnf.rs", "xtask/src/lean_src.rs"]).unwrap(),
            CommitKind::Mixed {
                engine_crates: vec!["slean-kernel".into()],
                port_crates: vec!["xtask/src/lean_src.rs".into()],
            }
        );
        assert!(classify_paths(&["crates/slean-unknown-crate/src/lib.rs"]).is_err());
    }

    /// spec 036 FR8: `sync_repo` propagates engine-only commits cleanly onto a `lean-<minor>`
    /// branch while skipping port-only commits, and refuses loudly when any commit mixes engine
    /// and port crates.
    #[test]
    fn sync_engines_refuses_mixed_commits_and_propagates_engine_only() {
        let dir = std::env::temp_dir().join(format!("slean-sync-engines-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let git = |args: &[&str]| {
            let o = Command::new("git")
                .args(args)
                .current_dir(&dir)
                .env("GIT_AUTHOR_NAME", "test")
                .env("GIT_AUTHOR_EMAIL", "test@example.com")
                .env("GIT_COMMITTER_NAME", "test")
                .env("GIT_COMMITTER_EMAIL", "test@example.com")
                .output()
                .expect("git");
            assert!(
                o.status.success(),
                "git {:?} failed: {}",
                args,
                String::from_utf8_lossy(&o.stderr)
            );
        };
        let write = |rel: &str, body: &str| {
            let p = dir.join(rel);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, body).unwrap();
        };

        git(&["init", "-b", "main"]);
        write(
            "crates/slean-kernel/src/lib.rs",
            "pub fn k() -> u32 { 1 }\n",
        );
        write(
            "crates/slean-lean/src/elab/lib.rs",
            "pub fn e() -> u32 { 1 }\n",
        );
        git(&["add", "."]);
        git(&["commit", "-m", "base"]);
        git(&["branch", "lean-4.36"]);

        // Add one engine-only commit and one port-only commit on main.
        write(
            "crates/slean-kernel/src/lib.rs",
            "pub fn k() -> u32 { 2 }\n",
        );
        git(&["add", "."]);
        git(&["commit", "-m", "engine: speedup k"]);

        write(
            "crates/slean-lean/src/elab/lib.rs",
            "pub fn e() -> u32 { 2 }\n",
        );
        git(&["add", "."]);
        git(&["commit", "-m", "port: v4.37 elab change"]);

        // Dry-run sees 1 engine-only and 1 port-only; succeeds.
        let dry = sync_repo(&dir, "main", "lean-4.36", true).unwrap();
        assert_eq!(dry.len(), 2);
        assert!(matches!(dry[0].kind, CommitKind::EngineOnly { .. }));
        assert!(matches!(dry[1].kind, CommitKind::PortOnly { .. }));

        // Live sync propagates only the engine commit onto lean-4.36.
        sync_repo(&dir, "main", "lean-4.36", false).unwrap();
        assert_eq!(
            std::fs::read_to_string(dir.join("crates/slean-kernel/src/lib.rs")).unwrap(),
            "pub fn k() -> u32 { 2 }\n"
        );
        assert_eq!(
            std::fs::read_to_string(dir.join("crates/slean-lean/src/elab/lib.rs")).unwrap(),
            "pub fn e() -> u32 { 1 }\n"
        );

        // Second sync is idempotent (already cherry-picked).
        let again = sync_repo(&dir, "main", "lean-4.36", true).unwrap();
        assert!(
            !again
                .iter()
                .any(|p| matches!(p.kind, CommitKind::EngineOnly { .. })),
            "already-propagated commit should not be re-selected: {again:?}"
        );

        // Add a mixed commit on main; sync-engines MUST refuse loudly.
        git(&["checkout", "main"]);
        write(
            "crates/slean-kernel/src/lib.rs",
            "pub fn k() -> u32 { 3 }\n",
        );
        write(
            "crates/slean-lean/src/elab/lib.rs",
            "pub fn e() -> u32 { 3 }\n",
        );
        git(&["add", "."]);
        git(&["commit", "-m", "mixed: touches kernel and elab"]);

        let err = sync_repo(&dir, "main", "lean-4.36", true).unwrap_err();
        assert!(err.contains("mix engine and port crates"), "{err}");
        assert!(err.contains("slean-kernel"), "{err}");
        assert!(err.contains("slean-lean"), "{err}");

        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 036 FR9: main and every lean-<minor> branch carry zero `ports-compat.txt` files, zero
    /// multi-version `compat/` overlay trees, zero `compat_entries.rs` files, zero `lean_4_3*`
    /// Cargo features in port crates, and zero `slean_version::if_*_4_3*!` macro invocations in
    /// port crates.
    #[test]
    fn zero_port_compat_files_overlays_or_version_macros() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("workspace root");
        for krate in PORT_CRATES {
            let dir = root.join("crates").join(krate);
            assert!(
                !dir.join("ports-compat.txt").exists(),
                "crates/{krate}/ports-compat.txt must be deleted (spec 036 FR9)"
            );
            assert!(
                !dir.join("compat").exists(),
                "crates/{krate}/compat/ overlay tree must be deleted (spec 036 FR9)"
            );
            let manifest = std::fs::read_to_string(dir.join("Cargo.toml")).unwrap_or_default();
            for feat in [
                "lean_4_33",
                "lean_4_34",
                "lean_4_35",
                "lean_4_36",
                "lean_4_37",
            ] {
                assert!(
                    !manifest.contains(feat),
                    "crates/{krate}/Cargo.toml must not declare {feat} (spec 036 FR9)"
                );
            }
            let mut files = Vec::new();
            crate::util::walk(&dir.join("src"), &mut files);
            for f in files {
                if f.file_name().is_some_and(|n| n == "compat_entries.rs") {
                    panic!("{} must be deleted (spec 036 FR9)", f.display());
                }
                if f.extension().is_some_and(|e| e == "rs") {
                    let text = std::fs::read_to_string(&f).unwrap_or_default();
                    for (idx, line) in text.lines().enumerate() {
                        let code = line.split("//").next().unwrap_or("");
                        assert!(
                            !code.contains("slean_version::if_"),
                            "{}:{}: port crate must not invoke slean_version::if_* (spec 036 FR9)",
                            f.display(),
                            idx + 1
                        );
                    }
                }
            }
        }
        assert!(
            !root.join("crates/slean-version/compat").exists(),
            "crates/slean-version/compat/ overlay tree must be deleted (spec 036 FR9)"
        );
    }
}
