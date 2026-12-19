//! `cargo xtask incr-check`: spec 043's cut-off against a run without a snapshot. Each scenario
//! file (tests/incr-edits) holds the versions of one file, between `-- incr-edits: next version`
//! lines, each marked `(spliced)` when the cut-off must give back the commands after its edit
//! and `(declined)` when it must not. The first version is elaborated with `--incr-save`; each
//! next one with `--incr-load` of the last version's snapshot, then without, and every output
//! (`.olean` parts, `.ilean`, the messages) must be the same; then its own snapshot is saved for
//! the next, as Lake's background save does (spec 043 DEC-6).
use crate::util::{Args, repo_root};
use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str = "  incr-check [--slean BIN] [--keep] <file or dir>...
      spec 043's cut-off against a run without a snapshot, over the scenario files given (each
      `.lean` file of a directory; default tests/incr-edits): their versions, between
      `-- incr-edits: next version` lines, each marked `(spliced)` or `(declined)`. Each version
      after the first is elaborated with `--incr-load` of the previous one's snapshot and
      without: every output (`.olean` parts, `.ilean`, messages) must be the same, and the
      cut-off must have spliced the later commands or declined as marked. --keep leaves the
      scratch directory. BIN defaults to target/slean-toolchain/bin/lean.
";

/// What a version's marker asks of the cut-off.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expect {
    Spliced,
    Declined,
}

/// The versions of a scenario file: the first one's text, then each next one's with what its
/// marker asks.
pub fn versions(text: &str) -> Result<(String, Vec<(String, Expect)>), String> {
    let mut first = String::new();
    let mut rest: Vec<(String, Expect)> = Vec::new();
    for line in text.split_inclusive('\n') {
        if let Some(marker) = line.trim_end().strip_prefix("-- incr-edits: next version") {
            let expect = match marker.trim() {
                "(spliced)" => Expect::Spliced,
                "(declined)" => Expect::Declined,
                m => {
                    return Err(format!(
                        "a version marker is `(spliced)` or `(declined)`, not `{m}`"
                    ));
                }
            };
            rest.push((String::new(), expect));
        } else if let Some((t, _)) = rest.last_mut() {
            t.push_str(line);
        } else {
            first.push_str(line);
        }
    }
    if rest.is_empty() {
        return Err("no `-- incr-edits: next version` line".into());
    }
    Ok((first, rest))
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["slean"])?;
    args.check(&["slean", "keep"])?;
    let root = repo_root();
    let bin = args
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target/slean-toolchain/bin/lean"));
    let inputs: Vec<PathBuf> = if args.positional.is_empty() {
        vec![root.join("tests/incr-edits")]
    } else {
        args.positional.iter().map(PathBuf::from).collect()
    };
    let mut files = Vec::new();
    for i in &inputs {
        if i.is_dir() {
            let mut fs: Vec<PathBuf> = std::fs::read_dir(i)
                .map_err(|e| format!("{}: {e}", i.display()))?
                .flatten()
                .map(|e| e.path())
                .filter(|p| p.extension().is_some_and(|x| x == "lean"))
                .collect();
            fs.sort();
            files.extend(fs);
        } else {
            files.push(i.clone());
        }
    }
    let scratch = std::env::temp_dir().join(format!("slean-incr-check-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).map_err(|e| e.to_string())?;
    let mut failures = Vec::new();
    for f in &files {
        let text = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
        let name = f
            .file_stem()
            .map(|s| s.to_string_lossy().to_string())
            .unwrap_or_default();
        match scenario(&bin, &scratch.join(&name), &text) {
            Ok(n) => println!("{name}: {n} versions, every output the same as without a snapshot"),
            Err(e) => {
                println!("{name}: FAILED: {e}");
                failures.push(name);
            }
        }
    }
    if !args.has("keep") {
        let _ = std::fs::remove_dir_all(&scratch);
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "{} scenario(s) failed: {}",
            failures.len(),
            failures.join(", ")
        ))
    }
}

/// One `lean` run in `dir` on `Scenario.lean`: its standard output (the messages).
fn lean(bin: &Path, dir: &Path, args: &[String], log: bool) -> Result<(String, String), String> {
    let mut cmd = Command::new(bin);
    // `./`: the file's directory known to Lean (`include_str` reads a path relative to it).
    cmd.current_dir(dir).args(args).arg("./Scenario.lean");
    // A cache of the run's own, so that one run's caches do not serve another's.
    cmd.env("XDG_CACHE_HOME", dir.join("cache"));
    if log {
        cmd.env("SLEAN_LOG", "incr");
    }
    let out = cmd
        .output()
        .map_err(|e| format!("{}: {e}", bin.display()))?;
    // The messages with the exit code: a run with a snapshot fails or succeeds as one without.
    Ok((
        format!(
            "{}exit {}\n",
            String::from_utf8_lossy(&out.stdout),
            out.status.code().unwrap_or(-1)
        ),
        String::from_utf8_lossy(&out.stderr).to_string(),
    ))
}

/// spec 043 FR8, FR10: snapshots that cannot be read, made from `snap`: one whose `.deps` is gone
/// (another build's trim removing the entry under a reader), one whose bytes changed after it was
/// sealed. Each must be no snapshot: the run's messages, exit code and files a run's without one.
fn check_unreadable(
    bin: &Path,
    dir: &Path,
    snap: &Path,
    outs: &dyn Fn(&str) -> Vec<String>,
    clean_msgs: &str,
) -> Result<(), String> {
    let copy = |from: &Path, to: &Path| {
        std::fs::copy(from, to)
            .map(|_| ())
            .map_err(|e| e.to_string())
    };
    let with = |p: &Path, ext: &str| PathBuf::from(format!("{}{ext}", p.display()));
    for tag in ["no-deps", "damaged"] {
        let broken = dir.join(format!("{tag}.incr"));
        copy(snap, &broken)?;
        copy(&with(snap, ".seal"), &with(&broken, ".seal"))?;
        if tag == "damaged" {
            copy(&with(snap, ".deps"), &with(&broken, ".deps"))?;
            let mut bytes = std::fs::read(&broken).map_err(|e| e.to_string())?;
            let mid = bytes.len() / 2;
            bytes[mid] ^= 0x5a;
            std::fs::write(&broken, &bytes).map_err(|e| e.to_string())?;
        } else {
            let _ = std::fs::remove_file(with(&broken, ".deps"));
        }
        let mut args = vec![format!("--incr-load={}", broken.display())];
        args.extend(outs(tag));
        let (msgs, log) = lean(bin, dir, &args, true)?;
        if !log.contains("the snapshot was not read") {
            return Err(format!("{tag} snapshot: read, or no reason given:\n{log}"));
        }
        if msgs != clean_msgs {
            return Err(format!(
                "{tag} snapshot: messages differ\n--- with it\n{msgs}--- without\n{clean_msgs}"
            ));
        }
        for ext in [".olean", ".olean.server", ".olean.private", ".ilean"] {
            let a = std::fs::read(dir.join(format!("{tag}{ext}"))).ok();
            let b = std::fs::read(dir.join(format!("clean{ext}"))).ok();
            if a != b {
                return Err(format!("{tag} snapshot: {ext} differs"));
            }
        }
    }
    Ok(())
}

/// Runs one scenario in `dir`; the number of versions checked.
fn scenario(bin: &Path, dir: &Path, text: &str) -> Result<usize, String> {
    let (first, rest) = versions(text)?;
    std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    let src = dir.join("Scenario.lean");
    let snap = dir.join("snap.incr");
    let save = |t: &str| -> Result<(), String> {
        std::fs::write(&src, t).map_err(|e| e.to_string())?;
        lean(
            bin,
            dir,
            &[format!("--incr-save={}", snap.display())],
            false,
        )?;
        Ok(())
    };
    save(&first)?;
    for (k, (t, expect)) in rest.iter().enumerate() {
        let v = k + 2;
        std::fs::write(&src, t).map_err(|e| e.to_string())?;
        let outs = |tag: &str| {
            let o = dir.join(format!("{tag}.olean"));
            vec![
                "-o".to_string(),
                o.display().to_string(),
                "-i".to_string(),
                dir.join(format!("{tag}.ilean")).display().to_string(),
            ]
        };
        let mut incr_args = vec![format!("--incr-load={}", snap.display())];
        incr_args.extend(outs("incr"));
        let (incr_msgs, log) = lean(bin, dir, &incr_args, true)?;
        let (clean_msgs, _) = lean(bin, dir, &outs("clean"), false)?;
        let spliced = log.contains("slean incr: spliced");
        match (expect, spliced) {
            (Expect::Spliced, false) => {
                let why = log
                    .lines()
                    .find(|l| l.contains("declined"))
                    .unwrap_or("no decision");
                return Err(format!(
                    "version {v}: expected the cut-off to splice; {why}"
                ));
            }
            (Expect::Declined, true) => {
                return Err(format!(
                    "version {v}: expected the cut-off to decline, it spliced"
                ));
            }
            _ => {}
        }
        if incr_msgs != clean_msgs {
            return Err(format!(
                "version {v}: messages differ\n--- with the snapshot\n{incr_msgs}--- without\n{clean_msgs}"
            ));
        }
        for ext in [".olean", ".olean.server", ".olean.private", ".ilean"] {
            let a = std::fs::read(dir.join(format!("incr{ext}"))).ok();
            let b = std::fs::read(dir.join(format!("clean{ext}"))).ok();
            if a != b {
                return Err(format!("version {v}: {ext} differs"));
            }
        }
        if k == 0 {
            check_unreadable(bin, dir, &snap, &outs, &clean_msgs)
                .map_err(|e| format!("version {v}: {e}"))?;
        }
        save(t)?;
    }
    Ok(rest.len() + 1)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 043 FR1: a scenario file's versions, each with what its marker asks.
    #[test]
    fn versions_split_at_their_markers() {
        let text = "a\n-- incr-edits: next version (spliced)\nb\nc\n-- incr-edits: next version (declined)\nd\n";
        let (first, rest) = versions(text).unwrap();
        assert_eq!(first, "a\n");
        assert_eq!(
            rest,
            vec![
                ("b\nc\n".to_string(), Expect::Spliced),
                ("d\n".to_string(), Expect::Declined)
            ]
        );
        assert!(versions("a\n").is_err());
        assert!(versions("a\n-- incr-edits: next version\nb\n").is_err());
    }
}
