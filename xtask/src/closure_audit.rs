//! `cargo xtask closure-audit [--root DIR] [--list]`: the `Closure::from_fn` and
//! `Closure::from_monadic_fn` call sites whose closure captures a value that is not `Send + Sync`
//! (a plain `Obj` or typed handle), per owner (spec 003 FR13; the coordinator, Dec 10: such a
//! capture keeps non-atomic reference counts when the closure runs or drops on another thread,
//! and corrupts memory; `Closure::from_fn_with` is the fix, and the `Send + Sync` bound lands on
//! both constructors once this count is 0).
//!
//! A scratch worktree of the tree gets the bound on both constructors, and `cargo check` names
//! the call sites that break it. A crate that fails to check hides its dependents, so the sites
//! found are switched to unbounded twins and the check runs again, until no new site appears.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str = "  closure-audit [--root DIR] [--list]
      The Closure::from_fn / from_monadic_fn call sites capturing a non-Send value (a plain
      Obj), per owner, found by checking a scratch worktree of DIR (default: this checkout)
      with the Send + Sync bound on both constructors (spec 003 FR13). --list: every site.
";

/// The constructors the audit bounds, and their unbounded twins in the scratch tree.
const CALLS: &[(&str, &str)] = &[
    ("from_fn(", "from_fn_unaudited("),
    ("from_fn::<", "from_fn_unaudited::<"),
    ("from_monadic_fn(", "from_monadic_fn_unaudited("),
    ("from_monadic_fn::<", "from_monadic_fn_unaudited::<"),
];

/// `closure.rs` with the bound: the original constructors renamed to their unbounded twins, and
/// bounded ones forwarding to them.
pub fn bound_constructors(src: &str) -> Result<String, String> {
    let from_fn =
        "    pub fn from_fn(arity: usize, f: impl Fn(Vec<Obj>) -> Obj + 'static) -> Closure {";
    let monadic = "    pub fn from_monadic_fn<M: MonadFamily>(";
    if !src.contains(from_fn) || !src.contains(monadic) {
        return Err("closure-audit: lean-obj's from_fn / from_monadic_fn signatures changed; update the audit".into());
    }
    let bounded = "    /// The audit's bounded constructor (spec 003 FR13).
    pub fn from_fn(arity: usize, f: impl Fn(Vec<Obj>) -> Obj + Send + Sync + 'static) -> Closure {
        Closure::from_fn_unaudited(arity, f)
    }

    /// The audit's bounded constructor (spec 003 FR13).
    pub fn from_monadic_fn<M: MonadFamily>(
        arity: usize,
        f: impl Fn(&mut M::Handle<'_>, Vec<Obj>) -> Result<Obj, Obj> + Send + Sync + 'static,
    ) -> Closure {
        Closure::from_monadic_fn_unaudited::<M>(arity, f)
    }

";
    // The original monadic constructor is renamed first: the bounded block inserted at `from_fn`
    // (above it) has a `from_monadic_fn` of its own, which a later first-match rename would hit
    // instead (Dec 11: every from_monadic_fn site went unaudited that way).
    let out = src
        .replacen(
            monadic,
            "    pub fn from_monadic_fn_unaudited<M: MonadFamily>(",
            1,
        )
        .replacen(
            from_fn,
            &format!(
                "{bounded}    pub fn from_fn_unaudited(arity: usize, f: impl Fn(Vec<Obj>) -> Obj + 'static) -> Closure {{"
            ),
            1,
        );
    Ok(out)
}

/// The call sites (path relative to the tree, 1-based line) of the bound violations in `cargo
/// check --message-format=json` output: an E0277 "cannot be sent / shared between threads
/// safely" error, located at the nearest constructor call at or above its primary span.
pub fn violations(json: &str, tree: &Path) -> BTreeSet<(String, usize)> {
    let mut out = BTreeSet::new();
    for l in json.lines() {
        let Ok(v) = serde_json::from_str::<serde_json::Value>(l) else {
            continue;
        };
        if v["reason"] != "compiler-message" {
            continue;
        }
        let m = &v["message"];
        let text = m["rendered"].as_str().unwrap_or("");
        if m["code"]["code"] != "E0277"
            || !(text.contains("cannot be sent between threads safely")
                || text.contains("cannot be shared between threads safely"))
        {
            continue;
        }
        let Some(span) = m["spans"]
            .as_array()
            .and_then(|s| s.iter().find(|s| s["is_primary"] == true))
        else {
            continue;
        };
        let (Some(file), Some(line)) = (span["file_name"].as_str(), span["line_start"].as_u64())
        else {
            continue;
        };
        let rel = file
            .strip_prefix(&format!("{}/", tree.display()))
            .unwrap_or(file)
            .to_string();
        let Ok(src) = std::fs::read_to_string(tree.join(&rel)) else {
            continue;
        };
        let lines: Vec<&str> = src.lines().collect();
        let at = (line as usize)
            .saturating_sub(1)
            .min(lines.len().saturating_sub(1));
        if let Some(call) = (at.saturating_sub(40)..=at)
            .rev()
            .find(|&i| CALLS.iter().any(|(c, _)| lines[i].contains(c)))
        {
            out.insert((rel, call + 1));
        }
    }
    out
}

/// Switches the constructor call on `line` (1-based) of `file` to its unbounded twin.
fn unbind(file: &Path, line: usize) -> Result<(), String> {
    let src = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
    let mut lines: Vec<String> = src.lines().map(String::from).collect();
    if let Some(l) = lines.get_mut(line - 1) {
        for (c, twin) in CALLS {
            if l.contains(c) {
                *l = l.replacen(c, twin, 1);
                break;
            }
        }
    }
    let mut text = lines.join("\n");
    if src.ends_with('\n') {
        text.push('\n');
    }
    std::fs::write(file, text).map_err(|e| format!("{}: {e}", file.display()))
}

fn git(dir: &Path, args: &[&str]) -> Result<String, String> {
    let o = Command::new("git")
        .args(args)
        .current_dir(dir)
        .output()
        .map_err(|e| e.to_string())?;
    if !o.status.success() {
        return Err(format!(
            "git {}: {}",
            args.join(" "),
            String::from_utf8_lossy(&o.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&o.stdout).trim().to_string())
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let root = args
        .iter()
        .position(|a| a == "--root")
        .and_then(|i| args.get(i + 1))
        .map(PathBuf::from)
        .unwrap_or_else(crate::util::repo_root);
    let list = args.iter().any(|a| a == "--list");
    let rev = git(&root, &["rev-parse", "HEAD"])?;
    let tree = std::env::temp_dir().join("slean-closure-audit");
    if tree.join(".git").exists() {
        git(&tree, &["checkout", "-q", "-f", "--detach", &rev])?;
    } else {
        let _ = std::fs::remove_dir_all(&tree);
        git(
            &root,
            &[
                "worktree",
                "add",
                "-q",
                "--detach",
                &tree.to_string_lossy(),
                &rev,
            ],
        )?;
    }
    let closure_rs = tree.join("crates/lean-obj/src/closure.rs");
    let src = std::fs::read_to_string(&closure_rs).map_err(|e| e.to_string())?;
    // Once the bound is on both constructors (spec 003 FR13, Dec 11 at a count of 0), rustc checks
    // every call site itself.
    if bound_in_place(&src) {
        println!(
            "closure-audit at {}: 0 call site(s) capture a non-Send value (the Send + Sync bound is on both constructors: rustc checks every site)",
            &rev[..12.min(rev.len())]
        );
        return Ok(());
    }
    std::fs::write(&closure_rs, bound_constructors(&src)?).map_err(|e| e.to_string())?;
    let target = std::env::temp_dir().join("slean-closure-audit-target");
    let mut sites: BTreeSet<(String, usize)> = BTreeSet::new();
    for round in 1..=15 {
        let o = Command::new("cargo")
            .args([
                "check",
                "--workspace",
                "--all-targets",
                "--keep-going",
                "--message-format=json",
                "-q",
            ])
            .env("CARGO_TARGET_DIR", &target)
            .current_dir(&tree)
            .output()
            .map_err(|e| format!("cargo check: {e}"))?;
        let found = violations(&String::from_utf8_lossy(&o.stdout), &tree);
        let new: Vec<(String, usize)> = found.difference(&sites).cloned().collect();
        eprintln!(
            "closure-audit: round {round}: {} new site(s){}",
            new.len(),
            if o.status.success() {
                ", the tree checks"
            } else {
                ""
            }
        );
        if new.is_empty() {
            if !o.status.success() {
                eprintln!(
                    "closure-audit: the check still fails for other reasons (see `cargo check` in {})",
                    tree.display()
                );
            }
            break;
        }
        for (f, l) in &new {
            unbind(&tree.join(f), *l)?;
        }
        sites.extend(new);
    }
    // Per owner, from each file's ported module.
    let mut per: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (f, l) in &sites {
        let text = std::fs::read_to_string(tree.join(f)).unwrap_or_default();
        let owner = crate::remaining::ported_modules_of(&text)
            .first()
            .map(|m| crate::porting::owner(m).to_string())
            .unwrap_or_else(|| {
                let c = f.split('/').nth(1).unwrap_or(f);
                format!("({c})")
            });
        per.entry(owner).or_default().push(format!("{f}:{l}"));
    }
    println!(
        "closure-audit at {}: {} call site(s) capture a non-Send value",
        &rev[..12],
        sites.len()
    );
    println!("| owner | sites |\n|---|--:|");
    for (o, s) in &per {
        println!("| {o} | {} |", s.len());
    }
    if list {
        for (o, s) in &per {
            for site in s {
                println!("{o}\t{site}");
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR13: the audit bounds both constructors and keeps unbounded twins, and locates
    /// a violation at its constructor call.
    #[test]
    fn the_audit_bounds_the_constructors_and_locates_violations() {
        let src = "impl Closure {
    pub fn from_fn(arity: usize, f: impl Fn(Vec<Obj>) -> Obj + 'static) -> Closure {
        Closure::from_boxed(arity, Box::new(f))
    }

    pub fn from_monadic_fn<M: MonadFamily>(
        arity: usize,
        f: impl Fn(&mut M::Handle<'_>, Vec<Obj>) -> Result<Obj, Obj> + 'static,
    ) -> Closure {
        Closure::monadic_with::<M>(Vec::new(), arity, move |m, _, args| f(m, args))
    }
}
";
        let out = bound_constructors(src).unwrap();
        assert!(out.contains(
            "pub fn from_fn(arity: usize, f: impl Fn(Vec<Obj>) -> Obj + Send + Sync + 'static)"
        ));
        assert!(out.contains(
            "pub fn from_fn_unaudited(arity: usize, f: impl Fn(Vec<Obj>) -> Obj + 'static)"
        ));
        assert!(out.contains("pub fn from_monadic_fn_unaudited<M: MonadFamily>("));
        assert!(out.contains("Result<Obj, Obj> + Send + Sync + 'static,"));
        // The bounded constructor keeps the name call sites use; the original is the unbounded twin.
        assert!(out.contains(
            "pub fn from_monadic_fn<M: MonadFamily>(\n        arity: usize,\n        f: impl Fn(&mut M::Handle<'_>, Vec<Obj>) -> Result<Obj, Obj> + Send + Sync + 'static,"
        ));
        assert!(out.contains(
            "pub fn from_monadic_fn_unaudited<M: MonadFamily>(\n        arity: usize,\n        f: impl Fn(&mut M::Handle<'_>, Vec<Obj>) -> Result<Obj, Obj> + 'static,"
        ));
        assert!(bound_constructors("fn other() {}").is_err());

        let dir =
            std::env::temp_dir().join(format!("slean-closure-audit-test-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("crates/x/src")).unwrap();
        std::fs::write(
            dir.join("crates/x/src/lib.rs"),
            "fn f(o: Obj) -> Closure {\n    Closure::from_fn(1, move |a| {\n        o.clone()\n    })\n}\n",
        )
        .unwrap();
        let msg = serde_json::json!({
            "reason": "compiler-message",
            "message": {
                "code": {"code": "E0277"},
                "rendered": "error[E0277]: `*mut lean_object` cannot be sent between threads safely",
                "spans": [{"is_primary": true, "file_name": "crates/x/src/lib.rs", "line_start": 3}],
            }
        });
        let other = serde_json::json!({
            "reason": "compiler-message",
            "message": {"code": {"code": "E0308"}, "rendered": "mismatched types", "spans": []}
        });
        let found = violations(&format!("{msg}\n{other}\n"), &dir);
        assert_eq!(
            found.into_iter().collect::<Vec<_>>(),
            vec![("crates/x/src/lib.rs".to_string(), 2)]
        );
        unbind(&dir.join("crates/x/src/lib.rs"), 2).unwrap();
        let text = std::fs::read_to_string(dir.join("crates/x/src/lib.rs")).unwrap();
        assert!(text.contains("Closure::from_fn_unaudited(1, move |a| {"));
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// Whether lean-obj's `from_fn` and `from_monadic_fn` already carry the `Send + Sync` bound.
pub fn bound_in_place(src: &str) -> bool {
    src.contains(
        "    pub fn from_fn(arity: usize, f: impl Fn(Vec<Obj>) -> Obj + Send + Sync + 'static) -> Closure {",
    ) && src.contains("-> Result<Obj, Obj> + Send + Sync + 'static,\n    ) -> Closure {")
}

#[cfg(test)]
mod bound_tests {
    /// spec 003 FR13: the audit recognizes the landed bound (positive control: the unbounded
    /// constructors are not recognized).
    #[test]
    fn the_landed_bound_is_recognized() {
        let src = std::fs::read_to_string(
            crate::util::repo_root().join("crates/lean-obj/src/closure.rs"),
        )
        .unwrap();
        assert!(super::bound_in_place(&src));
        let unbounded = src.replace(" + Send + Sync + 'static", " + 'static");
        assert!(!super::bound_in_place(&unbounded));
    }
}
