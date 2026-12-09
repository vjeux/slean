//! `cargo xtask push`: the only way to push to main (spec 004 FR13). It rebases on origin/main,
//! runs `cargo xtask pre-push` (built from the rebased tree), pushes HEAD to main, fetches, and
//! confirms with `git merge-base --is-ancestor HEAD origin/main`; on a rejection (main moved) it
//! rebases and tries again. It exits non-zero unless the commit is on origin/main, so a push
//! git rejected is never reported as landed.

use crate::util::repo_root;
use std::path::Path;
use std::process::Command;

pub const USAGE: &str = "  push [--tries N] [--tests]
      The only way to push to main (spec 004 FR13): rebase on origin/main, `cargo xtask pre-push`
      (--tests: with tests), push HEAD to main, fetch, and confirm the commit is on origin/main
      (`git merge-base --is-ancestor HEAD origin/main`); a rejection (main moved) rebases and
      retries, up to N times (default 6), rerunning only what the incoming commits can affect
      (`pre-push --retry-incoming`: fmt, the incremental build, spec-check, unsafe-report and the
      generators both sides touch). Exits non-zero unless the commit landed.
";

/// What one push attempt came to.
#[derive(Debug, PartialEq)]
pub enum Attempt {
    /// The commit is on origin/main.
    Landed,
    /// Git rejected the push because main moved: rebase and try again.
    Retry,
    /// Anything else: report it.
    Failed(String),
}

/// Classifies an attempt from git push's output and whether HEAD is now on origin/main.
pub fn classify(push_output: &str, on_main: bool) -> Attempt {
    if on_main {
        return Attempt::Landed;
    }
    let rejected = [
        "[rejected]",
        "fetch first",
        "non-fast-forward",
        "[remote rejected]",
    ]
    .iter()
    .any(|m| push_output.contains(m));
    if rejected && !push_output.contains("[remote rejected]") {
        Attempt::Retry
    } else {
        Attempt::Failed(push_output.trim().to_string())
    }
}

fn git(dir: &Path, args: &[&str]) -> Result<(bool, String), String> {
    let o = Command::new("git")
        .args(args)
        .current_dir(dir)
        .output()
        .map_err(|e| format!("git {}: {e}", args.join(" ")))?;
    Ok((
        o.status.success(),
        String::from_utf8_lossy(&o.stdout).to_string() + &String::from_utf8_lossy(&o.stderr),
    ))
}

/// The `-c` options that authenticate a push with the GitHub CLI's token, when `gh` has one
/// (otherwise git's own credentials are used).
fn auth_options() -> Vec<String> {
    let Ok(o) = Command::new("gh").args(["auth", "token"]).output() else {
        return vec![];
    };
    let token = String::from_utf8_lossy(&o.stdout).trim().to_string();
    if !o.status.success() || token.is_empty() {
        return vec![];
    }
    let basic = base64(format!("x-access-token:{token}").as_bytes());
    vec![
        "-c".into(),
        "credential.helper=".into(),
        "-c".into(),
        format!("http.extraHeader=Authorization: Basic {basic}"),
    ]
}

fn base64(bytes: &[u8]) -> String {
    const T: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::new();
    for chunk in bytes.chunks(3) {
        let b = [
            chunk[0],
            *chunk.get(1).unwrap_or(&0),
            *chunk.get(2).unwrap_or(&0),
        ];
        let n = (b[0] as u32) << 16 | (b[1] as u32) << 8 | b[2] as u32;
        for i in 0..4 {
            if i <= chunk.len() {
                out.push(T[(n >> (18 - 6 * i) & 63) as usize] as char);
            } else {
                out.push('=');
            }
        }
    }
    out
}

/// Pushes HEAD of the repository at `dir` to `remote`'s main until it lands or `tries` run out;
/// `check` runs before each push (the pre-push checks) and must succeed. Returns the commit
/// that landed.
pub fn push_until_landed(
    dir: &Path,
    remote: &str,
    tries: usize,
    auth: &[String],
    check: &dyn Fn(Option<&str>) -> Result<(), String>,
) -> Result<String, String> {
    // The origin/main the last full or partial check passed on: on a retry, only the checks
    // the commits since then can affect rerun.
    let mut checked_on: Option<String> = None;
    for attempt in 1..=tries {
        let (ok, out) = git(dir, &["pull", "--rebase", remote, "main"])?;
        if !ok {
            let _ = git(dir, &["rebase", "--abort"]);
            return Err(format!(
                "push: rebasing on {remote}/main failed (a conflict to resolve by hand):\n{out}"
            ));
        }
        let base = git(dir, &["rev-parse", &format!("{remote}/main")])?
            .1
            .trim()
            .to_string();
        let incoming = checked_on.as_ref().map(|c| format!("{c}..{base}"));
        check(incoming.as_deref())?;
        checked_on = Some(base);
        let mut args: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
        args.extend(["push", remote, "HEAD:main"]);
        let (_, out) = git(dir, &args)?;
        let _ = git(dir, &["fetch", "-q", remote, "main"])?;
        let (on_main, _) = git(
            dir,
            &[
                "merge-base",
                "--is-ancestor",
                "HEAD",
                &format!("{remote}/main"),
            ],
        )?;
        match classify(&out, on_main) {
            Attempt::Landed => {
                let (_, head) = git(dir, &["rev-parse", "--short=12", "HEAD"])?;
                return Ok(head.trim().to_string());
            }
            Attempt::Retry => {
                eprintln!("push: attempt {attempt}: main moved, rebasing and retrying")
            }
            Attempt::Failed(why) => return Err(format!("push: git push failed:\n{why}")),
        }
    }
    Err(format!(
        "push: not on {remote}/main after {tries} attempts (main kept moving): nothing landed"
    ))
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let tries = args
        .iter()
        .position(|a| a == "--tries")
        .and_then(|i| args.get(i + 1))
        .and_then(|n| n.parse().ok())
        .unwrap_or(6);
    let tests = args.iter().any(|a| a == "--tests");
    let root = repo_root();
    let check = |incoming: Option<&str>| -> Result<(), String> {
        // A subprocess built from the rebased tree: the checks' own code (budgets, spec
        // rules) must be the tree's, not this binary's. The first attempt runs the whole
        // pre-push; a retry after a clean rebase only what the incoming commits can affect.
        let mut a = vec!["xtask", "pre-push", "--no-fetch"];
        match incoming {
            None if tests => a.push("--tests"),
            None => {}
            Some(range) => {
                a.push("--retry-incoming");
                a.push(range);
            }
        }
        let status = Command::new("cargo")
            .args(&a)
            .current_dir(&root)
            .status()
            .map_err(|e| format!("cargo xtask pre-push: {e}"))?;
        if status.success() {
            Ok(())
        } else {
            Err("push: pre-push failed; nothing was pushed".into())
        }
    };
    let head = push_until_landed(&root, "origin", tries, &auth_options(), &check)?;
    println!("push: {head} is on origin/main");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR13: a push lands only when the commit is on origin/main; a rejection retries;
    /// anything else fails.
    #[test]
    fn a_push_is_landed_only_when_on_origin_main() {
        assert_eq!(classify("", true), Attempt::Landed);
        assert_eq!(
            classify(" ! [rejected]        HEAD -> main (fetch first)", false),
            Attempt::Retry
        );
        assert!(matches!(
            classify("fatal: unable to access", false),
            Attempt::Failed(_)
        ));
        assert!(matches!(
            classify(" ! [remote rejected] HEAD -> main (protected)", false),
            Attempt::Failed(_)
        ));
        assert_eq!(base64(b"x-access-token:abc"), "eC1hY2Nlc3MtdG9rZW46YWJj");
    }

    /// spec 004 FR13: with a local remote that moves under it, the push rebases, retries and
    /// lands; the result is confirmed on the remote's main.
    #[test]
    fn a_rejected_push_rebases_and_lands() {
        let base = std::env::temp_dir().join(format!("slean-push-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        let run = |dir: &Path, args: &[&str]| {
            let (ok, out) = git(dir, args).unwrap();
            assert!(ok, "git {args:?}: {out}");
        };
        let origin = base.join("origin.git");
        run(
            &base,
            &[
                "init",
                "-q",
                "--bare",
                "-b",
                "main",
                origin.to_str().unwrap(),
            ],
        );
        let clone = |name: &str| {
            let d = base.join(name);
            run(
                &base,
                &["clone", "-q", origin.to_str().unwrap(), d.to_str().unwrap()],
            );
            run(&d, &["config", "user.email", "t@example.com"]);
            run(&d, &["config", "user.name", "t"]);
            d
        };
        let a = clone("a");
        std::fs::write(a.join("f"), "1").unwrap();
        run(&a, &["add", "f"]);
        run(&a, &["commit", "-q", "-m", "one"]);
        run(&a, &["push", "-q", "origin", "HEAD:main"]);
        let b = clone("b");
        // a moves main; b's first push is rejected, then it rebases and lands.
        std::fs::write(a.join("g"), "2").unwrap();
        run(&a, &["add", "g"]);
        run(&a, &["commit", "-q", "-m", "two"]);
        run(&a, &["push", "-q", "origin", "HEAD:main"]);
        std::fs::write(b.join("h"), "3").unwrap();
        run(&b, &["add", "h"]);
        run(&b, &["commit", "-q", "-m", "three"]);
        // The first check (the full pre-push) runs while a moves main again, so the first push
        // is rejected; the retry checks only what came in since (Some(range)) and lands.
        let calls: std::cell::RefCell<Vec<Option<String>>> = Default::default();
        let head = push_until_landed(&b, "origin", 3, &[], &|incoming| {
            if calls.borrow().is_empty() {
                std::fs::write(a.join("j"), "5").unwrap();
                run(&a, &["add", "j"]);
                run(&a, &["commit", "-q", "-m", "five"]);
                run(&a, &["push", "-q", "origin", "HEAD:main"]);
            }
            calls.borrow_mut().push(incoming.map(String::from));
            Ok(())
        })
        .unwrap();
        assert!(!head.is_empty());
        let (on, _) = git(&b, &["merge-base", "--is-ancestor", "HEAD", "origin/main"]).unwrap();
        assert!(on);
        let calls = calls.into_inner();
        assert_eq!(calls.len(), 2, "{calls:?}");
        assert!(
            calls[0].is_none(),
            "the first attempt runs the full pre-push"
        );
        let range = calls[1].clone().expect("the retry names what came in");
        let (_, log) = git(&b, &["log", "--format=%s", &range]).unwrap();
        assert_eq!(log.trim(), "five");
        // A failing check pushes nothing.
        std::fs::write(b.join("i"), "4").unwrap();
        run(&b, &["add", "i"]);
        run(&b, &["commit", "-q", "-m", "four"]);
        assert!(push_until_landed(&b, "origin", 3, &[], &|_| Err("no".into())).is_err());
        let (on, _) = git(&b, &["merge-base", "--is-ancestor", "HEAD", "origin/main"]).unwrap();
        assert!(!on);
        let _ = std::fs::remove_dir_all(&base);
    }
}
