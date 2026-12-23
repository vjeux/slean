//! spec 004 FR51: the lander and `cargo xtask push` reach GitHub through a relay from a box that
//! cannot (the post-merge OD, where github.com is refused). With `SLEAN_GIT_RELAY` naming a
//! relay client (`<client> '<command>'` runs one command on the relay machine, its stdin and
//! stdout forwarded both ways), the repository's `origin` is the relay's bare mirror of GitHub
//! (`SLEAN_GIT_RELAY_REPO`, by default `~/slean-relay/slean.git`), reached over git's `ext::`
//! transport (`git remote set-url origin` to `ext::env <-u each proxy variable> <client> --timeout
//! 600 -- %S% <mirror>`, with `protocol.ext.allow=always`: the client runs without the box's proxy
//! variables), and the network commands to `origin` keep GitHub's meaning:
//! - `ls-remote` runs on the relay, against GitHub;
//! - `fetch` first has the mirror take every branch GitHub has, then fetches from the mirror;
//! - `push` sends the commits to the mirror (under `refs/relay/`), then the relay pushes them to
//!   GitHub with the same options, so leases and fast-forward checks are GitHub's, and the scratch
//!   refs are deleted.

use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};

/// The mirror's path on the relay machine when `SLEAN_GIT_RELAY_REPO` does not name one.
const DEFAULT_REPO: &str = "~/slean-relay/slean.git";

/// How long one command on the relay may take, in seconds.
const TIMEOUT: &str = "600";

/// The relay client and the mirror's path on the relay machine, when `SLEAN_GIT_RELAY` is set.
fn relay() -> Option<(String, String)> {
    let bin = std::env::var("SLEAN_GIT_RELAY")
        .ok()
        .filter(|b| !b.is_empty())?;
    let repo = std::env::var("SLEAN_GIT_RELAY_REPO")
        .ok()
        .filter(|r| !r.is_empty())
        .unwrap_or_else(|| DEFAULT_REPO.to_string());
    Some((bin, repo))
}

/// The proxy variables the relay client must not see: it reaches its relay through the proxy its
/// own configuration names, and the box's `https_proxy` (for cargo) refuses that destination.
const PROXY_VARS: [&str; 4] = ["https_proxy", "HTTPS_PROXY", "http_proxy", "HTTP_PROXY"];

/// A git command's outcome: whether it succeeded, its stdout, its stderr.
pub(crate) type Outcome = (bool, String, String);

/// `args` (a git command line, after any `-c` options) through the relay when it is set and the
/// command is a `fetch`, `ls-remote` or `push` to `origin`; `None` runs git as usual.
pub(crate) fn intercept(dir: &Path, args: &[&str]) -> Option<Result<Outcome, String>> {
    // A test's remotes are its own scratch repositories: the relay, a git configuration or a
    // wrong URL must not take its pushes anywhere else (Dec 21: with SLEAN_GIT_RELAY set, the
    // push tests' `git push origin HEAD:main` reached the real repository, which refused them
    // only because their histories are unrelated).
    if cfg!(test) {
        return Some(scratch_only(dir, args));
    }
    let (bin, repo) = relay()?;
    let (sub, opts, specs) = network_to_origin(args)?;
    Some(match sub {
        "ls-remote" => on_relay(
            &bin,
            &format!(
                "git -C {repo} ls-remote {} origin {}",
                quoted(opts),
                quoted(specs)
            ),
            None,
        ),
        "fetch" => sync(&bin, &repo).and_then(|s| if s.0 { local(dir, args) } else { Ok(s) }),
        _ => push(dir, &bin, &repo, opts, specs),
    })
}

/// A network command to `origin` in `args` (after any `-c` options): the command, its options
/// and its refspecs or patterns.
fn network_to_origin<'a>(args: &'a [&'a str]) -> Option<(&'a str, &'a [&'a str], &'a [&'a str])> {
    let mut i = 0;
    while i + 1 < args.len() && args[i] == "-c" {
        i += 2;
    }
    let sub = *args.get(i)?;
    let rest = &args[i + 1..];
    let r = rest.iter().position(|a| !a.starts_with('-'))?;
    if rest[r] != "origin" || !matches!(sub, "fetch" | "ls-remote" | "push") {
        return None;
    }
    Some((sub, &rest[..r], &rest[r + 1..]))
}

/// The mirror takes every branch GitHub has now (each slean ref is a branch).
fn sync(bin: &str, repo: &str) -> Result<Outcome, String> {
    on_relay(
        bin,
        &format!("git -C {repo} fetch -q --prune origin '+refs/heads/*:refs/heads/*'"),
        None,
    )
}

/// A push to GitHub through the mirror: each refspec's commit goes to the mirror under a scratch
/// ref, the relay pushes the commits to their destinations with the same options, and the scratch
/// refs go, whatever the push's outcome.
fn push(
    dir: &Path,
    bin: &str,
    repo: &str,
    opts: &[&str],
    specs: &[&str],
) -> Result<Outcome, String> {
    let mut forward = vec![];
    let mut scratch = vec![];
    let mut outcome = Ok((true, String::new(), String::new()));
    for (n, spec) in specs.iter().enumerate() {
        let (plus, spec) = match spec.strip_prefix('+') {
            Some(s) => ("+", s),
            None => ("", *spec),
        };
        let (src, dst) = spec.split_once(':').unwrap_or((spec, spec));
        let dst = if dst.starts_with("refs/") {
            dst.to_string()
        } else {
            format!("refs/heads/{dst}")
        };
        if src.is_empty() {
            forward.push(format!(":{dst}"));
            continue;
        }
        let commit = local(
            dir,
            &["rev-parse", "--verify", &format!("{src}^{{commit}}")],
        )?;
        if !commit.0 {
            outcome = Ok(commit);
            break;
        }
        let commit = commit.1.trim().to_string();
        let tmp = format!("refs/relay/{}-{n}", std::process::id());
        let sent = local(
            dir,
            &["push", "-q", "-f", "origin", &format!("{commit}:{tmp}")],
        )?;
        scratch.push(tmp);
        if !sent.0 {
            outcome = Ok(sent);
            break;
        }
        forward.push(format!("{plus}{commit}:{dst}"));
    }
    if matches!(outcome, Ok((true, _, _))) {
        outcome = on_relay(
            bin,
            &format!(
                "git -C {repo} push {} origin {}",
                quoted(opts),
                quoted(&forward.iter().map(String::as_str).collect::<Vec<_>>())
            ),
            None,
        );
    }
    if !scratch.is_empty() {
        let deletes: String = scratch.iter().map(|t| format!("delete {t}\n")).collect();
        let _ = on_relay(
            bin,
            &format!("git -C {repo} update-ref --stdin"),
            Some(&deletes),
        );
    }
    outcome
}

/// One command on the relay machine, `input` as its stdin.
fn on_relay(bin: &str, command: &str, input: Option<&str>) -> Result<Outcome, String> {
    let mut c = Command::new(bin);
    for v in PROXY_VARS {
        c.env_remove(v);
    }
    c.args(["--timeout", TIMEOUT]);
    if input.is_none() {
        c.arg("--no-stdin");
    }
    let mut child = c
        .arg(command)
        .stdin(if input.is_some() {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("relay {bin}: {e}"))?;
    if let (Some(text), Some(mut stdin)) = (input, child.stdin.take()) {
        stdin
            .write_all(text.as_bytes())
            .map_err(|e| format!("relay {bin}: {e}"))?;
    }
    let o = child
        .wait_with_output()
        .map_err(|e| format!("relay {bin}: {e}"))?;
    Ok((
        o.status.success(),
        String::from_utf8_lossy(&o.stdout).to_string(),
        String::from_utf8_lossy(&o.stderr).to_string(),
    ))
}

/// The git commands that contact a remote.
const NETWORK: [&str; 6] = ["clone", "fetch", "ls-remote", "pull", "push", "remote"];

/// spec 004 FR69: a git command of a test. One that contacts a remote runs only when the remote,
/// as git resolves it (`insteadOf`, `pushurl` and the rest applied), is a local path in the test's
/// own scratch directory: the directory right under the system's temporary one that holds `dir`.
/// Any other remote, or one that cannot be resolved, is an error and nothing runs, and so is an option
/// before the command other than `-c`. Every command runs with `GIT_ALLOW_PROTOCOL=file`, so that git
/// itself refuses every other transport to one that this doesn't take for a command of a remote
/// (`remote add -f`).
fn scratch_only(dir: &Path, args: &[&str]) -> Result<Outcome, String> {
    let run = || {
        outcome(
            Command::new("git")
                .args(crate::push::both_names(args))
                .current_dir(dir)
                .env("GIT_ALLOW_PROTOCOL", "file"),
            args,
        )
    };
    let mut i = 0;
    while i + 1 < args.len() && args[i] == "-c" {
        i += 2;
    }
    let refused = |why: String| {
        Err(format!(
            "git {}: refused in a test: {why} (spec 004 FR69: a test's remotes are in its own temporary directory)",
            shown(args)
        ))
    };
    let sub = args.get(i).copied().unwrap_or_default();
    if sub.starts_with('-') {
        return refused(format!("`{sub}` before the command is not checked"));
    }
    if !NETWORK.contains(&sub) {
        return run();
    }
    let rest = &args[(i + 1).min(args.len())..];
    let first = rest.iter().find(|a| !a.starts_with('-')).copied();
    // `git remote` contacts a remote only to update, prune or show one.
    if sub == "remote" && !matches!(first, Some("update" | "prune" | "show")) {
        return run();
    }
    if matches!(sub, "remote" | "pull") {
        return refused(format!("`git {sub}` is not checked"));
    }
    let Some(name) = first.or((sub != "clone").then_some("origin")) else {
        return refused("no repository to clone".into());
    };
    // Where git would go: every URL it would push to or read from. A name with no URL of its own
    // is a URL or a path itself, which `ls-remote --get-url` rewrites as git would.
    let resolve = |a: &[&str]| -> Result<Vec<String>, String> {
        let (ok, out, err) = local(dir, a)?;
        if ok {
            Ok(out.lines().map(str::to_string).collect())
        } else {
            Err(err.trim().to_string())
        }
    };
    let configured = match sub {
        "push" => resolve(&["remote", "get-url", "--push", "--all", name]),
        "clone" => Err(String::new()),
        _ => resolve(&["remote", "get-url", "--all", name]),
    };
    let urls = match configured.or_else(|_| resolve(&["ls-remote", "--get-url", name])) {
        Ok(u) if !u.is_empty() => u,
        Ok(_) => return refused(format!("{name} resolves to nothing")),
        Err(e) => return refused(format!("{name} cannot be resolved: {e}")),
    };
    let Some(scratch) = scratch_root(dir) else {
        return refused(format!(
            "{} is not in a scratch directory under {}",
            dir.display(),
            std::env::temp_dir().display()
        ));
    };
    for url in &urls {
        let path = Path::new(url.strip_prefix("file://").unwrap_or(url));
        if !path.is_absolute() || scratch_root(path).as_ref() != Some(&scratch) {
            return refused(format!("{name} is {url}"));
        }
    }
    run()
}

/// The directory right under the system's temporary one that holds `path` (symbolic links
/// followed), or `None` when `path` does not exist or lies elsewhere.
fn scratch_root(path: &Path) -> Option<std::path::PathBuf> {
    let tmp = std::env::temp_dir().canonicalize().ok()?;
    let path = path.canonicalize().ok()?;
    let below = path.strip_prefix(&tmp).ok()?;
    Some(tmp.join(below.components().next()?))
}

/// A git command in `dir` on this box (`origin` the mirror, over `ext::`).
fn local(dir: &Path, args: &[&str]) -> Result<Outcome, String> {
    outcome(Command::new("git").args(args).current_dir(dir), args)
}

/// Runs `cmd` (git with `args`) to its outcome.
fn outcome(cmd: &mut Command, args: &[&str]) -> Result<Outcome, String> {
    let o = cmd
        .output()
        .map_err(|e| format!("git {}: {e}", shown(args)))?;
    Ok((
        o.status.success(),
        String::from_utf8_lossy(&o.stdout).to_string(),
        String::from_utf8_lossy(&o.stderr).to_string(),
    ))
}

/// `args` (a git command line) for a message: without its `-c` options, which carry the login header
/// made from the GitHub token (`push::auth_options`; Dec 21: a failed push wrote it to a log).
pub(crate) fn shown(args: &[&str]) -> String {
    let mut out: Vec<&str> = Vec::new();
    let mut rest = args.iter();
    while let Some(a) = rest.next() {
        if *a == "-c" {
            rest.next();
        } else {
            out.push(a);
        }
    }
    out.join(" ")
}

/// Arguments for the relay's shell, each in single quotes.
fn quoted(args: &[&str]) -> String {
    args.iter()
        .map(|a| format!("'{}'", a.replace('\'', r"'\''")))
        .collect::<Vec<_>>()
        .join(" ")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR51: a relay command's arguments reach its shell as they are (a refspec's `*`
    /// unexpanded, a quote kept).
    #[test]
    fn relay_commands_keep_their_arguments() {
        assert_eq!(
            quoted(&["-q", "+refs/heads/*:refs/heads/*", "it's"]),
            r"'-q' '+refs/heads/*:refs/heads/*' 'it'\''s'"
        );
    }

    /// spec 004 FR51: only `fetch`, `ls-remote` and `push` to `origin` go through the relay, their
    /// options and refspecs apart; a fetch from a path, a remote-tracking read or `-c` options
    /// alone do not (positive controls).
    #[test]
    fn only_network_commands_to_origin_are_relayed() {
        let push = [
            "-c",
            "a=b",
            "push",
            "-q",
            "--force-with-lease=r:x",
            "origin",
            "HEAD:main",
        ];
        assert_eq!(
            network_to_origin(&push),
            Some((
                "push",
                &["-q", "--force-with-lease=r:x"][..],
                &["HEAD:main"][..]
            ))
        );
        assert_eq!(
            network_to_origin(&["ls-remote", "origin", "refs/heads/push-lock"]),
            Some(("ls-remote", &[][..], &["refs/heads/push-lock"][..]))
        );
        assert_eq!(network_to_origin(&["fetch", "/tmp/repo", "main"]), None);
        assert_eq!(network_to_origin(&["log", "origin/main"]), None);
        assert_eq!(network_to_origin(&["-c", "a=b"]), None);
    }

    /// spec 004 FR51: a git error names the command without its `-c` options, so the login header
    /// never reaches a message or a log: a failed command's, the test guard's refusal and the lock's
    /// (`git_out`) alike; the rest of the command stays.
    #[test]
    fn a_git_error_never_shows_the_login_header() {
        let secret = "http.extraHeader=Authorization: Basic c2VjcmV0";
        let here = std::env::temp_dir();
        let args = [
            "-c",
            "credential.helper=",
            "-c",
            secret,
            "rev-parse",
            "nope",
        ];
        assert_eq!(shown(&args), "rev-parse nope");
        let failed = crate::push::git_out(&here, &args).unwrap_err();
        let push = [
            "-c",
            secret,
            "push",
            "https://example.invalid/x.git",
            "HEAD:main",
        ];
        let refused = intercept(&here, &push).unwrap().unwrap_err();
        for e in [failed, refused] {
            assert!(
                !e.contains("c2VjcmV0") && !e.contains("Authorization"),
                "{e}"
            );
            assert!(
                e.contains("rev-parse nope") || e.contains("push https"),
                "{e}"
            );
        }
    }

    /// A scratch directory of one test, removed at its end.
    struct Scratch(std::path::PathBuf);

    impl Scratch {
        fn new(name: &str) -> Scratch {
            let d = std::env::temp_dir().join(format!("slean-relay-{name}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&d);
            std::fs::create_dir_all(&d).unwrap();
            Scratch(d)
        }
        /// Runs git in `dir`, which must succeed; none of these commands contacts a remote.
        fn git(&self, dir: &str, args: &[&str]) {
            let (ok, out, err) = local(&self.0.join(dir), args).unwrap();
            assert!(ok, "git {args:?}: {out}{err}");
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// spec 004 FR69: a test's git command reaches a remote in its own scratch directory (positive
    /// control: the push lands there) and no other: an `https` or `ext::` remote, one only
    /// `pushurl` or `insteadOf` names, a URL given on the command line, the repository's own
    /// checkout, another test's directory and an unresolvable name are each refused, and nothing
    /// runs.
    #[test]
    fn a_test_reaches_no_remote_outside_its_scratch_directory() {
        let s = Scratch::new("guard");
        let other = Scratch::new("guard-other");
        other.git("", &["init", "-q", "--bare", "o.git"]);
        s.git("", &["init", "-q", "--bare", "origin.git"]);
        s.git("", &["init", "-q", "-b", "main", "a"]);
        let a = s.0.join("a");
        s.git("a", &["config", "user.name", "t"]);
        s.git("a", &["config", "user.email", "t@example.com"]);
        s.git("a", &["commit", "-q", "--allow-empty", "-m", "c"]);
        let origin = s.0.join("origin.git").to_string_lossy().to_string();
        s.git("a", &["remote", "add", "origin", &origin]);
        let push = ["push", "-q", "origin", "HEAD:main"];
        let (ok, out, err) = intercept(&a, &push).unwrap().unwrap();
        assert!(ok, "{out}{err}");
        let (ok, out, _) = intercept(&a, &["ls-remote", "origin", "refs/heads/main"])
            .unwrap()
            .unwrap();
        assert!(ok && out.contains("refs/heads/main"), "{out}");
        // Not a network command: git runs it.
        assert!(intercept(&a, &["log", "origin/main"]).unwrap().unwrap().0);
        let (ok, out, _) = intercept(&a, &["remote", "get-url", "origin"])
            .unwrap()
            .unwrap();
        assert!(ok && out.trim() == origin, "{out}");

        let refused = |args: &[&str], what: &str| {
            let e = intercept(&a, args).unwrap().unwrap_err();
            assert!(e.contains("refused in a test"), "{what}: {e}");
        };
        let elsewhere = "https://example.invalid/x.git";
        refused(&["push", "-q", elsewhere, "HEAD:main"], "a URL argument");
        refused(&["fetch", "-q", "nowhere"], "an unknown name");
        refused(&["clone", "-q", elsewhere, "c"], "a clone");
        refused(&["pull", "-q", "origin"], "a pull");
        let before = ["-C", ".", "push", "-q", &origin, "HEAD:main"];
        refused(&before, "an option before the command");
        // One that isn't taken for a command of a remote: git has no transport to go there.
        let add = ["remote", "add", "-f", "new", elsewhere];
        let (ok, _, err) = intercept(&a, &add).unwrap().unwrap();
        assert!(
            !ok && err.contains("transport 'https' not allowed"),
            "{err}"
        );
        let checkout = crate::util::repo_root().to_string_lossy().to_string();
        let theirs = other.0.join("o.git").to_string_lossy().to_string();
        for url in [elsewhere, "ext::false %S x", &checkout, &theirs] {
            s.git("a", &["remote", "set-url", "origin", url]);
            refused(&push, url);
            refused(&["-c", "a.b=c", "fetch", "-q", "origin", "main"], url);
        }
        s.git("a", &["remote", "set-url", "origin", &origin]);
        s.git("a", &["remote", "set-url", "--push", "origin", elsewhere]);
        refused(&push, "a push URL");
        s.git("a", &["config", "--unset", "remote.origin.pushurl"]);
        let rewrite = format!("url.{elsewhere}.insteadOf");
        s.git("a", &["config", &rewrite, &origin]);
        refused(&push, "a rewritten URL");
        refused(
            &["push", "-q", &origin, "HEAD:main"],
            "a rewritten argument",
        );
    }

    /// spec 004 FR69: with SLEAN_GIT_RELAY set, as on the lander's box, the push tests still pass
    /// against their scratch remote (the relay named here answers nothing: a test that used it
    /// would fail).
    #[test]
    fn the_relay_variable_does_not_reach_the_tests() {
        let o = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "push::tests::a_rejected_push_rebases_and_lands",
                "push::lock_tests::the_push_lock_serializes_pushers",
            ])
            .env("SLEAN_GIT_RELAY", "false")
            .output()
            .unwrap();
        let out = String::from_utf8_lossy(&o.stdout);
        assert!(o.status.success() && out.contains("2 passed"), "{out}");
    }
}
