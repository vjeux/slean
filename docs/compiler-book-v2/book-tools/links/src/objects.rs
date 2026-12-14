//! After public GETs in this very run, complete local object proofs against the exact observed OIDs.
//! One opt-in fetch of the same fixed public main into the book's private *bare* cache; no page retry or substitution.
use crate::{Check, Public, policy::Policy, urls};
use std::{env, path::Path, process::Command};
fn pending(c: &Check) -> bool {
    c.web.status == "pass"
        && c.local_error
            .as_deref()
            .is_some_and(|x| x.starts_with("commit unavailable,"))
        && c.web
            .git_oid
            .as_deref()
            .is_some_and(|s| s.len() == 40 && s.bytes().all(|c| c.is_ascii_hexdigit()))
        && Public::parse(&c.destination).is_ok_and(|u| {
            matches!(
                u.github(),
                Some(("vjeux", "slean", "blob" | "tree", "main", _))
            )
        })
}
pub fn finish(checks: &mut [Check], home: &Path, root: &Path, policy: &Policy) {
    if env::var("BOOK_LINKS_REFRESH_SLEAN_OBJECTS").as_deref() != Ok("1")
        || checks.iter().any(|c| {
            c.destination.starts_with("https://github.com/")
                && c.web.hops.iter().any(|h| {
                    matches!(h.status, Some(401 | 403 | 407 | 451))
                        || h.error
                            .as_deref()
                            .is_some_and(|s| s.contains("refused") || s.contains("blocked"))
                })
        })
        || !checks.iter().any(pending)
    {
        return;
    }
    // The checkout can be reached via a convenience symlink. Pin writes to the physical
    // root that owns this compiled validator, never to an argument-selected repository.
    let Some(book) = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .and_then(|p| p.canonicalize().ok())
    else {
        return;
    };
    let dir = book.join("book-tools/.build/git/slean.git");
    if dir.canonicalize().ok().as_deref() != Some(dir.as_path())
        || root.canonicalize().ok().as_deref() != Some(book.as_path())
    {
        eprintln!("Refusing object refresh outside book's own canonical bare cache");
        return;
    }
    let proxy = env::var("https_proxy")
        .or_else(|_| env::var("HTTPS_PROXY"))
        .unwrap_or_default();
    if proxy.contains('@')
        || proxy.contains(char::is_whitespace)
        || (!proxy.starts_with("http://") && !proxy.starts_with("https://"))
    {
        return;
    }
    let bare = Command::new("git")
        .arg("-C")
        .arg(&dir)
        .args(["rev-parse", "--is-bare-repository"])
        .output();
    if bare
        .ok()
        .filter(|p| p.status.success() && p.stdout == b"true\n")
        .is_none()
    {
        return;
    }
    let status = Command::new("git")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("GIT_ASKPASS", "/bin/false")
        .env("GIT_ALLOW_PROTOCOL", "https")
        .env("NO_PROXY", "")
        .env("no_proxy", "")
        .env_remove("GIT_ALTERNATE_OBJECT_DIRECTORIES")
        .arg("-C")
        .arg(&dir)
        .args([
            "-c",
            &format!("http.proxy={proxy}"),
            "-c",
            "http.sslVerify=true",
            "-c",
            "http.followRedirects=false",
            "-c",
            "credential.helper=",
            "-c",
            "core.hooksPath=/dev/null",
            "fetch",
            "--no-recurse-submodules",
            "--no-tags",
            "--no-write-fetch-head",
            "--no-auto-maintenance",
            "https://github.com/vjeux/slean",
            &format!(
                "+refs/heads/main:refs/book-links/run-{}",
                std::process::id()
            ),
        ])
        .status();
    if !status.is_ok_and(|s| s.success()) {
        eprintln!(
            "Same-repository object fetch failed; retaining original nonpassing receipts without another route"
        );
        return;
    }
    for c in checks.iter_mut().filter(|c| pending(c)) {
        let u = Public::parse(&c.destination).expect("already verified");
        if let Ok(Some(proof)) =
            urls::prove_seen(&u, &c.destination, home, policy, c.web.git_oid.as_deref())
        {
            c.local_evidence = Some(proof);
            c.local_error = None;
            c.status = c.web.status.clone()
        }
    }
}
