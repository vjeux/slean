//! spec 031 FR62: a repository's `HEAD` revision read from its `.git` directory, without running
//! git, when the directory holds it plainly; otherwise git answers, as in Lake
//! (`Lake.GitRepo.getHeadRevision?`, `git rev-parse --verify --end-of-options HEAD`). Lake asks
//! for every Git dependency's `HEAD` each time it loads a workspace. Std only.

#![forbid(unsafe_code)]

use std::path::Path;

/// spec 031 FR62: the object name `git rev-parse --verify --end-of-options HEAD` prints in the
/// repository at `repo` (git run there), read from `repo/.git`; `None` when git must answer: off
/// Linux; under a variable that moves the repository or its references or sets git's
/// configuration ([`moved_by_environment`]); unless
/// `repo/.git` is a directory (git looks for a repository above a directory without one, and a
/// `.git` file points elsewhere: a worktree or a submodule) and `repo` and it are owned by this
/// process's user (git refuses another user's repository unless `safe.directory` allows it); for a
/// linked worktree's directory (`commondir`); and when `HEAD` does not resolve, through at most
/// five symbolic references (`ref: refs/…`), to an object name in a loose reference file or in
/// `packed-refs` (an unborn branch, the reftable format, anything else).
pub fn head(repo: &Path) -> Option<String> {
    if !cfg!(target_os = "linux") {
        return None;
    }
    if moved_by_environment(std::env::vars_os().map(|(k, _)| k.to_string_lossy().into_owned())) {
        return None;
    }
    let git_dir = repo.join(".git");
    if !std::fs::symlink_metadata(&git_dir).is_ok_and(|m| m.is_dir()) {
        return None;
    }
    let user = effective_uid()?;
    if !owned_by(repo, user) || !owned_by(&git_dir, user) {
        return None;
    }
    if git_dir.join("commondir").exists() {
        return None;
    }
    let head = std::fs::read_to_string(git_dir.join("HEAD")).ok()?;
    resolve(&git_dir, &head, 0)
}

/// Whether one of the variables `names` changes which repository or references git reads, or its
/// configuration: `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR`, `GIT_NAMESPACE`, the configuration's
/// (`GIT_CONFIG*`, `git -c`'s `GIT_CONFIG_PARAMETERS`) and git's test switches (`GIT_TEST_*`).
/// Others, such as `GIT_PAGER`, `GIT_TERMINAL_PROMPT` or `GIT_CEILING_DIRECTORIES` (which bounds
/// only the search for a repository above a directory without `.git`), leave `HEAD` as it is.
pub fn moved_by_environment(names: impl IntoIterator<Item = String>) -> bool {
    const MOVING: [&str; 4] = [
        "GIT_DIR",
        "GIT_WORK_TREE",
        "GIT_COMMON_DIR",
        "GIT_NAMESPACE",
    ];
    names.into_iter().any(|n| {
        MOVING.contains(&n.as_str()) || n.starts_with("GIT_CONFIG") || n.starts_with("GIT_TEST_")
    })
}

/// A reference file's content resolved to an object name: a symbolic reference followed (a loose
/// reference file first, else `packed-refs`, as git looks them up), an object name as it is.
fn resolve(git_dir: &Path, content: &str, depth: u32) -> Option<String> {
    let content = content.trim_end();
    if let Some(name) = content.strip_prefix("ref:") {
        let name = name.trim_start();
        if depth >= 5
            || !name.starts_with("refs/")
            || name
                .split('/')
                .any(|c| c.is_empty() || c == "." || c == "..")
        {
            return None;
        }
        return match std::fs::read_to_string(git_dir.join(name)) {
            Ok(c) => resolve(git_dir, &c, depth + 1),
            Err(_) => packed(git_dir, name),
        };
    }
    is_object_name(content).then(|| content.to_string())
}

/// The object name `packed-refs` records for the reference `name` (its lines `<name> <ref>`;
/// comments `#` and peeled lines `^` skipped).
fn packed(git_dir: &Path, name: &str) -> Option<String> {
    let text = std::fs::read_to_string(git_dir.join("packed-refs")).ok()?;
    text.lines()
        .filter(|l| !l.starts_with('#') && !l.starts_with('^'))
        .find_map(|l| {
            let (oid, r) = l.split_once(' ')?;
            (r == name && is_object_name(oid)).then(|| oid.to_string())
        })
}

/// A full object name: 40 (SHA-1) or 64 (SHA-256) lowercase hexadecimal digits.
fn is_object_name(s: &str) -> bool {
    (s.len() == 40 || s.len() == 64) && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// This process's effective user id (`/proc/self/status`'s second `Uid:` field).
fn effective_uid() -> Option<u32> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let uids = status.lines().find_map(|l| l.strip_prefix("Uid:"))?;
    uids.split_whitespace().nth(1)?.parse().ok()
}

#[cfg(unix)]
fn owned_by(p: &Path, user: u32) -> bool {
    use std::os::unix::fs::MetadataExt;
    std::fs::metadata(p).is_ok_and(|m| m.uid() == user)
}

#[cfg(not(unix))]
fn owned_by(_: &Path, _: u32) -> bool {
    false
}
