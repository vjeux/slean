//! spec 031 FR107: the read-only git queries a recorded run makes, observed through their inputs
//! rather than run again: what `git diff --exit-code HEAD` (and the native queries' fallbacks)
//! answers in a dependency's repository is a function of the repository's `HEAD`, its index, its
//! configuration (and the user's and the system's), its attributes, the tracked files of its
//! working tree and the git program itself; each of those is a file whose stamp the plan keeps.

use slean_base::stamp::Stamp;
use std::path::{Path, PathBuf};

/// The read-only git commands Lake runs as it loads a workspace (`GitRepo.hasDiff`,
/// `getHeadRevision?`, `getRemoteUrl?`, `findTag?`'s callers excluded): their arguments.
const ALLOWED: &[&[&str]] = &[
    &["diff", "--exit-code", "HEAD"],
    &["rev-parse", "--verify", "--end-of-options", "HEAD"],
    &["rev-parse", "HEAD"],
    &["remote", "get-url", "origin"],
];

/// The repository directory of an allowed git query (`argv` started in `cwd`, `root` when
/// `None`), or `None` when the command is not one.
pub(crate) fn allowed(argv: &[&[u8]], cwd: Option<&[u8]>, root: &Path) -> Option<PathBuf> {
    let (program, args) = argv.split_first()?;
    if Path::new(&*String::from_utf8_lossy(program)).file_name()? != "git" {
        return None;
    }
    let args: Vec<&str> = args
        .iter()
        .map(|a| std::str::from_utf8(a).ok())
        .collect::<Option<_>>()?;
    if !ALLOWED.iter().any(|a| *a == args.as_slice()) {
        return None;
    }
    Some(match cwd {
        Some(c) => root.join(&*String::from_utf8_lossy(c)),
        None => root.to_path_buf(),
    })
}

type Obs = (Vec<u8>, bool, Option<Stamp>);

fn obs(path: &Path, follow: bool) -> Obs {
    (
        path.as_os_str().as_encoded_bytes().to_vec(),
        follow,
        Stamp::at(path, follow),
    )
}

/// The observations that bound the answers of the git queries run in `dir` (FR107), or why
/// they cannot be bounded (the run is then not replayable).
pub(crate) fn inputs(dir: &Path) -> Result<Vec<Obs>, String> {
    let git = dir.join(".git");
    let md = std::fs::symlink_metadata(&git)
        .map_err(|_| format!("{}: a git query outside a repository's top", dir.display()))?;
    if !md.is_dir() {
        return Err(format!(
            "{}: a linked worktree or submodule (`.git` is not a directory)",
            dir.display()
        ));
    }
    if git.join("commondir").exists() {
        return Err(format!("{}: a linked worktree", dir.display()));
    }
    let mut out = vec![obs(dir, true), obs(&git, true)];
    // `commondir` absent (no linked worktree); `remotes/` and `branches/`: the older ways to name
    // a remote, which git (and FR65's reader) consult before the configuration.
    for f in [
        "HEAD",
        "index",
        "packed-refs",
        "config",
        "shallow",
        "commondir",
        "info/attributes",
        "info/exclude",
        "info/sparse-checkout",
        "remotes/origin",
        "branches/origin",
    ] {
        out.push(obs(&git.join(f), true));
    }
    // HEAD's branch, when HEAD names one.
    if let Ok(head) = std::fs::read_to_string(git.join("HEAD"))
        && let Some(r) = head.trim().strip_prefix("ref: ")
    {
        out.push(obs(&git.join(r), true));
    }
    // The repository's object format: only SHA-1 indexes are read here.
    let config = std::fs::read_to_string(git.join("config")).unwrap_or_default();
    if config.to_ascii_lowercase().contains("objectformat") {
        return Err(format!(
            "{}: a repository of another object format",
            dir.display()
        ));
    }
    // The user's and the system's configuration and attributes, and what they include.
    let home = std::env::var_os("HOME").map(PathBuf::from);
    let xdg = std::env::var_os("XDG_CONFIG_HOME")
        .map(PathBuf::from)
        .or_else(|| home.as_ref().map(|h| h.join(".config")));
    let mut configs: Vec<PathBuf> = vec![PathBuf::from("/etc/gitconfig"), git.join("config")];
    if let Some(h) = &home {
        configs.push(h.join(".gitconfig"));
    }
    if let Some(x) = &xdg {
        configs.push(x.join("git").join("config"));
        out.push(obs(&x.join("git").join("attributes"), true));
    }
    let mut seen = std::collections::BTreeSet::new();
    while let Some(c) = configs.pop() {
        if !seen.insert(c.clone()) || seen.len() > 64 {
            continue;
        }
        out.push(obs(&c, true));
        if let Ok(text) = std::fs::read_to_string(&c) {
            configs.extend(included(&text, &c, home.as_deref()));
        }
    }
    // The git program `PATH` finds.
    if let Some(path) = std::env::var_os("PATH") {
        for d in std::env::split_paths(&path) {
            let candidate = d.join("git");
            let o = obs(&candidate, true);
            let found = o.2.is_some_and(|s| s.kind == 1);
            out.push(o);
            if found {
                break;
            }
        }
    }
    // The tracked files, and the attributes files of their directories.
    let index = std::fs::read(git.join("index")).unwrap_or_default();
    let tracked = if index.is_empty() {
        Vec::new()
    } else {
        tracked_paths(&index).map_err(|e| format!("{}: {e}", git.join("index").display()))?
    };
    let mut dirs = std::collections::BTreeSet::new();
    dirs.insert(Vec::new());
    for p in &tracked {
        let mut d = p.as_slice();
        while let Some(i) = d.iter().rposition(|&b| b == b'/') {
            d = &d[..i];
            if !dirs.insert(d.to_vec()) {
                break;
            }
        }
    }
    // Their stamps, on as many threads as the machine has cores (Mathlib tracks ~9500 files).
    let threads = std::thread::available_parallelism()
        .map_or(4, |n| n.get())
        .clamp(1, 32);
    let chunk = tracked.len().div_ceil(threads).max(256);
    let stamped: Vec<Vec<Obs>> = std::thread::scope(|s| {
        let parts: Vec<_> = tracked
            .chunks(chunk)
            .map(|part| {
                s.spawn(move || {
                    part.iter()
                        .map(|p| obs(&dir.join(&*String::from_utf8_lossy(p)), false))
                        .collect::<Vec<Obs>>()
                })
            })
            .collect();
        parts
            .into_iter()
            .map(|h| h.join().unwrap_or_default())
            .collect()
    });
    out.extend(stamped.into_iter().flatten());
    for d in dirs {
        let at = if d.is_empty() {
            dir.to_path_buf()
        } else {
            dir.join(&*String::from_utf8_lossy(&d))
        };
        out.push(obs(&at.join(".gitattributes"), false));
    }
    Ok(out)
}

/// The files a git configuration file `at` includes (`[include]` and `[includeIf]` sections'
/// `path`), `~/` meaning `home` and a relative path the including file's directory.
fn included(text: &str, at: &Path, home: Option<&Path>) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut in_include = false;
    for line in text.lines() {
        let l = line.trim();
        if l.starts_with('[') {
            let sect = l.trim_start_matches('[').to_ascii_lowercase();
            in_include = sect.starts_with("include");
            continue;
        }
        if !in_include {
            continue;
        }
        let Some((k, v)) = l.split_once('=') else {
            continue;
        };
        if !k.trim().eq_ignore_ascii_case("path") {
            continue;
        }
        let v = v.trim().trim_matches('"');
        let p = if let Some(rest) = v.strip_prefix("~/") {
            match home {
                Some(h) => h.join(rest),
                None => continue,
            }
        } else if Path::new(v).is_absolute() {
            PathBuf::from(v)
        } else {
            at.parent().unwrap_or(Path::new("/")).join(v)
        };
        out.push(p);
    }
    out
}

/// The paths a git index (versions 2 to 4, SHA-1) tracks; an index this cannot read in full (a
/// split or sparse index, a submodule entry) is an error.
pub(crate) fn tracked_paths(index: &[u8]) -> Result<Vec<Vec<u8>>, String> {
    let be32 = |b: &[u8], at: usize| -> Result<u32, String> {
        b.get(at..at + 4)
            .map(|s| u32::from_be_bytes(s.try_into().expect("4 bytes")))
            .ok_or_else(|| "a cut index".to_string())
    };
    if index.get(..4) != Some(b"DIRC") {
        return Err("not an index".into());
    }
    let version = be32(index, 4)?;
    if !(2..=4).contains(&version) {
        return Err(format!("index version {version}"));
    }
    let count = be32(index, 8)? as usize;
    let mut at = 12;
    let mut out: Vec<Vec<u8>> = Vec::with_capacity(count);
    let mut prev: Vec<u8> = Vec::new();
    for _ in 0..count {
        let start = at;
        let mode = be32(index, at + 24)?;
        if mode & 0o170000 == 0o040000 {
            return Err("a sparse index".into());
        }
        if mode & 0o170000 == 0o160000 {
            return Err("a submodule".into());
        }
        let flags = index
            .get(at + 60..at + 62)
            .map(|s| u16::from_be_bytes([s[0], s[1]]))
            .ok_or("a cut index")?;
        at += 62;
        if flags & 0x4000 != 0 {
            if version < 3 {
                return Err("an extended entry in a version 2 index".into());
            }
            at += 2;
        }
        let path = if version == 4 {
            // The bytes to drop from the previous path (git's offset varint), then the rest.
            let mut b = *index.get(at).ok_or("a cut index")?;
            at += 1;
            let mut drop = usize::from(b & 0x7f);
            while b & 0x80 != 0 {
                b = *index.get(at).ok_or("a cut index")?;
                at += 1;
                drop = ((drop + 1) << 7) | usize::from(b & 0x7f);
            }
            let end = at
                + index[at..]
                    .iter()
                    .position(|&c| c == 0)
                    .ok_or("a cut index")?;
            let keep = prev.len().checked_sub(drop).ok_or("a bad path prefix")?;
            let mut p = prev[..keep].to_vec();
            p.extend_from_slice(&index[at..end]);
            at = end + 1;
            p
        } else {
            let end = at
                + index[at..]
                    .iter()
                    .position(|&c| c == 0)
                    .ok_or("a cut index")?;
            let p = index[at..end].to_vec();
            // Entries are padded with NULs to a multiple of 8 bytes.
            let len = end + 1 - start;
            at = start + len.div_ceil(8) * 8;
            p
        };
        prev.clone_from(&path);
        out.push(path);
    }
    // Extensions, up to the trailing checksum: a split index's entries live in another file.
    while at + 8 <= index.len().saturating_sub(20) {
        let sig = &index[at..at + 4];
        let size = be32(index, at + 4)? as usize;
        if sig == b"link" {
            return Err("a split index".into());
        }
        if sig == b"sdir" {
            return Err("a sparse index".into());
        }
        at += 8 + size;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entry(path: &[u8], version: u32, prev: &[u8]) -> Vec<u8> {
        let mut e = vec![0u8; 62];
        e[24..28].copy_from_slice(&0o100644u32.to_be_bytes());
        let flags = path.len().min(0xfff) as u16;
        e[60..62].copy_from_slice(&flags.to_be_bytes());
        if version == 4 {
            let shared = prev.iter().zip(path).take_while(|(a, b)| a == b).count();
            let drop = prev.len() - shared;
            assert!(drop < 0x80);
            e.push(drop as u8);
            e.extend_from_slice(&path[shared..]);
            e.push(0);
        } else {
            e.extend_from_slice(path);
            e.push(0);
            while e.len() % 8 != 0 {
                e.push(0);
            }
        }
        e
    }

    fn index(version: u32, paths: &[&[u8]], ext: &[u8]) -> Vec<u8> {
        let mut b = b"DIRC".to_vec();
        b.extend_from_slice(&version.to_be_bytes());
        b.extend_from_slice(&(paths.len() as u32).to_be_bytes());
        let mut prev: &[u8] = &[];
        for p in paths {
            b.extend(entry(p, version, prev));
            prev = p;
        }
        b.extend_from_slice(ext);
        b.extend_from_slice(&[0u8; 20]);
        b
    }

    /// spec 031 FR107: the tracked paths of git indexes of versions 2 and 4 (path prefix
    /// compression); a split index is refused.
    #[test]
    fn a_git_index_lists_its_tracked_paths() {
        let paths: &[&[u8]] = &[
            b"Mathlib.lean",
            b"Mathlib/Algebra/A.lean",
            b"Mathlib/Algebra/B.lean",
        ];
        for v in [2, 3, 4] {
            let got = tracked_paths(&index(v, paths, &[])).unwrap();
            assert_eq!(
                got,
                paths.iter().map(|p| p.to_vec()).collect::<Vec<_>>(),
                "version {v}"
            );
        }
        let mut link = b"link".to_vec();
        link.extend_from_slice(&4u32.to_be_bytes());
        link.extend_from_slice(&[0; 4]);
        assert!(tracked_paths(&index(2, paths, &link)).is_err());
    }

    /// spec 031 FR107: only Lake's read-only git queries are allowed, in the directory they ran
    /// in.
    #[test]
    fn only_read_only_git_queries_are_allowed() {
        let root = Path::new("/ws");
        let diff: Vec<&[u8]> = vec![b"git", b"diff", b"--exit-code", b"HEAD"];
        assert_eq!(
            allowed(&diff, Some(b".lake/packages/mathlib"), root),
            Some(PathBuf::from("/ws/.lake/packages/mathlib"))
        );
        let fetch: Vec<&[u8]> = vec![b"git", b"fetch", b"origin"];
        assert_eq!(allowed(&fetch, None, root), None);
        let lean: Vec<&[u8]> = vec![b"lean", b"--version"];
        assert_eq!(allowed(&lean, None, root), None);
    }
}
