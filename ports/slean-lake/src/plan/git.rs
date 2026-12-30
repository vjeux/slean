//! spec 031 FR107: the read-only git queries a recorded run makes, observed through their inputs
//! rather than run again: what `git diff --exit-code HEAD` and the others answer in a dependency's
//! repository is a function of the repository's `HEAD`, its index, its configuration (and the user's and
//! the system's), its attributes, the tracked files of its working tree and the git program itself; each
//! of those is a file whose stamp the plan keeps. Which files make its configuration, git says. A
//! repository that is not a plain one bounds nothing.

use slean_base::env;
use slean_base::file::{FileId, Kind};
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
/// `None`), or `None` when the command is not one: the program `git` that `PATH` finds, not another file of
/// that name.
pub(crate) fn allowed(argv: &[&[u8]], cwd: Option<&[u8]>, root: &Path) -> Option<PathBuf> {
    let (program, args) = argv.split_first()?;
    if *program != b"git" {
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

type Obs = (Vec<u8>, bool, Option<FileId>);

fn obs(path: &Path, follow: bool) -> Obs {
    (
        path.as_os_str().as_encoded_bytes().to_vec(),
        follow,
        FileId::at(path, follow),
    )
}

/// `bytes`, a path as git writes it.
fn path_of(bytes: &[u8]) -> PathBuf {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt as _;
        std::ffi::OsStr::from_bytes(bytes).into()
    }
    #[cfg(not(unix))]
    String::from_utf8_lossy(bytes).into_owned().into()
}

/// Git's variables under which a repository answers the queries as without them, but for what they
/// configure ([`configuration`] lists that). Every one is in a plan ([`super::watched_env`]); any other
/// can name another repository, index, object store or set of attributes.
fn harmless(variable: &str) -> bool {
    const NAMES: &[&str] = &[
        "GIT_ASKPASS",
        "GIT_CEILING_DIRECTORIES",
        "GIT_CONFIG_COUNT",
        "GIT_CONFIG_GLOBAL",
        "GIT_CONFIG_NOSYSTEM",
        "GIT_CONFIG_PARAMETERS",
        "GIT_CONFIG_SYSTEM",
        "GIT_DISCOVERY_ACROSS_FILESYSTEM",
        "GIT_EDITOR",
        "GIT_EXEC_PATH",
        "GIT_MERGE_AUTOEDIT",
        "GIT_OPTIONAL_LOCKS",
        "GIT_PAGER",
        "GIT_PAGER_IN_USE",
        "GIT_SEQUENCE_EDITOR",
        "GIT_SSH",
        "GIT_SSH_COMMAND",
        "GIT_SSH_VARIANT",
        "GIT_TERMINAL_PROMPT",
    ];
    const PREFIXES: &[&str] = &[
        "GIT_AUTHOR_",
        "GIT_COMMITTER_",
        "GIT_CONFIG_KEY_",
        "GIT_CONFIG_VALUE_",
        "GIT_LFS_",
        "GIT_PS1_",
        "GIT_TRACE",
    ];
    !variable.starts_with("GIT_")
        || NAMES.contains(&variable)
        || PREFIXES.iter().any(|p| variable.starts_with(p))
}

/// What git prints for `args` in `dir`, when it succeeds; an error where it can't be asked. (It gets the process's variables, and those
/// are what this module reads.)
fn asked(dir: &Path, args: &[&str]) -> Result<Option<Vec<u8>>, String> {
    let mut git = std::process::Command::new("git");
    let git = git.args(args).current_dir(dir);
    let git = git
        .stdin(std::process::Stdio::null())
        .stderr(std::process::Stdio::null());
    let said = slean_base::asked::answer(git)?;
    Ok(said.status.success().then_some(said.stdout))
}

/// The observations that bound the answers of the git queries run in each of `dirs` (FR107), or why
/// they cannot be bounded (the run is then not replayable).
pub(crate) fn inputs(dirs: &[PathBuf]) -> Result<Vec<Obs>, String> {
    let Some(first) = dirs.first() else {
        return Ok(Vec::new());
    };
    for (name, _) in env::all() {
        let name = name.to_string_lossy();
        if !harmless(&name) {
            return Err(format!("git queries with ${name} set"));
        }
    }
    let mut files = machine(first)?;
    // The git program `PATH` finds, by its name on this system.
    let git = format!("git{}", std::env::consts::EXE_SUFFIX);
    if let Some(path) = env::PATH.in_the_process() {
        for d in std::env::split_paths(&path) {
            let candidate = d.join(&git);
            let found = FileId::at(&candidate, true).is_some_and(|s| s.kind() == Kind::File);
            files.push(candidate);
            if found {
                break;
            }
        }
    }
    let mut out: Vec<Obs> = files.iter().map(|f| obs(f, true)).collect();
    for of_one in slean_base::desks::each(dirs.len(), |i| repository(&dirs[i])) {
        out.extend(of_one?);
    }
    Ok(out)
}

/// The home directory and the directory of git's files of the user's, as git finds them.
fn homes() -> (Option<PathBuf>, Option<PathBuf>) {
    let dir = |v: env::Var| {
        let d = v.in_the_process().filter(|d| !d.is_empty());
        d.map(PathBuf::from)
    };
    let home = dir(env::HOME);
    let xdg = dir(env::XDG_CONFIG_HOME).or_else(|| home.as_ref().map(|h| h.join(".config")));
    (home, xdg.map(|x| x.join("git")))
}

/// The configuration and attributes files of the user's and of the machine's, there or not. Git's build
/// decides where the machine's are: git says it since 2.42 (`git var`), and they are in `/etc` or under
/// the directory git is installed in. (Another one, Apple's, is named by [`configuration`].)
fn machine(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let (home, xdg) = homes();
    let mut out = vec!["/etc/gitconfig".into(), "/etc/gitattributes".into()];
    out.extend(home.map(|h| h.join(".gitconfig")));
    out.extend(xdg.iter().map(|x| x.join("config")));
    out.extend(xdg.iter().map(|x| x.join("attributes")));
    for v in [env::GIT_CONFIG_GLOBAL, env::GIT_CONFIG_SYSTEM] {
        out.extend(v.in_the_process().map(|f| dir.join(f)));
    }
    let line = |args: &[&str]| {
        let text = asked(dir, args)?;
        let path = |t: Vec<u8>| path_of(t.strip_suffix(b"\n").unwrap_or(&t));
        Ok::<_, String>(text.map(path))
    };
    let of_git = line(&["--exec-path"])?;
    let installed = of_git
        .as_deref()
        .and_then(Path::parent)
        .and_then(Path::parent);
    out.extend(installed.map(|d| d.join("etc/gitconfig")));
    out.extend(installed.map(|d| d.join("etc/gitattributes")));
    for v in ["GIT_CONFIG_SYSTEM", "GIT_ATTR_SYSTEM"] {
        out.extend(line(&["var", v])?);
    }
    Ok(out)
}

/// [`inputs`] of the repository `dir`, those of its own.
fn repository(dir: &Path) -> Result<Vec<Obs>, String> {
    let why = |what: &str| format!("{}: {what}", dir.display());
    let git = dir.join(".git");
    let md = std::fs::symlink_metadata(&git)
        .map_err(|_| why("a git query outside a repository's top"))?;
    if !md.is_dir() {
        return Err(why(
            "a linked worktree or submodule (`.git` is not a directory)",
        ));
    }
    if git.join("commondir").exists() {
        return Err(why("a linked worktree"));
    }
    if git.join("objects/info/alternates").exists() {
        return Err(why("a repository with another one's objects"));
    }
    let mut out = vec![obs(dir, true), obs(&git, true)];
    // `commondir` and `alternates` absent; `remotes/` and `branches/`: the older ways to name a remote,
    // which git consults before the configuration; `replace` and `grafts`: other contents and parents for
    // commits.
    for f in [
        "commondir",
        "config",
        "index",
        "info/attributes",
        "info/grafts",
        "objects/info/alternates",
        "packed-refs",
        "refs/replace",
        "remotes/origin",
        "branches/origin",
        "shallow",
    ] {
        out.push(obs(&git.join(f), true));
    }
    for f in references(&git).map_err(|e| why(&e))? {
        out.push(obs(&f, true));
    }
    let mut attributes = vec![git.join("info/attributes")];
    let config = configuration(dir).map_err(|e| why(&e))?;
    let named = config.files.iter().chain(&config.attributes);
    out.extend(named.map(|f| obs(f, true)));
    attributes.extend(config.attributes);
    attributes.extend(homes().1.map(|x| x.join("attributes")));
    // The tracked files, their directories (a link put in place of one leads nowhere for git), and the
    // attributes files in them.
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
    // Their stamps, on several threads (Mathlib tracks ~9500 files).
    let stamped: Vec<Obs> = slean_base::desks::each(tracked.len(), |k| {
        obs(&dir.join(path_of(&tracked[k])), false)
    });
    out.extend(stamped);
    for d in dirs {
        let at = if d.is_empty() {
            dir.to_path_buf()
        } else {
            let at = dir.join(path_of(&d));
            out.push(obs(&at, false));
            at
        };
        let in_it = at.join(".gitattributes");
        out.push(obs(&in_it, false));
        attributes.push(in_it);
    }
    // (`filter=lfs`: a file whose times changed is compared by what a program of the user's makes of it)
    let filters = |f: &PathBuf| {
        std::fs::read(f).is_ok_and(|t| t.windows(6).any(|w| w.eq_ignore_ascii_case(b"filter")))
    };
    if let Some(f) = attributes.iter().find(|f| filters(f)) {
        return Err(why(&format!("{} names a filter", f.display())));
    }
    // (Such a program is asked of the files that differ alone. That none does is asked after their stamps were taken, so it holds as long as these do:
    // proofs/NothingToShow.lean. And after it's known that no attribute names a filter: `diff-index` would start that.)
    if let Some(setting) = config.shows {
        let differ = asked(dir, &["diff-index", "--name-only", "-z", "HEAD"])?;
        if differ.is_none_or(|files| !files.is_empty()) {
            return Err(why(&setting));
        }
    }
    Ok(out)
}

/// The files that say which commit `HEAD` is: itself and the references it leads to by name, each a file
/// of its own unless it is packed. (`git` is a repository's directory whose references are files:
/// [`configuration`] refuses another.)
fn references(git: &Path) -> Result<Vec<PathBuf>, String> {
    let mut out = Vec::new();
    let mut name = "HEAD".to_string();
    // (git follows five)
    for _ in 0..=5 {
        let file = git.join(&name);
        out.push(file.clone());
        match std::fs::symlink_metadata(&file) {
            Ok(md) if md.is_file() => {}
            Ok(_) => return Err(format!("{name} is no plain file")),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(out),
            Err(e) => return Err(format!("{name}: {e}")),
        }
        let text = std::fs::read_to_string(&file).map_err(|e| format!("{name}: {e}"))?;
        let Some(next) = text.strip_prefix("ref:") else {
            return Ok(out);
        };
        name = next.trim().to_string();
        let plain = |c: &str| !matches!(c, "" | "." | "..");
        if !name.starts_with("refs/") || !name.split('/').all(plain) {
            return Err(format!("a reference named {name}"));
        }
    }
    Err("references that lead to one another".into())
}

/// What [`configuration`] finds.
struct Configuration {
    /// Its files, with those they include or would (one that is not there, one under a condition).
    files: Vec<PathBuf>,
    /// The attributes files it names.
    attributes: Vec<PathBuf>,
    /// A setting that names a program of the user's which shows how a file differs, if it has one.
    shows: Option<String>,
}

/// The configuration git reads in `dir`, as git lists it. An error for a setting under which the answers depend on more than
/// [`repository`] observes.
fn configuration(dir: &Path) -> Result<Configuration, String> {
    /// What git takes for a truth value (a number, too: that isn't recorded).
    const BOOLEANS: [&str; 9] = ["true", "false", "yes", "no", "on", "off", "1", "0", ""];
    let list = asked(dir, &["config", "--list", "--show-origin", "-z"])?
        .ok_or("a configuration git does not list")?;
    let home = homes().0;
    // A path as git takes one in a configuration, relative to `base`.
    let path = |value: &[u8], base: &Path| -> Option<PathBuf> {
        let value = value.strip_prefix(b":(optional)").unwrap_or(value);
        match value {
            [b'~', b'/', rest @ ..] => Some(home.as_ref()?.join(path_of(rest))),
            [b'~', ..] => None,
            v if v.starts_with(b"%(") => None,
            v => Some(base.join(path_of(v))),
        }
    };
    let (mut files, mut attributes) = (std::collections::BTreeSet::new(), Vec::new());
    let mut shows = None;
    let mut fields = list.split(|&b| b == 0);
    while let (Some(origin), Some(entry)) = (fields.next(), fields.next()) {
        let end = entry.iter().position(|&b| b == b'\n');
        let (key, value) = entry.split_at(end.unwrap_or(entry.len()));
        let (key, value) = (String::from_utf8_lossy(key), value.get(1..));
        let shown = || {
            format!(
                "{key} = {}",
                String::from_utf8_lossy(value.unwrap_or_default())
            )
        };
        let base = match origin.strip_prefix(b"file:") {
            Some(file) => {
                let file = dir.join(path_of(file));
                let base = file.parent().unwrap_or(dir).to_path_buf();
                files.insert(file);
                base
            }
            // (a variable's or an argument's: relative paths are errors there)
            None if origin == b"command line:" => dir.to_path_buf(),
            None => return Err(format!("{}: {}", String::from_utf8_lossy(origin), shown())),
        };
        let value_is = |v: &str| value.is_some_and(|x| x.eq_ignore_ascii_case(v.as_bytes()));
        match key.as_ref() {
            k if k == "include.path" || k.starts_with("includeif.") && k.ends_with(".path") => {
                let file = value.and_then(|v| path(v, &base)).ok_or_else(shown)?;
                files.insert(file);
            }
            "core.attributesfile" => {
                attributes.push(value.and_then(|v| path(v, dir)).ok_or_else(shown)?);
            }
            // (attributes out of a tree)
            "attr.tree" | "core.worktree" => return Err(shown()),
            "diff.external" => shows = shows.or_else(|| Some(shown())),
            k if k.starts_with("diff.")
                && (k.ends_with(".command") || k.ends_with(".textconv")) =>
            {
                shows = shows.or_else(|| Some(shown()));
            }
            // (which files changed at all a program of the user's says, as with a filter)
            "core.fsmonitor" if value.is_some() && !BOOLEANS.iter().any(|v| value_is(v)) => {
                return Err(shown());
            }
            "extensions.partialclone" | "extensions.preciousobjects" => {}
            "extensions.objectformat" if value_is("sha1") => {}
            "extensions.refstorage" if value_is("files") => {}
            "extensions.worktreeconfig" if value_is("false") => {}
            k if k.starts_with("extensions.") => return Err(shown()),
            _ => {}
        }
    }
    // (one git does not take for a repository has the user's configuration only)
    if !files.contains(&dir.join(".git/config")) {
        return Err("no repository to git".into());
    }
    let files = files.into_iter().collect();
    Ok(Configuration {
        files,
        attributes,
        shows,
    })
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
        let another: Vec<&[u8]> = vec![b"tools/git", b"rev-parse", b"HEAD"];
        assert_eq!(allowed(&another, None, root), None);
    }
}
