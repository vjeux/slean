//! spec 031 FR62, FR65: a repository's `HEAD` revision read from its `.git` directory, and its
//! `origin` remote's URL from git's configuration files, without running git, when they hold them
//! plainly; otherwise git answers, as in Lake (`Lake.GitRepo.getHeadRevision?`, `git rev-parse
//! --verify --end-of-options HEAD`; `getRemoteUrl?`, `git remote get-url origin`). Lake asks every
//! Git dependency for both each time it loads a workspace. Std only.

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

/// spec 031 FR65: the configuration files git reads, in its order, but a repository's own: the
/// system's (`git var GIT_CONFIG_SYSTEM`'s, git's build deciding where it is; `None` when git
/// names none), then the user's (`$XDG_CONFIG_HOME/git/config`, or `~/.config/git/config`, then
/// `~/.gitconfig`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConfigFiles {
    pub system: Option<std::path::PathBuf>,
    pub global: Vec<std::path::PathBuf>,
}

/// [`ConfigFiles`] for this process: the system's file asked of git once (`None` when git cannot
/// say, as before git 2.42: git then answers every query), the user's from the environment.
pub fn config_files() -> Option<&'static ConfigFiles> {
    static FILES: slean_base::sync::OnceLock<Option<ConfigFiles>> =
        slean_base::sync::OnceLock::new();
    FILES
        .get_or_init(|| {
            let out = std::process::Command::new("git")
                .args(["var", "GIT_CONFIG_SYSTEM"])
                .stdin(std::process::Stdio::null())
                .stderr(std::process::Stdio::null())
                .output()
                .ok()?;
            if !out.status.success() {
                return None;
            }
            let system = String::from_utf8(out.stdout).ok()?;
            let system = system.trim_end_matches('\n');
            let home = std::env::var_os("HOME").filter(|h| !h.is_empty())?;
            let home = std::path::PathBuf::from(home);
            let xdg = match std::env::var_os("XDG_CONFIG_HOME").filter(|x| !x.is_empty()) {
                Some(x) => std::path::PathBuf::from(x).join("git").join("config"),
                None => home.join(".config").join("git").join("config"),
            };
            Some(ConfigFiles {
                system: (!system.is_empty()).then(|| system.into()),
                global: vec![xdg, home.join(".gitconfig")],
            })
        })
        .as_ref()
}

/// spec 031 FR65: what `git remote get-url origin` prints in the repository at `repo` (git run
/// there), read from git's configuration files (`files`, then `repo/.git/config`), as git reads
/// them: the first `remote.origin.url`, rewritten by the longest `url.<base>.insteadOf` prefix
/// (the first of equal ones), `[include]`s followed. `Some(None)`: git finds no remote `origin`
/// (and fails). `None` when git must answer: in [`head`]'s cases but for `HEAD`'s own (git's
/// directory, its owner, the environment); for a conditional include (`includeIf`), an include
/// not under `~/`, relative or absolute, or deeper than ten; a worktree's configuration
/// (`extensions.worktreeConfig`); a remote in `.git/remotes` or `.git/branches`; a remote `origin`
/// with no URL (git prints its name); a key git rejects or a value it cannot use (no `=`, a bad
/// escape, an unterminated quote, an old-style `[section.subsection]` header).
pub fn remote_url(repo: &Path, files: &ConfigFiles) -> Option<Option<String>> {
    let git_dir = plain_git_dir(repo)?;
    for legacy in ["remotes", "branches"] {
        if git_dir.join(legacy).join("origin").exists() {
            return None;
        }
    }
    let mut c = Collected::default();
    let local = git_dir.join("config");
    for f in files.system.iter().chain(&files.global).chain([&local]) {
        read_config(f, &mut c, 0, f == &local)?;
    }
    match c.urls.first() {
        Some(url) => {
            let rewrite = c
                .instead_of
                .iter()
                .filter(|(_, prefix)| url.starts_with(prefix.as_str()))
                .fold(None::<&(String, String)>, |best, r| match best {
                    Some(b) if b.1.len() >= r.1.len() => Some(b),
                    _ => Some(r),
                });
            Some(Some(match rewrite {
                Some((base, prefix)) => format!("{base}{}", &url[prefix.len()..]),
                None => url.clone(),
            }))
        }
        None if c.origin_configured => None,
        None => Some(None),
    }
}

/// `repo/.git` when [`head`] would read it: a plain directory, `repo` and it owned by this
/// process's user, no linked worktree, nothing in the environment moving them.
fn plain_git_dir(repo: &Path) -> Option<std::path::PathBuf> {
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
    if !owned_by(repo, user) || !owned_by(&git_dir, user) || git_dir.join("commondir").exists() {
        return None;
    }
    Some(git_dir)
}

/// What [`remote_url`] reads of the configuration.
#[derive(Default)]
struct Collected {
    urls: Vec<String>,
    origin_configured: bool,
    /// `(base, prefix)`: `url.<base>.insteadOf = <prefix>`.
    instead_of: Vec<(String, String)>,
}

/// Reads the configuration file `file` (none when it does not exist, as git skips it) into `c`,
/// its includes where they appear; `None` when git must answer.
fn read_config(file: &Path, c: &mut Collected, depth: u32, local: bool) -> Option<()> {
    let Ok(bytes) = std::fs::read(file) else {
        return if file.exists() { None } else { Some(()) };
    };
    let bytes = bytes.strip_prefix(b"\xef\xbb\xbf").unwrap_or(&bytes);
    for (section, subsection, key, value) in parse_config(bytes)? {
        match (section.as_str(), subsection.as_deref(), key.as_str()) {
            ("include", None, "path") => {
                let path = include_path(file, value.as_deref()?)?;
                if depth >= 10 {
                    return None;
                }
                read_config(&path, c, depth + 1, local)?;
            }
            ("includeif", _, _) => return None,
            ("extensions", None, "worktreeconfig") if local => return None,
            ("remote", Some("origin"), k) => {
                c.origin_configured = true;
                if k == "url" {
                    c.urls.push(value?);
                }
            }
            ("url", Some(base), "insteadof") => c.instead_of.push((base.to_string(), value?)),
            _ => {}
        }
    }
    Some(())
}

/// An include's file: under `~/` the home directory's, relative the including file's directory's,
/// absolute as it is; `None` for another `~` form or with no home.
fn include_path(including: &Path, path: &str) -> Option<std::path::PathBuf> {
    if let Some(rest) = path.strip_prefix("~/") {
        let home = std::env::var_os("HOME").filter(|h| !h.is_empty())?;
        return Some(std::path::PathBuf::from(home).join(rest));
    }
    if path.starts_with('~') {
        return None;
    }
    let p = Path::new(path);
    Some(if p.is_absolute() {
        p.to_path_buf()
    } else {
        including.parent()?.join(p)
    })
}

/// One configuration entry: the section (lowercase), its subsection (as written), the key
/// (lowercase) and the value (`None`: a key without `=`).
type Entry = (String, Option<String>, String, Option<String>);

/// A configuration file's entries in order, parsed as git parses them (config.c's
/// `git_parse_source`, `get_base_var`, `get_value`, `parse_value`); `None` for what git rejects,
/// and for an old-style `[section.subsection]` header (lowercased by git: left to it).
pub fn parse_config(bytes: &[u8]) -> Option<Vec<Entry>> {
    let mut chars = Chars { bytes, at: 0 };
    let mut out = Vec::new();
    let mut section: Option<(String, Option<String>)> = None;
    let mut comment = false;
    loop {
        let Some(c) = chars.next() else {
            return Some(out);
        };
        if c == b'\n' {
            comment = false;
            continue;
        }
        if comment || c.is_ascii_whitespace() {
            continue;
        }
        if c == b'#' || c == b';' {
            comment = true;
            continue;
        }
        if c == b'[' {
            section = Some(section_header(&mut chars)?);
            continue;
        }
        if !c.is_ascii_alphabetic() {
            return None;
        }
        let (sec, sub) = section.clone()?;
        let mut key = String::from((c as char).to_ascii_lowercase());
        let mut c = chars.next_or_newline();
        while c.is_ascii_alphanumeric() || c == b'-' {
            key.push((c as char).to_ascii_lowercase());
            c = chars.next_or_newline();
        }
        while c == b' ' || c == b'\t' {
            c = chars.next_or_newline();
        }
        let value = if c == b'\n' {
            None
        } else if c == b'=' {
            Some(value(&mut chars)?)
        } else {
            return None;
        };
        out.push((sec, sub, key, value));
    }
}

/// A section header after its `[`: `name]` or `name "subsection"]`.
fn section_header(chars: &mut Chars) -> Option<(String, Option<String>)> {
    let mut name = String::new();
    loop {
        let c = chars.next()?;
        match c {
            b']' => {
                // An old-style `[section.subsection]`: git lowercases its subsection.
                return (!name.is_empty() && !name.contains('.')).then_some((name, None));
            }
            b' ' | b'\t' => break,
            c if c.is_ascii_alphanumeric() || c == b'-' || c == b'.' => {
                name.push((c as char).to_ascii_lowercase())
            }
            _ => return None,
        }
    }
    if name.is_empty() || name.contains('.') {
        return None;
    }
    let mut c = chars.next()?;
    while c == b' ' || c == b'\t' {
        c = chars.next()?;
    }
    if c != b'"' {
        return None;
    }
    let mut sub = Vec::new();
    loop {
        match chars.next()? {
            b'\n' => return None,
            b'"' => break,
            b'\\' => match chars.next()? {
                b'\n' => return None,
                c => sub.push(c),
            },
            c => sub.push(c),
        }
    }
    if chars.next()? != b']' {
        return None;
    }
    Some((name, Some(String::from_utf8(sub).ok()?)))
}

/// A value after its `=`, up to the end of its line: whitespace outside quotes kept as single
/// spaces between words (each whitespace character a space), quotes removed, `\\`, `\"`, `\n`,
/// `\t` and `\b` unescaped, a backslash before a newline joining the next line, a comment (`#`,
/// `;`) outside quotes ending it; `None` for another escape or a quote left open.
fn value(chars: &mut Chars) -> Option<String> {
    let mut v = Vec::new();
    let (mut quote, mut comment, mut space) = (false, false, 0usize);
    loop {
        let c = chars.next_or_newline();
        if c == b'\n' {
            return if quote {
                None
            } else {
                String::from_utf8(v).ok()
            };
        }
        if comment {
            continue;
        }
        if c.is_ascii_whitespace() && !quote {
            if !v.is_empty() {
                space += 1;
            }
            continue;
        }
        if !quote && (c == b';' || c == b'#') {
            comment = true;
            continue;
        }
        v.extend(std::iter::repeat_n(b' ', space));
        space = 0;
        if c == b'\\' {
            match chars.next_or_newline() {
                b'\n' => continue,
                b't' => v.push(b'\t'),
                b'b' => v.push(8),
                b'n' => v.push(b'\n'),
                c @ (b'\\' | b'"') => v.push(c),
                _ => return None,
            }
            continue;
        }
        if c == b'"' {
            quote = !quote;
            continue;
        }
        v.push(c);
    }
}

/// A configuration file's bytes as git's parser reads them: `\r\n` as `\n`.
struct Chars<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Chars<'_> {
    fn next(&mut self) -> Option<u8> {
        let c = *self.bytes.get(self.at)?;
        self.at += 1;
        if c == b'\r' && self.bytes.get(self.at) == Some(&b'\n') {
            self.at += 1;
            return Some(b'\n');
        }
        Some(c)
    }

    /// The end of the file as a newline, as git's `get_next_char` gives it.
    fn next_or_newline(&mut self) -> u8 {
        self.next().unwrap_or(b'\n')
    }
}
