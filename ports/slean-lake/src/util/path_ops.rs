//! Pure `System.FilePath` string helpers shared by `build::actions`, `util::io`, and
//! `config::module` across Lean versions (including v4.37, where `build::actions` runs ported
//! without `config::module`, spec 036 FR4).

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_types::init::system::file_path::{FilePath, FilePathApi};

/// `System.FilePath.normalize`: on Windows, separators become `\` and a drive letter upper case;
/// elsewhere the path itself.
pub(crate) fn normalize(p: FilePath) -> FilePath {
    if !cfg!(windows) {
        return p;
    }
    FilePath::mk(LString::new(&normalize_str(p.to_string().as_str())))
}

/// [`normalize`] on a path's string.
pub(crate) fn normalize_str(s: &str) -> std::borrow::Cow<'_, str> {
    if !cfg!(windows) {
        return std::borrow::Cow::Borrowed(s);
    }
    let mut out: String = s.chars().map(|c| if c == '/' { '\\' } else { c }).collect();
    let b = out.as_bytes();
    if b.len() >= 2 && b[1] == b':' && b[0].is_ascii_lowercase() {
        let up = (b[0] as char).to_ascii_uppercase().to_string();
        out.replace_range(0..1, &up);
    }
    std::borrow::Cow::Owned(out)
}

const SEP: char = if cfg!(windows) { '\\' } else { '/' };

fn is_sep(c: char) -> bool {
    c == '/' || (cfg!(windows) && c == '\\')
}

fn is_absolute(p: &str) -> bool {
    let b = p.as_bytes();
    p.chars().next().is_some_and(is_sep) || (cfg!(windows) && b.len() >= 2 && b[1] == b':')
}

/// `FilePath.join`: `sub` itself when it is absolute.
pub(crate) fn join(p: &str, sub: &str) -> String {
    if is_absolute(sub) {
        sub.to_string()
    } else {
        format!("{p}{SEP}{sub}")
    }
}

fn last_sep(p: &str) -> Option<usize> {
    p.char_indices()
        .rev()
        .find(|&(_, c)| is_sep(c))
        .map(|(i, _)| i)
}

/// `FilePath.fileName`.
pub(crate) fn file_name(p: &str) -> Option<&str> {
    let last = match last_sep(p) {
        Some(i) => &p[i + 1..],
        None => p,
    };
    (!last.is_empty() && last != "." && last != "..").then_some(last)
}

/// `FilePath.parent` (Unix roots; Windows drive roots are three characters).
pub(crate) fn parent(p: &str) -> Option<String> {
    let before_last = last_sep(p).map(|i| p[..i].to_string());
    if is_absolute(p) {
        let after_root = if p.chars().next().is_some_and(is_sep) {
            1
        } else {
            3.min(p.len())
        };
        if after_root >= p.len() {
            None
        } else if last_sep(p).map(|i| i + 1) == Some(after_root) {
            Some(p[..after_root].to_string())
        } else {
            before_last
        }
    } else {
        before_last
    }
}

/// `FilePath.addExtension p ext`.
pub(crate) fn add_extension(p: &str, ext: &str) -> String {
    match file_name(p) {
        None => p.to_string(),
        Some(f) => {
            let f = if ext.is_empty() {
                f.to_string()
            } else {
                format!("{f}.{ext}")
            };
            match parent(p) {
                None => f,
                Some(q) => join(&q, &f),
            }
        }
    }
}
