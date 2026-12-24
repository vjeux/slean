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

/// `p / a / b / …`: [`join`] with each of `subs`. (A `/` written between two of them by hand is Lean's on every system but
/// Windows.)
pub(crate) fn join_all(p: &str, subs: &[&str]) -> String {
    subs.iter().fold(p.to_string(), |p, sub| join(&p, sub))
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

#[cfg(test)]
mod tests {
    use super::*;
    use lean_types::containers::OptionApi as _;
    use slean_init::system::init::system::file_path as lean;

    /// spec 035 FR11: these are `System.FilePath`'s functions on a path's string. They're asked beside the ports of Lean's own
    /// (slean-init), and what's joined has the system's separator between its parts.
    #[test]
    fn paths_are_joined_and_taken_apart_as_lean_does() {
        let file = |s: &str| FilePath::mk(LString::new(s));
        let text = |p: FilePath| p.to_string().as_str().to_owned();
        let paths = [
            "",
            "a",
            "a/b",
            "a\\b",
            "/",
            "/a",
            "/a/",
            "C:\\",
            "C:\\a",
            "c:/a/b.c",
            "C:a",
            ".",
            "..",
            "a/..",
            "\\\\h\\s\\x",
            "数/é",
        ];
        for p in paths {
            assert_eq!(
                parent(p),
                lean::parent(file(p)).get().cloned().map(text),
                "{p}"
            );
            assert_eq!(normalize_str(p), text(lean::normalize(file(p))), "{p}");
            for sub in paths {
                assert_eq!(
                    join(p, sub),
                    text(lean::join(file(p), file(sub))),
                    "{p}, {sub}"
                );
            }
        }
        let sep = std::path::MAIN_SEPARATOR;
        assert_eq!(
            join_all("t", &["lib", "lean"]),
            format!("t{sep}lib{sep}lean")
        );
        assert_eq!(join_all("t", &[]), "t");
    }
}
