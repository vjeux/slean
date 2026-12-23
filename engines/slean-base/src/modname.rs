//! Module names as keys and paths (spec 017 FR45, FR54): a module's name is a list of string
//! components (`Fc.Arxiv.«2607.27197»` is `["Fc", "Arxiv", "2607.27197"]`, `ErdosProblems.«103»`
//! is `["ErdosProblems", "103"]`), its source and artifacts are the files of those components'
//! path (`Fc/Arxiv/2607.27197.olean`), and the packs, Lake's builds and `lean` name it by one
//! dotted key: the components joined by `.`, a component that holds a `.`, a `«` or a `»`, or that is
//! empty, written between `«` and `»` as Lean writes it, so that [`split`] gives back exactly the
//! components [`join`] was given (splitting a key at every `.` made `2607.27197` two components,
//! and its `.olean` `2607.olean`). A component holding `»` has no key, as it has no Lean name.

use crate::part::Part;
use std::path::{Path, PathBuf};

/// Whether a component is written between `«` and `»` in a key.
fn escaped(c: &str) -> bool {
    c.is_empty() || c.contains(['.', '«', '»'])
}

/// The dotted key of the components `parts` ([`split`]'s inverse).
pub fn join<S: AsRef<str>>(parts: &[S]) -> String {
    let mut out = String::new();
    for (i, p) in parts.iter().enumerate() {
        let p = p.as_ref();
        if i > 0 {
            out.push('.');
        }
        if escaped(p) {
            out.push('«');
            out.push_str(p);
            out.push('»');
        } else {
            out.push_str(p);
        }
    }
    out
}

/// The components of the dotted key `key` ([`join`]'s inverse): split at each `.` outside `«`…`»`,
/// the guillemets dropped. A key Lean wrote the same way (`Name.toString` of a module name) gives
/// the same components.
pub fn split(key: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut quoted = false;
    let mut any = false;
    for ch in key.chars() {
        match ch {
            '«' if !quoted => quoted = true,
            '»' if quoted => quoted = false,
            '.' if !quoted => {
                out.push(std::mem::take(&mut cur));
                any = false;
                continue;
            }
            c => cur.push(c),
        }
        any = true;
    }
    if any || !out.is_empty() || !cur.is_empty() {
        out.push(cur);
    }
    out
}

/// The key of the module whose file, relative to its search-path directory and without its
/// extension, is `rel` (`Fc/Arxiv/2607.27197`): its path components.
pub fn of_path(rel: &Path) -> Option<String> {
    let parts: Option<Vec<&str>> = rel.iter().map(|c| c.to_str()).collect();
    let parts = parts?;
    (!parts.is_empty()).then(|| join(&parts))
}

/// The files of the module with key `key` relative to their search-path directory, without an
/// extension ([`of_path`]'s inverse, with `/` on every platform): `Fc/Arxiv/2607.27197`.
pub fn stem(key: &str) -> String {
    split(key).join("/")
}

/// The file `part` of the module with key `key` under `dir`.
pub fn path(dir: &Path, key: &str, part: Part) -> PathBuf {
    file(dir, &split(key), part)
}

/// The file `part` of the module of the components `parts` under `dir`: its components as the path's, and the ending.
pub fn file<S: AsRef<str>>(dir: &Path, parts: &[S], part: Part) -> PathBuf {
    let mut stem = dir.to_path_buf();
    stem.extend(parts.iter().map(AsRef::as_ref));
    part.at(stem)
}

/// The directory that the module of the components `parts` was looked for in, when `file` is one of its files there
/// ([`file`]'s inverse): as many components fewer.
pub fn dir_of<'a, S>(file: &'a Path, parts: &[S]) -> Option<&'a Path> {
    file.ancestors().nth(parts.len())
}

/// `Name.hash` of the name of the components `parts`.
pub fn hash<S: AsRef<str>>(parts: &[S]) -> u64 {
    let hash =
        |h, part: &S| crate::hash::mix_hash(h, crate::hash::string_hash(part.as_ref().as_bytes()));
    parts.iter().fold(1723, hash)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR45: a key gives back the components it was made of, a component with a `.`
    /// included, and a key Lean prints for a module name reads as its components.
    #[test]
    fn a_module_key_keeps_its_components() {
        for parts in [
            vec!["Fc", "Arxiv", "2607.27197"],
            vec!["ErdosProblems", "103"],
            vec!["Init"],
            vec!["A", "b c", "c.d.e", ""],
        ] {
            assert_eq!(split(&join(&parts)), parts, "{parts:?}");
        }
        assert_eq!(
            join(&["Fc", "Arxiv", "2607.27197"]),
            "Fc.Arxiv.«2607.27197»"
        );
        assert_eq!(join(&["ErdosProblems", "103"]), "ErdosProblems.103");
        assert_eq!(split("ErdosProblems.«103»"), ["ErdosProblems", "103"]);
        assert_eq!(split("Mathlib.Order.Basic"), ["Mathlib", "Order", "Basic"]);
    }

    /// spec 017 FR45: a module's file is its components' path with the extension added, a last
    /// component with a `.` kept whole.
    #[test]
    fn a_module_s_file_keeps_its_last_component_whole() {
        let key = join(&["Fc", "Arxiv", "2607.27197"]);
        assert_eq!(
            path(Path::new("lib"), &key, Part::Olean),
            Path::new("lib/Fc/Arxiv/2607.27197.olean")
        );
        assert_eq!(
            of_path(Path::new("Fc/Arxiv/2607.27197")).as_deref(),
            Some("Fc.Arxiv.«2607.27197»")
        );
        assert_eq!(stem(&key), "Fc/Arxiv/2607.27197");
        assert_eq!(
            path(Path::new("lib"), "Mathlib.Order.Basic", Part::Slean),
            Path::new("lib/Mathlib/Order/Basic.slean")
        );
    }
}
