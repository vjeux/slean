//! Port of Lake's `Lake.Util.FilePath` (`src/lake/Lake/Util/FilePath.lean`): relative paths,
//! joining, and module names from file paths.
//!
//! A `FilePath` is represented by its `String`. The port implements the non-Windows platform
//! (`/` the only separator, `FilePath.normalize` the identity), which is the one slean targets.
//! A result that is an argument in Lean is that argument here too (the same object). The scoped
//! instances are the original's objects (export!'s aliases). Lake code is not under a heartbeat
//! budget.

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_types::init::prelude::{Name, NameApi};
use lean_types::init::system::file_path::{FilePath, FilePathApi};

/// `relPathFrom root path`: `path` without the prefix `root` and the character after it, or
/// `path` itself when `root` is not a prefix.
pub fn rel_path_from<'a>(root: &[u8], path: &'a [u8]) -> Option<&'a [u8]> {
    let rest = path.strip_prefix(root)?;
    // `drop 1`: one character (UTF-8 aware).
    let skip = match rest.first() {
        None => 0,
        Some(&b) if b < 0x80 => 1,
        Some(&b) if b >= 0xF0 => 4,
        Some(&b) if b >= 0xE0 => 3,
        Some(_) => 2,
    };
    Some(&rest[skip.min(rest.len())..])
}

/// `Lake.relPathFrom`.
pub fn rel_path_from_port(root: &FilePath, path: FilePath) -> FilePath {
    match rel_path_from(root.to_string().as_bytes(), path.to_string().as_bytes()) {
        // The rest starts at a character boundary of a valid string.
        Some(rel) => FilePath::mk(LString::new(&String::from_utf8_lossy(rel))),
        None => path,
    }
}

/// `Lake.mkRelPathString`: the path's string itself (separators are already `/`).
pub fn mk_rel_path_string(path: FilePath) -> LString {
    path.to_string().clone()
}

/// `joinRelative a b`: the other path when either is `.`, else `FilePath.join a b` (`b` when it
/// is absolute, else `a/b`); `None` when the result is one of the two.
pub fn join_relative(a: &[u8], b: &[u8]) -> Option<Vec<u8>> {
    if b == b"." || a == b"." || b.first() == Some(&b'/') {
        return None;
    }
    Some([a, b"/", b].concat())
}

/// `Lake.joinRelative`.
pub fn join_relative_port(a: FilePath, b: FilePath) -> FilePath {
    let b_is_dot = b.to_string().as_bytes() == b".";
    let a_is_dot = a.to_string().as_bytes() == b".";
    let b_is_absolute = b.to_string().as_bytes().first() == Some(&b'/');
    if b_is_dot {
        return a;
    }
    if a_is_dot || b_is_absolute {
        return b;
    }
    let joined = [a.to_string().as_str(), "/", b.to_string().as_str()].concat();
    FilePath::mk(LString::new(&joined))
}

/// `modOfFilePath`'s `removeExts`: the path up to its last component's first `.` (scanning
/// back from the end, every `.` after the last `/` cuts).
fn remove_exts(s: &[u8]) -> &[u8] {
    let mut e = s.len();
    for i in (0..s.len()).rev() {
        match s[i] {
            b'/' => break,
            b'.' => e = i,
            _ => {}
        }
    }
    &s[..e]
}

/// `modOfFilePath.removeExts s i e` (private): `s` up to `e`, moved to each `.` met going back from
/// `i`, until a `/` or the start.
pub fn mod_of_file_path_remove_exts(
    s: &LString,
    i: lean_types::init::prelude::PosRaw,
    e: lean_types::init::prelude::PosRaw,
) -> LString {
    use lean_types::init::prelude::PosRawApi;
    let st = s.as_str();
    let pos = |p: lean_types::init::prelude::PosRaw| {
        p.byte_idx().to_u64().map_or(usize::MAX, |n| n as usize)
    };
    let (mut i, mut e) = (pos(i).min(st.len()), pos(e));
    // `Pos.Raw.extract s 0 e`: past the end, or off a character boundary, the rest.
    let extract = |e: usize| {
        if e < st.len() && st.is_char_boundary(e) {
            LString::new(&st[..e])
        } else {
            s.clone()
        }
    };
    loop {
        if i == 0 {
            return extract(e);
        }
        // `i.prev s`: the start of the character before `i`.
        let mut j = i - 1;
        while j > 0 && !st.is_char_boundary(j) {
            j -= 1;
        }
        match st[j..].chars().next() {
            Some('/') => return extract(e),
            Some('.') => (i, e) = (j, j),
            _ => i = j,
        }
    }
}

/// The components of `modOfFilePath path`: extensions removed, one trailing `/` dropped, split
/// at `/` (empty components kept).
pub fn mod_components(path: &[u8]) -> Vec<&[u8]> {
    let p = remove_exts(path);
    let p = p.strip_suffix(b"/").unwrap_or(p);
    p.split(|&c| c == b'/').collect()
}

/// `Lake.modOfFilePath`: each component a string component (`Name.str`), from the root.
pub fn mod_of_file_path(path: FilePath) -> Name {
    mod_components(path.to_string().as_bytes())
        .into_iter()
        .fold(Name::anonymous(), |p, c| {
            // Components split at `/` from a valid string are valid.
            Name::str(p, LString::new(&String::from_utf8_lossy(c)))
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn module_components_match_lake() {
        // `modOfFilePath`'s documented examples.
        let c = |p: &str| -> Vec<String> {
            mod_components(p.as_bytes())
                .into_iter()
                .map(|s| String::from_utf8(s.to_vec()).unwrap())
                .collect()
        };
        assert_eq!(c("Foo/Bar"), ["Foo", "Bar"]);
        assert_eq!(c("Foo/Bar/"), ["Foo", "Bar"]);
        assert_eq!(c("Foo/Bar.lean"), ["Foo", "Bar"]);
        assert_eq!(c("Foo/Bar.tar.gz"), ["Foo", "Bar"]);
        assert_eq!(c("Foo/Bar.lean/"), ["Foo", "Bar.lean"]);
    }

    #[test]
    fn relative_paths() {
        assert_eq!(rel_path_from(b"/a", b"/a/b/c"), Some(b"b/c".as_slice()));
        assert_eq!(rel_path_from(b"/a", b"/a"), Some(b"".as_slice()));
        assert_eq!(rel_path_from(b"/x", b"/a/b"), None);
        assert_eq!(join_relative(b"a", b"b"), Some(b"a/b".to_vec()));
        assert_eq!(join_relative(b".", b"b"), None);
        assert_eq!(join_relative(b"a", b"/b"), None);
    }
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

lean_obj::import! {
    pap fn join_relative_pap() -> lean_obj::closure::Closure = "l_Lake_joinRelative" / 2;
    pap fn to_json_pap() -> lean_obj::closure::Closure = "l_Lake_instToJsonFilePath__lake___lam__0" / 1;
}

/// `Lake.instDivFilePath_lake` and `Lake.instHDivFilePathString_lake`: `⟨joinRelative⟩`.
pub fn inst_div_file_path() -> lean_obj::Obj {
    lean_obj::Value::into_obj(join_relative_pap())
}

/// `Lake.instToJsonFilePath_lake`: `⟨(toJson ·.toString)⟩`.
pub fn inst_to_json_file_path() -> lean_obj::Obj {
    lean_obj::Value::into_obj(to_json_pap())
}

/// `Lake.instToJsonFilePath_lake._lam_0`: `toJson (mkRelPathString p)`.
pub fn inst_to_json_file_path_lam_0(p: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value;
    let s = mk_rel_path_string(lean_types::init::system::file_path::FilePath::from_obj(p));
    lean_obj::Obj::new_ctor(3, [s.into_obj()], 0).finish()
}
