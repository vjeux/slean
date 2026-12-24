//! Port of Lake's `Lake.Util.FilePath` (`src/lake/Lake/Util/FilePath.lean`): relative paths,
//! joining, and module names from file paths.
//!
//! A `FilePath` is represented by its `String`. A result that is an argument in Lean is that
//! argument here too (the same object). The scoped instances are the original's objects (export!'s
//! aliases). Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_types::init::prelude::{Name, NameApi};
use lean_types::init::system::file_path::{FilePath, FilePathApi};

fn is_sep_byte(b: u8, windows: bool) -> bool {
    b == b'/' || (windows && b == b'\\')
}

fn is_sep_char(c: char, windows: bool) -> bool {
    c == '/' || (windows && c == '\\')
}

fn is_abs_bytes(p: &[u8], windows: bool) -> bool {
    p.first().is_some_and(|&b| is_sep_byte(b, windows)) || (windows && p.len() >= 2 && p[1] == b':')
}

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
#[lean_obj::lean_export("Lake.relPathFrom", boxed)]
pub fn rel_path_from_port(root: &FilePath, path: FilePath) -> FilePath {
    match rel_path_from(root.to_string().as_bytes(), path.to_string().as_bytes()) {
        // The rest starts at a character boundary of a valid string.
        Some(rel) => FilePath::mk(LString::new(&String::from_utf8_lossy(rel))),
        None => path,
    }
}

fn mk_rel_path_string_for(path: &str, windows: bool) -> Option<String> {
    (windows && path.contains('\\')).then(|| path.replace('\\', "/"))
}

/// `Lake.mkRelPathString`: replaces `\` with `/` on Windows, else the path's string itself.
#[lean_obj::lean_export("Lake.mkRelPathString")]
pub fn mk_rel_path_string(path: FilePath) -> LString {
    match mk_rel_path_string_for(path.to_string().as_str(), cfg!(windows)) {
        Some(s) => LString::new(&s),
        None => path.to_string().clone(),
    }
}

fn join_relative_for(a: &[u8], b: &[u8], windows: bool) -> Option<Vec<u8>> {
    if b == b"." || a == b"." || is_abs_bytes(b, windows) {
        return None;
    }
    let sep: &[u8] = if windows { b"\\" } else { b"/" };
    Some([a, sep, b].concat())
}

/// `joinRelative a b`: the other path when either is `.`, else `FilePath.join a b` (`b` when it
/// is absolute, else `a/b` or `a\b` on Windows); `None` when the result is one of the two.
pub fn join_relative(a: &[u8], b: &[u8]) -> Option<Vec<u8>> {
    join_relative_for(a, b, cfg!(windows))
}

/// `Lake.joinRelative` (spec 035 FR11: honors Windows drive-letter & backslash absolute paths).
#[lean_obj::lean_export("Lake.joinRelative")]
pub fn join_relative_port(a: FilePath, b: FilePath) -> FilePath {
    match join_relative_str(a.to_string().as_str(), b.to_string().as_str()) {
        Joined::First => a,
        Joined::Second => b,
        Joined::Both(joined) => FilePath::mk(LString::new(&joined)),
    }
}

/// [`join_relative_port`]'s answer on the paths' strings.
pub(crate) enum Joined {
    /// The first path itself (the second is `.`).
    First,
    /// The second path itself (the first is `.`, or the second is absolute).
    Second,
    /// Both, with the platform's separator between them.
    Both(String),
}

/// `Lake.joinRelative a b` on strings ([`join_relative_port`]'s rules).
pub(crate) fn join_relative_str(a: &str, b: &str) -> Joined {
    if b == "." {
        return Joined::First;
    }
    if a == "." || is_abs_bytes(b.as_bytes(), cfg!(windows)) {
        return Joined::Second;
    }
    let sep = if cfg!(windows) { "\\" } else { "/" };
    Joined::Both([a, sep, b].concat())
}

/// `modOfFilePath`'s `removeExts`: the path up to its last component's first `.` (scanning
/// back from the end, every `.` after the last separator cuts).
fn remove_exts_for(s: &[u8], windows: bool) -> &[u8] {
    let mut e = s.len();
    for i in (0..s.len()).rev() {
        if is_sep_byte(s[i], windows) {
            break;
        }
        if s[i] == b'.' {
            e = i;
        }
    }
    &s[..e]
}

/// `modOfFilePath.removeExts s i e` (private): `s` up to `e`, moved to each `.` met going back from
/// `i`, until a path separator or the start.
#[lean_obj::lean_export("_private.Lake.Util.FilePath.0.Lake.modOfFilePath.removeExts", boxed)]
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
            Some(c) if is_sep_char(c, cfg!(windows)) => return extract(e),
            Some('.') => (i, e) = (j, j),
            _ => i = j,
        }
    }
}

fn mod_components_for(path: &[u8], windows: bool) -> Vec<&[u8]> {
    let p = remove_exts_for(path, windows);
    let p = if p.last().is_some_and(|&b| is_sep_byte(b, windows)) {
        &p[..p.len() - 1]
    } else {
        p
    };
    p.split(|&c| is_sep_byte(c, windows)).collect()
}

/// The components of `modOfFilePath path`: extensions removed, one trailing separator dropped,
/// split at path separators (empty components kept).
pub fn mod_components(path: &[u8]) -> Vec<&[u8]> {
    mod_components_for(path, cfg!(windows))
}

/// `Lake.modOfFilePath`: each component a string component (`Name.str`), from the root.
#[lean_obj::lean_export("Lake.modOfFilePath")]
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
        assert_eq!(join_relative_for(b"a", b"b", false), Some(b"a/b".to_vec()));
        assert_eq!(join_relative_for(b"a", b"b", true), Some(br"a\b".to_vec()));
        assert_eq!(join_relative(b".", b"b"), None);
        assert_eq!(join_relative(b"a", b"/b"), None);
        // spec 035 FR11: Windows drive-letter paths are absolute in `joinRelative`, `mkRelPathString`
        // normalizes backslashes, and `modOfFilePath` splits on `\`.
        assert_eq!(join_relative_for(br"D:\ws", br"D:\ws\src", true), None);
        assert_eq!(join_relative_for(br"D:\ws", br"\abs", true), None);
        assert_eq!(
            join_relative_for(br"D:\ws", br"src\Init.lean", true),
            Some(br"D:\ws\src\Init.lean".to_vec())
        );
        assert_eq!(
            mk_rel_path_string_for(r"Init\Data\Nat.lean", true).as_deref(),
            Some("Init/Data/Nat.lean")
        );
        assert_eq!(
            mod_components_for(br"Init\Data\Nat.lean", true),
            vec![&b"Init"[..], &b"Data"[..], &b"Nat"[..]]
        );
    }
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

lean_obj::import! {
    pap fn join_relative_pap() -> lean_obj::closure::Closure = "l_Lake_joinRelative" / 2;
    pap fn to_json_pap() -> lean_obj::closure::Closure = "l_Lake_instToJsonFilePath__lake___lam__0" / 1;
}

/// `Lake.instDivFilePath_lake` and `Lake.instHDivFilePathString_lake`: `⟨joinRelative⟩`.
#[lean_obj::lean_export("Lake.instHDivFilePathString_lake", module = "Lake.Util.FilePath")]
#[lean_obj::lean_export("Lake.instDivFilePath_lake", module = "Lake.Util.FilePath")]
pub fn inst_div_file_path() -> lean_obj::Obj {
    lean_obj::Value::into_obj(join_relative_pap())
}

/// `Lake.instToJsonFilePath_lake`: `⟨(toJson ·.toString)⟩`.
#[lean_obj::lean_export("Lake.instToJsonFilePath_lake", module = "Lake.Util.FilePath")]
pub fn inst_to_json_file_path() -> lean_obj::Obj {
    lean_obj::Value::into_obj(to_json_pap())
}

/// `Lake.instToJsonFilePath_lake._lam_0`: `toJson (mkRelPathString p)`.
#[lean_obj::lean_export("Lake.instToJsonFilePath_lake._lam_0")]
pub fn inst_to_json_file_path_lam_0(p: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value;
    let s = mk_rel_path_string(lean_types::init::system::file_path::FilePath::from_obj(p));
    lean_obj::Obj::new_ctor(3, [s.into_obj()], 0).finish()
}
