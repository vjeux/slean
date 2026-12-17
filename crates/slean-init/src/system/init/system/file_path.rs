//! `Init.System.FilePath` (src/Init/System/FilePath.lean): paths as strings, with the platform's
//! separators. The functions follow Rust's `std::path::Path` names and Lean's semantics, which they
//! port on the path's bytes (separators and `.` are ASCII).

use lean_obj::LString;
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::{Option, OptionApi as _};

/// `System.Platform.isWindows`, as the runtime answers it.
fn is_windows() -> bool {
    cfg!(windows)
}

/// `System.FilePath.pathSeparator` (a constant): `'\\'` on Windows, else `'/'`.
#[lean_obj::lean_export("System.FilePath.pathSeparator", module = "Init.System.FilePath")]
pub fn path_separator() -> u32 {
    if is_windows() {
        '\\' as u32
    } else {
        '/' as u32
    }
}

/// `System.FilePath.pathSeparators` (a constant): `['\\', '/']` on Windows, else `['/']` (characters
/// boxed).
#[lean_obj::lean_export("System.FilePath.pathSeparators", module = "Init.System.FilePath")]
pub fn path_separators() -> lean_types::List<lean_obj::Obj> {
    use lean_types::ListApi as _;
    let seps: &[char] = if is_windows() { &['\\', '/'] } else { &['/'] };
    lean_types::List::from_vec(
        seps.iter()
            .map(|&c| lean_obj::Obj::boxed(c as usize))
            .collect(),
    )
}

/// Whether `c` is one of `System.FilePath.pathSeparators` (`['\\', '/']` on Windows, else
/// `['/']`).
fn is_sep(c: char) -> bool {
    c == '/' || (is_windows() && c == '\\')
}

/// `System.FilePath.extSeparator` (a constant): `'.'`.
#[lean_obj::lean_export("System.FilePath.extSeparator", module = "Init.System.FilePath")]
pub fn ext_separator() -> u32 {
    '.' as u32
}

/// `System.FilePath.exeExtension` (a constant): `"exe"` on Windows, else `""`.
#[lean_obj::lean_export("System.FilePath.exeExtension", module = "Init.System.FilePath")]
pub fn exe_extension() -> LString {
    LString::new(if is_windows() { "exe" } else { "" })
}

/// `isAbsolute` on a path's string: its first character a separator, or on Windows its second
/// one `:` (`String.front` of the empty string is `'A'`, no separator).
fn is_absolute_str(s: &str) -> bool {
    s.chars().next().is_some_and(is_sep) || (is_windows() && s.chars().nth(1) == Some(':'))
}

/// `System.FilePath.isAbsolute p`.
#[lean_obj::lean_export("System.FilePath.isAbsolute", boxed)]
pub fn is_absolute(p: FilePath) -> bool {
    is_absolute_str(p.to_string().as_str())
}

/// `System.FilePath.isRelative p`: `!p.isAbsolute`.
#[lean_obj::lean_export("System.FilePath.isRelative", boxed)]
pub fn is_relative(p: FilePath) -> bool {
    !is_absolute(p)
}

/// `posOfLastSep p` (private): the byte position of the path's last separator.
fn pos_of_last_sep(s: &str) -> std::option::Option<usize> {
    s.char_indices()
        .rev()
        .find(|&(_, c)| is_sep(c))
        .map(|(i, _)| i)
}

/// `afterRootDirectory p` (private): after the first character when it is a separator, else after
/// the first three (`C:\`), stopping at the end.
fn after_root_directory(s: &str) -> usize {
    let n = if s.chars().next().is_some_and(is_sep) {
        1
    } else {
        3
    };
    s.char_indices().nth(n).map_or(s.len(), |(i, _)| i)
}

/// `p.join sub` on strings.
fn join_str(p: &str, sub: &str) -> String {
    let sep = if is_windows() { '\\' } else { '/' };
    format!("{p}{sep}{sub}")
}

/// `System.FilePath.join p sub` (`p / sub`): `sub` when it is absolute, else `p`, the separator
/// and `sub`.
#[lean_obj::lean_export("System.FilePath.join")]
pub fn join(p: FilePath, sub: FilePath) -> FilePath {
    if is_absolute_str(sub.to_string().as_str()) {
        sub
    } else {
        FilePath::mk(LString::new(&join_str(
            p.to_string().as_str(),
            sub.to_string().as_str(),
        )))
    }
}

/// `parent` on a path's string.
fn parent_str(s: &str) -> std::option::Option<&str> {
    let extract = || pos_of_last_sep(s).map(|i| &s[..i]);
    if is_absolute_str(s) {
        let after = after_root_directory(s);
        if after == s.len() {
            // a root directory
            None
        } else if pos_of_last_sep(s).map(|i| i + 1) == Some(after) {
            // a direct child of the root (a separator is one byte)
            Some(&s[..after])
        } else {
            extract()
        }
    } else {
        extract()
    }
}

/// `System.FilePath.parent p`: `none` for a root directory (or a drive's root).
#[lean_obj::lean_export("System.FilePath.parent")]
pub fn parent(p: FilePath) -> Option<FilePath> {
    match parent_str(p.to_string().as_str()) {
        Some(q) => Option::some(FilePath::mk(LString::new(q))),
        None => Option::none(),
    }
}

/// `fileName` on a path's string.
fn file_name_str(s: &str) -> std::option::Option<&str> {
    let last = match pos_of_last_sep(s) {
        Some(i) => &s[i + 1..],
        None => s,
    };
    if last.is_empty() || last == "." || last == ".." {
        None
    } else {
        Some(last)
    }
}

/// `System.FilePath.fileName p`: the last component, unless it is empty, `.` or `..`.
#[lean_obj::lean_export("System.FilePath.fileName")]
pub fn file_name(p: FilePath) -> Option<LString> {
    match file_name_str(p.to_string().as_str()) {
        Some(f) => Option::some(LString::new(f)),
        None => Option::none(),
    }
}

/// `fileStem` on a path's string: the file name without its last extension (a leading `.` is no
/// extension).
fn file_stem_str(s: &str) -> std::option::Option<&str> {
    file_name_str(s).map(|f| match f.rfind('.') {
        Some(0) | None => f,
        Some(i) => &f[..i],
    })
}

/// `System.FilePath.fileStem p`.
#[lean_obj::lean_export("System.FilePath.fileStem")]
pub fn file_stem(p: FilePath) -> Option<LString> {
    match file_stem_str(p.to_string().as_str()) {
        Some(f) => Option::some(LString::new(f)),
        None => Option::none(),
    }
}

/// `System.FilePath.extension p`: the file name's last extension (none for a leading `.`).
#[lean_obj::lean_export("System.FilePath.extension")]
pub fn extension(p: FilePath) -> Option<LString> {
    let ext = file_name_str(p.to_string().as_str()).and_then(|f| match f.rfind('.') {
        Some(0) | None => None,
        Some(i) => Some(&f[i + 1..]),
    });
    match ext {
        Some(e) => Option::some(LString::new(e)),
        None => Option::none(),
    }
}

/// `withFileName` on a path's string: `fname` in the path's parent directory, or alone.
fn with_file_name_str(s: &str, fname: &str) -> String {
    match parent_str(s) {
        None => fname.to_string(),
        Some(_) if is_absolute_str(fname) => fname.to_string(),
        Some(q) => join_str(q, fname),
    }
}

/// `System.FilePath.withFileName p fname`.
#[lean_obj::lean_export("System.FilePath.withFileName")]
pub fn with_file_name(p: FilePath, fname: LString) -> FilePath {
    let s = p.to_string().as_str();
    if parent_str(s).is_none() {
        return FilePath::mk(fname);
    }
    FilePath::mk(LString::new(&with_file_name_str(s, fname.as_str())))
}

/// `System.FilePath.addExtension p ext`: `ext` appended to the file name after a `.` (nothing
/// when `ext` is empty), the path unchanged when it has no file name.
#[lean_obj::lean_export("System.FilePath.addExtension", boxed)]
pub fn add_extension(p: FilePath, ext: &LString) -> FilePath {
    let s = p.to_string().as_str();
    let Some(fname) = file_name_str(s) else {
        return p;
    };
    let ext = ext.as_str();
    let name = if ext.is_empty() {
        fname.to_string()
    } else {
        format!("{fname}.{ext}")
    };
    FilePath::mk(LString::new(&with_file_name_str(s, &name)))
}

/// `System.FilePath.withExtension p ext`: the file name's last extension replaced by `ext` (or
/// removed when `ext` is empty), the path unchanged when it has no file name.
#[lean_obj::lean_export("System.FilePath.withExtension", boxed)]
pub fn with_extension(p: FilePath, ext: &LString) -> FilePath {
    let s = p.to_string().as_str();
    let Some(stem) = file_stem_str(s) else {
        return p;
    };
    let ext = ext.as_str();
    let name = if ext.is_empty() {
        stem.to_string()
    } else {
        format!("{stem}.{ext}")
    };
    FilePath::mk(LString::new(&with_file_name_str(s, &name)))
}

/// `System.FilePath.normalize p`: on Windows a lowercase drive letter made uppercase and `/` made
/// `\`; elsewhere (one separator) the path itself.
#[lean_obj::lean_export("System.FilePath.normalize")]
pub fn normalize(p: FilePath) -> FilePath {
    if !is_windows() {
        return p;
    }
    let s = p.to_string().as_str();
    let mut chars: Vec<char> = s.chars().collect();
    if chars.len() >= 2 && chars[1] == ':' && chars[0].is_ascii_lowercase() {
        chars[0] = chars[0].to_ascii_uppercase();
    }
    let out: String = chars
        .into_iter()
        .map(|c| if is_sep(c) { '\\' } else { c })
        .collect();
    FilePath::mk(LString::new(&out))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The documented examples of Init/System/FilePath.lean (POSIX separators).
    #[cfg(unix)]
    #[test]
    fn paths_split_as_lean_splits_them() {
        assert_eq!(file_stem_str("app.exe"), Some("app"));
        assert_eq!(file_stem_str("file.tar.gz"), Some("file.tar"));
        assert_eq!(file_stem_str("files/"), None);
        assert_eq!(file_stem_str("files/picture.jpg"), Some("picture"));
        assert_eq!(file_stem_str(".bashrc"), Some(".bashrc"));
        assert_eq!(file_name_str("a/b/.."), None);
        assert_eq!(file_name_str("a/b/."), None);
        assert_eq!(file_name_str("/"), None);
        assert_eq!(file_name_str("c"), Some("c"));
        assert_eq!(parent_str("/"), None);
        assert_eq!(parent_str("/a"), Some("/"));
        assert_eq!(parent_str("/a/b"), Some("/a"));
        assert_eq!(parent_str("a/b"), Some("a"));
        assert_eq!(parent_str("a"), None);
        assert_eq!(parent_str(""), None);
        assert_eq!(join_str("a", "b"), "a/b");
        assert_eq!(
            with_file_name_str("files/picture.jpeg", "picture.jpg"),
            "files/picture.jpg"
        );
        assert_eq!(with_file_name_str("files", "files.zip"), "files.zip");
        assert!(is_absolute_str("/x") && !is_absolute_str("x") && !is_absolute_str(""));
        assert_eq!(after_root_directory("/"), 1);
        assert_eq!(after_root_directory("ab"), 2);
    }
}

// ---- `FilePath`'s instance lambdas (Init/System/FilePath.lean; a `FilePath` is its `toString`),
// ported for a pure-Rust link (spec 002 FR28; frontend, at the coordinator's request). ----

/// `instance : Coe String FilePath := ⟨FilePath.mk⟩` (`_lam_0`): the string itself.
#[lean_obj::lean_export("System.instCoeStringFilePath._lam_0", boxed)]
pub fn inst_coe_string_file_path_lam(s: &lean_obj::Obj) -> lean_obj::Obj {
    s.clone()
}

/// `instance : ToString FilePath := ⟨fun p => p.toString⟩` (`_lam_0`).
#[lean_obj::lean_export("System.instToStringFilePath._lam_0", boxed)]
pub fn inst_to_string_file_path_lam(p: &lean_obj::Obj) -> lean_obj::Obj {
    p.clone()
}

/// `instance : Repr FilePath` (`_lam_0`): `Repr.addAppParen ("FilePath.mk " ++ repr p.toString)
/// prec`.
#[lean_obj::lean_export("System.instReprFilePath._lam_0", boxed)]
pub fn inst_repr_file_path_lam(p: lean_obj::Obj, prec: &lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    let q = crate::core_data::init::data::repr::string_quote(LString::from_obj(p));
    let f = Format::append(Format::text(LString::new("FilePath.mk ")), Format::text(q));
    crate::core_data::init::data::repr::repr_add_app_paren(f, lean_obj::Nat::cast_ref(prec))
        .into_obj()
}

/// `Option Char`'s `==` as `isAbsolute` specializes it (`instBEqOption.beq._at_.
/// System.FilePath.isAbsolute.spec_1`): equal when both `none` or both `some` of one character.
#[lean_obj::lean_export("instBEqOption.beq._at_.System.FilePath.isAbsolute.spec_1", boxed)]
pub fn option_char_beq_spec(x: &lean_obj::Obj, y: &lean_obj::Obj) -> u8 {
    let v = |o: &lean_obj::Obj| o.ctor().map(|c| c.field(0).unbox());
    (v(x) == v(y)) as u8
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        fn f_lean_system_platform_windows(a0: lean_obj::Obj) -> u8 = "lean_system_platform_windows";
        pap fn p_l_system_filepath_join_0() -> lean_obj::closure::Closure = "l_System_FilePath_join" / 2;
        pap fn p_l_system_instcoestringfilepath_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_System_instCoeStringFilePath___lam__0___boxed" / 1;
        pap fn p_l_system_instreprfilepath_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_System_instReprFilePath___lam__0___boxed" / 2;
        pap fn p_l_system_insttostringfilepath_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_System_instToStringFilePath___lam__0___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.FilePath.instDiv", module = "Init.System.FilePath")] pub c_l_system_filepath_instdiv "System.FilePath.instDiv" = { c_l_system_filepath_instdiv_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_system_filepath_instdiv_closed_0 "System.FilePath.instDiv._closed_0" = { obj(p_l_system_filepath_join_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.FilePath.instHDivString", module = "Init.System.FilePath")] pub c_l_system_filepath_insthdivstring "System.FilePath.instHDivString" = { c_l_system_filepath_instdiv_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.FilePath.isAbsolute._closed_0._boxed_const_1", module = "Init.System.FilePath")] pub c_l_system_filepath_isabsolute_closed_0_boxed_const_1 "System.FilePath.isAbsolute._closed_0._boxed_const_1" = { let x_1 = 58u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.FilePath.pathSeparators._closed_0._boxed_const_1", module = "Init.System.FilePath")] pub c_l_system_filepath_pathseparators_closed_0_boxed_const_1 "System.FilePath.pathSeparators._closed_0._boxed_const_1" = { let x_1 = 47u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.FilePath.pathSeparators._closed_1._boxed_const_1", module = "Init.System.FilePath")] pub c_l_system_filepath_pathseparators_closed_1_boxed_const_1 "System.FilePath.pathSeparators._closed_1._boxed_const_1" = { let x_1 = 92u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.instCoeStringFilePath", module = "Init.System.FilePath")] pub c_l_system_instcoestringfilepath "System.instCoeStringFilePath" = { obj(p_l_system_instcoestringfilepath_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.instReprFilePath", module = "Init.System.FilePath")] pub c_l_system_instreprfilepath "System.instReprFilePath" = { obj(p_l_system_instreprfilepath_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("System.instToStringFilePath", module = "Init.System.FilePath")] pub c_l_system_insttostringfilepath "System.instToStringFilePath" = { obj(p_l_system_insttostringfilepath_lam_0_boxed_0()) } }
    /// `System.SearchPath.separator`
    #[lean_obj::lean_export("System.SearchPath.separator", module = "Init.System.FilePath")]
    pub fn c_l_system_searchpath_separator() -> u32 {
        let x_1 = {
            let x_1 = {
                let x_1 = lean_obj::Obj::boxed(0);
                f_lean_system_platform_windows(x_1.clone())
            };
            x_1
        };
        match x_1 {
            0 => 58u32,
            1 => 59u32,
            _ => unreachable!("a case with no alternative for its value"),
        }
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "file_path/derived.rs"]
pub mod derived;
