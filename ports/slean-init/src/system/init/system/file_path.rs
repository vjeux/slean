//! `Init.System.FilePath` (src/Init/System/FilePath.lean): paths as strings, with the platform's
//! separators. The functions follow Rust's `std::path::Path` names and Lean's semantics, which they
//! port on the path's bytes (separators and `.` are ASCII).

use lean_obj::{LString, Nat};
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::{Option, OptionApi as _};
use slean_base::utf8;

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
/// one `:` (`String.front` of the empty string is `'A'`, no separator). (Asked of its bytes: where they are no text, the
/// first one alone says how many the first character has, spec 010 FR84.)
fn is_absolute_str(s: &LString) -> bool {
    let s = s.as_bytes();
    s.first().is_some_and(|&first| {
        is_sep(first.into())
            || (is_windows() && s.get(utf8::width(first)).is_some_and(|c| *c == b':'))
    })
}

/// `System.FilePath.isAbsolute p`.
#[lean_obj::lean_export("System.FilePath.isAbsolute", boxed)]
pub fn is_absolute(p: FilePath) -> bool {
    is_absolute_str(p.to_string())
}

/// `System.FilePath.isRelative p`: `!p.isAbsolute`.
#[lean_obj::lean_export("System.FilePath.isRelative", boxed)]
pub fn is_relative(p: FilePath) -> bool {
    !is_absolute(p)
}

/// The part of `s` from byte `b` to byte `e` as `String.extract` gives it (`String.Slice.copy`): the bytes as they are.
fn copied(s: &LString, b: usize, e: usize) -> LString {
    slean_rt::string::utf8_extract_fast(s, &Nat::small(b), &Nat::small(e))
}

/// The same as `String.Pos.Raw.extract` gives it: nothing where no character begins at `b`, and all to the end where none begins at `e`.
fn extracted(s: &LString, b: usize, e: usize) -> LString {
    slean_rt::string::utf8_extract(s, &Nat::small(b), &Nat::small(e))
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
fn join_str(p: LString, sub: &LString) -> LString {
    p.push(if is_windows() { '\\' } else { '/' })
        .append_string(sub)
}

/// `System.FilePath.join p sub` (`p / sub`): `sub` when it is absolute, else `p`, the separator
/// and `sub`.
#[lean_obj::lean_export("System.FilePath.join")]
pub fn join(p: FilePath, sub: FilePath) -> FilePath {
    if is_absolute_str(sub.to_string()) {
        sub
    } else {
        FilePath::mk(join_str(p.to_string().clone(), sub.to_string()))
    }
}

/// Where the parent of a path ends in the path's string.
fn parent_end(path: &LString) -> std::option::Option<usize> {
    let s = path.as_str();
    let last = pos_of_last_sep(s);
    if is_absolute_str(path) {
        let after = after_root_directory(s);
        if after == s.len() {
            // a root directory
            return None;
        }
        if last.map(|i| i + 1) == Some(after) {
            // a direct child of the root (a separator is one byte)
            return Some(after);
        }
    }
    last
}

/// `System.FilePath.parent p`: `none` for a root directory (or a drive's root).
#[lean_obj::lean_export("System.FilePath.parent")]
pub fn parent(p: FilePath) -> Option<FilePath> {
    let s = p.to_string();
    let end = parent_end(s);
    Option::from_option(end.map(|e| FilePath::mk(copied(s, 0, e))))
}

/// `p` without the separators at its end, but for a root directory's.
pub fn without_end_separators(p: &FilePath) -> FilePath {
    let s = p.to_string();
    let text = s.as_str();
    let root = match is_absolute_str(s) {
        true => after_root_directory(text),
        false => 0,
    };
    let end = text.trim_end_matches(is_sep).len().max(root);
    FilePath::mk(s.part(0, end))
}

/// The path's last component, unless it is empty, `.` or `..`.
fn name_of(s: &LString) -> std::option::Option<LString> {
    let name = match pos_of_last_sep(s.as_str()) {
        Some(i) => copied(s, i + 1, s.as_bytes().len()),
        None => s.clone(),
    };
    (!matches!(name.as_bytes(), b"" | b"." | b"..")).then_some(name)
}

/// `System.FilePath.fileName p`: the last component, unless it is empty, `.` or `..`.
#[lean_obj::lean_export("System.FilePath.fileName")]
pub fn file_name(p: FilePath) -> Option<LString> {
    Option::from_option(name_of(p.to_string()))
}

/// Where the last extension of the file name `name` begins, with its `.` (a leading one is none).
fn ext_start(name: &LString) -> std::option::Option<usize> {
    name.as_str().rfind('.').filter(|&i| i > 0)
}

/// The file name `name` without its last extension.
fn stem_of(name: &LString) -> LString {
    match ext_start(name) {
        Some(i) => extracted(name, 0, i),
        None => name.clone(),
    }
}

/// `System.FilePath.fileStem p`: the file name without its last extension (a leading `.` is no extension).
#[lean_obj::lean_export("System.FilePath.fileStem")]
pub fn file_stem(p: FilePath) -> Option<LString> {
    Option::from_option(name_of(p.to_string()).map(|name| stem_of(&name)))
}

/// `System.FilePath.extension p`: the file name's last extension (none for a leading `.`).
#[lean_obj::lean_export("System.FilePath.extension")]
pub fn extension(p: FilePath) -> Option<LString> {
    let of = |name: LString| {
        let end = name.as_bytes().len();
        ext_start(&name).map(|i| extracted(&name, i + 1, end))
    };
    Option::from_option(name_of(p.to_string()).and_then(of))
}

/// `System.FilePath.withFileName p fname`: `fname` in the path's parent directory, or alone.
#[lean_obj::lean_export("System.FilePath.withFileName")]
pub fn with_file_name(p: FilePath, fname: LString) -> FilePath {
    let s = p.to_string();
    FilePath::mk(match parent_end(s) {
        Some(e) if !is_absolute_str(&fname) => join_str(copied(s, 0, e), &fname),
        _ => fname,
    })
}

/// The path with the file name `name`, and `ext` after a `.` behind it unless that's empty.
fn with_name_and_extension(p: FilePath, name: LString, ext: &LString) -> FilePath {
    let name = match ext.as_bytes().is_empty() {
        true => name,
        false => name.push('.').append_string(ext),
    };
    with_file_name(p, name)
}

/// `System.FilePath.addExtension p ext`: `ext` appended to the file name after a `.` (nothing
/// when `ext` is empty), the path unchanged when it has no file name.
#[lean_obj::lean_export("System.FilePath.addExtension", boxed)]
pub fn add_extension(p: FilePath, ext: &LString) -> FilePath {
    match name_of(p.to_string()) {
        Some(name) => with_name_and_extension(p, name, ext),
        None => p,
    }
}

/// `System.FilePath.withExtension p ext`: the file name's last extension replaced by `ext` (or
/// removed when `ext` is empty), the path unchanged when it has no file name.
#[lean_obj::lean_export("System.FilePath.withExtension", boxed)]
pub fn with_extension(p: FilePath, ext: &LString) -> FilePath {
    match name_of(p.to_string()) {
        Some(name) => with_name_and_extension(p, stem_of(&name), ext),
        None => p,
    }
}

/// `System.FilePath.normalize p`: on Windows a lowercase drive letter made uppercase and `/` made
/// `\`; elsewhere (one separator) the path itself.
#[lean_obj::lean_export("System.FilePath.normalize")]
pub fn normalize(p: FilePath) -> FilePath {
    match is_windows() {
        true => FilePath::mk(windows_form(p.to_string())),
        false => p,
    }
}

/// [`normalize`] on Windows.
#[cfg(any(windows, test))]
fn windows_form(path: &LString) -> LString {
    let mut bytes = path.as_bytes().to_vec();
    if let [drive @ b'a'..=b'z', b':', ..] = &mut *bytes {
        drive.make_ascii_uppercase();
    }
    if std::str::from_utf8(&bytes).is_ok() {
        for b in bytes.iter_mut().filter(|b| **b == b'/') {
            *b = b'\\';
        }
        return LString::from_bytes(&bytes);
    }
    // spec 010 FR84: `String.map` of what is no text writes back what Lean's runtime takes for a character at each place, whose bytes can go on into
    // the zero behind the last one.
    let mut s = LString::from_bytes(&bytes);
    let mut at = 0;
    while at < s.as_bytes().len() {
        let with_zero = [s.as_bytes(), &[0]].concat();
        let c = utf8::decode(&with_zero, at).map_or('A' as u32, |(c, _)| c);
        let c = if c == '/' as u32 { '\\' as u32 } else { c };
        s = slean_rt::string::utf8_set(s, &Nat::small(at), c);
        at += utf8::encode(c).1;
    }
    s
}

#[cfg(not(any(windows, test)))]
fn windows_form(path: &LString) -> LString {
    path.clone()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The documented examples of Init/System/FilePath.lean (POSIX separators).
    #[cfg(unix)]
    #[test]
    fn paths_split_as_lean_splits_them() {
        let path = |p: &str| FilePath::mk(LString::new(p));
        let of = |o: Option<LString>| o.get().map(|s| s.as_str().to_string());
        let stem = |p| of(file_stem(path(p)));
        assert_eq!(stem("app.exe").as_deref(), Some("app"));
        assert_eq!(stem("file.tar.gz").as_deref(), Some("file.tar"));
        assert_eq!(stem("files/"), None);
        assert_eq!(stem("files/picture.jpg").as_deref(), Some("picture"));
        assert_eq!(stem(".bashrc").as_deref(), Some(".bashrc"));
        let name = |p| of(file_name(path(p)));
        assert_eq!(name("a/b/.."), None);
        assert_eq!(name("a/b/."), None);
        assert_eq!(name("/"), None);
        assert_eq!(name("c").as_deref(), Some("c"));
        let text = |p: &FilePath| p.to_string().as_str().to_string();
        let up = |p| parent(path(p)).get().map(text);
        assert_eq!(up("/"), None);
        assert_eq!(up("/a").as_deref(), Some("/"));
        assert_eq!(up("/a/b").as_deref(), Some("/a"));
        assert_eq!(up("a/b").as_deref(), Some("a"));
        assert_eq!(up("a"), None);
        assert_eq!(up(""), None);
        assert_eq!(text(&join(path("a"), path("b"))), "a/b");
        let with = |p, name| text(&with_file_name(path(p), LString::new(name)));
        assert_eq!(
            with("files/picture.jpeg", "picture.jpg"),
            "files/picture.jpg"
        );
        assert_eq!(with("files", "files.zip"), "files.zip");
        let ext = |p| text(&with_extension(path(p), &LString::new("x")));
        assert_eq!(ext("a.b/c.d.e"), "a.b/c.d.x");
        assert_eq!(ext("a.b/.c"), "a.b/.c.x");
        assert_eq!(
            text(&add_extension(path("a.b/c"), &LString::new(""))),
            "a.b/c"
        );
        let absolute = |p: &str| is_absolute_str(&LString::new(p));
        assert!(absolute("/x") && !absolute("x") && !absolute(""));
        assert_eq!(after_root_directory("/"), 1);
        assert_eq!(after_root_directory("ab"), 2);
    }

    /// spec 010 FR84, spec 035 FR11: a path's normal form on Windows, as official Lean 4.36.0 gave it there (in wine), also where its bytes are no text.
    #[test]
    fn a_path_s_normal_form_on_windows() {
        let form = |bytes: &[u8]| {
            windows_form(&LString::from_bytes(bytes))
                .as_bytes()
                .to_vec()
        };
        for (path, is) in [
            ("", ""),
            ("a/b\\c", "a\\b\\c"),
            ("c:/a/B", "C:\\a\\B"),
            ("c/a", "c\\a"),
            ("é:/ℝ", "é:\\ℝ"),
        ] {
            assert_eq!(form(path.as_bytes()), is.as_bytes());
        }
        for (path, is) in [
            (
                &[47, 255, 226, 194, 226, 195][..],
                &[92, 255, 226, 130, 162, 195, 128][..],
            ),
            (&[195, 130, 226, 122], &[195, 130, 226, 186, 128]),
            (&[192, 237, 58, 130, 226], &[65, 58, 130, 65]),
            (
                &[244, 195, 159, 92, 46, 255, 191],
                &[244, 131, 159, 156, 46, 255, 191],
            ),
            (
                &[143, 58, 224, 255, 65, 245, 144, 240],
                &[143, 58, 224, 191, 129, 65],
            ),
            (
                &[239, 244, 160, 224, 143, 226, 244, 46],
                &[239, 180, 160, 65, 65],
            ),
            (&[122, 47, 244, 191, 226], &[122, 92, 65]),
            (&[47, 244, 192, 122, 97], &[92, 244, 128, 186, 161]),
            (
                &[58, 47, 245, 191, 191, 92, 194, 46],
                &[58, 92, 65, 194, 174],
            ),
        ] {
            assert_eq!(form(path), is, "{path:?}");
        }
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

/// `Option Char`'s `==` as `isAbsolute` specializes it (`Option.instBEq.beq._at_.
/// System.FilePath.isAbsolute.spec_1`): equal when both `none` or both `some` of one character.
#[lean_obj::lean_export("Option.instBEq.beq._at_.System.FilePath.isAbsolute.spec_1", boxed)]
pub fn option_char_beq_spec(x: &lean_obj::Obj, y: &lean_obj::Obj) -> u8 {
    let v = |o: &lean_obj::Obj| o.ctor().map(|c| c.field(0).unbox());
    (v(x) == v(y)) as u8
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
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
