//! Port of Lake's `Lake.Util.FilePath` (`src/lake/Lake/Util/FilePath.lean`): relative paths,
//! joining, and module names from file paths.
//!
//! A `FilePath` is represented by its `String`. The port implements the non-Windows platform
//! (`/` the only separator, `FilePath.normalize` the identity), which is the one slean targets.
//! Lake code is not under a heartbeat budget.

use slean_leanobj::crosscheck::Shape;
use slean_leanobj::port;
use slean_leanobj::statics::SyncPtr;
use slean_rt::lean::*;

const MODULE: &str = "Lake.Util.FilePath";

type Obj = *mut lean_object;
type F1 = unsafe extern "C" fn(Obj) -> Obj;
type F2 = unsafe extern "C" fn(Obj, Obj) -> Obj;

#[cfg(windows)]
compile_error!("Lake.Util.FilePath's port implements the non-Windows path rules only");

unsafe extern "C" {
    fn l_Lean_Name_str___override(p: Obj, s: Obj) -> Obj;
}

unsafe fn bytes<'a>(s: Obj) -> &'a [u8] {
    unsafe { std::slice::from_raw_parts(lean_string_cstr(s), lean_string_size(s) - 1) }
}

unsafe fn mk(s: &[u8]) -> Obj {
    unsafe { lean_mk_string_from_bytes(s.as_ptr().cast(), s.len()) }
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

/// # Safety
/// Called by Lean with a borrowed root and an owned path.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_relPathFrom(root: Obj, path: Obj) -> Obj {
    const SYM: &str = "l_Lake_relPathFrom";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F2>(SYM)(root, path) };
    }
    port::object(
        MODULE,
        "Lake.relPathFrom",
        Shape::Full,
        &[path],
        || unsafe {
            match rel_path_from(bytes(root), bytes(path)) {
                Some(rel) => {
                    let r = mk(rel);
                    lean_dec(path);
                    r
                }
                None => path,
            }
        },
        || unsafe { port::original::<F2>(SYM)(root, path) },
    )
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_relPathFrom___boxed(root: Obj, path: Obj) -> Obj {
    unsafe {
        let r = l_Lake_relPathFrom(root, path);
        lean_dec(root);
        r
    }
}

/// `mkRelPathString path`: the path itself (separators are already `/`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_mkRelPathString(path: Obj) -> Obj {
    path
}

/// `joinRelative a b`: the other path when either is `.`, else `FilePath.join a b` (`b` when it
/// is absolute, else `a/b`).
pub fn join_relative(a: &[u8], b: &[u8]) -> Option<Vec<u8>> {
    if b == b"." || a == b"." || b.first() == Some(&b'/') {
        return None;
    }
    Some([a, b"/", b].concat())
}

/// # Safety
/// Called by Lean with owned paths.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_joinRelative(a: Obj, b: Obj) -> Obj {
    const SYM: &str = "l_Lake_joinRelative";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F2>(SYM)(a, b) };
    }
    port::object(
        MODULE,
        "Lake.joinRelative",
        Shape::Full,
        &[a, b],
        || unsafe {
            let (ab, bb) = (bytes(a), bytes(b));
            if bb == b"." {
                lean_dec(b);
                return a;
            }
            if ab == b"." || bb.first() == Some(&b'/') {
                lean_dec(a);
                return b;
            }
            let r = mk(&join_relative(ab, bb).unwrap());
            lean_dec(a);
            lean_dec(b);
            r
        },
        || unsafe { port::original::<F2>(SYM)(a, b) },
    )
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

/// The components of `modOfFilePath path`: extensions removed, one trailing `/` dropped, split
/// at `/` (empty components kept).
pub fn mod_components(path: &[u8]) -> Vec<&[u8]> {
    let p = remove_exts(path);
    let p = p.strip_suffix(b"/").unwrap_or(p);
    p.split(|&c| c == b'/').collect()
}

/// # Safety
/// Called by Lean with an owned path.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_modOfFilePath(path: Obj) -> Obj {
    const SYM: &str = "l_Lake_modOfFilePath";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F1>(SYM)(path) };
    }
    port::object(
        MODULE,
        "Lake.modOfFilePath",
        Shape::Full,
        &[path],
        || unsafe {
            let n = mod_components(bytes(path))
                .into_iter()
                .fold(lean_box(0), |p, c| l_Lean_Name_str___override(p, mk(c)));
            lean_dec(path);
            n
        },
        || unsafe { port::original::<F1>(SYM)(path) },
    )
}

// The scoped instances: static objects of the compiled module, shared with the original.
#[unsafe(no_mangle)]
pub static mut l_Lake_instToJsonFilePath__lake: SyncPtr = SyncPtr::boxed(0);
#[unsafe(no_mangle)]
pub static mut l_Lake_instDivFilePath__lake: SyncPtr = SyncPtr::boxed(0);
#[unsafe(no_mangle)]
pub static mut l_Lake_instHDivFilePathString__lake: SyncPtr = SyncPtr::boxed(0);

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lake_Util_FilePath, meta_initialize_Lake_Util_FilePath, initialize_Lake_Util_FilePath;
    imports: [
        Lean_Data_Json: runtime_initialize_Lean_Data_Json, initialize_Lean_Data_Json,
        Init_Data_String_TakeDrop: runtime_initialize_Init_Data_String_TakeDrop, initialize_Init_Data_String_TakeDrop,
        Init_Data_String_Modify: runtime_initialize_Init_Data_String_Modify, initialize_Init_Data_String_Modify,
        Init_System_Platform: runtime_initialize_Init_System_Platform, initialize_Init_System_Platform,
    ];
    globals: [];
    aliases: [l_Lake_instToJsonFilePath__lake, l_Lake_instDivFilePath__lake, l_Lake_instHDivFilePathString__lake];
    runtime: |_| {
        port::without_heartbeat_budget(MODULE);
        None
    };
    meta: |_| None;
}

/// Every entry point of the port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lake_relPathFrom as *const (),
        l_Lake_relPathFrom___boxed as *const (),
        l_Lake_mkRelPathString as *const (),
        l_Lake_joinRelative as *const (),
        l_Lake_modOfFilePath as *const (),
        &raw const l_Lake_instToJsonFilePath__lake as *const (),
        &raw const l_Lake_instDivFilePath__lake as *const (),
        &raw const l_Lake_instHDivFilePathString__lake as *const (),
        runtime_initialize_Lake_Util_FilePath as *const (),
        meta_initialize_Lake_Util_FilePath as *const (),
        initialize_Lake_Util_FilePath as *const (),
    ]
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
