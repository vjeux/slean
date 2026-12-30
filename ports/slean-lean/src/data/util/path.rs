//! Lean/Util/Path.lean: module names and file paths (`modToFilePath`, `moduleNameOfFileName`),
//! search path lookups (`SearchPath.findRootWithExt`/`findWithExt`/`findModuleWithExt`,
//! `findLean`), the search paths read from the environment, and `getBuildDir`. The path
//! operations are `System.FilePath`'s on Unix (one separator, `/`). `findOLean` and
//! `initSearchPath` (the search path and cache references),
//! `forEachModuleInDir` and `getLibDir` stay Lean's.

use lean_obj::LString;
use lean_types::List;
use lean_types::init::prelude::{Name, NameView};
use lean_types::init::system::file_path::FilePath;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::prelude::*;
use slean_base::part::Part;
use slean_base::{modname, names};

type LOption<T> = lean_types::Option<T>;

// `System.FilePath` on Unix.

const SEP: &str = if cfg!(windows) { "\\" } else { "/" };
const SEP_CHAR: char = if cfg!(windows) { '\\' } else { '/' };
const SEARCH_SEP: char = if cfg!(windows) { ';' } else { ':' };

fn is_sep(c: char) -> bool {
    if cfg!(windows) {
        c == '\\' || c == '/'
    } else {
        c == '/'
    }
}

fn is_abs(s: &str) -> bool {
    let b = s.as_bytes();
    if cfg!(windows) {
        b.first().is_some_and(|&c| c == b'\\' || c == b'/')
            || (b.len() >= 2 && b[0].is_ascii_alphabetic() && b[1] == b':')
    } else {
        b.first() == Some(&b'/')
    }
}

fn fp(s: &str) -> FilePath {
    FilePath::mk(LString::new(s))
}
/// The strings one after the other, in one allocation (start-up builds every imported module's
/// paths: `format!` was a tenth of `lean` on an empty file).
fn concat(parts: &[&str]) -> String {
    let mut s = String::with_capacity(parts.iter().map(|p| p.len()).sum());
    for p in parts {
        s.push_str(p);
    }
    s
}
/// `p / sub`: `sub` when it is absolute.
fn join(p: &str, sub: &str) -> String {
    if is_abs(sub) {
        sub.to_owned()
    } else {
        concat(&[p, SEP, sub])
    }
}
/// `FilePath.parent p`.
fn parent(s: &str) -> Option<&str> {
    let last = s.rfind(is_sep);
    if cfg!(windows) {
        let b = s.as_bytes();
        // Drive root `C:\` or `C:/` or `C:` has no parent.
        if b.len() >= 2 && b[0].is_ascii_alphabetic() && b[1] == b':' {
            if b.len() == 2 || (b.len() == 3 && is_sep(b[2] as char)) {
                return None;
            }
            if last == Some(2) {
                return Some(&s[..3]);
            }
            return last.map(|i| &s[..i]);
        }
    }
    if s.starts_with(is_sep) {
        if s.len() == 1 {
            None
        } else if last == Some(0) {
            Some(&s[..1])
        } else {
            last.map(|i| &s[..i])
        }
    } else {
        last.map(|i| &s[..i])
    }
}
/// `FilePath.fileName p`.
fn file_name(s: &str) -> Option<&str> {
    let last = match s.rfind(is_sep) {
        Some(i) => &s[i + 1..],
        None => s,
    };
    if last.is_empty() || last == "." || last == ".." {
        None
    } else {
        Some(last)
    }
}
/// `FilePath.withFileName p fname`.
fn with_file_name(s: &str, fname: &str) -> String {
    match parent(s) {
        None => fname.to_owned(),
        Some(p) => join(p, fname),
    }
}
/// `FilePath.withFileName p (name ++ "." ++ ext)` for a file name `name` (never absolute), or
/// `name` alone when `ext` is empty.
fn with_name_ext(s: &str, name: &str, ext: &str) -> String {
    if ext.is_empty() {
        return with_file_name(s, name);
    }
    match parent(s) {
        None => concat(&[name, ".", ext]),
        Some(p) => concat(&[p, SEP, name, ".", ext]),
    }
}
/// `FilePath.addExtension p ext`.
fn add_extension(s: &str, ext: &str) -> String {
    match file_name(s) {
        None => s.to_owned(),
        Some(f) => with_name_ext(s, f, ext),
    }
}
/// `FilePath.fileStem p`.
fn file_stem(s: &str) -> Option<&str> {
    file_name(s).map(|f| match f.rfind('.') {
        Some(0) | None => f,
        Some(i) => &f[..i],
    })
}
/// `FilePath.withExtension p ext`.
fn with_extension(s: &str, ext: &str) -> String {
    match file_stem(s) {
        None => s.to_owned(),
        Some(stem) => with_name_ext(s, stem, ext),
    }
}
/// `SearchPath.parse s`: split at `SearchPath.separator` (`:` on Unix, `;` on Windows), empty
/// entries kept.
fn parse_search_path(s: &str) -> Vec<FilePath> {
    s.split(SEARCH_SEP).map(fp).collect()
}

// Names.

/// `Name.getRoot n`.
pub(crate) fn get_root(n: &Name) -> Name {
    let mut n = n.clone();
    loop {
        let p = match n.view() {
            NameView::Str { pre, .. } | NameView::Num { pre, .. } => pre.clone(),
            _ => return n,
        };
        if matches!(p.view(), NameView::Anonymous) {
            return n;
        }
        n = p;
    }
}
/// The root `n` (one component) built afresh on the heap, for the root-package cache: the cache lives
/// as long as the process, longer than the regions an import's module names come from (its modules'
/// regions, which `Environment.freeRegions` unmaps), so it keeps none of their objects (spec 017
/// FR7: a module imported again after the first import's regions were freed read a cached root
/// of those regions, unmapped since).
fn heap_root(n: &Name) -> Name {
    match n.view() {
        NameView::Str { str, .. } => Name::str(Name::anonymous(), LString::new(str.as_str())),
        _ => n.clone(),
    }
}

fn root_string(m: &Name) -> LString {
    slean_init::core_data::init::data::to_string::name::name_to_string(get_root(m), false)
}
/// Lean's `panic! msg` in a declaration returning a path: the message for `decl` at `module`
/// `line:col`, then the default path `""`.
fn path_panic(module: &str, decl: &str, line: usize, col: usize, msg: &str) -> String {
    let m = slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new(module),
        &LString::new(decl),
        lean_obj::Nat::small(line),
        lean_obj::Nat::small(col),
        &LString::new(msg),
    );
    let inst = lean_types::init::prelude::Inhabited::<FilePath>::from_obj(fp("").into_obj());
    lean_types::externs::init::prelude::panic_core(&inst, m)
        .to_string()
        .as_str()
        .to_owned()
}
/// `modToFilePath.go base mod`.
fn mod_path(base: &FilePath, m: &Name) -> FilePath {
    // The components from the leaf up, then joined onto the base in one string.
    let mut parts: Vec<&LString> = Vec::new();
    let mut n = m;
    let mut path = loop {
        match n.view() {
            NameView::Anonymous => break base.to_string().as_bytes().to_vec(),
            NameView::Str { pre, str } => {
                parts.push(str);
                n = pre;
            }
            // `| Name.num _ _ => panic! "ill-formed import"` (Path.lean 52:20): `""`, which the
            // components above it extend (`A.2.B` gives `/B`); the components below it are not
            // reached.
            _ => {
                let empty = path_panic(
                    "Lean.Util.Path",
                    "_private.Lean.Util.Path.0.Lean.modToFilePath.go",
                    52,
                    20,
                    "ill-formed import",
                );
                break empty.into_bytes();
            }
        }
    };
    for p in parts.iter().rev() {
        // `acc / p`: `p` alone when it is absolute.
        if is_abs(p.as_str()) {
            path.clear();
        } else {
            path.push(SEP_CHAR as u8);
        }
        // (its own bytes, also where they're no text: spec 010 FR84)
        path.extend_from_slice(p.as_bytes());
    }
    FilePath::mk(LString::from_bytes(&path))
}

/// `modToFilePath base mod ext`.
#[lean_obj::lean_export("Lean.modToFilePath", boxed)]
pub fn mod_to_file_path(base: &FilePath, m: Name, ext: &LString) -> FilePath {
    slean_init::system::init::system::file_path::add_extension(mod_path(base, &m), ext)
}
/// Whether the search-path entry `base` has a directory `pkg` or a file `pkg.ext`, no `.olean`: what's in a pack counts as the files it
/// stands for (`slean_pack::held`).
fn dir_holds_root(base: &FilePath, pkg: &LString, ext: &LString) -> Result<bool, IoError> {
    use crate::env::fs_view::Import;
    use crate::env::pack_read::unread_package;
    use slean_pack::held::has_directory;
    // spec 044 FR8: resolve relative/empty search-path entries against the session's cwd.
    let base = base.to_string();
    let base = crate::env::fs_view::resolve_path(std::path::Path::new(base.as_str()));
    let pkg = names::Part::of_bytes(pkg.as_bytes());
    if has_directory(&Import, &base, pkg).map_err(unread_package)? {
        return Ok(true);
    }
    let mut file = base.join(modname::file_name(pkg)).into_os_string();
    if !ext.as_bytes().is_empty() {
        file.push(".");
        file.push(ext.as_str());
    }
    let file = std::path::Path::new(&file);
    Ok(crate::env::fs_view::exists(file) || slean_pack::adapter::held_part_pack(file).is_some())
}

/// The first entry of `sp` with a directory or file for `m`'s root package, as they are now.
fn find_root(sp: &List<FilePath>, ext: &LString, m: &Name) -> Result<Option<FilePath>, IoError> {
    crate::env::fs_view::now(|| find_root_seen(sp, ext, m))
}

/// [`find_root`] as the import sees them (spec 044 FR22).
fn find_root_seen(
    sp: &List<FilePath>,
    ext: &LString,
    m: &Name,
) -> Result<Option<FilePath>, IoError> {
    use crate::env::fs_view::{package, resolve_path};
    let pkg = root_string(m);
    if ext.as_str() == Part::Olean.ext() {
        let dir = |p: &FilePath| resolve_path(p.to_string().as_str().as_ref()).into_owned();
        let dirs: Vec<_> = sp.iter().map(dir).collect();
        let at = package(&dirs, names::Part::of_bytes(pkg.as_bytes()));
        let at = at.map_err(crate::env::pack_read::unread_package)?;
        return Ok(at.and_then(|at| sp.iter().nth(at).cloned()));
    }
    for entry in sp.iter() {
        if dir_holds_root(entry, &pkg, ext)? {
            return Ok(Some(entry.clone()));
        }
    }
    Ok(None)
}
/// `SearchPath.findRootWithExt sp ext mod`: the first entry with a directory or file for the
/// module's root package.
#[lean_obj::lean_export("Lean.SearchPath.findRootWithExt", io, boxed)]
pub fn find_root_with_ext(
    sp: List<FilePath>,
    ext: &LString,
    m: &Name,
) -> Result<LOption<FilePath>, IoError> {
    slean_rt::observe::outside();
    Ok(LOption::from_option(find_root(&sp, ext, m)?))
}
/// `SearchPath.findWithExt sp ext mod` (the file need not exist).
#[lean_obj::lean_export("Lean.SearchPath.findWithExt", io, boxed)]
pub fn find_with_ext(
    sp: List<FilePath>,
    ext: &LString,
    m: Name,
) -> Result<LOption<FilePath>, IoError> {
    slean_rt::observe::outside();
    match find_root(&sp, ext, &m)? {
        None => Ok(LOption::none()),
        Some(root) => Ok(LOption::some(mod_to_file_path(&root, m, ext))),
    }
}
/// `SearchPath.findModuleWithExt sp ext mod`: `findWithExt` when the file exists.
#[lean_obj::lean_export("Lean.SearchPath.findModuleWithExt", io, boxed)]
pub fn find_module_with_ext(
    sp: List<FilePath>,
    ext: &LString,
    m: Name,
) -> Result<LOption<FilePath>, IoError> {
    slean_rt::observe::outside();
    let r = find_with_ext(sp, ext, m)?;
    Ok(match r.get() {
        Some(p) if slean_init::system::init::system::io::path_exists(p) => LOption::some(p.clone()),
        _ => LOption::none(),
    })
}
/// `findLean sp mod`.
#[lean_obj::lean_export("Lean.findLean", io, boxed)]
pub fn find_lean(sp: List<FilePath>, m: Name) -> Result<FilePath, IoError> {
    let ext = LString::new("lean");
    if let Some(root) = find_root(&sp, &ext, &m)? {
        return Ok(mod_to_file_path(&root, m, &ext));
    }
    Err(unknown_prefix(&sp, &m, "lean"))
}
/// Lean's error where no entry of `sp` has the package of `m`, for the files `.ext`.
fn unknown_prefix(sp: &List<FilePath>, m: &Name, ext: &str) -> IoError {
    let pkg = root_string(m);
    let pkg = pkg.as_bytes();
    let parts: [&[u8]; 8] = [
        b"unknown module prefix '",
        pkg,
        b"'\n\nNo directory '",
        pkg,
        b"' or file '",
        pkg,
        b".",
        ext.as_bytes(),
    ];
    let mut text = parts.concat();
    text.extend_from_slice(b"' in the search path entries:\n");
    for (i, entry) in sp.iter().enumerate() {
        if i > 0 {
            text.push(b'\n');
        }
        text.extend_from_slice(entry.to_string().as_bytes());
    }
    IoError::user_error(LString::from_bytes(&text))
}
/// `addSearchPathFromEnv sp`: `LEAN_PATH`'s entries first, then `sp`.
#[lean_obj::lean_export("Lean.addSearchPathFromEnv", io, boxed)]
pub fn add_search_path_from_env(sp: List<FilePath>) -> Result<List<FilePath>, IoError> {
    let lean_path = lean_types::externs::init::system::io::get_env(&LString::new("LEAN_PATH"));
    let Some(v) = lean_path.get() else {
        return Ok(sp);
    };
    Ok(List::from_vec_onto(parse_search_path(v.as_str()), sp))
}
/// `getSrcSearchPath`: `LEAN_SRC_PATH`, then `<appDir>/../src/lean/lake` and `<appDir>/../src/lean`.
#[lean_obj::lean_export("Lean.getSrcSearchPath", io, boxed)]
pub fn get_src_search_path() -> Result<List<FilePath>, IoError> {
    let mut all = match lean_types::externs::init::system::io::get_env(&LString::new(
        "LEAN_SRC_PATH",
    ))
    .get()
    {
        Some(v) => parse_search_path(v.as_str()),
        None => Vec::new(),
    };
    let dir = slean_init::system::init::system::io::app_dir()?;
    let src = join(&join(&join(dir.to_string().as_str(), ".."), "src"), "lean");
    all.push(fp(&join(&src, "lake")));
    all.push(fp(&src));
    Ok(List::from_vec(all))
}
/// `getBuildDir`: the parent of the binary's directory.
#[lean_obj::lean_export("Lean.getBuildDir", io, boxed)]
pub fn get_build_dir() -> Result<FilePath, IoError> {
    let dir = slean_init::system::init::system::io::app_dir()?;
    match parent(dir.to_string().as_str()) {
        Some(p) => Ok(fp(p)),
        // `.get!` on a root directory (`Option.get!`, BasicAux.lean 22:14): `""`.
        None => Ok(fp(&path_panic(
            "Init.Data.Option.BasicAux",
            "Option.get!",
            22,
            14,
            "value is none",
        ))),
    }
}
/// `realPathNormalized p` (`normalize` is the identity on Unix).
#[lean_obj::lean_export("Lean.realPathNormalized", io, boxed)]
pub fn real_path_normalized(p: FilePath) -> Result<FilePath, IoError> {
    lean_types::externs::init::system::io::real_path(p)
}
fn module_name_of(fname: &FilePath, root_dir: Option<&FilePath>) -> Result<Name, IoError> {
    let fname = match lean_types::externs::init::system::io::real_path(fname.clone()) {
        Ok(f) => f,
        // spec 017 FR46: a module held natively has no `.olean` file; `findAllWithExt` lists it by
        // the `.olean` path `findOLean` resolves it to, whose directory exists.
        Err(e) => native_olean_path(fname).ok_or(e)?,
    };
    let root = match root_dir {
        Some(r) => r.clone(),
        None => lean_types::externs::init::system::io::current_dir()?,
    };
    let root = lean_types::externs::init::system::io::real_path(root)?;
    name_under(&fname, &root).ok_or_else(|| {
        let f = fname.to_string().as_str();
        let root = with_sep(&root);
        IoError::user_error(LString::new(&format!(
            "input file '{f}' must be contained in root directory ({root})"
        )))
    })
}
/// The directory `root` with a separator at its end.
fn with_sep(root: &FilePath) -> String {
    let mut root = root.to_string().as_str().to_owned();
    if !root.ends_with(is_sep) {
        root.push(SEP_CHAR);
    }
    root
}
/// The module whose file is `file` under the directory `root`, both real paths; `None`: it's not under it.
fn name_under(file: &FilePath, root: &FilePath) -> Option<Name> {
    let suffix = file.to_string().as_str().strip_prefix(&with_sep(root))?;
    let suffix = with_extension(suffix, "");
    let parts = suffix.split(is_sep);
    Some(parts.fold(Name::anonymous(), |n, c| Name::str(n, LString::new(c))))
}
/// spec 017 FR46: the real path of the `.olean` path `fname` of a module held natively (no such file,
/// its directory real), as [`find_all_with_ext`] lists it; `None` for anything else.
fn native_olean_path(fname: &FilePath) -> Option<FilePath> {
    let s = fname.to_string().as_str().to_owned();
    let (dir, file) = s.rsplit_once(is_sep)?;
    if !Part::Olean.is(file.as_ref()) || dir.is_empty() {
        return None;
    }
    let dir = lean_types::externs::init::system::io::real_path(fp(dir)).ok()?;
    Some(fp(&format!("{}{SEP}{file}", dir.to_string().as_str())))
}

/// `moduleNameOfFileName fname rootDir`: the path below the root directory (the current one by
/// default), without its extension, as a name.
#[lean_obj::lean_export("Lean.moduleNameOfFileName", io, boxed)]
pub fn module_name_of_file_name(
    fname: FilePath,
    root_dir: LOption<FilePath>,
) -> Result<Name, IoError> {
    module_name_of(&fname, root_dir.get())
}
/// `searchModuleNameOfFileName fname rootDirs`: the first root directory containing the file.
#[lean_obj::lean_export("Lean.searchModuleNameOfFileName", io, boxed)]
pub fn search_module_name_of_file_name(
    fname: FilePath,
    root_dirs: &List<FilePath>,
) -> Result<LOption<Name>, IoError> {
    for r in root_dirs.iter() {
        if let Ok(n) = module_name_of(&fname, Some(r)) {
            return Ok(LOption::some(n));
        }
    }
    Ok(LOption::none())
}
/// The modules in the search path `sp`: [`search_module_name_of_file_name`] of each file that [`find_all_with_ext`] lists for `.olean`, in
/// its order, by one question about each file and each directory. What's listed is there, and what is no link lies in its directory's real
/// path by its own name; a module that a pack holds, whose directory may be none, in that of the nearest one above that is
/// (proofs/RealPaths.lean). Asked one by one, the 2,600 modules of Lean's own library in one pack were 330,000 questions.
pub fn modules_in(sp: &List<FilePath>) -> Result<Vec<Name>, IoError> {
    use lean_types::externs::init::system::io::real_path;
    use std::collections::HashMap;
    use std::path::{Path, PathBuf};
    fn real(dir: &Path, asked: &mut HashMap<PathBuf, Option<FilePath>>) -> Option<FilePath> {
        if let Some(is) = asked.get(dir) {
            return is.clone();
        }
        let here = Some(dir).filter(|d| !d.as_os_str().is_empty());
        let here = here.unwrap_or(Path::new("."));
        let is = real_path(fp(&here.to_string_lossy())).ok();
        let is = is.or_else(|| Some(below(&real(dir.parent()?, asked)?, dir.file_name()?)));
        asked.insert(dir.to_path_buf(), is.clone());
        is
    }
    fn below(dir: &FilePath, name: &std::ffi::OsStr) -> FilePath {
        fp(&[&with_sep(dir), &*name.to_string_lossy()].concat())
    }
    // (a directory that isn't there has no file)
    let roots: Vec<FilePath> = sp
        .iter()
        .filter_map(|r| real_path(r.clone()).ok())
        .collect();
    let mut asked = HashMap::new();
    let mut modules = Vec::new();
    for file in find_all_with_ext(sp, LString::new(Part::Olean.ext()))?.iter() {
        let text = file.to_string();
        let path = Path::new(text.as_str());
        // (Lean's own `symlinkMetadata` would look for a pack that has it)
        let is = crate::env::fs_view::resolve_path(path).symlink_metadata();
        let is_link = is.is_ok_and(|m| m.is_symlink());
        let at = match (path.parent(), path.file_name()) {
            (Some(dir), Some(name)) if !is_link => {
                real(dir, &mut asked).map(|dir| below(&dir, name))
            }
            _ => real_path(file.clone()).ok(),
        };
        modules.extend(at.and_then(|at| roots.iter().find_map(|root| name_under(&at, root))));
    }
    Ok(modules)
}
/// `FilePath.addExtension p ext` on a `FilePath`.
pub fn file_path_add_extension(p: &FilePath, ext: &str) -> FilePath {
    fp(&add_extension(p.to_string().as_str(), ext))
}
/// The file `part` of the module of which `file` is another ([`Part::beside`]).
pub fn part_beside(file: &FilePath, part: Part) -> FilePath {
    let beside = part.beside(std::path::Path::new(file.to_string().as_str()));
    fp(&beside.to_string_lossy())
}

// ----- The library directory, the search path reference and `findOLean` -----

/// `Internal.isStage0 ()`: `lean_internal_is_stage0`, lean.h's inline constant `LEAN_IS_STAGE0`
/// (as in slean-rt-core), false outside a stage-0 build.
fn is_stage0(_u: lean_obj::Obj) -> bool {
    false
}

/// The search path's directories, as `searchPathRef` holds them now.
pub fn search_path_dirs() -> Vec<String> {
    List::<FilePath>::from_obj(search_path_ref().get())
        .iter()
        .map(|p| p.to_string().as_str().to_owned())
        .collect()
}

fn search_path_ref() -> lean_obj::monad::LeanRef<lean_obj::Obj> {
    lean_obj::monad::LeanRef::new(
        crate::lean_globals::lean::util::path::SEARCH_PATH_REF
            .get()
            .clone(),
    )
    .expect("searchPathRef: an IO.Ref")
}

/// In which directory this session's `findOLean` found each package so far, and on which search path (`oleanRootCacheRef`).
pub(crate) fn roots_found() -> lean_obj::Obj {
    olean_root_cache_ref().get()
}

/// It has found these from now on: what [`roots_found`] gave of a session that found all that this one has, in the same places.
pub(crate) fn finds_roots(roots: lean_obj::Obj) {
    olean_root_cache_ref().set(roots);
}

fn olean_root_cache_ref() -> lean_obj::monad::LeanRef<lean_obj::Obj> {
    lean_obj::monad::LeanRef::new(
        crate::lean_globals::lean::util::path::OLEAN_ROOT_CACHE_REF
            .get()
            .clone(),
    )
    .expect("oleanRootCacheRef: an IO.Ref")
}

/// `getLibDir leanSysroot`: `<sysroot>/lib/lean` (`<sysroot>/../stage1/lib/lean` for a stage0
/// executable).
#[lean_obj::lean_export("Lean.getLibDir", io, boxed)]
pub fn get_lib_dir(sysroot: FilePath) -> Result<FilePath, IoError> {
    let mut build_dir = sysroot.to_string().as_str().to_owned();
    if is_stage0(lean_obj::Obj::boxed(0)) {
        build_dir = join(&join(&build_dir, ".."), "stage1");
    }
    Ok(fp(&join(&join(&build_dir, "lib"), "lean")))
}

/// `getBuiltinSearchPath leanSysroot`: `[← getLibDir leanSysroot]`.
#[lean_obj::lean_export("Lean.getBuiltinSearchPath", io, boxed)]
pub fn get_builtin_search_path(sysroot: FilePath) -> Result<List<FilePath>, IoError> {
    Ok(List::from_vec(vec![get_lib_dir(sysroot)?]))
}

/// `initSearchPath leanSysroot sp`: `sp`, then `LEAN_PATH`'s entries, then the builtin path.
#[lean_obj::lean_export("Lean.initSearchPath", io, boxed, types(ret = "()"))]
pub fn init_search_path(sysroot: FilePath, sp: List<FilePath>) -> Result<lean_obj::Obj, IoError> {
    let rest = add_search_path_from_env(get_builtin_search_path(sysroot)?)?;
    let all = List::from_vec_onto(sp.iter().cloned().collect(), rest);
    search_path_ref().set(all.into_obj());
    Ok(lean_obj::Obj::boxed(0))
}

/// `initSearchPathInternal` (private, `lean_init_search_path`): from `getBuildDir`.
#[lean_obj::lean_export(
    "_private.Lean.Util.Path.0.Lean.initSearchPathInternal",
    symbol = "lean_init_search_path",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_search_path_internal() -> Result<lean_obj::Obj, IoError> {
    init_search_path(get_build_dir()?, List::nil())
}

fn search_path_eq(a: &List<FilePath>, b: &List<FilePath>) -> bool {
    let (mut a, mut b) = (a.iter(), b.iter());
    loop {
        match (a.next(), b.next()) {
            (None, None) => return true,
            (Some(x), Some(y)) if x.to_string().as_bytes() == y.to_string().as_bytes() => {}
            _ => return false,
        }
    }
}

/// `findOLean mod`: through the root-package cache (`oleanRootCacheRef`), valid while the search
/// path is the one it was resolved against.
#[lean_obj::lean_export("Lean.findOLean", io, boxed)]
pub fn find_olean(m: Name) -> Result<FilePath, IoError> {
    slean_rt::observe::outside();
    crate::env::fs_view::now(|| find_olean_own(m))
}

/// [`find_olean`], for slean's own code: Lean code that asks reaches outside itself (spec 043 FR3), and
/// an import reads the toolchain's files or tells of itself ([`crate::env::module_data::import_modules`]).
/// It sees the files as its import does (spec 044 FR22).
pub(crate) fn find_olean_own(m: Name) -> Result<FilePath, IoError> {
    let sp = List::<FilePath>::from_obj(search_path_ref().get());
    let ext = LString::new(Part::Olean.ext());
    {
        use lean_types::{Prod, ProdApi};
        type Cache = List<Prod<Name, FilePath>>;
        let pkg = get_root(&m);
        let cached = Prod::<List<FilePath>, Cache>::from_obj(olean_root_cache_ref().get());
        let cache: Cache = if search_path_eq(cached.fst(), &sp) {
            cached.snd().clone()
        } else {
            List::nil()
        };
        if let Some(e) = cache.iter().find(|e| *e.fst() == pkg) {
            return Ok(mod_to_file_path(e.snd(), m, &ext));
        }
        let root = root_on(&sp, &m)?;
        let entry = Prod::new(heap_root(&pkg), root.clone());
        let cache = List::cons(entry, cache);
        olean_root_cache_ref().set(Prod::new(sp, cache).into_obj());
        Ok(mod_to_file_path(&root, m, &ext))
    }
}

/// [`find_olean_own`] with the search path `sp`.
pub fn find_olean_on(sp: &List<FilePath>, m: &Name) -> Result<FilePath, IoError> {
    let root = root_on(sp, m)?;
    Ok(mod_to_file_path(
        &root,
        m.clone(),
        &LString::new(Part::Olean.ext()),
    ))
}

/// The entry of `sp` that an import finds the module `m` in: the first that has its package ([`dir_holds_root`]).
fn root_on(sp: &List<FilePath>, m: &Name) -> Result<FilePath, IoError> {
    find_root_seen(sp, &LString::new(Part::Olean.ext()), m)?.ok_or_else(|| {
        // (another slean's pack of a whole package may have it)
        let may_have_it = |p: &FilePath| {
            let dir = p.to_string();
            let dir = crate::env::fs_view::resolve_path(dir.as_str().as_ref());
            crate::env::pack_read::in_another_s(&dir)
        };
        if let Some(e) = sp.iter().find_map(may_have_it) {
            return e;
        }
        unknown_prefix(sp, m, Part::Olean.ext())
    })
}

/// `SearchPath.findAllWithExt sp ext`: the files with extension `ext` under the search path's
/// directories, each directory walked in turn (`walkDir`, entering every subdirectory). spec 017
/// FR3: asked for `.olean` files, it also lists, as the `.olean` paths `findOLean` resolves them
/// to, the modules a directory holds natively: in its package packs and in their own `.slean`
/// files (an `.olean` file of the same module listed once), but for one that has no outputs, whose own
/// `.slean` holds nothing (spec 017 DEC-12).
#[lean_obj::lean_export("Lean.SearchPath.findAllWithExt", io, boxed)]
pub fn find_all_with_ext(
    sp: &List<FilePath>,
    ext: LString,
) -> Result<lean_obj::LArray<FilePath>, IoError> {
    slean_rt::observe::outside();
    crate::env::fs_view::now(|| find_all(sp, &ext))
}

/// `walkDir p`: all that's under the directory `p`.
fn files_in(p: &FilePath) -> Result<lean_obj::LArray<FilePath>, IoError> {
    use lean_obj::Value as _;
    // the default `enter := fun _ => pure true`, an `IO` closure (`EST.Out`)
    let enter = lean_obj::closure::Closure::from_fn_with(Vec::new(), 2, |_, _| {
        lean_obj::closure::est_out(Ok(lean_obj::Obj::boxed(1)))
    });
    slean_init::system::init::system::io::walk_dir(p.clone(), enter.into_obj())
}

/// [`files_in`] of the disk alone, pushed onto `found`: of Lean's own library it's what's in the pack's directory, and not
/// what the pack stands for (spec 017 FR45), 15,000 names that a language server would wait for when it begins.
fn walk_disk(dir: &FilePath, found: &mut Vec<FilePath>) -> Result<(), IoError> {
    use lean_types::externs::init::system::io;
    let on_disk = |p: &FilePath| {
        let path = p.to_string();
        crate::env::fs_view::resolve_path(path.as_str().as_ref()).into_owned()
    };
    // (an error is Lean's)
    let Ok(entries) = std::fs::read_dir(on_disk(dir)) else {
        return io::read_dir(dir).map(drop);
    };
    for entry in entries.filter_map(Result::ok) {
        let name = entry.file_name();
        let path = fp(&join(dir.to_string().as_str(), &name.to_string_lossy()));
        found.push(path.clone());
        match std::fs::metadata(on_disk(&path)) {
            Ok(is) if is.is_dir() => walk_disk(&path, found)?,
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => io::metadata(&path).map(drop)?,
            _ => {}
        }
    }
    Ok(())
}

/// `f.extension == some ext`.
fn has_extension(f: &FilePath, ext: &str) -> bool {
    let of = slean_init::system::init::system::file_path::extension(f.clone());
    of.get().is_some_and(|of| of.as_str() == ext)
}

/// `findAllWithExt sp "ilean"` as it is where stock Lean built what's there: in the place of each pack the `.ilean`
/// files that it holds, at the paths `lean` would have written them to (spec 031 FR118). For the language server: a
/// program that looks for `.ilean` files sees those on disk ([`find_all_with_ext`]).
pub fn find_ileans(sp: &List<FilePath>) -> Result<Vec<FilePath>, IoError> {
    let mut paths = Vec::new();
    for p in sp.iter() {
        if !slean_init::system::init::system::io::is_dir(p) {
            continue;
        }
        let mut found = Vec::new();
        walk_disk(p, &mut found)?;
        for f in found.iter() {
            if has_extension(f, Part::Ilean.ext()) {
                paths.push(f.clone());
            } else if has_extension(f, Part::Slean.ext()) {
                let held = slean_pack::ilean::held_in(f.to_string().as_str().as_ref());
                paths.extend(held.iter().map(|i| fp(&i.to_string_lossy())));
            }
        }
    }
    Ok(paths)
}

fn find_all(sp: &List<FilePath>, ext: &LString) -> Result<lean_obj::LArray<FilePath>, IoError> {
    let native = Part::of_ext(ext.as_str()) == Some(Part::Olean);
    let mut paths = Vec::new();
    let mut held: Vec<String> = Vec::new();
    for p in sp.iter() {
        if !slean_init::system::init::system::io::is_dir(p) {
            continue;
        }
        // spec 017 FR54: the modules of the directory's package packs (`lib/lean/core.slean`), each by the path that the walk below has for its file
        // where there is one: with the system's separator.
        if native {
            let dir = p.to_string().as_str().to_owned();
            for rel in crate::env::pack_read::package_modules(std::path::Path::new(&dir))? {
                held.push(Part::Olean.name(&join(&dir, &rel.replace('/', SEP))));
            }
        }
        for f in files_in(p)?.iter() {
            if has_extension(f, ext.as_str()) {
                paths.push(f.clone());
            } else if native
                && let s = f.to_string().as_str().to_owned()
                && let Some((stem, Part::Slean)) = Part::split(&s)
            {
                use slean_pack::held::{Own, own_by};
                let olean = Part::Olean.name(stem);
                match own_by(olean.as_ref(), &crate::env::fs_view::Import) {
                    Own::Pack(_) | Own::Other(_) => held.push(olean),
                    // (none; a package's pack, whose modules are listed above; a module that has its `.olean`)
                    Own::Nothing | Own::Unsaid | Own::Files => {}
                }
            }
        }
    }
    if !held.is_empty() {
        let listed: std::collections::HashSet<String> = paths
            .iter()
            .map(|f| f.to_string().as_str().to_owned())
            .collect();
        let mut seen = std::collections::HashSet::new();
        for h in held {
            if !listed.contains(&h) && seen.insert(h.clone()) {
                paths.push(fp(&h));
            }
        }
    }
    Ok(lean_obj::LArray::from_vec(paths))
}

/// `findSysroot lean`: `LEAN_SYSROOT` when set, else the output of `lean --print-prefix` (stdio
/// inherited, the environment inherited) with its ASCII whitespace trimmed (`trimAscii`).
#[lean_obj::lean_export("Lean.findSysroot", io, boxed)]
pub fn find_sysroot(lean: LString) -> Result<FilePath, IoError> {
    use lean_types::init::system::io::{
        SpawnArgs, SpawnArgsApi as _, Stdio, StdioConfig, StdioConfigApi as _,
    };
    if let Some(root) =
        lean_types::externs::init::system::io::get_env(&LString::new("LEAN_SYSROOT")).get()
    {
        return Ok(FilePath::mk(root.clone()));
    }
    let args = SpawnArgs::mk(
        StdioConfig::mk(Stdio::Inherit, Stdio::Inherit, Stdio::Inherit),
        lean,
        lean_obj::LArray::from_vec(vec![LString::new("--print-prefix")]),
        LOption::none(),
        lean_obj::LArray::new(),
        true,
        false,
    );
    // v4.37's `IO.Process.run` takes its `input?` owned.
    let out = slean_init::system::init::system::io::run(args, &LOption::none())?;
    Ok(fp(slean_base::chars::trim_ascii(out.as_str())))
}

/// `builtin_initialize searchPathRef : IO.Ref SearchPath ← IO.mkRef {}` (src/Lean/Util/Path.lean:88):
/// its `initFn`, a reference to the empty search path.
#[lean_obj::lean_export(
    "_private.Lean.Util.Path.0.Lean.initFn._@.Lean.Util.Path.2007882598._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_search_path_ref() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    Ok(lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(
        lean_types::List::<lean_obj::Obj>::nil().into_obj(),
    )
    .as_obj()
    .clone())
}

/// `private builtin_initialize oleanRootCacheRef : IO.Ref (SearchPath × List (Name × FilePath)) ←
/// IO.mkRef ([], [])` (src/Lean/Util/Path.lean:134): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Util.Path.0.Lean.initFn._@.Lean.Util.Path.182869876._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_olean_root_cache_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let nil = || lean_types::List::<lean_obj::Obj>::nil().into_obj();
    let pair = lean_types::Prod::<lean_obj::Obj, lean_obj::Obj>::new(nil(), nil());
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(pair.into_obj())
            .as_obj()
            .clone(),
    )
}

/// `FilePath.extension p`: the file name's text after its last `.`, unless that `.` starts it.
fn extension(s: &str) -> Option<&str> {
    file_name(s).and_then(|f| match f.rfind('.') {
        Some(0) | None => None,
        Some(i) => Some(&f[i + 1..]),
    })
}

/// `liftM` of an `IO` action computing `io arg`, through the `MonadLiftT IO m` instance (its one
/// method, `monadLift`).
fn lift_io(
    inst_lift: &lean_obj::Obj,
    arg: lean_obj::Obj,
    io: fn(&lean_obj::Obj) -> Result<lean_obj::Obj, lean_obj::Obj>,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_obj::closure::Closure;
    let act = Closure::from_fn_with(vec![arg], 1, move |c, _| {
        lean_obj::closure::est_out(io(&c[0]))
    });
    Closure::cast_ref(inst_lift).apply2(lean_obj::Obj::boxed(0), act.into_obj())
}

/// `Lean.forEachModuleInDir dir f` (Lean/Util/Path.lean; its `_redArg`, given its monad's `Monad`
/// and `MonadLiftT IO` instances): for each entry of `dir` (`readDir`), in order, a directory's
/// modules (`forEachModuleInDir entry.path (f <| n ++ ·)`, `n` the directory's name), or a
/// `.lean` file's module (`f` of the file name without its extension, as a name).
#[lean_obj::lean_export("Lean.forEachModuleInDir._redArg")]
pub fn for_each_module_in_dir_red_arg(
    inst_monad: lean_obj::Obj,
    inst_lift: lean_obj::Obj,
    dir: lean_obj::Obj,
    f: lean_obj::Obj,
) -> lean_obj::Obj {
    use crate::data::monad::Dict;
    use lean_obj::Value as _;
    let d = Dict::of(&inst_monad);
    let read = lift_io(&inst_lift, dir, |dir| {
        lean_types::externs::init::system::io::read_dir(FilePath::cast_ref(dir))
            .map(lean_obj::Value::into_obj)
            .map_err(lean_obj::Value::into_obj)
    });
    d.bind_with(read, vec![d.inst(), inst_lift, f], |c, entries| {
        let d = Dict::of(&c[0]);
        let unit = lean_obj::Obj::boxed(0);
        let caps = vec![c[1].take(), c[2].take()];
        let entries = lean_obj::LArray::<lean_obj::Obj>::from_obj(entries);
        let each = d.for_with(entries, unit, caps, module_entry_step);
        d.bind_with(each, vec![d.inst()], |c, _| {
            Dict::of(&c[0]).pure(lean_obj::Obj::boxed(0))
        })
    })
}

/// One entry of [`for_each_module_in_dir_red_arg`]'s loop (its captures: the `MonadLiftT IO m`
/// instance and `f`); an `IO.FS.DirEntry` is its root and its file name.
fn module_entry_step(
    d: &crate::data::monad::Dict,
    c: &[lean_obj::Obj],
    entry: lean_obj::Obj,
    _: lean_obj::Obj,
) -> lean_obj::Obj {
    use crate::data::monad::Dict;
    use lean_obj::Value as _;
    use lean_obj::closure::Closure;
    let e = entry.ctor().expect("an IO.FS.DirEntry");
    let root = FilePath::cast_ref(e.field(0))
        .to_string()
        .as_str()
        .to_owned();
    let path = fp(&join(&root, LString::cast_ref(e.field(1)).as_str())).into_obj();
    let dir_q = lift_io(&c[0], path.clone(), |p| {
        Ok(lean_obj::Obj::boxed(usize::from(
            slean_init::system::init::system::io::is_dir(FilePath::cast_ref(p)),
        )))
    });
    let caps = vec![d.inst(), c[0].clone(), c[1].clone(), entry.clone(), path];
    d.bind_with(dir_q, caps, |c, is_dir_b| {
        let (inst_lift, f, path) = (&c[1], &c[2], &c[4]);
        let d = Dict::of(&c[0]);
        let next = |c: &mut [lean_obj::Obj], _| {
            Dict::of(&c[0]).pure(crate::data::monad::go_on(lean_obj::Obj::boxed(0)))
        };
        let file_name = LString::cast_ref(c[3].ctor().expect("an IO.FS.DirEntry").field(1));
        if is_dir_b.unbox() == Some(1) {
            let n = Name::str(Name::anonymous(), file_name.clone());
            let g = Closure::from_fn_with(vec![f.clone(), n.into_obj()], 1, |c, mut args| {
                let x = Name::from_obj(args.remove(0));
                let m = slean_init::core_data::init::prelude::name_append(
                    Name::from_obj(c[1].take()),
                    x,
                );
                Closure::from_obj(c[0].take()).into_apply1(m.into_obj())
            });
            let x = for_each_module_in_dir_red_arg(
                c[0].clone(),
                inst_lift.clone(),
                path.clone(),
                g.into_obj(),
            );
            d.bind_with(x, vec![d.inst()], next)
        } else if extension(FilePath::cast_ref(path).to_string().as_str()) == Some("lean") {
            let stem = with_extension(file_name.as_str(), "");
            let n = Name::str(Name::anonymous(), LString::new(&stem));
            let x = Closure::cast_ref(f).apply1(n.into_obj());
            d.bind_with(x, vec![d.inst()], next)
        } else {
            next(&mut [d.inst()], lean_obj::Obj::boxed(0))
        }
    })
}
