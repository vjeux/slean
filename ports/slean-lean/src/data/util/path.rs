//! Lean/Util/Path.lean: module names and file paths (`modToFilePath`, `moduleNameOfFileName`),
//! search path lookups (`SearchPath.findRootWithExt`/`findWithExt`/`findModuleWithExt`,
//! `findLean`), the search paths read from the environment, and `getBuildDir`. The path
//! operations are `System.FilePath`'s on Unix (one separator, `/`). `findOLean` and
//! `initSearchPath` (the search path and cache references),
//! `forEachModuleInDir` and `getLibDir` stay Lean's.

use lean_obj::LString;
use lean_types::List;
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::{Error as IoError, ErrorApi};
use lean_types::prelude::*;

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
fn get_root(n: &Name) -> Name {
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

fn root_string(m: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(get_root(m), false)
        .as_str()
        .to_owned()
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
fn mod_path(base: &str, m: &Name) -> String {
    // The components from the leaf up, then joined onto the base in one string.
    let mut parts: Vec<&str> = Vec::new();
    let mut n = m;
    let base = loop {
        match n.view() {
            NameView::Anonymous => break std::borrow::Cow::Borrowed(base),
            NameView::Str { pre, str } => {
                parts.push(str.as_str());
                n = pre;
            }
            // `| Name.num _ _ => panic! "ill-formed import"` (Path.lean 52:20): `""`, which the
            // components above it extend (`A.2.B` gives `/B`); the components below it are not
            // reached.
            _ => {
                break std::borrow::Cow::Owned(path_panic(
                    "Lean.Util.Path",
                    "_private.Lean.Util.Path.0.Lean.modToFilePath.go",
                    52,
                    20,
                    "ill-formed import",
                ));
            }
        }
    };
    let mut s =
        String::with_capacity(base.len() + parts.iter().map(|p| p.len() + 1).sum::<usize>());
    s.push_str(&base);
    for p in parts.iter().rev() {
        // `acc / p`: `p` alone when it is absolute.
        if is_abs(p) {
            s.clear();
        } else {
            s.push(SEP_CHAR);
        }
        s.push_str(p);
    }
    s
}

/// `modToFilePath base mod ext`.
#[lean_obj::lean_export("Lean.modToFilePath", boxed)]
pub fn mod_to_file_path(base: &FilePath, m: Name, ext: &LString) -> FilePath {
    let p = mod_path(base.to_string().as_str(), &m);
    fp(&add_extension(&p, ext.as_str()))
}
fn dir_holds_root(base_str: &str, pkg: &str, ext: &str) -> bool {
    // spec 044 FR8: resolve relative search-path entries (and empty `""` entries) against the bound
    // session's working directory before querying `fs_view`, `package_holds_root`, or `part_holder`.
    let base_cow = crate::env::fs_view::resolve_path(std::path::Path::new(base_str));
    let base = base_cow.as_ref();
    let d_path = base.join(pkg);
    if crate::env::fs_view::is_dir(&d_path) {
        return true;
    }
    let f = add_extension(&d_path.to_string_lossy(), ext);
    let f_path = std::path::Path::new(&f);
    if crate::env::fs_view::exists(f_path) {
        return true;
    }
    match ext {
        "slean" => crate::env::pack_read::package_holds_root(base, pkg),
        "olean" | "olean.server" | "olean.private" | "ir" | "ir.sig" => {
            crate::env::pack_read::package_holds_root(base, pkg)
                && crate::env::pack_read::part_holder(f_path).is_some()
        }
        _ => false,
    }
}

/// Process-wide `fs_view`-validated root-package lookup cache so concurrent in-process sessions
/// sharing a `LEAN_PATH` skip linearly scanning dozens of search-path directories per root package
/// (while remaining exact whenever any directory in the scanned prefix changes).
struct RootCacheEntry {
    checked_at: std::sync::atomic::AtomicU64,
    ext: String,
    pkg: String,
    sp: Vec<String>,
    prefix_ids: Vec<Option<crate::env::fs_view::FileIdentity>>,
    found: String,
}

fn root_cache_key(sp: &List<FilePath>, ext: &str, pkg: &str) -> u128 {
    use std::hash::{Hash as _, Hasher as _};
    let mut h1 = rustc_hash::FxHasher::default();
    ext.hash(&mut h1);
    0xffu8.hash(&mut h1);
    pkg.hash(&mut h1);
    0xfeu8.hash(&mut h1);
    for p in sp.iter() {
        p.to_string().as_str().hash(&mut h1);
        0u8.hash(&mut h1);
    }
    let lo = h1.finish();
    let mut h2 = rustc_hash::FxHasher::default();
    pkg.hash(&mut h2);
    ext.hash(&mut h2);
    for p in sp.iter() {
        p.to_string().as_str().len().hash(&mut h2);
    }
    ((h2.finish() as u128) << 64) | (lo as u128)
}

fn find_root(sp: &List<FilePath>, ext: &str, m: &Name) -> Option<FilePath> {
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::{Arc, RwLock};
    static ROOT_CACHE: RwLock<Option<rustc_hash::FxHashMap<u128, Arc<RootCacheEntry>>>> =
        RwLock::new(None);

    let pkg = root_string(m);
    let all_abs = sp
        .iter()
        .all(|p| std::path::Path::new(p.to_string().as_str()).is_absolute());
    if all_abs
        && !slean_pack::mem_store::is_enabled()
        && let Some(e_since) = crate::env::fs_view::current_epoch()
    {
        let k = root_cache_key(sp, ext, &pkg);
        let held = {
            let guard = ROOT_CACHE.read().unwrap_or_else(|e| e.into_inner());
            guard.as_ref().and_then(|m| m.get(&k).cloned())
        };
        if let Some(entry) = held {
            let same_key = entry.ext == ext
                && entry.pkg == pkg
                && entry.sp.len() == sp.iter().count()
                && entry
                    .sp
                    .iter()
                    .zip(sp.iter())
                    .all(|(a, b)| a == b.to_string().as_str());
            if same_key {
                if entry.checked_at.load(Ordering::Acquire) >= e_since {
                    return Some(fp(&entry.found));
                }
                let mut min_checked = u64::MAX;
                let mut all_same = true;
                for (dir_s, prev_id) in entry.sp.iter().zip(entry.prefix_ids.iter()) {
                    match crate::env::fs_view::dir_identity(std::path::Path::new(dir_s)) {
                        Some((at, id)) if id == *prev_id => {
                            min_checked = min_checked.min(at);
                        }
                        _ => {
                            all_same = false;
                            break;
                        }
                    }
                }
                if all_same && min_checked != u64::MAX {
                    entry.checked_at.fetch_max(min_checked, Ordering::Release);
                    return Some(fp(&entry.found));
                }
            }
        }
        let sp_vec: Vec<String> = sp
            .iter()
            .map(|p| p.to_string().as_str().to_owned())
            .collect();
        for (idx, base_str) in sp_vec.iter().enumerate() {
            if dir_holds_root(base_str, &pkg, ext) {
                let mut prefix_ids = Vec::with_capacity(idx + 1);
                let mut min_checked = u64::MAX;
                for dir_s in &sp_vec[..=idx] {
                    if let Some((at, id)) =
                        crate::env::fs_view::dir_identity(std::path::Path::new(dir_s))
                    {
                        min_checked = min_checked.min(at);
                        prefix_ids.push(id);
                    } else {
                        min_checked = 0;
                        break;
                    }
                }
                let found = base_str.clone();
                if min_checked > 0 && min_checked != u64::MAX {
                    let entry = Arc::new(RootCacheEntry {
                        checked_at: AtomicU64::new(min_checked),
                        ext: ext.to_owned(),
                        pkg: pkg.clone(),
                        sp: sp_vec,
                        prefix_ids,
                        found: found.clone(),
                    });
                    let mut guard = ROOT_CACHE.write().unwrap_or_else(|e| e.into_inner());
                    guard
                        .get_or_insert_with(rustc_hash::FxHashMap::default)
                        .insert(k, entry);
                }
                return Some(fp(&found));
            }
        }
        return None;
    }

    sp.iter()
        .find(|p| dir_holds_root(p.to_string().as_str(), &pkg, ext))
        .cloned()
}
/// `SearchPath.findRootWithExt sp ext mod`: the first entry with a directory or file for the
/// module's root package.
#[lean_obj::lean_export("Lean.SearchPath.findRootWithExt", io, boxed)]
pub fn find_root_with_ext(
    sp: List<FilePath>,
    ext: &LString,
    m: &Name,
) -> Result<LOption<FilePath>, IoError> {
    Ok(LOption::from_option(find_root(&sp, ext.as_str(), m)))
}
fn find_with(sp: &List<FilePath>, ext: &str, m: &Name) -> Option<String> {
    let root = find_root(sp, ext, m)?;
    Some(add_extension(&mod_path(root.to_string().as_str(), m), ext))
}
/// `SearchPath.findWithExt sp ext mod` (the file need not exist).
#[lean_obj::lean_export("Lean.SearchPath.findWithExt", io, boxed)]
pub fn find_with_ext(
    sp: List<FilePath>,
    ext: &LString,
    m: Name,
) -> Result<LOption<FilePath>, IoError> {
    match find_root(&sp, ext.as_str(), &m) {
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
    let r = find_with_ext(sp, ext, m)?;
    Ok(match r.get() {
        Some(p) if slean_init::system::init::system::io::path_exists(p) => LOption::some(p.clone()),
        _ => LOption::none(),
    })
}
/// `findLean sp mod`.
#[lean_obj::lean_export("Lean.findLean", io, boxed)]
pub fn find_lean(sp: List<FilePath>, m: Name) -> Result<FilePath, IoError> {
    if let Some(p) = find_with(&sp, "lean", &m) {
        return Ok(fp(&p));
    }
    let pkg = root_string(&m);
    let entries: Vec<String> = sp
        .iter()
        .map(|p| p.to_string().as_str().to_owned())
        .collect();
    Err(IoError::user_error(LString::new(&format!(
        "unknown module prefix '{pkg}'\n\nNo directory '{pkg}' or file '{pkg}.lean' in the search path entries:\n{}",
        entries.join("\n")
    ))))
}
/// spec 042 FR5: what a run of lookups of modules' sources ([`with_source_lookups`]) found once:
/// the entry each root package's directory or file is in, each directory's real path, and each
/// module's source (its real path), in the run's source search path.
struct SourceLookups {
    sp: List<FilePath>,
    roots: std::collections::HashMap<String, Option<String>>,
    real_dirs: std::collections::HashMap<String, Option<String>>,
    sources: std::collections::HashMap<String, Option<String>>,
}

thread_local! {
    static SOURCE_LOOKUPS: std::cell::RefCell<Option<SourceLookups>> =
        const { std::cell::RefCell::new(None) };
}

/// spec 042 FR5: runs `f` with this thread's lookups of modules' sources in the source search path
/// `sp` ([`source_of`]) each found once for the run: a module's source, the entry of its root
/// package and its directory's real path (the language server's load of the search path's
/// `.ilean` files asks for each one's module and direct imports: Mathlib's 9,117 files asked about
/// 100,000 times, each probing every package's directory for the root and resolving every
/// component of the path, a million file-system calls).
pub fn with_source_lookups<T>(sp: List<FilePath>, f: impl FnOnce() -> T) -> T {
    let run = SourceLookups {
        sp,
        roots: Default::default(),
        real_dirs: Default::default(),
        sources: Default::default(),
    };
    let outer = SOURCE_LOOKUPS.with(|s| s.borrow_mut().replace(run));
    let r = f();
    SOURCE_LOOKUPS.with(|s| *s.borrow_mut() = outer);
    r
}

/// spec 042 FR5: the real path of module `m`'s source in the run's source search path (`findLean`'s
/// file when it exists, symlinks resolved as `IO.FS.realPath` resolves them), as a run of
/// [`with_source_lookups`] found it; `None` outside one.
pub fn source_of(m: &Name) -> Option<Result<Option<String>, IoError>> {
    let key = crate::env::native_slean::dotted(m)?;
    let cached =
        SOURCE_LOOKUPS.with(|s| s.borrow().as_ref().map(|l| l.sources.get(&key).cloned()))?;
    if let Some(found) = cached {
        return Some(Ok(found));
    }
    let found = find_source(m);
    if let Ok(f) = &found {
        SOURCE_LOOKUPS.with(|s| {
            if let Some(l) = s.borrow_mut().as_mut() {
                l.sources.insert(key, f.clone());
            }
        });
    }
    Some(found)
}

/// [`source_of`]'s lookup, through the run's search path, roots and directories.
fn find_source(m: &Name) -> Result<Option<String>, IoError> {
    let Some(sp) = SOURCE_LOOKUPS.with(|s| s.borrow().as_ref().map(|l| l.sp.clone())) else {
        return Ok(None);
    };
    let pkg = root_string(m);
    let entry = match SOURCE_LOOKUPS
        .with(|s| s.borrow().as_ref().and_then(|l| l.roots.get(&pkg).cloned()))
    {
        Some(e) => e,
        None => {
            let e = find_root(&sp, "lean", m).map(|r| r.to_string().as_str().to_owned());
            SOURCE_LOOKUPS.with(|s| {
                if let Some(l) = s.borrow_mut().as_mut() {
                    l.roots.insert(pkg, e.clone());
                }
            });
            e
        }
    };
    let Some(entry) = entry else {
        return Ok(None);
    };
    let file = add_extension(&mod_path(&entry, m), "lean");
    let path = std::path::Path::new(&file);
    let Ok(meta) = std::fs::symlink_metadata(path) else {
        return Ok(None);
    };
    // A symlink of its own, or a file without a directory: `realPath` of the whole path.
    let (Some(dir), Some(name)) = (path.parent(), path.file_name()) else {
        return real(&file).map(Some);
    };
    if meta.file_type().is_symlink() {
        return real(&file).map(Some);
    }
    let dir = dir.to_string_lossy().into_owned();
    let real_dir = match SOURCE_LOOKUPS.with(|s| {
        s.borrow()
            .as_ref()
            .and_then(|l| l.real_dirs.get(&dir).cloned())
    }) {
        Some(r) => r,
        None => {
            let r = real(&dir).ok();
            SOURCE_LOOKUPS.with(|s| {
                if let Some(l) = s.borrow_mut().as_mut() {
                    l.real_dirs.insert(dir.clone(), r.clone());
                }
            });
            r
        }
    };
    match real_dir {
        Some(d) => Ok(Some(join(&d, &name.to_string_lossy()))),
        None => real(&file).map(Some),
    }
}

/// `IO.FS.realPath p`.
fn real(p: &str) -> Result<String, IoError> {
    lean_types::externs::init::system::io::real_path(fp(p))
        .map(|r| r.to_string().as_str().to_owned())
}

/// `addSearchPathFromEnv sp`: `LEAN_PATH`'s entries first, then `sp`.
#[lean_obj::lean_export("Lean.addSearchPathFromEnv", io, boxed)]
pub fn add_search_path_from_env(sp: List<FilePath>) -> Result<List<FilePath>, IoError> {
    let lean_path = lean_types::externs::init::system::io::get_env(&LString::new("LEAN_PATH"));
    let Some(v) = lean_path.get() else {
        return Ok(sp);
    };
    let mut all = parse_search_path(v.as_str());
    all.extend(sp.iter().cloned());
    Ok(List::from_vec(all))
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
    let mut root = root.to_string().as_str().to_owned();
    if !root.ends_with(is_sep) {
        root.push(SEP_CHAR);
    }
    let f = fname.to_string().as_str();
    if !f.starts_with(&root) {
        return Err(IoError::user_error(LString::new(&format!(
            "input file '{f}' must be contained in root directory ({root})"
        ))));
    }
    let suffix = with_extension(&f[root.len()..], "");
    Ok(suffix
        .split(is_sep)
        .fold(Name::anonymous(), |n, c| Name::str(n, LString::new(c))))
}
/// spec 017 FR46: the real path of the `.olean` path `fname` of a module held natively (no such file,
/// its directory real), as [`find_all_with_ext`] lists it; `None` for anything else.
fn native_olean_path(fname: &FilePath) -> Option<FilePath> {
    let s = fname.to_string().as_str().to_owned();
    let (dir, file) = s.rsplit_once(is_sep)?;
    if !file.ends_with(".olean") || dir.is_empty() {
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
/// `FilePath.addExtension p ext` on a `FilePath`.
pub fn file_path_add_extension(p: &FilePath, ext: &str) -> FilePath {
    fp(&add_extension(p.to_string().as_str(), ext))
}
/// `FilePath.withExtension p ext` on a `FilePath`.
pub fn file_path_with_extension(p: &FilePath, ext: &str) -> FilePath {
    fp(&with_extension(p.to_string().as_str(), ext))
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
    let mut all: Vec<FilePath> = sp.iter().cloned().collect();
    all.extend(rest.iter().cloned());
    search_path_ref().set(List::from_vec(all).into_obj());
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

#[allow(dead_code)]
fn search_path_eq(a: &List<FilePath>, b: &List<FilePath>) -> bool {
    let (mut a, mut b) = (a.iter(), b.iter());
    loop {
        match (a.next(), b.next()) {
            (None, None) => return true,
            (Some(x), Some(y)) if x.to_string().as_str() == y.to_string().as_str() => {}
            _ => return false,
        }
    }
}

/// `findOLean mod`: through the root-package cache (`oleanRootCacheRef`), valid while the search
/// path is the one it was resolved against.
#[lean_obj::lean_export("Lean.findOLean", io, boxed)]
pub fn find_olean(m: Name) -> Result<FilePath, IoError> {
    let sp = List::<FilePath>::from_obj(search_path_ref().get());
    let ext = LString::new("olean");
    // spec 017 FR44: a package whose root module is only a `.slean` file or in a store (with
    // `SLEAN_PACK=0` too: a module's `.olean` is preferred, one held only natively still found).
    let slean = || find_root(&sp, "slean", &m);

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
        if let Some(e) = cache
            .iter()
            .find(|e| lean_types::externs::init::prelude::name_beq(e.fst(), &pkg))
        {
            return Ok(mod_to_file_path(e.snd(), m, &ext));
        }
        match find_root(&sp, "olean", &m).or_else(slean) {
            Some(root) => {
                let entry = Prod::new(heap_root(&pkg), root.clone());
                let cache = List::cons(entry, cache);
                olean_root_cache_ref().set(Prod::new(sp, cache).into_obj());
                Ok(mod_to_file_path(&root, m, &ext))
            }
            None => {
                let pkg = root_string(&m);
                let entries: Vec<String> = sp
                    .iter()
                    .map(|p| p.to_string().as_str().to_owned())
                    .collect();
                Err(IoError::user_error(LString::new(&format!(
                    "unknown module prefix '{pkg}'\n\nNo directory '{pkg}' or file '{pkg}.olean' in the search path entries:\n{}",
                    entries.join("\n")
                ))))
            }
        }
    }
}

/// `SearchPath.findAllWithExt sp ext`: the files with extension `ext` under the search path's
/// directories, each directory walked in turn (`walkDir`, entering every subdirectory). spec 017
/// FR3: asked for `.olean` files, it also lists, as the `.olean` paths `findOLean` resolves them
/// to, the modules a directory holds natively: in its package packs and in their own `.slean`
/// files (an `.olean` file of the same module listed once).
#[lean_obj::lean_export("Lean.SearchPath.findAllWithExt", io, boxed)]
pub fn find_all_with_ext(
    sp: &List<FilePath>,
    ext: LString,
) -> Result<lean_obj::LArray<FilePath>, IoError> {
    use lean_obj::Value as _;
    let native = ext.as_str() == "olean";
    let mut paths = Vec::new();
    let mut held: Vec<String> = Vec::new();
    for p in sp.iter() {
        if !slean_init::system::init::system::io::is_dir(p) {
            continue;
        }
        // spec 017 FR54: the modules of the directory's package packs (`lib/lean/core.slean`).
        if native {
            let dir = p.to_string().as_str().to_owned();
            for rel in crate::env::pack_read::package_modules(std::path::Path::new(&dir)) {
                held.push(format!("{dir}/{rel}.olean"));
            }
        }
        // `walkDir`'s default `enter := fun _ => pure true`, an `IO` closure (`EST.Out`)
        let enter = lean_obj::closure::Closure::from_fn_with(Vec::new(), 2, |_, _| {
            lean_obj::closure::est_out(Ok(lean_obj::Obj::boxed(1)))
        });
        let all = slean_init::system::init::system::io::walk_dir(p.clone(), enter.into_obj())?;
        for f in all.iter() {
            let e = slean_init::system::init::system::file_path::extension(f.clone());
            if e.get().is_some_and(|e| e.as_str() == ext.as_str()) {
                paths.push(f.clone());
            } else if native && e.get().is_some_and(|e| e.as_str() == "slean") {
                let s = f.to_string().as_str().to_owned();
                // A package pack holds modules, listed above; it is none itself (a package pack is
                // a top-level file of its search-path directory: only those are opened).
                let file = std::path::Path::new(&s);
                let top = file.parent() == Some(std::path::Path::new(p.to_string().as_str()));
                if !(top && crate::env::pack_read::is_package_pack(file))
                    && let Some(stem) = s.strip_suffix(".slean")
                {
                    held.push(format!("{stem}.olean"));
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
    let out = slean_init::system::init::system::io::run(args, LOption::none())?;
    Ok(fp(out
        .as_str()
        .trim_matches(|c| matches!(c, ' ' | '\t' | '\r' | '\n'))))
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
/// IO.mkRef ([], [])` (src/Lean/Util/Path.lean:137): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Util.Path.0.Lean.initFn._@.Lean.Util.Path.1261712593._hygCtx._hyg.2",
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
        Dict::of(&c[0]).fold_with(
            lean_obj::LArray::<lean_obj::Obj>::from_obj(entries),
            0,
            lean_obj::Obj::boxed(0),
            vec![c[1].clone(), c[2].clone()],
            module_entry_step,
        )
    })
}

/// One entry of [`for_each_module_in_dir_red_arg`]'s loop (its captures: the `MonadLiftT IO m`
/// instance and `f`); an `IO.FS.DirEntry` is its root and its file name.
fn module_entry_step(
    d: &crate::data::monad::Dict,
    c: &[lean_obj::Obj],
    _acc: lean_obj::Obj,
    entry: &lean_obj::Obj,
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
        let file_name = LString::cast_ref(c[3].ctor().expect("an IO.FS.DirEntry").field(1));
        if is_dir_b.unbox() == Some(1) {
            let n = Name::str(Name::anonymous(), file_name.clone());
            let g = Closure::from_fn_with(vec![f.clone(), n.into_obj()], 1, |c, mut args| {
                let x = Name::from_obj(args.remove(0));
                let m = slean_init::core_data::init::prelude::name_append(
                    Name::from_obj(c[1].clone()),
                    x,
                );
                Closure::cast_ref(&c[0]).apply1(m.into_obj())
            });
            for_each_module_in_dir_red_arg(
                c[0].clone(),
                inst_lift.clone(),
                path.clone(),
                g.into_obj(),
            )
        } else if extension(FilePath::cast_ref(path).to_string().as_str()) == Some("lean") {
            let stem = with_extension(file_name.as_str(), "");
            Closure::cast_ref(f)
                .apply1(Name::str(Name::anonymous(), LString::new(&stem)).into_obj())
        } else {
            Dict::of(&c[0]).pure(lean_obj::Obj::boxed(0))
        }
    })
}
