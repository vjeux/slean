//! spec 017 FR44: modules read from `.slean` files, slean's native format (slean-db's `native`):
//! for each module, in the search-path directory `findOLean` resolved it to,
//! - (a) the directory's store, `<dir>/.store.slean` (the toolchain's core store, a package's CDN
//!   store), when it holds the module; a delta store over its base, found among the search path's
//!   stores by content id;
//! - (b) the module's own `<dir>/M.slean` (`lean -o M.slean`), when its `.olean` does not exist;
//! - (c) its `.olean` files, as before.
//!
//! A module read from a `.slean` is mapped from the machine-local region cache (spec 017 DEC-7:
//! its regions under its own content id, written there the first time it is read), or decoded in
//! memory when there is no writable cache, its regions then loaded from the decoded bytes
//! (slean-olean-abi's `slean_compacted_region_read_bytes`): no `.olean` is read or written beside
//! the project's files. `SLEAN_OLEAN=1` (`--olean`) reads `.olean` files only. `--setup` may name a
//! module's `.slean` or a store as its import artifacts' first path.

use crate::env::module_data::region;
use lean_obj::{LArray, LByteArray};
use lean_types::init::prelude::{Name, NameView};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::compacted_region::CompactedRegion;
use lean_types::lean::environment::ModuleData;
use lean_types::{Prod, ProdApi};
use slean_db::native::{Files, Held, STORE_FILE};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

type Parts = LArray<Prod<ModuleData, CompactedRegion>>;

/// The search path's directories (where a delta store's base is looked for).
fn search() -> Vec<PathBuf> {
    crate::data::util::path::search_path_dirs()
        .into_iter()
        .map(PathBuf::from)
        .collect()
}

/// spec 017 FR44: whether the store of the search-path directory `dir` holds modules of the root
/// package `pkg` (slean-data's `findOLean` asks).
fn store_holds_root(dir: &str, pkg: &str) -> bool {
    slean_db::native::store_at(&Path::new(dir).join(STORE_FILE), &search)
        .is_some_and(|s| s.roots.contains(pkg))
        || crate::env::pack_read::package_holds_root(Path::new(dir), pkg)
}

/// Registers [`store_holds_root`] with slean-data's `findOLean`, [`virtual_file`] with slean-rt
/// and [`held_part_bytes`] with slean-olean-abi's `CompactedRegion.read` (the driver at startup,
/// and `lean_initialize` in a program linked against slean's `libleanshared`).
pub fn install_store_hook() {
    crate::data::util::path::set_store_root_hook(store_holds_root);
    slean_rt::io::set_virtual_file_hook(virtual_file);
    slean_olean_abi::externs::set_held_part_hook(held_part_bytes);
    slean_olean::prevalidate::set_filler(fill_own);
}

/// spec 017 FR28: fills the region cache entry of module `name` from its own `.slean` at `slean`
/// (slean-olean's prevalidation workers, ahead of the import walk that reads it, which then maps
/// it): nothing for a module pack, which the walk builds from its rows (`read_own_pack`), nor
/// when the entry is there. What fails is the walk's to report, which decodes it again.
fn fill_own(slean: &str, name: &str) {
    let path = PathBuf::from(slean);
    let mut magic = [0u8; 8];
    let readable = std::fs::File::open(&path)
        .and_then(|mut f| std::io::Read::read_exact(&mut f, &mut magic))
        .is_ok();
    if !readable || slean_pack::raw::is_pack(&magic) {
        return;
    }
    let _ = slean_db::native::ensure_cached(&Held::Own(path), name, &search);
}

/// spec 017 FR28: the own `.slean` of module `m` (its path, then its dotted name) when an import
/// reads it from there (spec 017 FR44's (b): no `.olean` on disk, no store of its directory
/// holding it): what the import walk submits for filling ahead of it once the region cache is a
/// cold one.
pub fn own_slean_of(m: &Name) -> Option<(String, String)> {
    let m_file = crate::data::util::path::find_olean(m.clone()).ok()?;
    if crate::env::module_data::on_disk(&m_file) {
        return None;
    }
    let olean = PathBuf::from(m_file.to_string().as_str());
    let Held::Own(own) = slean_db::native::find_own(&olean)? else {
        return None;
    };
    let name = dotted(m)?;
    // The search-path directory: the `.olean` path without the module's own `A/B/C.olean`.
    let rel = name.len() + ".olean".len();
    let o = olean.to_str()?;
    let dir = o.get(..o.len().checked_sub(rel + 1)?)?;
    if slean_db::native::find_in_store(Path::new(dir), &name, &search).is_some() {
        return None;
    }
    sweep(Path::new(dir));
    Some((own.to_string_lossy().into_owned(), name))
}

/// spec 017 FR28: submits the own `.slean` files of the search-path directory `dir` (its tree, but
/// those with an `.olean` beside them) for filling behind the walk's own, once per process, when
/// the first of its modules is filled: none for a directory with a store, whose modules it holds.
fn sweep(dir: &Path) {
    static SWEPT: Mutex<Option<std::collections::HashSet<PathBuf>>> = Mutex::new(None);
    if !SWEPT
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get_or_insert_with(Default::default)
        .insert(dir.to_path_buf())
        || dir.join(STORE_FILE).is_file()
    {
        return;
    }
    fn walk(d: &Path, prefix: &mut Vec<String>, out: &mut Vec<(String, String)>) {
        let Ok(entries) = std::fs::read_dir(d) else {
            return;
        };
        for e in entries.flatten() {
            let path = e.path();
            let Ok(kind) = e.file_type() else { continue };
            let Some(stem) = path.file_stem().and_then(|s| s.to_str()) else {
                continue;
            };
            if kind.is_dir() {
                prefix.push(stem.to_string());
                walk(&path, prefix, out);
                prefix.pop();
            } else if path.extension().is_some_and(|x| x == "slean")
                && !path.with_extension("olean").exists()
                && !stem.starts_with('.')
            {
                prefix.push(stem.to_string());
                out.push((path.to_string_lossy().into_owned(), prefix.join(".")));
                prefix.pop();
            }
        }
    }
    let mut fills = Vec::new();
    walk(dir, &mut Vec::new(), &mut fills);
    slean_olean::prevalidate::submit_sweep(fills);
}

/// slean-db's `native::held_part_meta` as slean-rt's virtual file hook: `IO.FS.realPath` and `IO.FS.metadata` of a
/// store-held module part file the file system lacks (spec 017 FR45); for a part a package pack
/// holds (`pack_read::part_holder`, spec 017 FR54), a regular file of size 0 (the pack keeps no
/// part file's bytes) with the pack's modification time.
fn virtual_file(path: &[u8], need_size: bool) -> Option<slean_rt::io::VirtualFile> {
    let path = Path::new(std::str::from_utf8(path).ok()?);
    let (size, mtime) = match slean_db::native::held_part_meta(path, need_size, &search) {
        Some(meta) => meta,
        None => {
            let pack = crate::env::pack_read::part_holder(path)?;
            (0, std::fs::metadata(&pack).ok()?.modified().ok()?)
        }
    };
    let d = mtime.duration_since(std::time::UNIX_EPOCH).ok()?;
    Some(slean_rt::io::VirtualFile {
        size,
        mtime_sec: d.as_secs() as i64,
        mtime_nsec: d.subsec_nanos(),
    })
}

/// spec 017 FR45: the bytes of the module part file a search-path directory's store holds at `path`
/// (slean-db's `native::held_part`), which the file system lacks: slean-olean-abi's
/// `CompactedRegion.read` of such a path (`readModuleData (← findOLean m)` in a store-only
/// release), registered by [`install_store_hook`].
fn held_part_bytes(path: &str) -> Option<std::sync::Arc<[u8]>> {
    slean_db::native::held_part_bytes(Path::new(path), &search)
}

/// The module files decoded in memory (no writable cache) and not yet loaded, until both of a
/// module's chains are read.
fn memo() -> &'static Mutex<HashMap<(PathBuf, String), Files>> {
    static M: OnceLock<Mutex<HashMap<(PathBuf, String), Files>>> = OnceLock::new();
    M.get_or_init(Default::default)
}

/// The data or IR suffixes, in chain order.
fn suffixes(ir: bool) -> &'static [&'static str] {
    if ir {
        &slean_db::values::IR_SUFFIXES
    } else {
        &slean_db::values::DATA_SUFFIXES
    }
}

/// The regions of a module's parts given as bytes (its data parts, or with `ir` its IR parts), each
/// loaded with the earlier parts' regions, named as the files beside `stem` would be.
fn load(
    files: &[(&'static str, Vec<u8>)],
    stem: &Path,
    ir: bool,
    limit: usize,
) -> Result<Parts, IoError> {
    let mut deps: LArray<CompactedRegion> = LArray::new();
    let mut parts = LArray::new();
    for s in suffixes(ir).iter().take(limit) {
        let Some((_, bytes)) = files.iter().find(|(x, _)| x == s) else {
            break;
        };
        let fname = FilePath::mk(lean_obj::LString::new(&format!(
            "{}{s}",
            stem.to_string_lossy()
        )));
        let part = region::read_bytes(&fname, &LByteArray::from_slice(bytes), &deps)?;
        deps = deps.push(part.snd().clone());
        parts = parts.push(part);
    }
    Ok(parts)
}

fn os_bytes(s: &std::ffi::OsStr) -> std::borrow::Cow<'_, [u8]> {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        std::borrow::Cow::Borrowed(s.as_bytes())
    }
    #[cfg(not(unix))]
    {
        match s.to_str() {
            Some(t) => std::borrow::Cow::Borrowed(t.as_bytes()),
            None => std::borrow::Cow::Owned(s.to_string_lossy().into_owned().into_bytes()),
        }
    }
}

/// The regions of a module's cached part files (its data parts, or with `ir` its IR parts), mapped
/// as `.olean` files are, each with the earlier parts' regions.
fn read_cached(stem: &Path, ir: bool, limit: usize) -> Result<Parts, IoError> {
    // The entry's archive says which parts it holds (no `stat` a part; the region reader maps
    // them from the same archive, opened once).
    let archive = stem
        .parent()
        .and_then(|d| slean_olean::archive::shared(&os_bytes(d.as_os_str())))
        .filter(|a| a.content_addressed());
    let base = stem.file_name().map(os_bytes);
    let stem = stem.to_string_lossy();
    let mut fnames = LArray::new();
    let (mut p, mut name) = (String::new(), Vec::new());
    for s in suffixes(ir).iter().take(limit) {
        p.clear();
        p.push_str(&stem);
        p.push_str(s);
        let held = match (&archive, &base) {
            (Some(a), Some(b)) => {
                name.clear();
                name.extend_from_slice(b);
                name.extend_from_slice(s.as_bytes());
                a.find(&name).is_some()
            }
            _ => Path::new(&p).is_file(),
        };
        if !held {
            break;
        }
        fnames = fnames.push(FilePath::mk(lean_obj::LString::new(&p)));
    }
    crate::env::module_data::read_module_data_parts(&fnames)
}

/// spec 017 FR44: the parts of module `m` (its data parts, or with `ir` its IR parts) where it is
/// held: mapped from the region cache (written there first when it lacks them, DEC-2), or else
/// decoded in memory, the regions then named as the files beside `olean` would be.
fn read_held(
    held: &Held,
    name: &str,
    olean: &Path,
    ir: bool,
    limit: usize,
) -> Result<Parts, IoError> {
    note_held(held.path());
    // spec 011 FR26: what decided that the module is read from this `.slean` (an import image's
    // manifest records it): the file, the `.olean` path beside it, and the search path's stores (a
    // delta store's base is found among them)
    slean_olean::archive::note_input(held.path().as_os_str().as_encoded_bytes());
    slean_olean::archive::note_input(olean.as_os_str().as_encoded_bytes());
    for d in search() {
        slean_olean::archive::note_input(d.join(STORE_FILE).as_os_str().as_encoded_bytes());
    }
    let fail = |e: slean_db::Error| {
        crate::env::module_data::user_error(&format!(
            "failed to read '{}': {e}",
            held.path().display()
        ))
    };
    if let Some(stem) = slean_db::native::ensure_cached(held, name, &search) {
        let stem = stem.map_err(fail)?;
        return match read_cached(&stem, ir, limit) {
            // The entry, its archive's file closed since this process opened it (each region mapped),
            // was removed (a collection) or replaced (another process's fill) before a region was
            // read again: filled again if need be, and read once more from the archive now there.
            Err(e)
                if stem.parent().is_some_and(|d| {
                    slean_olean::archive::shared_gone(&os_bytes(d.as_os_str()))
                }) =>
            {
                match slean_db::native::ensure_cached(held, name, &search) {
                    Some(Ok(s)) => read_cached(&s, ir, limit),
                    _ => Err(e),
                }
            }
            r => r,
        };
    }
    let key = (held.path().to_path_buf(), name.to_owned());
    let hit = if ir {
        memo().lock().unwrap().remove(&key)
    } else {
        memo().lock().unwrap().get(&key).cloned()
    };
    let files = match hit {
        Some(f) => f,
        None => {
            let f = slean_db::native::module_files(held, name, &search).map_err(fail)?;
            if !ir {
                memo().lock().unwrap().insert(key, f.clone());
            }
            f
        }
    };
    load(&files, &olean.with_extension(""), ir, limit)
}

/// spec 017 FR44: the parts of module `m`, whose `.olean` `findOLean` resolved to `m_file`, from
/// its directory's store ((a) above); `None` when the directory has no store holding it.
pub fn read_store(m: &Name, m_file: &FilePath, ir: bool) -> Option<Result<Parts, IoError>> {
    // Nothing to do (no string built, no lookup) when no search-path directory has a store, as
    // with a toolchain of `.olean` files: every module of every import comes here.
    static ANY_STORE: OnceLock<bool> = OnceLock::new();
    let any = *ANY_STORE.get_or_init(|| {
        search().iter().any(|d| {
            d.join(STORE_FILE).is_file() || !crate::env::pack_read::package_packs(d).is_empty()
        })
    });
    if !any {
        return None;
    }
    let olean = m_file.to_string();
    // `SLEAN_OLEAN=1`: the module's `.olean`, when it exists, wins over the store.
    if slean_db::native::olean_only() && Path::new(olean.as_str()).exists() {
        return None;
    }
    let name = dotted(m)?;
    // The search-path directory: the `.olean` path without the module's own `A/B/C.olean`.
    let rel = name.len() + ".olean".len();
    let dir = olean
        .as_str()
        .get(..olean.as_str().len().checked_sub(rel + 1)?)?;
    // spec 017 FR54: a package pack of the directory holding the module, its objects built from
    // the pack's rows.
    if let Some(parts) = crate::env::pack_read::read_package(Path::new(dir), m, ir, usize::MAX) {
        if !ir {
            slean_olean_abi::externs::note_olean_read(Path::new(olean.as_str()));
        }
        return Some(parts);
    }
    let held = slean_db::native::find_in_store(Path::new(dir), &name, &search)?;
    Some(read_held(
        &held,
        &name,
        Path::new(olean.as_str()),
        ir,
        usize::MAX,
    ))
}

/// spec 017 FR44: the parts of module `m` from the first search-path directory whose store holds it
/// by name: the last resort, when its directory (the one `findOLean` resolved `m_file` into, by its
/// root's directory) has neither a store holding it, nor its `.olean`, nor its own `.slean`. A CDN
/// install leaves each package's Lake files in its own directory and its modules in the store of
/// one directory (the object's): `lake env lean`, leanchecker and run-time imports read them so.
/// The regions are named as the module's files in the store's directory.
pub fn read_any_store(m: &Name, m_file: &FilePath, ir: bool) -> Option<Result<Parts, IoError>> {
    let name = dotted(m)?;
    let olean = m_file.to_string();
    // The module's own `A/B/C.olean`, the dotted name's length plus the extension's.
    let rel = olean.as_str().get(
        olean
            .as_str()
            .len()
            .checked_sub(name.len() + ".olean".len())?..,
    )?;
    search().iter().find_map(|d| {
        let held = slean_db::native::find_in_store(d, &name, &search)?;
        Some(read_held(&held, &name, &d.join(rel), ir, usize::MAX))
    })
}

/// spec 017 DEC-9 (P1): the parts of the module whose `.olean` path is `m_file` (its data parts, or
/// with `ir` its IR parts) from its own `.slean` when that is a module pack (no `.olean` file is
/// beside it, which the caller asked): built from the pack's rows ([`crate::env::pack_read`]), no
/// region mapped. `None` otherwise.
pub fn read_own_pack(m_file: &FilePath, ir: bool) -> Option<Result<Parts, IoError>> {
    // The callers asked the file system that no `.olean` is there (`module_data::on_disk`).
    let olean = PathBuf::from(m_file.to_string().as_str());
    let own = olean.with_extension("slean");
    let mut magic = [0u8; 8];
    let mut f = std::fs::File::open(&own).ok()?;
    std::io::Read::read_exact(&mut f, &mut magic).ok()?;
    if !slean_pack::raw::is_pack(&magic) {
        return None;
    }
    note_held(&own);
    slean_olean::archive::note_input(own.as_os_str().as_encoded_bytes());
    if !ir {
        slean_olean_abi::externs::note_olean_read(&olean);
    }
    Some(crate::env::pack_read::read_parts(&own, ir, usize::MAX))
}

/// spec 017 FR44: the parts of module `m` from its own `.slean` beside `m_file` ((b) above), which
/// the caller found missing; `None` when there is no such `.slean`.
pub fn read_own(m: &Name, m_file: &FilePath, ir: bool) -> Option<Result<Parts, IoError>> {
    let olean = PathBuf::from(m_file.to_string().as_str());
    let held = slean_db::native::find_own(&olean)?;
    let name = dotted(m).unwrap_or_default();
    Some(read_held(&held, &name, &olean, ir, usize::MAX))
}

/// spec 017 FR44: the file `lean --deps` names for module `m`, whose `.olean` `findOLean` resolved
/// to `m_file`. That is the `.olean` when it is on disk, as stock prints it. Otherwise it is the
/// file that holds the module natively, where `readModuleData` reads it: its directory's store,
/// its own `.slean`, else the first search-path store holding it. A `make` rule built from the
/// list (`leanmake`'s `.depend` files) then names a file that exists. A store-held module's
/// `.olean` path answers `pathExists` in slean's runtime, which `make` does not see. `m_file` when
/// nothing holds the module.
pub fn deps_file(m: &Name, m_file: &FilePath) -> FilePath {
    let olean = m_file.to_string();
    let olean = olean.as_str();
    if Path::new(olean).exists() {
        return m_file.clone();
    }
    // spec 017 FR54: a module a package pack holds is named by the pack (`lib/lean/core.slean`).
    if let Some(p) = crate::env::pack_read::holder_of(Path::new(olean)) {
        return FilePath::mk(lean_obj::LString::new(&p.to_string_lossy()));
    }
    let holder = dotted(m).and_then(|name| {
        // The search-path directory: the `.olean` path without the module's own `A/B/C.olean`.
        let rel = name.len() + ".olean".len();
        let dir = olean.get(..olean.len().checked_sub(rel + 1)?)?;
        slean_db::native::find(Path::new(dir), &name, &search).or_else(|| {
            search()
                .iter()
                .find_map(|d| slean_db::native::find_in_store(d, &name, &search))
        })
    });
    match holder {
        Some(h) => FilePath::mk(lean_obj::LString::new(&h.path().to_string_lossy())),
        None => m_file.clone(),
    }
}

/// Whether `--setup` names the module's `.slean` or a store (its import artifacts' first path ends
/// in `.slean`): its path.
pub fn setup_slean(first: Option<&FilePath>) -> Option<PathBuf> {
    let p = first?.to_string();
    p.as_str()
        .ends_with(".slean")
        .then(|| PathBuf::from(p.as_str()))
}

/// spec 017 FR44: the first `limit` parts of module `m` (its data parts, or with `ir` its IR parts)
/// from the `.slean` `--setup` names for it (a module's own file, or a store holding it): as many as
/// the import artifacts list (Lake writes the lists it writes for `.olean` files, each path the
/// module's `.slean`: a plain import of a `module` reads no private part), the regions named as its
/// files in that directory would be.
pub fn read_setup(slean: &Path, m: &Name, ir: bool, limit: usize) -> Result<Parts, IoError> {
    let name = dotted(m).unwrap_or_default();
    // spec 035 FR22: a package pack (a CDN install's) holding the module, which Lake names as the
    // artifact of a module it holds.
    if crate::env::pack_read::is_package_pack(slean) {
        let dir = slean.parent().unwrap_or(Path::new(""));
        return crate::env::pack_read::read_package(dir, m, ir, limit).unwrap_or_else(|| {
            Err(crate::env::module_data::user_error(&format!(
                "{}: no module {name}",
                slean.display()
            )))
        });
    }
    let (held, olean) = if slean.file_name().is_some_and(|f| f == STORE_FILE) {
        let mut p = slean.parent().unwrap_or(Path::new("")).to_path_buf();
        p.extend(name.split('.'));
        (Held::Store(slean.to_path_buf()), p.with_extension("olean"))
    } else {
        (
            Held::Own(slean.to_path_buf()),
            slean.with_extension("olean"),
        )
    };
    read_held(&held, &name, &olean, ir, limit)
}

/// spec 017 FR46: saves `data` as one region (`saveModuleData path key data`'s bytes) in a `.slean`
/// at `path`, a one-part one-module store under the local profile (the REPL's pickles); written
/// under a temporary name and renamed into place.
pub fn save_object(path: &Path, key: &Name, data: &ModuleData) -> Result<(), IoError> {
    let fail = |m: String| {
        crate::env::module_data::user_error(&format!("failed to write '{}': {m}", path.display()))
    };
    // The region's bytes, saved to memory (slean-olean-abi's `capture_saves`): no file beside it.
    let fname = FilePath::mk(lean_obj::LString::new(
        &path.with_extension("olean").to_string_lossy(),
    ));
    let (saved, captured) = slean_olean_abi::externs::capture_saves(|| {
        crate::env::module_data::save_module_data(&fname, key, data)
    });
    saved?;
    let (_, bytes) = captured
        .into_iter()
        .next()
        .ok_or_else(|| fail("no region saved".into()))?;
    let enc = slean_db::values::encode_parts(vec![slean_db::values::PartsModule {
        name: vec![dotted(key).unwrap_or_default()],
        path: path.with_extension("olean"),
        parts: vec![(".olean".to_string(), bytes)],
    }])
    .map_err(|e| fail(e.to_string()))?;
    let file = slean_db::values::to_file_with(enc, slean_db::values::Profile::Local)
        .map_err(|e| fail(e.to_string()))?;
    let tmp = PathBuf::from(format!("{}.tmp.{}", path.display(), std::process::id()));
    std::fs::write(&tmp, file).map_err(|e| fail(e.to_string()))?;
    std::fs::rename(&tmp, path).map_err(|e| fail(e.to_string()))
}

/// spec 017 FR46: the region a `.slean` at `path` holds as its one module's `.olean` part (what
/// [`save_object`] wrote), read as `readModuleData` reads a file: decoded in memory, nothing
/// written.
pub fn read_object(path: &Path) -> Result<Prod<ModuleData, CompactedRegion>, IoError> {
    let fail = |m: String| {
        crate::env::module_data::user_error(&format!("failed to read '{}': {m}", path.display()))
    };
    let enc = slean_db::values::of_path(path)
        .map_err(|e| fail(e.to_string()))?
        .ok_or_else(|| fail("not a .slean store".into()))?;
    let dec = slean_db::values::decode(&enc).map_err(|e| fail(e.to_string()))?;
    if dec.modules.len() != 1 {
        return Err(fail(format!("{} modules, not one", dec.modules.len())));
    }
    let files = dec.module_files(0).map_err(|e| fail(e.to_string()))?;
    let (_, bytes) = files
        .iter()
        .find(|(s, _)| *s == ".olean")
        .ok_or_else(|| fail("no region".into()))?;
    let fname = FilePath::mk(lean_obj::LString::new(&path.to_string_lossy()));
    region::read_bytes(&fname, &LByteArray::from_slice(bytes), &LArray::new())
}

/// spec 017 FR48 tier 2: the proof-term cache entries of the modules this process elaborates, by
/// main module (perf-meta's elaboration adds them as each theorem's proof is stored, from the
/// commands' linter tasks; `lean -o M.slean` stores them in the module's `.slean`).
fn proof_entries() -> &'static std::sync::Mutex<HashMap<String, Vec<([u8; 32], Vec<u8>)>>> {
    static E: std::sync::OnceLock<std::sync::Mutex<HashMap<String, Vec<([u8; 32], Vec<u8>)>>>> =
        std::sync::OnceLock::new();
    E.get_or_init(Default::default)
}

/// spec 017 FR48 tier 2: adds proof-term cache entries (a key and its blob) to those the module
/// `main` (its dotted name) stores when written as a `.slean`.
pub fn add_proof_entries(main: &str, entries: Vec<([u8; 32], Vec<u8>)>) {
    proof_entries()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .entry(main.to_owned())
        .or_default()
        .extend(entries);
}

/// The proof-term cache entries added for the module `main`, taken (`write_module_slean`).
pub(crate) fn take_proof_entries(main: &str) -> Vec<([u8; 32], Vec<u8>)> {
    proof_entries()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .remove(main)
        .unwrap_or_default()
}

/// The `.slean` files (a module's own, a directory's store) this process read modules from.
/// spec 017 FR48 tier 2: the proof-term caches of the `.slean` files this process imported modules
/// from, indexed by key as they are first needed (a native build's module imports thousands of
/// its own `.slean` files: a lookup is one probe, not one a file).
#[derive(Default)]
struct ProofIndex {
    seen: std::collections::HashSet<PathBuf>,
    /// Noted, not yet indexed.
    pending: Vec<PathBuf>,
    caches: Vec<slean_db::values::ProofCache>,
    /// Each key's cache (the first file noted that stores it).
    keys: HashMap<[u8; 32], u32>,
    /// Whether the `.slean` files an import image's manifest recorded were noted (spec 011 FR26).
    replayed: bool,
}

fn proof_index() -> &'static std::sync::Mutex<ProofIndex> {
    static F: std::sync::OnceLock<std::sync::Mutex<ProofIndex>> = std::sync::OnceLock::new();
    F.get_or_init(Default::default)
}

fn note_held(path: &Path) {
    let mut ix = proof_index().lock().unwrap_or_else(|e| e.into_inner());
    // A store holds most of an import's modules: the last file noted is the next, mostly.
    if ix.pending.last().is_some_and(|p| p == path) {
        return;
    }
    if !ix.seen.contains(path) {
        ix.seen.insert(path.to_path_buf());
        ix.pending.push(path.to_path_buf());
    }
}

/// spec 017 FR48 tier 2: the blob stored for proof-term cache `key` in the `.slean` files this
/// process imported modules from (each file's cache mapped once, looked up in place), if any.
pub fn proof_entry(key: &[u8; 32]) -> Option<Vec<u8>> {
    let mut ix = proof_index().lock().unwrap_or_else(|e| e.into_inner());
    // spec 011 FR26: an import image hit without the walk read no `.slean`: the files its manifest
    // recorded the walk reading modules from stand for them
    if !ix.replayed {
        ix.replayed = true;
        for (p, id) in slean_olean::archive::inputs() {
            let path = PathBuf::from(String::from_utf8_lossy(&p).as_ref());
            if id.is_some() && p.ends_with(b".slean") && !ix.seen.contains(&path) {
                ix.seen.insert(path.clone());
                ix.pending.push(path);
            }
        }
    }
    for f in std::mem::take(&mut ix.pending) {
        if let Ok(Some(c)) = slean_db::values::ProofCache::of_path(&f) {
            let at = ix.caches.len() as u32;
            for k in c.keys() {
                ix.keys.entry(k).or_insert(at);
            }
            ix.caches.push(c);
        }
    }
    let at = *ix.keys.get(key)?;
    ix.caches[at as usize].find(key).map(<[u8]>::to_vec)
}

/// The components of the module name `m`, unescaped (`Foo.«3d»` is `["Foo", "3d"]`): what a store's
/// module table and a module's own `.slean` record it by (spec 017 FR45; [`dotted`] joins them).
pub(crate) fn components(m: &Name) -> Option<Vec<String>> {
    let mut parts = Vec::new();
    let mut n = m.clone();
    loop {
        let next = match n.view() {
            NameView::Anonymous => break,
            NameView::Str { pre, str } => {
                parts.push(str.as_str().to_owned());
                pre.clone()
            }
            NameView::Num { pre, i } => {
                parts.push(i.to_u64()?.to_string());
                pre.clone()
            }
        };
        n = next;
    }
    parts.reverse();
    Some(parts)
}

/// A module name's components, unescaped, joined with `.`.
pub(crate) fn dotted(m: &Name) -> Option<String> {
    components(m).map(|p| p.join("."))
}
