//! spec 017 FR44, FR54 (DEC-9): modules read from `.slean` files, slean's packs: for each module,
//! in the search-path directory `findOLean` resolved it to,
//! - (a) a package pack of the directory (`lib/lean/core.slean`, a CDN install's), when it holds
//!   the module;
//! - (b) the module's own `<dir>/M.slean`, a module pack (`lean -o M.slean`), when its `.olean` does
//!   not exist;
//! - (c) its `.olean` files, as before.
//!
//! A module read from a pack is built from its rows ([`crate::env::pack_read`]): nothing is mapped
//! from a region file and nothing is written beside the project's files. `SLEAN_PACK=0`
//! (`--olean`) reads `.olean` files only. `--setup` may name a module's `.slean` or a package pack
//! as its import artifacts' first path.

use lean_obj::LArray;
use lean_types::Prod;
use lean_types::init::prelude::{Name, NameView};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::compacted_region::CompactedRegion;
use lean_types::lean::environment::ModuleData;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

type Parts = LArray<Prod<ModuleData, CompactedRegion>>;

/// Registers [`virtual_file`] with slean-rt (the driver at startup, and `lean_initialize` in a
/// program linked against slean's `libleanshared`).
pub fn install_pack_hooks() {
    slean_rt::io::set_virtual_file_hook(virtual_file);
}

/// slean-rt's virtual file hook: `IO.FS.realPath` and `IO.FS.metadata` of a module part file the
/// file system lacks that a package pack holds (`pack_read::part_holder`, spec 017 FR45, FR54): a
/// regular file of size 0 (the pack keeps no part file's bytes) with the pack's modification time.
fn virtual_file(path: &[u8], _need_size: bool) -> Option<slean_rt::io::VirtualFile> {
    let path = Path::new(std::str::from_utf8(path).ok()?);
    let pack = crate::env::pack_read::part_holder(path)?;
    let mtime = std::fs::metadata(&pack).ok()?.modified().ok()?;
    let d = mtime.duration_since(std::time::UNIX_EPOCH).ok()?;
    Some(slean_rt::io::VirtualFile {
        size: 0,
        mtime_sec: d.as_secs() as i64,
        mtime_nsec: d.subsec_nanos(),
    })
}

/// spec 017 FR54: the parts of module `m`, whose `.olean` `findOLean` resolved to `m_file`, from a
/// package pack of its directory ((a) above); `None` when none holds it.
pub fn read_package_held(
    m: &Name,
    m_file: &FilePath,
    ir: bool,
    limit: usize,
) -> Option<Result<Parts, IoError>> {
    // Nothing to do (no string built, no lookup) when no search-path directory has a package pack,
    // as with a toolchain of `.olean` files: every module of every import comes here.
    static ANY_PACK: OnceLock<bool> = OnceLock::new();
    let any = *ANY_PACK.get_or_init(|| {
        crate::data::util::path::search_path_dirs()
            .iter()
            .any(|d| !crate::env::pack_read::package_packs(Path::new(d)).is_empty())
    });
    if !any {
        return None;
    }
    let olean = m_file.to_string();
    // `SLEAN_PACK=0`: the module's `.olean`, when it exists, wins over the pack.
    if crate::env::module_data::olean_forced()
        && crate::env::fs_view::exists(Path::new(olean.as_str()))
    {
        return None;
    }
    // spec 017 DEC-12: the module's own `.slean` beside the package pack (an installed package's
    // module edited in place) overrides it
    if crate::env::pack_read::is_pack_file(&Path::new(olean.as_str()).with_extension("slean")) {
        return None;
    }
    let dir = search_dir(m, olean.as_str())?;
    let parts = crate::env::pack_read::read_package(Path::new(dir), m, ir, limit)?;
    if !ir {
        slean_olean_abi::externs::note_olean_read(Path::new(olean.as_str()));
    }
    Some(parts)
}

/// The search-path directory of module `m` whose `.olean` path is `olean`: the path without the
/// module's own `A/B/C.olean`.
fn search_dir<'a>(m: &Name, olean: &'a str) -> Option<&'a str> {
    let rel = dotted(m)?.len() + ".olean".len();
    olean.get(..olean.len().checked_sub(rel + 1)?)
}

/// spec 017 DEC-13: [`read_own_pack`] of module `m`, but when its own `.slean` is gone since the
/// import saw it, the module's parts from its directory's package pack: another process compacted
/// the module pack into the package pack (renamed into place first, then the module pack deleted)
/// between the import's look at the directory and its read. The import's view of the file system
/// is then asked again ([`crate::env::fs_view::recheck`]: the directory's listing, the files'
/// identities and headers, the package packs and the packs opened at their paths, a pack swapped
/// in being another identity). A failed read of a module pack still there is the error it was.
pub fn read_own_pack_or_held(
    m: &Name,
    m_file: &FilePath,
    ir: bool,
    limit: usize,
) -> Option<Result<Parts, IoError>> {
    let read = read_own_pack(m_file, ir, limit);
    let Some(Err(e)) = read else {
        return read;
    };
    let olean = m_file.to_string();
    // (the file system itself: the import's view still lists the module pack)
    if Path::new(olean.as_str()).with_extension("slean").exists() {
        return Some(Err(e));
    }
    crate::env::fs_view::recheck();
    let held = search_dir(m, olean.as_str())
        .and_then(|dir| crate::env::pack_read::read_package(Path::new(dir), m, ir, limit));
    Some(held.unwrap_or(Err(e)))
}

/// spec 017 DEC-9 (P1): the parts of the module whose `.olean` path is `m_file` (its data parts, or
/// with `ir` its IR parts) from its own `.slean` when that is a module pack (no `.olean` file is
/// beside it, which the caller asked): built from the pack's rows ([`crate::env::pack_read`]), no
/// region mapped. `None` otherwise.
pub fn read_own_pack(m_file: &FilePath, ir: bool, limit: usize) -> Option<Result<Parts, IoError>> {
    // The callers asked the file system that no `.olean` is there (`module_data::on_disk`).
    let olean = PathBuf::from(m_file.to_string().as_str());
    let own = olean.with_extension("slean");
    // (its header read once while it is unchanged, spec 044 FR22)
    if !crate::env::pack_read::is_pack_file(&own) {
        return None;
    }
    note_held(&own);
    if !ir {
        slean_olean_abi::externs::note_olean_read(&olean);
    }
    Some(crate::env::pack_read::read_parts(&own, ir, limit))
}

/// spec 017 FR44: the file `lean --deps` names for module `m`, whose `.olean` `findOLean` resolved
/// to `m_file`. That is the `.olean` when it is on disk, as stock prints it. Otherwise it is the
/// file that holds the module natively, where `readModuleData` reads it: its own `.slean`, else
/// the package pack of its directory (DEC-12). A `make` rule built from the list (`leanmake`'s
/// `.depend` files) then names a file that exists. `m_file` when nothing holds the module.
pub fn deps_file(_m: &Name, m_file: &FilePath) -> FilePath {
    let olean = m_file.to_string();
    let olean = Path::new(olean.as_str());
    if olean.exists() {
        return m_file.clone();
    }
    let own = olean.with_extension("slean");
    if crate::env::pack_read::is_pack_file(&own) {
        return FilePath::mk(lean_obj::LString::new(&own.to_string_lossy()));
    }
    // spec 017 FR54: a module a package pack holds is named by the pack (`lib/lean/core.slean`).
    if let Some(p) = crate::env::pack_read::holder_of(olean) {
        return FilePath::mk(lean_obj::LString::new(&p.to_string_lossy()));
    }
    m_file.clone()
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
/// from the `.slean` `--setup` names for it (a module pack, or a package pack holding it): as many
/// as the import artifacts list (Lake writes the lists it writes for `.olean` files, each path the
/// module's `.slean`: a plain import of a `module` reads no private part).
pub fn read_setup(slean: &Path, m: &Name, ir: bool, limit: usize) -> Result<Parts, IoError> {
    let name = dotted(m).unwrap_or_default();
    // spec 035 FR22: a package pack (a CDN install's) holding the module, which Lake names as the
    // artifact of a module it holds: its header read once while the file is unchanged (a header
    // names its package's pack for each part of each import it holds, Mathlib's 9,117 modules
    // twice each; spec 044 FR22)
    if crate::env::pack_read::is_package_pack(slean) {
        let dir = slean.parent().unwrap_or(Path::new(""));
        return crate::env::pack_read::read_package(dir, m, ir, limit).unwrap_or_else(|| {
            Err(crate::env::module_data::user_error(&format!(
                "{}: no module {name}",
                slean.display()
            )))
        });
    }
    let not_a_pack = || {
        crate::env::module_data::user_error(&format!(
            "failed to read '{}': not a slean pack",
            slean.display()
        ))
    };
    let own = crate::env::pack_read::is_pack_file(slean).then(|| {
        note_held(slean);
        crate::env::pack_read::read_parts(slean, ir, limit)
    });
    match own {
        Some(Ok(parts)) => Ok(parts),
        // spec 017 DEC-13: a module pack another process compacted into its directory's package
        // pack since Lake named it ([`read_own_pack_or_held`])
        own if !slean.exists() => {
            crate::env::fs_view::recheck();
            let olean = slean.with_extension("olean");
            let olean = olean.to_string_lossy();
            let held = search_dir(m, &olean)
                .and_then(|dir| crate::env::pack_read::read_package(Path::new(dir), m, ir, limit));
            match (held, own) {
                (Some(parts), _) => parts,
                (None, Some(Err(e))) => Err(e),
                (None, _) => Err(not_a_pack()),
            }
        }
        Some(Err(e)) => Err(e),
        None => Err(not_a_pack()),
    }
}

/// spec 017 FR46: saves `data` (`saveModuleData path key data`'s region) in a `.slean` at `path`, a
/// module pack of the one part (the REPL's pickles); written under a temporary name and renamed
/// into place.
pub fn save_object(path: &Path, key: &Name, data: &ModuleData) -> Result<(), IoError> {
    let fail = |m: String| {
        crate::env::module_data::user_error(&format!("failed to write '{}': {m}", path.display()))
    };
    // The region's bytes, saved to memory (slean-olean-abi's `capture_saves`): no file beside it.
    let olean = path.with_extension("olean");
    let fname = FilePath::mk(lean_obj::LString::new(&olean.to_string_lossy()));
    let (saved, captured) = slean_olean_abi::externs::capture_saves(|| {
        crate::env::module_data::save_module_data(&fname, key, data)
    });
    saved?;
    let (_, bytes) = captured
        .into_iter()
        .next()
        .ok_or_else(|| fail("no region saved".into()))?;
    let part = slean_olean::image::Part::from_vec(olean, bytes).map_err(|e| fail(e.to_string()))?;
    let img = slean_olean::image::Image::from_parts(vec![part]).map_err(|e| fail(e.to_string()))?;
    let pack =
        slean_pack::adapter::module_pack(&dotted(key).unwrap_or_default(), &img, None, vec![])
            .map_err(|e| fail(e.to_string()))?;
    let tmp = PathBuf::from(format!("{}.tmp.{}", path.display(), std::process::id()));
    std::fs::write(&tmp, pack).map_err(|e| fail(e.to_string()))?;
    std::fs::rename(&tmp, path).map_err(|e| fail(e.to_string()))
}

/// spec 017 FR46: the one part a `.slean` module pack at `path` holds (what [`save_object`] wrote),
/// read as `readModuleData` reads a file: built from the pack's rows, nothing written.
pub fn read_object(path: &Path) -> Result<Prod<ModuleData, CompactedRegion>, IoError> {
    let parts = crate::env::pack_read::read_parts(path, false, 1)?;
    parts.iter().next().cloned().ok_or_else(|| {
        crate::env::module_data::user_error(&format!(
            "failed to read '{}': no module data",
            path.display()
        ))
    })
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

/// spec 017 FR62: the `.ilean` of each module this process elaborates and writes as a `.slean`, by
/// the `.slean`'s path less its extension (`lean -o M.slean -i M.ilean` stores it in the module's
/// `.slean`, not a file of its own): runs writing two packages' modules of one name at once each
/// take their own (Lake's tests "identical providers", "similar providers").
fn ileans() -> &'static std::sync::Mutex<HashMap<String, Vec<u8>>> {
    static E: std::sync::OnceLock<std::sync::Mutex<HashMap<String, Vec<u8>>>> =
        std::sync::OnceLock::new();
    E.get_or_init(Default::default)
}

/// spec 017 FR62: the `.ilean` (its JSON) the module written as the `.slean` at `stem` (its path
/// less the extension) stores.
pub(crate) fn put_ilean(stem: &str, json: Vec<u8>) {
    ileans()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(stem.to_owned(), json);
}

/// The `.ilean` put for the `.slean` at `stem`, taken (`write_module_slean`).
pub(crate) fn take_ilean(stem: &str) -> Option<Vec<u8>> {
    ileans()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .remove(stem)
}

/// The proof-term cache entries added for the module `main`, taken (`write_module_slean`).
pub(crate) fn take_proof_entries(main: &str) -> Vec<([u8; 32], Vec<u8>)> {
    proof_entries()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .remove(main)
        .unwrap_or_default()
}

/// The module packs this process read modules from.
/// spec 017 FR48 tier 2: the proof-term caches of the `.slean` files this process imported modules
/// from, indexed by key as they are first needed (a native build's module imports thousands of
/// its own `.slean` files: a lookup is one probe, not one a file).
#[derive(Default)]
struct ProofIndex {
    seen: std::collections::HashSet<PathBuf>,
    /// Noted, not yet indexed.
    pending: Vec<PathBuf>,
    caches: Vec<slean_pack::records::ProofCache>,
    /// Each key's cache (the first file noted that stores it).
    keys: HashMap<[u8; 32], u32>,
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

/// spec 017 FR48 tier 2: the blob stored for proof-term cache `key` in the module packs this
/// process imported modules from (each file's cache mapped once, looked up in place), if any.
pub fn proof_entry(key: &[u8; 32]) -> Option<Vec<u8>> {
    let mut ix = proof_index().lock().unwrap_or_else(|e| e.into_inner());
    for f in std::mem::take(&mut ix.pending) {
        if let Some(c) = slean_pack::records::ProofCache::of_path(&f) {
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

/// The components of the module name `m`, unescaped (`Foo.«3d»` is `["Foo", "3d"]`): what a
/// pack's module table records it by (spec 017 FR45; [`dotted`] joins them).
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

/// A module name's key ([`slean_base::modname::join`] of its components: `Fc.Arxiv.«2607.27197»`).
pub(crate) fn dotted(m: &Name) -> Option<String> {
    components(m).map(|p| slean_base::modname::join(&p))
}
