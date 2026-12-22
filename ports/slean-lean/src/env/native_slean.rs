//! spec 017 FR44, FR54 (DEC-9): modules read from `.slean` files, slean's packs: for each module,
//! in the search-path directory `findOLean` resolved it to (`slean_pack::held::own_by`'s order),
//! - (a) its `.olean` files, when they are there;
//! - (b) the module's own `<dir>/M.slean`, a module pack (`lean -o M.slean`); none when that file
//!   holds nothing (a build of the module that failed);
//! - (c) a package pack of the directory (`lib/lean/core.slean`, a CDN install's), when it holds
//!   the module.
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
use slean_pack::held::Own;
use std::collections::HashMap;
use std::path::{Path, PathBuf};

type Parts = LArray<Prod<ModuleData, CompactedRegion>>;

/// Registers [`virtual_file`] with slean-rt (the driver at startup, and `lean_initialize` in a
/// program linked against slean's `libleanshared`).
pub fn install_pack_hooks() {
    slean_rt::io::set_virtual_file_hook(virtual_file);
    slean_rt::io::set_virtual_bytes_hook(|path| Some(hash_file(path)?.0));
}

/// slean-rt's virtual file hook: `IO.FS.realPath` and `IO.FS.metadata` of a module part file the
/// file system lacks that a pack holds now, the module's own or a package's
/// (`slean_pack::adapter::held_part_pack`, spec 017 FR45, FR54): a regular file of size 0 (the pack
/// keeps no part file's bytes) with the pack's modification time. So too of the `.hash` files Lake
/// leaves beside the parts ([`hash_file`]).
fn virtual_file(path: &[u8], _need_size: bool) -> Option<slean_rt::io::VirtualFile> {
    let (size, (mtime_sec, mtime_nsec)) = match hash_file(path) {
        Some((text, mtime)) => (text.len() as u64, mtime),
        None => {
            let pack = slean_pack::adapter::held_part_pack(&absolute(path)?)?;
            (0, modified(&pack)?)
        }
    };
    Some(slean_rt::io::VirtualFile {
        size,
        mtime_sec,
        mtime_nsec,
    })
}

/// The path a program gives a file, in the session's directory when it is relative. (Lake's records
/// are found by the build directory their path goes through.)
fn absolute(path: &[u8]) -> Option<PathBuf> {
    let path = Path::new(std::str::from_utf8(path).ok()?);
    std::path::absolute(crate::env::fs_view::resolve_path(path)).ok()
}

/// The modification time of `file`.
fn modified(file: &Path) -> Option<(i64, u32)> {
    let mtime = std::fs::metadata(file).ok()?.modified().ok()?;
    Some(slean_pack::lake_traces::mtime_of(mtime))
}

/// spec 017 FR45: the text and the time of the `.hash` file at `path` that stock Lake would have left
/// beside an artifact of a module it built, when a pack holds the module: a part's hash is in the
/// pack (`slean_pack::adapter::held_hash_file`), another artifact's (the `.ilean`'s, a `.c`'s) among
/// Lake's records. TorchLean names the proofs it keeps by its imports' `.olean.hash` files and leaves
/// out those it does not find: with only the parts to be found, an edit of an import would have kept
/// the proofs from before it.
fn hash_file(path: &[u8]) -> Option<(Vec<u8>, (i64, u32))> {
    let path = absolute(path.ends_with(b".hash").then_some(path)?)?;
    let artifact = Path::new(path.to_str()?.strip_suffix(".hash")?);
    if let Some((pack, hash)) = slean_pack::adapter::held_hash_file(artifact) {
        return Some((format!("{hash:016x}").into_bytes(), modified(&pack)?));
    }
    let record = slean_pack::lake_traces::get_now(&path)?;
    Some((record.data, record.mtime))
}

/// spec 017 FR54: the parts of module `m`, whose `.olean` `findOLean` resolved to `m_file`, from a
/// package pack of its directory ((a) above); `None` when none holds it.
pub fn read_package_held(
    m: &Name,
    m_file: &FilePath,
    ir: bool,
    limit: usize,
) -> Option<Result<Parts, IoError>> {
    let olean = m_file.to_string();
    // spec 017 DEC-12: a module whose own files are there is none of the package pack's
    if crate::env::pack_read::own_files(Path::new(olean.as_str())) != Own::Unsaid {
        return None;
    }
    let dir = search_dir(m, olean.as_str())?;
    let parts = crate::env::pack_read::read_package(Path::new(dir), m, ir, limit)?;
    slean_olean_abi::externs::note_olean_read(Path::new(olean.as_str()), ir);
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
    slean_olean_abi::externs::note_olean_read(&olean, ir);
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
    let pack = match crate::env::pack_read::own_files(olean) {
        Own::Pack(own) => Some(own),
        Own::Apart => None,
        // spec 017 FR54: a module a package pack holds is named by the pack (`lib/lean/core.slean`).
        Own::Unsaid => crate::env::pack_read::holder_of(olean),
    };
    pack.map_or_else(
        || m_file.clone(),
        |p| FilePath::mk(lean_obj::LString::new(&p.to_string_lossy())),
    )
}

/// The `.slean` or store `--setup` names for the module (its import artifacts' first path), if any.
pub fn setup_slean(first: Option<&FilePath>) -> Option<PathBuf> {
    let p = first?.to_string();
    p.as_str()
        .ends_with(".slean")
        .then(|| PathBuf::from(p.as_str()))
}

/// spec 015 FR4: notes that the import read module `m` from `first`, the first file its setup names.
pub fn note_artifact(m: &Name, first: Option<&FilePath>) {
    if let (Some(m), Some(f)) = (dotted(m), first) {
        slean_olean_abi::externs::note_artifact_read(Path::new(f.to_string().as_str()), &m);
    }
}

/// spec 017 FR44: the first `limit` parts of module `m` (its data parts, or with `ir` its IR parts)
/// from the `.slean` `--setup` names for it (its module pack or a package pack): as many as the
/// import artifacts list (a plain import of a `module` reads no private part).
pub fn read_setup(slean: &Path, m: &Name, ir: bool, limit: usize) -> Result<Parts, IoError> {
    let name = dotted(m).unwrap_or_default();
    // spec 035 FR22, spec 044 FR22: a package pack, its header read once while it is unchanged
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

/// spec 017 FR46: saves the value `data` (a REPL's pickle) in a `.slean` at `path`, a module pack of the
/// one part: a module of no constants with one extension's entry, `data` (a pack holds modules, and
/// refuses any other value's region); written under a temporary name and renamed into place.
pub fn save_object(path: &Path, key: &Name, data: lean_obj::Obj) -> Result<(), IoError> {
    use lean_obj::LArray;
    use lean_types::ProdApi as _;
    let entry = Prod::new(key.clone(), LArray::from_vec(vec![data]));
    let none = || LArray::from_vec(vec![]);
    let data = lean_types::compat::module_data_mk(
        false,
        LArray::from_vec(vec![]),
        none(),
        LArray::from_vec(vec![]),
        none(),
        LArray::from_vec(vec![entry]),
    );
    let fail = |m: String| {
        crate::env::module_data::user_error(&format!("failed to write '{}': {m}", path.display()))
    };
    // The region's bytes, saved to memory (slean-olean-abi's `capture_saves`): no file beside it.
    let olean = path.with_extension("olean");
    let fname = FilePath::mk(lean_obj::LString::new(&olean.to_string_lossy()));
    let (saved, captured) = slean_olean_abi::externs::capture_saves(|| {
        crate::env::module_data::save_module_data_own(&fname, key, &data)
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

/// spec 017 FR46: the value [`save_object`] wrote at `path`, built from the pack's rows, nothing written,
/// and the region that holds it.
pub fn read_object(path: &Path) -> Result<(lean_obj::Obj, CompactedRegion), IoError> {
    use lean_types::ProdApi as _;
    use lean_types::lean::environment::ModuleDataApi as _;
    let parts = crate::env::pack_read::read_parts(path, false, 1)?;
    let value = |part: &Prod<ModuleData, CompactedRegion>| {
        let entry = part
            .fst()
            .entries()
            .iter()
            .next()?
            .snd()
            .iter()
            .next()?
            .clone();
        Some((entry, part.snd().clone()))
    };
    parts.iter().next().and_then(value).ok_or_else(|| {
        crate::env::module_data::user_error(&format!(
            "failed to read '{}': it holds no value",
            path.display()
        ))
    })
}

/// spec 017 FR48 tier 2: the proof-term cache entries of the module the bound session elaborates
/// (perf-meta's elaboration adds them as each theorem's proof is stored, from the commands' linter
/// tasks; `lean -o M.slean` stores them in the module's `.slean`). Each run's own (spec 044 FR3): runs
/// of one process may elaborate two packages' modules of one name at once.
static PROOF_ENTRIES: lean_obj::session::SessionLocal<
    crate::sync::Mutex<Vec<([u8; 32], Vec<u8>)>>,
> = lean_obj::session::SessionLocal::new();

/// spec 017 FR48 tier 2: adds proof-term cache entries (a key and its blob) to those the bound
/// session's module stores when written as a `.slean`.
pub fn add_proof_entries(entries: Vec<([u8; 32], Vec<u8>)>) {
    PROOF_ENTRIES
        .get()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .extend(entries);
}

/// spec 017 FR69: set (to `1`) by Lake for a module's `lean -o M.slean -c M.c`, whose C then goes into
/// the `.slean`, Lake writing the file for a target that asks for it. A run anyone else asks for
/// writes the file `-c` names.
pub const C_IN_SLEAN: &str = "SLEAN_INTERNAL_C_IN_SLEAN";

/// Whether Lake asked for that ([`C_IN_SLEAN`]) in the bound session's run (spec 044 FR8: a session's
/// own variable first, as a Lake worker runs several modules' `lean` in one process).
pub(crate) fn c_in_slean() -> bool {
    match slean_rt::session::env_var(C_IN_SLEAN) {
        Some(v) => v.is_some_and(|v| !v.is_empty()),
        None => std::env::var_os(C_IN_SLEAN).is_some_and(|v| !v.is_empty()),
    }
}

/// Which text of its own a module written as a `.slean` keeps there ([`put_text`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum ModuleText {
    /// spec 017 FR62: its `.ilean`'s JSON.
    Ilean,
    /// spec 017 FR69: its C.
    C,
}

type ModuleTexts = HashMap<(String, ModuleText), Vec<u8>>;

/// spec 017 FR62, FR69: the `.ilean` and the C of each module this process elaborates and writes as
/// a `.slean`, by the `.slean`'s path less its extension (`lean -o M.slean -i M.ilean` stores the first
/// in the module's `.slean`, not in a file of its own, and Lake's runs the second, [`C_IN_SLEAN`]):
/// runs writing two packages' modules of one name at once each take their own (Lake's tests
/// "identical providers", "similar providers").
fn texts() -> &'static crate::sync::Mutex<ModuleTexts> {
    static E: crate::sync::OnceLock<crate::sync::Mutex<ModuleTexts>> = crate::sync::OnceLock::new();
    E.get_or_init(Default::default)
}

/// The text `kind` the module written as the `.slean` at `stem` (its path less the extension)
/// stores.
pub(crate) fn put_text(stem: &str, kind: ModuleText, text: Vec<u8>) {
    texts()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert((stem.to_owned(), kind), text);
}

/// The text put for the `.slean` at `stem`, taken (`write_module_slean`).
pub(crate) fn take_text(stem: &str, kind: ModuleText) -> Option<Vec<u8>> {
    texts()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .remove(&(stem.to_owned(), kind))
}

/// The proof-term cache entries added in the bound session, taken (`write_module_slean`).
pub fn take_proof_entries() -> Vec<([u8; 32], Vec<u8>)> {
    std::mem::take(
        &mut *PROOF_ENTRIES
            .get()
            .lock()
            .unwrap_or_else(|e| e.into_inner()),
    )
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

fn proof_index() -> &'static crate::sync::Mutex<ProofIndex> {
    static F: crate::sync::OnceLock<crate::sync::Mutex<ProofIndex>> = crate::sync::OnceLock::new();
    F.get_or_init(Default::default)
}

fn note_held(path: &Path) {
    let mut ix = proof_index().lock().unwrap_or_else(|e| e.into_inner());
    // A store holds most of an import's modules: the last file noted is the next, mostly.
    if ix.pending.last().is_some_and(|p| p == path) {
        return;
    }
    if !ix.seen.contains(path) {
        // spec 044 FR51: the process's
        slean_rt::alloc::persistent(|| {
            ix.seen.insert(path.to_path_buf());
            ix.pending.push(path.to_path_buf());
        });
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
