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

use crate::env::pack_read::Parts;
use lean_types::Prod;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::compacted_region::CompactedRegion;
use lean_types::lean::environment::ModuleData;
use slean_base::part::Part;
use slean_pack::adapter::InLibrary;
use slean_pack::held::{Found, Held};
use std::collections::HashMap;
use std::path::{Path, PathBuf};

/// Registers [`virtual_file`] with slean-rt (the driver at startup, and `lean_initialize` in a
/// program linked against slean's `libleanshared`).
pub fn install_pack_hooks() {
    slean_rt::io::set_virtual_file_hook(virtual_file);
    slean_rt::io::set_virtual_bytes_hook(|path| match hash_file(path) {
        Some((text, _)) => Some(text),
        None => library_ilean(&absolute(path)?),
    });
    slean_rt::io::set_virtual_names_hook(names_in_library);
}

/// slean-rt's virtual names hook: what `readDir` finds in a directory of Lean's own library, whose modules a pack holds
/// (`slean_pack::adapter::in_library`, spec 017 FR45), beside what's there.
fn names_in_library(path: &[u8]) -> Option<Vec<(String, bool)>> {
    match slean_pack::adapter::in_library(&absolute(path)?)?.1 {
        InLibrary::Directory(names) => Some(names),
        InLibrary::File => None,
    }
}

/// The `.ilean` at `path` that Lean's own library has in its pack, as stock Lean's release has it.
fn library_ilean(path: &Path) -> Option<Vec<u8>> {
    if !Part::Ilean.is(path) {
        return None;
    }
    slean_pack::adapter::in_library(path)?;
    slean_pack::ilean::get(path)
}

/// slean-rt's virtual file hook: `IO.FS.realPath` and `IO.FS.metadata` of a module part file the
/// file system lacks that a pack holds now, the module's own or a package's
/// (`slean_pack::adapter::held_part_pack`, spec 017 FR45, FR54): a regular file of size 0 (the pack
/// keeps no part file's bytes) with the pack's modification time. So too of the `.hash` files Lake
/// leaves beside the parts ([`hash_file`]), and of the rest of what Lean's own library has: its `.ilean` files, of
/// their size, and its directories ([`names_in_library`]).
fn virtual_file(path: &[u8], need_size: bool) -> Option<slean_rt::io::VirtualFile> {
    let (size, (mtime_sec, mtime_nsec), is_dir) = match hash_file(path) {
        Some((text, mtime)) => (text.len() as u64, mtime, false),
        None => {
            let path = absolute(path)?;
            let (pack, is) = match slean_pack::adapter::held_part_pack(&path) {
                Some(pack) => (pack, InLibrary::File),
                None => slean_pack::adapter::in_library(&path)?,
            };
            let text = need_size.then(|| library_ilean(&path)).flatten();
            let size = text.map_or(0, |text| text.len() as u64);
            (size, modified(&pack)?, is != InLibrary::File)
        }
    };
    Some(slean_rt::io::VirtualFile {
        size,
        mtime_sec,
        mtime_nsec,
        is_dir,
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
    slean_base::file::FileId::at(file, true).map(|id| id.written_at())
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

/// spec 017 FR44: the file `lean --deps` names for module `m`, whose `.olean` `findOLean` resolved
/// to `m_file`. That is the `.olean` when it is on disk, as stock prints it. Otherwise it is the
/// file that holds the module natively, where `readModuleData` reads it: its own `.slean`, else
/// the package pack of its directory (DEC-12). A `make` rule built from the list (`leanmake`'s
/// `.depend` files) then names a file that exists. `m_file` when nothing holds the module.
pub fn deps_file(m: &Name, m_file: &FilePath) -> FilePath {
    let pack = match crate::env::pack_read::find_at(m_file.clone(), m) {
        Ok((_, Some(Found::Held(held)))) => held.path().to_path_buf(),
        Ok((_, Some(Found::Other(own)))) => own,
        _ => return m_file.clone(),
    };
    FilePath::mk(lean_obj::LString::new(&pack.to_string_lossy()))
}

/// The `.slean` or store `--setup` names for the module (its import artifacts' first path), if any.
pub fn setup_slean(first: Option<&FilePath>) -> Option<PathBuf> {
    let p = PathBuf::from(first?.to_string().as_str());
    Part::Slean.is(&p).then_some(p)
}

/// spec 017 FR44: the first `limit` parts of module `m` (its data parts, or with `ir` its IR parts)
/// from the `.slean` `--setup` names for it (its module pack or a package pack): as many as the
/// import artifacts list (a plain import of a `module` reads no private part).
pub fn read_setup(slean: &Path, m: &Name, ir: bool, limit: usize) -> Result<Parts, IoError> {
    // spec 035 FR22: a package pack
    if crate::env::pack_read::is_package_pack(slean) {
        let pack = crate::env::pack_read::open_pack(slean)?;
        let row =
            slean_pack::held::row_of(&pack, &lean_types::names::kept(m)).ok_or_else(|| {
                crate::env::module_data::user_error(&format!("{}: no module {m}", slean.display()))
            })?;
        let held = Held::Package(slean.to_path_buf(), row);
        return crate::env::pack_read::read(&held, ir, limit);
    }
    if !crate::env::pack_read::is_pack_file(slean) {
        return Err(crate::env::module_data::user_error(&format!(
            "failed to read '{}': not a slean pack",
            slean.display()
        )));
    }
    note_held(slean);
    crate::env::pack_read::read_parts(slean, ir, limit)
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
    // (no file beside it)
    let olean = Part::Olean.beside(path).to_string_lossy().into_owned();
    let img = crate::env::module_data::image_of(olean, key, &data).map_err(fail)?;
    let module = lean_types::names::kept(key);
    let pack = slean_pack::adapter::module_pack(&module, &img, None, vec![])
        .map_err(|e| fail(e.to_string()))?;
    slean_base::replace::replace_file(path, &pack).map_err(|e| fail(e.to_string()))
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

/// spec 017 FR69: whether the C that `-c` asks for goes into the module's `.slean`, where Lake writes the file from for a
/// target that asks for it: Lake says so to a module's `lean -o M.slean -c M.c`. A run that anyone else asks for writes
/// the file that `-c` names.
pub(crate) fn c_in_slean() -> bool {
    let set = slean_base::env::SLEAN_INTERNAL_C_IN_SLEAN.get();
    set.is_some_and(|v| !v.is_empty())
}

/// spec 017 FR88: what the run was given to make its module of.
static GIVEN: lean_obj::session::SessionLocal<
    crate::sync::Mutex<Option<slean_pack::made_of::Given>>,
> = lean_obj::session::SessionLocal::new();

/// The run makes its module of `given`.
pub(crate) fn is_given(given: slean_pack::made_of::Given) {
    *GIVEN.get().lock().unwrap_or_else(|e| e.into_inner()) = Some(given);
}

/// spec 017 FR88: where the module that's to stand at `target` is written, if Lake puts it there itself, and what it's made of. (What the
/// user's code writes in the same run has another name.)
pub(crate) fn made_at(target: &Path) -> Option<(PathBuf, slean_pack::made_of::Given)> {
    let at = PathBuf::from(slean_base::env::SLEAN_INTERNAL_MADE_AT.get()?);
    let given = *GIVEN.get().lock().unwrap_or_else(|e| e.into_inner());
    given
        .filter(|_| slean_base::replace::is_beside(&at, target))
        .map(|given| (at, given))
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
/// in the module's `.slean`, not in a file of its own, and Lake's runs the second, [`c_in_slean`]):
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

pub(crate) fn note_held(path: &Path) {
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
