//! spec 017 FR45, FR54 (DEC-9): where a module is held natively, as `lean` finds it ([`own_by`]'s
//! order: its `.olean` files, its own `.slean`, a module pack, else a package pack of its
//! search-path directory), and what Lake's native builds read of it: its part files, its content id
//! and Lake's hashes of its parts.

use crate::adapter;
use crate::raw::Pack;
use std::path::{Path, PathBuf};

/// spec 017 FR80: which modules of a package's pack are those of the directory that the pack lies in.
///
/// What an install left ([`crate::cdn::install::PACK_FILE`]) holds the modules of several packages, and lies in the directory
/// of each. There it stands for that one's modules, and for no other's. Any other, as Lean's own library, is all of its
/// directory. (In 1.9.0 and 1.10.0 an install's stood for all of its modules in each directory. So Mathlib was found in the
/// first directory of the search path, another package's, and what had been built in its own since was never looked at:
/// `lake env leanchecker` accepted a module of Mathlib's that had been edited, a proof of `False` in it, having checked the
/// one installed.)
#[derive(Clone, Debug)]
pub struct Whose(Option<String>);

impl Whose {
    /// Those of the pack `file`, by its path in the directory.
    pub fn of(file: &Path) -> Whose {
        if file.file_name() != Some(crate::cdn::install::PACK_FILE.as_ref()) {
            return Whose(None);
        }
        let at = |lib: &Path| crate::lake_traces::split_if(lib, |of| of == "lib/lean");
        let package = file.parent().and_then(|lib| {
            // (the second: by a link to the directory)
            at(lib).or_else(|| at(&lib.canonicalize().ok()?))
        });
        // (in a directory that's no package's it stands for nobody's: no package's name is empty)
        Whose(Some(
            package.map_or(String::new(), |(_, package, _)| package),
        ))
    }

    /// Whether the module `row` of `pack`, that file, is one of them.
    pub fn has(&self, pack: &Pack, row: u32) -> bool {
        let of = |package: &String| !package.is_empty() && pack.package_of(row) == Ok(package);
        self.0.as_ref().is_none_or(of)
    }
}

/// Where a module is held natively.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Held {
    /// A package pack of its search-path directory (`lib/lean/core.slean`, a CDN install's).
    Package(PathBuf),
    /// Its own `.slean`, a module pack (`lean -o M.slean`).
    Own(PathBuf),
}

impl Held {
    /// The pack's file.
    pub fn path(&self) -> &Path {
        match self {
            Held::Package(p) | Held::Own(p) => p,
        }
    }
}

/// What the files beside a module's `.olean` path say of the packs that may hold it ([`own_by`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Own {
    /// The module is its own `.slean`, a module pack.
    Pack(PathBuf),
    /// No pack is the module: its `.olean` files are there, or a `.slean` holding nothing
    /// ([`hide`]).
    Apart,
    /// Nothing: a package pack of its directory may hold it.
    Unsaid,
    /// The module is its own `.slean`, but one that a slean with another number made (spec 017 FR73):
    /// a build makes it again, and nothing else can read it.
    Other(PathBuf),
}

/// What a `.slean` is ([`own_by`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Is {
    /// A module's own pack, which this slean reads.
    Pack,
    /// A pack of another number (spec 017 FR73).
    Other,
    /// A package's pack, which this slean reads: no module's own file, whatever it is called.
    Package,
    /// No pack, or no file.
    None,
}

impl Is {
    /// What the file that begins with `head` (104 bytes, or the whole file) is.
    pub fn of(head: &[u8]) -> Is {
        match (crate::raw::is_pack(head), crate::raw::is_ours(head)) {
            (false, _) => Is::None,
            (true, false) => Is::Other,
            (true, true) if crate::raw::is_package(head) => Is::Package,
            (true, true) => Is::Pack,
        }
    }
}

/// The one place that says which of the files holding a module is the module, which every reader
/// asks (with its own view of the file system): the last written.
/// - Its `.olean` files, `olean` the first: a build that writes a pack removes them, so they are a
///   later build's, stock Lean's or one under `SLEAN_PACK=0`.
/// - Else its own `.slean`, which its last build wrote, or nothing, while it has no outputs
///   ([`hide`]).
/// - Else ([`Own::Unsaid`]) a package pack, which holds the version its install brought, whatever its name:
///   `core.slean` is no module `core`.
///
/// (Dec 21: slean-ir had the package's first: programs and native code kept the code from before
/// every edit. All readers had it before the `.olean` files: what stock Lean had built since was
/// never read.)
pub fn own_by(olean: &Path, exists: impl Fn(&Path) -> bool, is: impl Fn(&Path) -> Is) -> Own {
    let own = olean.with_extension("slean");
    if exists(olean) {
        return Own::Apart;
    }
    match is(&own) {
        Is::Pack => Own::Pack(own),
        Is::Other => Own::Other(own),
        Is::None if exists(&own) => Own::Apart,
        Is::None | Is::Package => Own::Unsaid,
    }
}

/// [`own_by`] as the file system is, unobserved.
pub(crate) fn own_of(olean: &Path) -> Own {
    own_by(olean, Path::exists, is)
}

/// [`own_by`] as the file system is, what it asks observed (spec 031 FR106: what a recorded `lake
/// build` looked for, absent files included), and with the modules held in RAM (spec 017 DEC-13's
/// in-memory build mode).
pub(crate) fn own_observed(olean: &Path) -> Own {
    let is = |p: &Path| {
        if crate::mem_store::is_enabled() && crate::mem_store::global().contains_path(p) {
            Is::Pack
        } else if slean_base::observe::is_file(p) {
            is(p)
        } else {
            Is::None
        }
    };
    own_by(olean, |p| slean_base::observe::exists(p), is)
}

/// What the file at `path` is.
pub fn is(path: &Path) -> Is {
    let mut head = [0u8; crate::format::MADE_AT + 16];
    let read =
        std::fs::File::open(path).and_then(|mut f| std::io::Read::read_exact(&mut f, &mut head));
    read.map_or(Is::None, |()| Is::of(&head))
}

/// The module with key `name` ([`slean_base::modname`]) of the search-path directory `dir`, as `lean`
/// reads it ([`own_by`]), when a pack holds it ([`own_observed`]).
pub fn find(dir: &Path, name: &str) -> Option<Held> {
    match own_observed(&slean_base::modname::path(dir, name, "olean")) {
        Own::Pack(own) => Some(Held::Own(own)),
        Own::Apart | Own::Other(_) => None,
        Own::Unsaid => adapter::package_pack_holding(dir, name).map(Held::Package),
    }
}

/// [`find`] for a reader whose questions are none of a recorded build's (the
/// compiler of a module's IR, `leanchecker`): it asks the file system unobserved. It is given a pack of
/// another number too, whose reading says what it is.
pub fn find_unobserved(dir: &Path, name: &str) -> Option<Held> {
    match own_of(&slean_base::modname::path(dir, name, "olean")) {
        Own::Pack(own) | Own::Other(own) => Some(Held::Own(own)),
        Own::Apart => None,
        Own::Unsaid => adapter::package_pack_holding(dir, name).map(Held::Package),
    }
}

/// spec 017 DEC-12: takes the module `name` of `dir` out of the package pack holding it, which
/// nothing removes a module from: a `.slean` of its own that holds nothing hides it, from the
/// removal of the module's outputs, before Lake builds it again, until the build writes the module
/// there. (Its version before stayed there to be imported once the build had failed, beside the new
/// version of what it imports: `False` followed from the two, with no axiom, Dec 21.)
pub fn hide(dir: &Path, name: &str) -> std::io::Result<()> {
    if adapter::package_pack_holding(dir, name).is_none() {
        return Ok(());
    }
    let own = slean_base::modname::path(dir, name, "slean");
    if let Some(parent) = own.parent() {
        std::fs::create_dir_all(parent)?;
    }
    slean_base::observe::mutate("write", &own);
    // (a new file: one there may be mapped)
    match std::fs::File::create_new(&own) {
        Err(e) if e.kind() != std::io::ErrorKind::AlreadyExists => Err(e),
        _ => Ok(()),
    }
}

/// Whether stock Lake has tried to build the module whose `.olean` path is `olean` since `pack`,
/// which holds it, was written: before it runs `lean`, it writes the module's `.setup.json`. With no
/// `.olean` files there, that build failed, and stock Lean then has no such module: it removes
/// every output it knows of first, and a pack is none. (An install writes setup files too, as old
/// as the publisher's build.) A copy that keeps no times may say so of any module: only an import
/// that also reads `.olean` files asks, and [`settle`] takes it back.
pub fn tried_since(olean: &Path, pack: &Path) -> bool {
    let at = |p: &Path| std::fs::metadata(p).and_then(|m| m.modified()).ok();
    match (setup_file(olean).and_then(|s| at(&s)), at(pack)) {
        (Some(tried), Some(written)) => tried > written,
        _ => false,
    }
}

/// The module whose `.olean` path is `olean` is `pack`'s after all, its build up to date with its
/// source and imports: its setup file, when it is newer ([`tried_since`]), is made as old.
pub fn settle(olean: &Path, pack: &Path) -> std::io::Result<()> {
    if tried_since(olean, pack)
        && let Some(setup) = setup_file(olean)
    {
        let written = std::fs::metadata(pack)?.modified()?;
        std::fs::File::options()
            .append(true)
            .open(setup)?
            .set_modified(written)?;
    }
    Ok(())
}

/// Lake's `.setup.json` of the module whose `.olean` path is `olean`: `<build>/ir/A/B.setup.json`
/// for `<build>/lib/lean/A/B.olean`.
fn setup_file(olean: &Path) -> Option<PathBuf> {
    let lib = olean.ancestors().find(|d| d.ends_with("lib/lean"))?;
    let build = lib.parent()?.parent()?;
    Some(
        build
            .join("ir")
            .join(olean.strip_prefix(lib).ok()?)
            .with_extension("setup.json"),
    )
}

/// The part files of the module `name` where it is held, made from the pack's rows: `(suffix,
/// bytes)` per part, in chain order.
pub fn module_files(held: &Held, name: &str) -> Result<Vec<(&'static str, Vec<u8>)>, String> {
    let fail = |m: String| format!("{}: {m}", held.path().display());
    let mem_pack = if crate::mem_store::is_enabled() {
        crate::mem_store::global()
            .get_by_path(held.path())
            .map(|(_, p)| p)
    } else {
        None
    };
    let disk_pack;
    let pack: &crate::raw::Pack = match &mem_pack {
        Some(p) => p,
        None => {
            disk_pack = adapter::open_mapped(held.path())
                .ok_or_else(|| fail("not a readable pack".into()))?;
            &disk_pack
        }
    };
    let files = match held {
        Held::Own(_) => adapter::module_files(pack),
        Held::Package(_) => {
            let row = adapter::module_row_in(pack, name)
                .ok_or_else(|| fail(format!("the pack holds no module {name}")))?;
            adapter::module_files_of(pack, row)
        }
    }
    .map_err(|e| fail(e.to_string()))?;
    files
        .into_iter()
        .map(|(info, b)| {
            let suffix = adapter::part_suffix(info.level)
                .ok_or_else(|| fail(format!("a part of level {}", info.level)))?;
            Ok((suffix, b))
        })
        .collect()
}

/// The content id of the module where it is held: a module pack's own (a package pack's module
/// has none of its own: `None`).
pub fn module_id(held: &Held) -> Option<[u8; 16]> {
    match held {
        Held::Own(p) => {
            if crate::mem_store::is_enabled()
                && let Some((_, pack)) = crate::mem_store::global().get_by_path(p)
            {
                return adapter::module_identity(&pack).ok().map(|(_, id)| id);
            }
            let pack = adapter::open_mapped(p)?;
            adapter::module_identity(&pack).ok().map(|(_, id)| id)
        }
        Held::Package(_) => None,
    }
}

/// spec 017 FR50: Lake's hashes of the module's part files as its module pack records them, read
/// each time (every rebuild of the module rewrites it); `None` for a package pack's module (a CDN
/// install's traces record them) or a module pack written before the record.
pub fn part_hashes(held: &Held) -> Option<Vec<(&'static str, u64)>> {
    let Held::Own(p) = held else {
        return None;
    };
    if crate::mem_store::is_enabled()
        && let Some((_, pack)) = crate::mem_store::global().get_by_path(p)
    {
        return crate::records::parse_part_hashes_record(adapter::part_hashes(&pack)?).ok();
    }
    let mut head = [0u8; 16];
    std::fs::File::open(p)
        .and_then(|mut f| std::io::Read::read_exact(&mut f, &mut head))
        .ok()?;
    if !crate::raw::is_pack(&head) || head[12] != crate::format::Profile::Module as u8 {
        return None;
    }
    let pack = adapter::open_mapped(p)?;
    crate::records::parse_part_hashes_record(adapter::part_hashes(&pack)?).ok()
}

/// spec 017 FR48: what a pack records of the content of the modules it holds, by their keys
/// ([`slean_base::modname`]): Lake's hashes of each one's part files ([`part_hashes_bytes`]), as
/// `lean -o` recorded them. A pack's merge, compaction or move keeps them, so that a proof-term
/// cache entry naming its imports by them outlives those of the pack's file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Contents {
    /// A module pack's module.
    Module {
        /// Its key.
        name: String,
        /// Its part hashes.
        hashes: Vec<u8>,
    },
    /// A package pack's modules (each one's hashes by its key), all of them recorded.
    Package(std::sync::Arc<rustc_hash::FxHashMap<String, Vec<u8>>>),
}

/// The part hashes `hashes` as bytes: each part's suffix, a 0, and its hash (little-endian).
pub fn part_hashes_bytes(hashes: &[(&str, u64)]) -> Vec<u8> {
    let mut b = Vec::with_capacity(hashes.len() * 24);
    for (s, h) in hashes {
        b.extend_from_slice(s.as_bytes());
        b.push(0);
        b.extend_from_slice(&h.to_le_bytes());
    }
    b
}

/// [`Contents`] of the pack `id`, which its reader read at `path`, asked of the file once;
/// `None` when the file there is another pack or none by now, or its modules' records are
/// not all there (a package pack merged from module packs some of which had none).
pub fn contents(path: &Path, id: crate::raw::Key) -> Option<Contents> {
    type Memo = rustc_hash::FxHashMap<crate::raw::Key, Option<Contents>>;
    static MEMO: slean_base::sync::OnceLock<slean_base::sync::Mutex<Memo>> =
        slean_base::sync::OnceLock::new();
    // An in-memory module pack (spec 017 DEC-13) is read where it is: it has no file to name.
    if crate::mem_store::is_enabled()
        && let Some((_, pack)) = crate::mem_store::global().get_by_path(path)
    {
        return (pack.key() == id).then(|| contents_in(&pack))?;
    }
    let memo = MEMO.get_or_init(Default::default);
    if let Some(c) = memo.lock().unwrap_or_else(|e| e.into_inner()).get(&id) {
        return c.clone();
    }
    let pack = adapter::open_mapped(path).filter(|pack| pack.key() == id)?;
    let c = contents_in(&pack);
    memo.lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(id, c.clone());
    c
}

fn contents_in(pack: &crate::raw::Pack) -> Option<Contents> {
    adapter::part_hashes(pack)?;
    if pack.profile == crate::format::Profile::Module as u8 {
        let (name, _) = adapter::module_identity(pack).ok()?;
        let hashes = part_hashes_bytes(&adapter::part_hashes_of(pack, 0)?);
        return Some(Contents::Module { name, hashes });
    }
    let names = adapter::module_names(pack).ok()?;
    let mut map = rustc_hash::FxHashMap::default();
    for (row, name) in names.into_iter().enumerate() {
        let hashes = adapter::part_hashes_of(pack, row as u32)?;
        map.insert(name, part_hashes_bytes(&hashes));
    }
    Some(Contents::Package(std::sync::Arc::new(map)))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR45: a module whose `.olean` exists is held by no pack of its own; one without it
    /// is held by its own `.slean` only when that is a pack.
    #[test]
    fn a_module_is_held_by_its_own_pack_only() {
        let d = std::env::temp_dir().join(format!("slean-pack-held-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("A")).unwrap();
        std::fs::write(d.join("A/B.slean"), b"SLEANDB1 not a pack").unwrap();
        assert_eq!(find(&d, "A.B"), None, "a value store is no pack");
        std::fs::write(d.join("A/C.olean"), b"").unwrap();
        std::fs::write(d.join("A/C.slean"), b"").unwrap();
        assert_eq!(find(&d, "A.C"), None, "the .olean is read");
        assert_eq!(find(&d, "A.D"), None);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR74: a package's pack is no module's own file, whatever its name: of the module `core` the file
    /// `core.slean` of a package says nothing, and one of a module's own is it.
    #[test]
    fn a_package_s_pack_is_no_module_s_own() {
        use crate::format::Profile;
        let d = std::env::temp_dir().join(format!("slean-pack-own-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        let (core, olean) = (d.join("core.slean"), d.join("core.olean"));
        for (profile, says) in [
            (Profile::Package, Own::Unsaid),
            (Profile::Module, Own::Pack(core.clone())),
        ] {
            std::fs::write(&core, crate::write::to_bytes(profile, "t", &[]).0).unwrap();
            assert_eq!(own_of(&olean), says);
            assert_eq!(own_observed(&olean), says);
        }
        let _ = std::fs::remove_dir_all(&d);
    }
}
