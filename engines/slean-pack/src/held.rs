//! spec 017 FR45, FR54 (DEC-9): where a module is held natively, as `lean` finds it (a package pack
//! of its search-path directory, else its own `.slean`, a module pack, when its `.olean` does not
//! exist), and what Lake's native builds read of it: its part files, its content id and Lake's
//! hashes of its parts.

use crate::adapter;
use std::path::{Path, PathBuf};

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

/// The module with key `name` ([`slean_base::modname`]) of the search-path directory `dir`, as `lean`
/// reads it: its own `.slean` when its `.olean` does not exist, else a package pack of `dir`
/// holding it (spec 017 DEC-12: a module's own pack overrides the package pack of its directory,
/// an installed package's module edited in place; spec 031 FR106: what a recorded `lake build`
/// looked for observed, absent ones included).
pub fn find(dir: &Path, name: &str) -> Option<Held> {
    let exists = |p: &Path| slean_base::observe::exists(p);
    find_by(dir, name, exists, |p| slean_base::observe::is_file(p))
}

/// [`find`] for a reader whose questions are none of a recorded build's (the compiler of a module's
/// IR, `leanchecker`): it asks the file system unobserved.
pub fn find_unobserved(dir: &Path, name: &str) -> Option<Held> {
    find_by(dir, name, Path::exists, Path::is_file)
}

/// The one place that says which of the packs holding a module is the module: a package pack holds
/// the version its last compaction or install brought, the module's own pack the one its last build
/// wrote. (slean-ir looked with an order of its own, the package's first. Past 64 modules a package's
/// edits are packs of their own beside its package pack: its programs and its ahead-of-time
/// library, and so `native_decide`, kept the code from before every edit, Dec 21.)
fn find_by(
    dir: &Path,
    name: &str,
    exists: impl Fn(&Path) -> bool,
    is_file: impl Fn(&Path) -> bool,
) -> Option<Held> {
    let olean = slean_base::modname::path(dir, name, "olean");
    if !exists(&olean)
        && let Some(own) = own_by(&olean, is_file)
    {
        return Some(own);
    }
    adapter::package_pack_holding(dir, name).map(Held::Package)
}

/// The module pack beside the `.olean` path `olean`, when there is one (in RAM under spec 017
/// DEC-13 in-memory build mode, or on disk).
fn own_by(olean: &Path, is_file: impl Fn(&Path) -> bool) -> Option<Held> {
    let own = olean.with_extension("slean");
    if crate::mem_store::is_enabled() && crate::mem_store::global().contains_path(&own) {
        return Some(Held::Own(own));
    }
    if !is_file(&own) {
        return None;
    }
    let mut magic = [0u8; 8];
    std::fs::File::open(&own)
        .and_then(|mut f| std::io::Read::read_exact(&mut f, &mut magic))
        .ok()?;
    crate::raw::is_pack(&magic).then_some(Held::Own(own))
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

/// [`Contents`] of the pack at `path` whose file has the identity `id` (as its reader read it: its
/// size, modification time and inode), read once per identity (a pack is renamed into place, never
/// changed in place); `None` for no pack, or a pack whose modules' records are not all there (a
/// package pack merged from module packs some of which had none).
pub fn contents(path: &Path, id: [u64; 5]) -> Option<Contents> {
    type Memo = rustc_hash::FxHashMap<(PathBuf, [u64; 5]), Option<Contents>>;
    static MEMO: slean_base::sync::OnceLock<slean_base::sync::Mutex<Memo>> =
        slean_base::sync::OnceLock::new();
    // An in-memory module pack (spec 017 DEC-13) is read where it is: it has no file to name.
    if crate::mem_store::is_enabled()
        && let Some((_, pack)) = crate::mem_store::global().get_by_path(path)
    {
        return contents_in(&pack);
    }
    let memo = MEMO.get_or_init(Default::default);
    let key = (path.to_path_buf(), id);
    if let Some(c) = memo.lock().unwrap_or_else(|e| e.into_inner()).get(&key) {
        return c.clone();
    }
    let c = adapter::open_mapped(path).and_then(|pack| contents_in(&pack));
    memo.lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(key, c.clone());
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
}
