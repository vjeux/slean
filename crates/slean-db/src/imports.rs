//! The import tables (DATABASE.md "Importing from the database", O3 v2): what an import needs to
//! map a module's regions without opening, `stat`-ing or reading its files first, and to build
//! `finalizeImport`'s constant maps without reading the names of its constants.
//!
//! Per module part (`.olean`, `.olean.server`, `.olean.private`, `.ir.sig`, `.ir`): its path when
//! the database was built, the file's identity then (size, times, device, inode), its size, the
//! base address its header names, the address of its root object, and, for data parts, the
//! `Name.hash` of every entry of its `constNames`, in order.

use crate::error::{Error, Result};
use crate::format;
use slean_olean::closure::ClosureModule;
use slean_olean::image::{Image, Part};
use slean_olean::{ModuleData, Ptr};
use std::path::Path;

/// `PartRec::kind`, in the order Lean reads a module's parts.
pub mod part {
    pub const OLEAN: u16 = 0;
    pub const SERVER: u16 = 1;
    pub const PRIVATE: u16 = 2;
    pub const IR_SIG: u16 = 3;
    pub const IR: u16 = 4;
}

/// One part file of a module.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(C)]
pub struct PartRec {
    pub module: u32,
    /// [`part`].
    pub kind: u16,
    /// The header's format version (2, or 3 with closures).
    pub version: u16,
    /// The file's size.
    pub size: u64,
    /// The base address in its header.
    pub base_addr: u64,
    /// The root object's address (the first word of the data section).
    pub root: u64,
    /// The absolute path: `PART_PATHS[path_off..path_off + path_len]`.
    pub path_off: u32,
    pub path_len: u32,
    /// Data parts: `Name.hash` of each `constNames` entry, `PART_HASHES[hashes_off..][..hashes_len]`.
    pub hashes_off: u32,
    pub hashes_len: u32,
    /// The file's identity when the database was built (as `slean_olean::archive::FileId`).
    pub id_size: u64,
    pub mtime: i64,
    pub mtime_ns: u64,
    pub ctime: i64,
    pub ctime_ns: u64,
    pub dev: u64,
    pub ino: u64,
}

const _: () = assert!(std::mem::size_of::<PartRec>() == 104);

impl PartRec {
    /// The identity it records.
    pub fn file_id(&self) -> slean_olean::archive::FileId {
        slean_olean::archive::FileId {
            size: self.id_size,
            mtime: self.mtime,
            mtime_ns: self.mtime_ns,
            ctime: self.ctime,
            ctime_ns: self.ctime_ns,
            dev: self.dev,
            ino: self.ino,
        }
    }
}

/// `Name.hash` of the name at `p` (stored after its two fields; `anonymous` is 1723).
fn name_hash(img: &Image, p: Ptr) -> Result<u64> {
    if p.is_scalar() {
        return Ok(1723);
    }
    Ok(img.obj(p)?.scalar_u64(0)?)
}

/// The tables' sections: `PARTS`, `PART_PATHS`, `PART_HASHES`, and each module's parts (first,
/// count) for its `ModuleRec`.
pub struct Tables {
    pub parts: Vec<PartRec>,
    pub paths: Vec<u8>,
    pub hashes: Vec<u64>,
    pub module_parts: Vec<(u32, u32)>,
    /// The modules' names (components joined with `.`), one per line, in module order.
    pub module_names: Vec<u8>,
}

fn rec(
    tables: &mut Tables,
    module: u32,
    kind: u16,
    part: &Part,
    hashes: &[u64],
) -> Result<PartRec> {
    let path = part.path();
    let bytes = path.as_os_str().as_encoded_bytes();
    let id = slean_olean::archive::FileId::of_path(bytes)
        .ok_or_else(|| Error::Io(path.to_path_buf(), std::io::Error::last_os_error()))?;
    let r = PartRec {
        module,
        kind,
        version: u16::from(part.header().version),
        size: part.len() as u64,
        base_addr: part.base(),
        root: part.root().0,
        path_off: tables.paths.len() as u32,
        path_len: bytes.len() as u32,
        hashes_off: tables.hashes.len() as u32,
        hashes_len: hashes.len() as u32,
        id_size: id.size,
        mtime: id.mtime,
        mtime_ns: id.mtime_ns,
        ctime: id.ctime,
        ctime_ns: id.ctime_ns,
        dev: id.dev,
        ino: id.ino,
    };
    tables.paths.extend_from_slice(bytes);
    tables.hashes.extend_from_slice(hashes);
    Ok(r)
}

/// The import tables of a closure (in its module order).
pub fn tables(closure: &[ClosureModule]) -> Result<Tables> {
    let mut t = Tables {
        parts: Vec::new(),
        paths: Vec::new(),
        hashes: Vec::new(),
        module_parts: Vec::with_capacity(closure.len()),
        module_names: Vec::new(),
    };
    for (mi, m) in closure.iter().enumerate() {
        let first = t.parts.len() as u32;
        let img = &m.image;
        let kinds: &[u16] = if img.parts().len() == 3 {
            &[part::OLEAN, part::SERVER, part::PRIVATE]
        } else {
            &[part::OLEAN]
        };
        for (p, &kind) in img.parts().iter().zip(kinds) {
            let data = ModuleData::read(img, p.root()).map_err(|e| e.in_file(p.path()))?;
            let hashes = data
                .const_names
                .iter()
                .map(|&n| name_hash(img, n))
                .collect::<Result<Vec<u64>>>()
                .map_err(|e| Error::Corrupt(format!("{}: {e}", p.path().display())))?;
            let r = rec(&mut t, mi as u32, kind, p, &hashes)?;
            t.parts.push(r);
        }
        let sig = with_ext(&m.path, "ir.sig");
        let ir = with_ext(&m.path, "ir");
        if sig.is_file() && ir.is_file() {
            let chain = Image::open_chain(&[&sig, &ir])?;
            for (p, kind) in chain.parts().iter().zip([part::IR_SIG, part::IR]) {
                let r = rec(&mut t, mi as u32, kind, p, &[])?;
                t.parts.push(r);
            }
        }
        t.module_parts.push((first, t.parts.len() as u32 - first));
        t.module_names
            .extend_from_slice(slean_olean::closure::mod_name_string(&m.name).as_bytes());
        t.module_names.push(b'\n');
    }
    Ok(t)
}

/// `p` with `ext` appended to its extension (`X.olean` -> `X.olean.ext`), or replacing it for
/// the IR files (`X.olean` -> `X.ir`).
fn with_ext(olean: &Path, ext: &str) -> std::path::PathBuf {
    olean.with_extension(ext)
}

impl Tables {
    pub fn into_sections(self) -> Vec<(u32, Vec<u8>)> {
        vec![
            (format::sec::PARTS, format::records_bytes(&self.parts)),
            (format::sec::PART_PATHS, self.paths),
            (
                format::sec::PART_HASHES,
                format::records_bytes(&self.hashes),
            ),
            (format::sec::MODULE_NAMES, self.module_names),
        ]
    }
}

impl PartRec {
    /// What the region reader needs of the record (`slean_olean::recorded`).
    pub fn recorded(&self) -> slean_olean::recorded::Recorded {
        slean_olean::recorded::Recorded {
            id: self.file_id(),
            size: self.size as usize,
            version: self.version as u8,
            base_addr: self.base_addr as usize,
            root: self.root as usize,
        }
    }
}

/// `X.olean` -> `X.<ext>`.
fn olean_with_ext(olean: &str, ext: &str) -> String {
    match olean.strip_suffix(".olean") {
        Some(stem) => format!("{stem}.{ext}"),
        None => format!("{olean}.{ext}"),
    }
}

/// The file Lean reads part `kind` of a module from, given its `.olean`
/// (`OLeanLevel.adjustFileName`, `readIRPartsOfMod`).
pub fn part_file(olean: &str, kind: u16) -> String {
    match kind {
        part::SERVER => format!("{olean}.server"),
        part::PRIVATE => format!("{olean}.private"),
        part::IR_SIG => olean_with_ext(olean, "ir.sig"),
        part::IR => olean_with_ext(olean, "ir"),
        _ => olean.to_string(),
    }
}

/// A database's import side (spec 018 FR9): the part files to read for a module, as the
/// database recorded them, when the `.olean` Lean resolved for it is the file the database was
/// built from.
pub struct Importer {
    pub db: crate::Db,
    by_name: rustc_hash::FxHashMap<String, u32>,
    /// Per module: one past the import (`generation`) in which its `.olean` was found to be the
    /// recorded file, so that its IR read in the same import needs no second `stat`.
    fresh: Vec<std::sync::atomic::AtomicU64>,
    /// The current import: [`Importer::next_import`] counts them.
    generation: std::sync::atomic::AtomicU64,
    /// Module reads planned, and modules left to their files.
    pub served: std::sync::atomic::AtomicU64,
    pub declined: std::sync::atomic::AtomicU64,
}

impl Importer {
    pub fn new(db: crate::Db) -> Importer {
        let by_name = db
            .import_module_names()
            .unwrap_or_default()
            .into_iter()
            .enumerate()
            .map(|(m, s)| (s.to_string(), m as u32))
            .collect();
        Importer {
            fresh: (0..db.modules().len())
                .map(|_| std::sync::atomic::AtomicU64::new(0))
                .collect(),
            by_name,
            generation: Default::default(),
            db,
            served: Default::default(),
            declined: Default::default(),
        }
    }

    /// The parts of module `module` (components joined with `.`) whose `.olean` Lean resolved to
    /// `olean`, in reading order, each with the file to read it from: its data parts as
    /// `readModuleDataPartsOfMod` reads them (`ir`: its IR parts, as `readIRPartsOfMod`), or
    /// `None` when the database lacks the module or `olean` is not the file it was built from
    /// (one `stat` per module).
    pub fn plan(&self, module: &str, olean: &str, ir: bool) -> Option<Vec<(String, PartRec)>> {
        use std::sync::atomic::Ordering::Relaxed;
        let &m = self.by_name.get(module)?;
        let parts = self.db.parts(m);
        // Checked once per import (a long-running process imports again after files change).
        let tag = self.generation.load(Relaxed) + 1;
        let fresh = self.fresh[m as usize].load(Relaxed) == tag || {
            let main = parts.iter().find(|p| p.kind == part::OLEAN);
            let ok = main.is_some_and(|r| {
                slean_olean::archive::FileId::of_path(olean.as_bytes()) == Some(r.file_id())
            });
            self.fresh[m as usize].store(if ok { tag } else { 0 }, Relaxed);
            ok
        };
        if !fresh {
            self.declined.fetch_add(1, Relaxed);
            return None;
        }
        self.served.fetch_add(1, Relaxed);
        Some(
            parts
                .iter()
                .filter(|p| {
                    if ir {
                        p.kind == part::IR_SIG || p.kind == part::IR
                    } else {
                        p.kind <= part::PRIVATE
                    }
                })
                .map(|p| (part_file(olean, p.kind), *p))
                .collect(),
        )
    }
}

impl Importer {
    /// The end of an import: the next one checks every module's `.olean` again.
    pub fn next_import(&self) {
        self.generation
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }
}
