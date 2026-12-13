//! `SLEAN_DB=<database>` imports (spec 018 FR9; DATABASE.md "Importing from the database"): the
//! modules a slean-db database holds are read through its import tables. A module is served when
//! the `.olean` Lean resolved for it (`findOLean`, unchanged) is the file the database was built
//! from (one `stat`): each of its parts is then read with what the database recorded about it
//! noted for the region reader (`slean_olean::recorded`), which maps it from its archive without
//! reading a byte of it, and the hashes of its constants' names noted for the constant maps.
//! Anything else reads the files as before; with `SLEAN_DB` unset nothing changes.

use crate::module_data::region;
use lean_obj::{LArray, Value};
use lean_types::init::prelude::{Name, NameView};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::compacted_region::CompactedRegion;
use lean_types::lean::environment::ModuleData;
use lean_types::{Prod, ProdApi};
use slean_db::imports::{Importer, part};
use std::sync::OnceLock;

/// The database of `SLEAN_DB`, opened once per process.
pub fn importer() -> Option<&'static Importer> {
    static I: OnceLock<Option<Importer>> = OnceLock::new();
    I.get_or_init(|| {
        let path = std::env::var_os("SLEAN_DB").filter(|p| !p.is_empty())?;
        match slean_db::Db::open(std::path::Path::new(&path)) {
            Ok(db) => Some(Importer::new(db)),
            Err(e) => {
                eprintln!(
                    "slean: SLEAN_DB={}: {e}; importing from the module files",
                    std::path::Path::new(&path).display()
                );
                None
            }
        }
    })
    .as_ref()
}

/// A module name's components joined with `.` (as the database lists them).
pub(crate) fn dotted(m: &Name) -> Option<String> {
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
    Some(parts.join("."))
}

/// The data parts (`ir`: the IR parts) of module `m`, whose `.olean` Lean resolved to `m_file`,
/// read as `readModuleDataPartsOfMod` (`readIRPartsOfMod`) reads them, when `SLEAN_DB` serves the
/// module; `None` reads the files.
pub fn read_parts(
    m: &Name,
    m_file: &FilePath,
    ir: bool,
) -> Option<Result<LArray<Prod<ModuleData, CompactedRegion>>, IoError>> {
    let imp = importer()?;
    let olean = m_file.to_string().as_str().to_owned();
    let plan = imp.plan(&dotted(m)?, &olean, ir)?;
    let mut out: Vec<Prod<ModuleData, CompactedRegion>> = Vec::with_capacity(plan.len());
    for (path, rec) in plan {
        slean_olean::recorded::note(&path, rec.recorded());
        let deps = LArray::from_vec(out.iter().map(|p| p.snd().clone()).collect());
        let fname = FilePath::mk(lean_obj::LString::new(&path));
        match region::read(&fname, &deps) {
            Ok(p) => {
                if rec.kind <= part::PRIVATE {
                    slean_olean::recorded::note_root_hashes(
                        p.fst().as_obj().addr(),
                        imp.db.part_hashes(&rec),
                    );
                }
                out.push(p);
            }
            Err(e) => return Some(Err(e)),
        }
    }
    Some(Ok(LArray::from_vec(out)))
}

/// The start of an import (`importModulesCore`): every module's `.olean` is checked again.
pub fn import_start() {
    if let Some(imp) = importer() {
        imp.next_import();
    }
}

/// The modules read (`finalizeImport`): with `SLEAN_DB_STATS=<file>`, one line `served <n>
/// declined <n>` (the database's module reads so far) is appended to the file, to check that a run
/// used the database without touching its output.
pub fn import_done() {
    use std::io::Write;
    let (Some(imp), Some(path)) = (importer(), std::env::var_os("SLEAN_DB_STATS")) else {
        return;
    };
    if let Ok(mut f) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
    {
        let _ = writeln!(
            f,
            "served {} declined {}",
            imp.served.load(std::sync::atomic::Ordering::Relaxed),
            imp.declined.load(std::sync::atomic::Ordering::Relaxed)
        );
    }
}

/// spec 018 FR13: puts the directory of the module files hydrated from the value store of the
/// database `SLEAN_DB` names on the module search path (last: after `LEAN_PATH`'s entries and the
/// toolchain's, so it serves only modules found nowhere else; slean-data's `addSearchPathFromEnv`),
/// a module's files being written there when it is imported ([`hydrate_if_missing`]). Called by
/// the driver before Lean's initializers run.
pub fn install_search_path_hook() {
    slean_data::util::path::set_extra_search_dir_hook(|| {
        slean_db::values::hydrated_from_env().map(|d| d.to_string_lossy().into_owned())
    });
}

/// spec 017 FR22, spec 018 FR13: the hook called with each module file a value store's hydration
/// writes (slean's driver records it as validated).
pub fn set_written_hook(hook: fn(&std::path::Path)) {
    slean_db::values::set_written_hook(hook);
}

/// spec 018 FR13: writes the files of the module whose `.olean` Lean resolved to `m_file` when it
/// lies in the directory of `SLEAN_DB`'s lazily hydrated value store and is missing
/// (`slean_db::values::hydrate_missing`). Nothing to do (no `stat`) in a process without such a
/// store.
pub fn hydrate_if_missing(m_file: &FilePath) {
    if !slean_db::values::lazy_active() {
        return;
    }
    let path = std::path::PathBuf::from(m_file.to_string().as_str());
    if !path.exists() {
        slean_db::values::hydrate_missing(&path);
    }
}
