//! What a `SLEAN_DB` database recorded about region files (spec 018 FR9): noted by the import
//! (slean-env) before it reads each part a database serves, and consulted by the region reader
//! (slean-olean-abi), which then maps the file without reading it first, and by the import's
//! constant maps, which take the names' hashes from the database. With nothing noted (no
//! `SLEAN_DB`), every lookup is one relaxed atomic load.

use crate::archive::FileId;
use rustc_hash::FxHashMap;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, OnceLock};

/// A region file as a database recorded it: its identity then, size, header version and base
/// address, and the address of its root object.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Recorded {
    pub id: FileId,
    pub size: usize,
    pub version: u8,
    pub base_addr: usize,
    pub root: usize,
}

static ANY_FILE: AtomicBool = AtomicBool::new(false);
static ANY_ROOT: AtomicBool = AtomicBool::new(false);

fn files() -> &'static Mutex<FxHashMap<String, Recorded>> {
    static F: OnceLock<Mutex<FxHashMap<String, Recorded>>> = OnceLock::new();
    F.get_or_init(Default::default)
}

fn roots() -> &'static Mutex<FxHashMap<usize, &'static [u64]>> {
    static R: OnceLock<Mutex<FxHashMap<usize, &'static [u64]>>> = OnceLock::new();
    R.get_or_init(Default::default)
}

/// Note what a database recorded about the region file `path`.
pub fn note(path: &str, rec: Recorded) {
    files().lock().unwrap().insert(path.to_owned(), rec);
    ANY_FILE.store(true, Ordering::Relaxed);
}

/// What a database recorded about the region file `path`, if one was noted.
pub fn get(path: &str) -> Option<Recorded> {
    if !ANY_FILE.load(Ordering::Relaxed) {
        return None;
    }
    files().lock().unwrap().get(path).copied()
}

/// Note the `Name.hash` of each `constNames` entry of the module data at `root`.
pub fn note_root_hashes(root: usize, hashes: &'static [u64]) {
    roots().lock().unwrap().insert(root, hashes);
    ANY_ROOT.store(true, Ordering::Relaxed);
}

/// The hashes noted for the module data at `root`.
pub fn root_hashes(root: usize) -> Option<&'static [u64]> {
    if !ANY_ROOT.load(Ordering::Relaxed) {
        return None;
    }
    roots().lock().unwrap().get(&root).copied()
}
