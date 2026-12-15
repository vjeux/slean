//! spec 030 FR29: module part reads kept for a fork-server's children (Phase 2a v0 of the
//! in-process `lake build`). A fork-server parent turns recording on ([`record`]) and walks the
//! imports its children will need (`importModulesCore` alone: no finalization, no initializer);
//! each module's data and IR parts are then kept, frozen (spec 010 FR26), under the files they were
//! read from. A forked child's walk takes a kept read instead of opening, mapping and validating
//! the files again: the same objects a read of the same files returns, so its import (walk, maps,
//! finalization, initializers) is a fresh process's, without the file I/O. Any other read reads
//! the files as before.
//!
//! A read is keyed by what it read: the module, its data or its IR, and the files its artifacts
//! list (none: the search path's files, every part of the module's); the import level only
//! changes which files are listed. The
//! process-wide state a read leaves (olean/db: the archive identities, the reader's validated
//! regions, the validation record) lives in process memory, which a forked child inherits.

use lean_obj::{Persistent, Value};
use std::collections::HashMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};

type Parts = lean_obj::LArray<
    lean_types::Prod<
        lean_types::lean::environment::ModuleData,
        lean_types::lean::compacted_region::CompactedRegion,
    >,
>;

/// Whether reads are kept and looked up ([`record`]): off in every process but a fork-server.
static ON: AtomicBool = AtomicBool::new(false);

/// The kept reads, by module and kind: the files each read, its parts and their summaries.
type Kept = HashMap<String, Vec<(Vec<String>, Persistent<Parts>, Summaries)>>;
type Summaries = crate::module_data::PartSummaries;
static KEPT: Mutex<Option<Kept>> = Mutex::new(None);

/// Turns recording on: from now on, this process's module part reads are kept and looked up.
pub fn record() {
    ON.store(true, Ordering::Release);
}

/// The number of reads kept.
pub fn kept() -> usize {
    KEPT.lock()
        .unwrap_or_else(|e| e.into_inner())
        .as_ref()
        .map_or(0, |k| k.values().map(Vec::len).sum())
}

/// What a read is kept and looked up under: the module and kind, and the files it reads.
pub(crate) struct Key {
    module_kind: String,
    files: Vec<String>,
}

impl Key {
    /// The key, readable (`SLEAN_LOG=part-memo`).
    pub(crate) fn describe(&self) -> String {
        format!(
            "{} {}",
            self.module_kind.replace('\u{0}', " "),
            self.files.join(" ")
        )
    }
}

/// The key of a read of `module`'s parts of `kind` (`"data"` or `"ir"`) from `files` (`None`:
/// the search path's), when recording is on.
pub(crate) fn key(
    module: &lean_types::init::prelude::Name,
    kind: &str,
    files: Option<&lean_obj::LArray<lean_types::init::system::file_path::FilePath>>,
) -> Option<Key> {
    if !ON.load(Ordering::Acquire) {
        return None;
    }
    let module_kind = format!(
        "{}\u{0}{kind}",
        lean_calls::init::data::to_string::name::to_string(module.clone(), false).as_str()
    );
    let files = match files {
        Some(fs) => {
            use lean_types::init::system::file_path::FilePathApi as _;
            fs.iter()
                .map(|f| f.to_string().as_str().to_owned())
                .collect()
        }
        None => vec!["?".to_owned()],
    };
    Some(Key { module_kind, files })
}

/// The read kept for `key`, its parts and their summaries (spec 017 FR27): a read of the same
/// files, or the first parts of a read of more files listed after them (a part is read with the
/// parts before it as its dependencies, so the first `n` parts of a longer list are what a read of
/// its first `n` files gives).
pub(crate) fn get(key: &Key) -> Option<(Parts, Summaries)> {
    let kept = KEPT.lock().unwrap_or_else(|e| e.into_inner());
    let (files, parts, sums) = kept
        .as_ref()?
        .get(&key.module_kind)?
        .iter()
        .find(|(files, _, _)| files.starts_with(&key.files))?;
    let parts = parts.to_owned();
    let n = key.files.len();
    if files.len() == n {
        return Some((parts, sums.clone()));
    }
    Some((
        lean_obj::LArray::from_vec(parts.iter().take(n).cloned().collect()),
        sums.iter().take(n).cloned().collect(),
    ))
}

/// Keeps `parts` and their summaries, read for `key`: the parts frozen first, so that no reference
/// a child takes or drops writes to them (and the pages stay shared).
pub(crate) fn put(key: Key, parts: &Parts, sums: &Summaries) {
    parts.as_obj().freeze_persistent();
    if let Some(p) = Persistent::of(parts) {
        KEPT.lock()
            .unwrap_or_else(|e| e.into_inner())
            .get_or_insert_with(HashMap::new)
            .entry(key.module_kind)
            .or_default()
            .push((key.files, p, sums.clone()));
    }
}
