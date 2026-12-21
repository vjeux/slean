//! spec 017 DEC-13: local package pack creation and automatic overlay compaction
//! (`<Pkg>/.lake/build/lib/lean/<Pkg>.package.slean`).
//!
//! - Cold / multi-module local builds serialize all completed modules into one deduplicated
//!   `Profile::Package` pack (`<Pkg>.package.slean`) carrying `PartHashes`, `ProofCache`, and
//!   `LakeTraces` (always last, outside the content id).
//! - Incremental edits write small `<Mod>.slean` overlays beside `<Pkg>.package.slean` (`Own >
//!   Package` per DEC-12). Once loose overlays in a package exceed [`COMPACT_THRESHOLD`] (64),
//!   [`maybe_auto_compact`] merges them back into `<Pkg>.package.slean`, removes the compacted
//!   overlays, and prunes now-empty subdirectories so DEC-12's sparse `readdir` stays 1 syscall.

use crate::adapter;
use crate::format::Profile;
use crate::lake_traces::Records;
use crate::merge::{self, MergeOptions};
use crate::raw::{self, Pack};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

/// Loose `<Mod>.slean` overlay threshold per package above which [`maybe_auto_compact`] merges
/// overlays back into `<Pkg>.package.slean` (spec 017 DEC-13: ~64 files, like `git gc --auto`).
pub const COMPACT_THRESHOLD: usize = 64;

/// Default memory cap across all in-memory buffered packages before spilling the largest package
/// to `<Pkg>.package.slean` (spec 017 DEC-13: 1 GiB).
pub const DEFAULT_MEM_BUDGET_BYTES: usize = 1024 * 1024 * 1024;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Suffix shared by every local `<Pkg>.package.slean` and CDN `cdn.package.slean` package pack.
pub const PACKAGE_PACK_SUFFIX: &str = ".package.slean";

/// Returns `true` iff `name` is a package pack file name (`*.package.slean`, including both local
/// `<Pkg>.package.slean` and CDN `cdn.package.slean`).
pub fn is_package_pack_name(name: &std::ffi::OsStr) -> bool {
    name.to_str()
        .is_some_and(|s| s.ends_with(PACKAGE_PACK_SUFFIX))
}

/// Path of a local package's merged package pack: `<lib_dir>/<pkg_name>.package.slean`.
pub fn package_pack_path(lib_dir: &Path, pkg_name: &str) -> PathBuf {
    lib_dir.join(format!("{pkg_name}{PACKAGE_PACK_SUFFIX}"))
}

/// Extracts `(lib_dir, pkg_name)` from a module pack path `<pkg>/.lake/build/lib/lean/<Mod>.slean`.
/// Handles Unix `/`, Windows `\`, and mixed separators alike.
pub fn package_of_slean(out: &Path) -> Option<(PathBuf, String)> {
    let s = out.to_str()?;
    let norm: std::borrow::Cow<'_, str> = if s.contains('\\') {
        std::borrow::Cow::Owned(s.replace('\\', "/"))
    } else {
        std::borrow::Cow::Borrowed(s)
    };
    const MARKER: &str = "/.lake/build/lib/lean/";
    let at = norm.rfind(MARKER)?;
    let pkg_dir = &norm[..at];
    let pkg_name = pkg_dir.rsplit('/').next()?.to_owned();
    if pkg_name.is_empty() {
        return None;
    }
    let lib_dir = PathBuf::from(&s[..at + MARKER.len() - 1]);
    Some((lib_dir, pkg_name))
}

/// spec 017 FR50, FR61, DEC-13: reads Lake's `PartHashes` for module `dotted` whether it lives in
/// its own module pack (`Held::Own`) or inside a compacted local package pack (`Held::Package`).
pub fn part_hashes_of_held(
    held: &crate::held::Held,
    dotted: &str,
) -> Option<Vec<(&'static str, u64)>> {
    match held {
        crate::held::Held::Own(_) => crate::held::part_hashes(held),
        crate::held::Held::Package(p) => {
            let pack = adapter::open_mapped(p)?;
            let row = adapter::module_row_in(&pack, dotted)?;
            adapter::part_hashes_of(&pack, row)
        }
    }
}

/// Summary of one [`compact_package`] run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompactStats {
    /// Destination `<Pkg>.package.slean` path.
    pub pack_path: PathBuf,
    /// Number of loose overlay `.slean` files compacted and removed.
    pub overlays_compacted: usize,
    /// Number of in-memory module packs merged into `<Pkg>.package.slean`.
    pub in_memory_merged: usize,
    /// Total serialized bytes written to `<Pkg>.package.slean`.
    pub bytes_written: usize,
}

/// Returns `true` iff `path` is a readable `Profile::Module` `.slean` pack (never a
/// `Profile::Package` pack like `*.package.slean` / `core.slean`, and never a `.tmp` file).
pub fn is_loose_module_pack(path: &Path) -> bool {
    if path.extension().is_none_or(|e| e != "slean") {
        return false;
    }
    let Some(name) = path.file_name().and_then(|s| s.to_str()) else {
        return false;
    };
    if name.ends_with(".package.slean") || name == crate::install::CORE {
        return false;
    }
    let mut head = [0u8; 16];
    std::fs::File::open(path)
        .and_then(|mut f| std::io::Read::read_exact(&mut f, &mut head))
        .is_ok()
        && raw::is_pack(&head)
        && head[12] == Profile::Module as u8
}

/// Lists all loose `Profile::Module` `.slean` overlays under `lib_dir` in deterministic sorted
/// order, skipping `Profile::Package` packs (`*.package.slean`, `core.slean`) and temp files.
pub fn list_loose_overlays(lib_dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut stack = vec![lib_dir.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&dir) else {
            continue;
        };
        for entry in rd.flatten() {
            let path = entry.path();
            let Ok(ft) = entry.file_type() else {
                continue;
            };
            if ft.is_dir() {
                stack.push(path);
            } else if ft.is_file() && is_loose_module_pack(&path) {
                out.push(path);
            }
        }
    }
    out.sort();
    out
}

/// Removes empty subdirectories below `lib_dir` (never removing `lib_dir` itself) so DEC-12's
/// sparse `readdir` sees zero subdirectories after compaction.
fn prune_empty_subdirs(lib_dir: &Path) {
    let mut dirs = Vec::new();
    let mut stack = vec![lib_dir.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&dir) else {
            continue;
        };
        for entry in rd.flatten() {
            if entry.file_type().is_ok_and(|t| t.is_dir()) {
                let p = entry.path();
                dirs.push(p.clone());
                stack.push(p);
            }
        }
    }
    // Deepest first so parent directories emptied by removing children are pruned too.
    dirs.sort_by_key(|p| std::cmp::Reverse(p.components().count()));
    for d in dirs {
        let _ = std::fs::remove_dir(&d);
    }
}

/// Atomically writes `bytes` into `dst` via a sibling temporary file + rename.
pub fn atomic_write(dst: &Path, bytes: &[u8]) -> Result<(), String> {
    atomic_write_then(dst, bytes, |_| Ok(()))
}

/// [`atomic_write`], `fill` writing into the temporary file before it is renamed into place
/// (a module's Lake records): a compaction never merges the file without them.
pub fn atomic_write_then(
    dst: &Path,
    bytes: &[u8],
    fill: impl FnOnce(&Path) -> Result<(), String>,
) -> Result<(), String> {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = dst.with_extension(format!("slean.{}.{}.tmp", std::process::id(), seq));
    // A compaction prunes the empty directories under its package, another process's included:
    // one pruned between its making and the write is made again.
    let mut tries = 0;
    loop {
        if let Some(parent) = dst.parent() {
            std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        }
        match std::fs::write(&tmp, bytes) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound && tries < 8 => tries += 1,
            r => break r.map_err(|e| format!("{}: {e}", tmp.display()))?,
        }
    }
    let done = fill(&tmp).and_then(|()| {
        let _lock = overlay_write_lock(dst);
        std::fs::rename(&tmp, dst)
            .map_err(|e| format!("{} -> {}: {e}", tmp.display(), dst.display()))
    });
    if done.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    done
}

/// What tells one file under a path from another: a module rebuilt is a new file renamed in
/// under its overlay's name (`lean`'s `writeModule`), a file written in place another length or
/// modification time.
#[derive(PartialEq, Eq)]
struct Identity {
    len: u64,
    modified: Option<std::time::SystemTime>,
    #[cfg(unix)]
    file: (u64, u64),
}

fn identity(p: &Path) -> Option<Identity> {
    #[cfg(unix)]
    use std::os::unix::fs::MetadataExt as _;
    let m = std::fs::symlink_metadata(p).ok()?;
    Some(Identity {
        len: m.len(),
        modified: m.modified().ok(),
        #[cfg(unix)]
        file: (m.dev(), m.ino()),
    })
}

/// The lock of `<Pkg>.package.slean`'s compactions, a file beside it held while one runs: one
/// compaction of a package at a time, across processes. The system lets go of it when its process
/// dies.
fn lock_package(dst: &Path) -> Result<std::fs::File, String> {
    let path = dst.with_extension("slean.lock");
    let f = std::fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(&path)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    f.lock().map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(f)
}

/// spec 017 FR61: the lock of the package of the module overlay `dst` (a Lake package's
/// `lib/lean/<A>/<B>.slean`), held shared while the overlay is renamed into place. A compaction
/// holds it exclusive ([`lock_package`]): it never removes an overlay that a rebuild renamed in
/// between its check that the overlay is the file it merged and its removal, which would serve the
/// older build merged into the package pack. Writers of overlays never wait on one another. `None`
/// for a package pack and for a file outside a Lake package.
fn overlay_write_lock(dst: &Path) -> Option<std::fs::File> {
    let name = dst.file_name()?.to_str()?;
    if !name.ends_with(".slean") || name.ends_with(".package.slean") || name == crate::install::CORE
    {
        return None;
    }
    let (lib_dir, pkg_name) = package_of_slean(dst)?;
    let path = package_pack_path(&lib_dir, &pkg_name).with_extension("slean.lock");
    let f = std::fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(&path)
        .ok()?;
    f.lock_shared().ok()?;
    Some(f)
}

/// Removes the temporary packs of `dst`'s compactions killed before their rename
/// ([`atomic_write`]'s `<Pkg>.package.slean.<pid>.<seq>.tmp`): under the package's lock, no other
/// compaction is writing one.
fn remove_stale_temps(dst: &Path) {
    let (Some(dir), Some(name)) = (dst.parent(), dst.file_name().and_then(|n| n.to_str())) else {
        return;
    };
    let prefix = format!("{name}.");
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let n = e.file_name();
        if n.to_str()
            .is_some_and(|n| n.starts_with(&prefix) && n.ends_with(".tmp"))
        {
            let _ = std::fs::remove_file(e.path());
        }
    }
}

/// Merges any existing `<Pkg>.package.slean` in `lib_dir`, all loose `<Mod>.slean` overlays under
/// `lib_dir`, and `in_mem_modules` (in precedence order: `in_mem_modules` > loose overlays > base
/// `<Pkg>.package.slean`) into one atomic `<Pkg>.package.slean`, removes the compacted loose
/// overlays, prunes empty subdirectories, and invalidates cached directory listings.
///
/// Compactions of one package from several processes at once lose no build: they run one at a
/// time (the package's lock), and an overlay is removed only while it is the file merged (one a
/// module's rebuild renamed in since stays, served over the package pack).
pub fn compact_package(
    lib_dir: &Path,
    pkg_name: &str,
    in_mem_modules: &[&Pack],
    extra_traces: &Records,
) -> Result<CompactStats, String> {
    let dst = package_pack_path(lib_dir, pkg_name);
    let _lock = lock_package(&dst)?;
    remove_stale_temps(&dst);
    let overlays = list_loose_overlays(lib_dir);
    let base_pack = if dst.is_file() {
        let raw_base =
            crate::install::raw_path(&dst).map_err(|e| format!("{}: {e}", dst.display()))?;
        Some(
            adapter::open_mapped(&raw_base)
                .ok_or_else(|| format!("{}: unreadable base package pack", dst.display()))?,
        )
    } else {
        None
    };

    // Nothing to merge into the base pack: it stays as it is (a compaction that ran meanwhile, in
    // another process, merged and removed the overlays this one listed).
    if overlays.is_empty() && in_mem_modules.is_empty() && extra_traces.is_empty() {
        return Ok(CompactStats {
            pack_path: dst,
            overlays_compacted: 0,
            in_memory_merged: 0,
            bytes_written: 0,
        });
    }

    let mut compacted_overlays: Vec<(PathBuf, Identity)> = Vec::with_capacity(overlays.len());
    let mut overlay_packs: Vec<Pack> = Vec::with_capacity(overlays.len());
    for p in &overlays {
        // The file mapped is the one named before and after: a rebuild renamed in meanwhile is
        // left for the next compaction.
        let Some(before) = identity(p) else {
            continue;
        };
        if let Some(pack) = adapter::open_mapped(p)
            && identity(p).is_some_and(|after| after == before)
        {
            compacted_overlays.push((p.clone(), before));
            overlay_packs.push(pack);
        }
    }

    if overlay_packs.is_empty() && in_mem_modules.is_empty() && extra_traces.is_empty() {
        return Ok(CompactStats {
            pack_path: dst,
            overlays_compacted: 0,
            in_memory_merged: 0,
            bytes_written: 0,
        });
    }

    let mut sources: Vec<&Pack> = Vec::with_capacity(
        usize::from(base_pack.is_some()) + overlay_packs.len() + in_mem_modules.len(),
    );
    if let Some(ref base) = base_pack {
        sources.push(base);
    }
    for p in &overlay_packs {
        sources.push(p);
    }
    sources.extend_from_slice(in_mem_modules);

    let opts = MergeOptions {
        pkg_name: Some(pkg_name),
        extra_traces,
        preserve_records: true,
    };
    let merged = merge::package_with_overrides(&sources, &opts)
        .map_err(|e| format!("{}: merge failed: {e}", dst.display()))?;
    // Drop mapped handles (local and process-wide caches) before renaming / removing overlays on
    // platforms that lock memory-mapped files (Windows `MapViewOfFile` blocks rename/delete).
    drop(sources);
    drop(overlay_packs);
    drop(base_pack);
    adapter::invalidate_dir(lib_dir);
    crate::lake_traces::invalidate_dir(lib_dir);
    crate::ilean::invalidate_dir(lib_dir);

    let bytes_written = merged.len();
    atomic_write(&dst, &merged)?;

    for (p, merged) in &compacted_overlays {
        if identity(p).is_some_and(|now| now == *merged) {
            let _ = std::fs::remove_file(p);
        }
    }
    prune_empty_subdirs(lib_dir);
    adapter::invalidate_dir(lib_dir);
    crate::lake_traces::invalidate_dir(lib_dir);
    crate::ilean::invalidate_dir(lib_dir);

    Ok(CompactStats {
        pack_path: dst,
        overlays_compacted: compacted_overlays.len(),
        in_memory_merged: in_mem_modules.len(),
        bytes_written,
    })
}

/// spec 017 DEC-13 item 2: auto-compacts loose `<Mod>.slean` overlays under `lib_dir` back into
/// `<Pkg>.package.slean` once loose overlays exceed `threshold` (normally [`COMPACT_THRESHOLD`]).
/// Packages backed by a CDN-managed `cdn.package.slean` keep their overlays separate so the CDN
/// pack is never shadowed or modified.
pub fn maybe_auto_compact(
    lib_dir: &Path,
    pkg_name: &str,
    threshold: usize,
) -> Result<Option<CompactStats>, String> {
    if lib_dir.join("cdn.package.slean").is_file() {
        return Ok(None);
    }
    let overlays = list_loose_overlays(lib_dir);
    if overlays.len() <= threshold {
        return Ok(None);
    }
    compact_package(lib_dir, pkg_name, &[], &Records::new()).map(Some)
}
