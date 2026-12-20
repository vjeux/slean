//! spec 017 DEC-13: process-local in-memory module pack buffer flushed once on build exit,
//! error, or `SIGINT`/`SIGTERM` into `<Pkg>/.lake/build/lib/lean/<Pkg>.package.slean`, with
//! tiny `<Mod>.slean` overlays on small incremental edits and automatic spill above the memory
//! budget (default 1 GiB).

use crate::adapter;
use crate::lake_traces::{self, Record, Records};
use crate::local_pack::{self, COMPACT_THRESHOLD, DEFAULT_MEM_BUDGET_BYTES};
use crate::raw::Pack;
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

static IN_MEMORY_MODE: AtomicBool = AtomicBool::new(false);
static NEXT_MEM_GEN: AtomicU64 = AtomicU64::new(1);

/// Enables or disables process-local in-memory module buffering (spec 017 DEC-13, paired with
/// spec 044 DEC-8 single-process builds).
pub fn set_enabled(on: bool) {
    IN_MEMORY_MODE.store(on, Ordering::Relaxed);
}

/// Returns `true` iff this process is buffering compiled `.slean` modules in [`global()`] instead
/// of writing loose module packs to disk per module.
#[inline]
pub fn is_enabled() -> bool {
    IN_MEMORY_MODE.load(Ordering::Relaxed)
}

/// Outcome of flushing one buffered package to disk.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FlushOutcome {
    /// Merged into `<Pkg>.package.slean` (cold build, spill, or `> COMPACT_THRESHOLD` overlays).
    Compacted(local_pack::CompactStats),
    /// Incremental edit on top of an existing `<Pkg>.package.slean`: wrote only the tiny
    /// `<Mod>.slean` overlay files beside it.
    WroteOverlays {
        lib_dir: PathBuf,
        overlays_written: usize,
        bytes_written: usize,
    },
}

/// Canonical module `.slean` path for `dotted` inside `lib_dir`: `<lib_dir>/<A>/<B>.slean`.
pub fn module_slean_path(lib_dir: &Path, dotted: &str) -> PathBuf {
    let mut p = lib_dir.to_path_buf();
    for part in dotted.split('.') {
        p.push(part);
    }
    p.set_extension("slean");
    p
}

struct MemModule {
    pack: Arc<Pack>,
    bytes_len: usize,
    generation: u64,
    path: PathBuf,
    /// Relative `.trace`/`.hash` records belonging to this module (keyed without `{pkg}/` prefix).
    traces: Records,
}

struct MemPackage {
    lib_dir: PathBuf,
    pkg_name: String,
    modules: BTreeMap<String, MemModule>,
    /// Extra package-scoped traces (`"{pkg}/{rel}"`) not tied to a single in-memory module.
    extra_traces: Records,
    total_bytes: usize,
}

impl MemPackage {
    fn new(lib_dir: PathBuf, pkg_name: String) -> Self {
        Self {
            lib_dir,
            pkg_name,
            modules: BTreeMap::new(),
            extra_traces: Records::new(),
            total_bytes: 0,
        }
    }

    fn insert_module(
        &mut self,
        dotted: String,
        pack: Arc<Pack>,
        bytes_len: usize,
        generation: u64,
        path: PathBuf,
    ) -> isize {
        let old = self
            .modules
            .insert(
                dotted,
                MemModule {
                    pack,
                    bytes_len,
                    generation,
                    path,
                    traces: Records::new(),
                },
            )
            .map_or(0, |m| m.bytes_len);
        self.total_bytes = self.total_bytes.saturating_sub(old) + bytes_len;
        bytes_len as isize - old as isize
    }
}

/// Thread-safe in-memory pack store for a single process (spec 017 DEC-13, paired with spec 044
/// DEC-8's single-process multithreaded build).
pub struct MemPackStore {
    inner: Mutex<StoreInner>,
}

struct StoreInner {
    packages: HashMap<PathBuf, MemPackage>,
    /// O(1) lookup by canonical `<lib_dir>/<Mod>.slean` path for zero-syscall RAM reads in
    /// `fs_view`, `pack_read::mapping`, and `held`.
    by_path: HashMap<PathBuf, (u64, Arc<Pack>)>,
    total_bytes: usize,
    budget_bytes: usize,
}

impl MemPackStore {
    /// Creates a store with the given in-memory byte cap (spills largest package when exceeded).
    pub fn with_budget(budget_bytes: usize) -> Self {
        Self {
            inner: Mutex::new(StoreInner {
                packages: HashMap::new(),
                by_path: HashMap::new(),
                total_bytes: 0,
                budget_bytes,
            }),
        }
    }

    /// Total raw module-pack bytes currently buffered in memory across all packages.
    pub fn total_bytes(&self) -> usize {
        self.inner
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .total_bytes
    }

    /// O(1) lookup of an in-memory module pack by its canonical `.slean` path, returning its
    /// monotonic generation id (for `fs_view` identity checks) and shared `Arc<Pack>`.
    pub fn get_by_path(&self, path: &Path) -> Option<(u64, Arc<Pack>)> {
        let st = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        if st.by_path.is_empty() {
            return None;
        }
        st.by_path.get(path).cloned()
    }

    /// Returns `true` iff `path` is currently held in memory in this store.
    pub fn contains_path(&self, path: &Path) -> bool {
        let st = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        !st.by_path.is_empty() && st.by_path.contains_key(path)
    }

    /// Stores a compiled `Profile::Module` pack for `dotted` inside `lib_dir` (package `pkg_name`)
    /// directly in RAM. If total buffered bytes exceed the configured budget, spills the largest
    /// package to `<Pkg>.package.slean` and frees its RAM.
    pub fn put_module(
        &self,
        lib_dir: &Path,
        pkg_name: &str,
        dotted: &str,
        raw_bytes: Vec<u8>,
    ) -> Result<Arc<Pack>, String> {
        let bytes_len = raw_bytes.len();
        let pack = Arc::new(
            Pack::open(Arc::new(raw_bytes))
                .map_err(|e| format!("{dotted}: invalid in-memory module pack: {e}"))?,
        );
        let generation = NEXT_MEM_GEN.fetch_add(1, Ordering::Relaxed);
        let path = module_slean_path(lib_dir, dotted);
        let to_spill: Option<MemPackage> = {
            let mut st = self.inner.lock().unwrap_or_else(|e| e.into_inner());
            st.by_path.insert(path.clone(), (generation, pack.clone()));
            let pkg = st
                .packages
                .entry(lib_dir.to_path_buf())
                .or_insert_with(|| MemPackage::new(lib_dir.to_path_buf(), pkg_name.to_owned()));
            let delta =
                pkg.insert_module(dotted.to_owned(), pack.clone(), bytes_len, generation, path);
            if delta >= 0 {
                st.total_bytes += delta as usize;
            } else {
                st.total_bytes = st.total_bytes.saturating_sub((-delta) as usize);
            }
            if st.total_bytes > st.budget_bytes {
                let victim_key = st
                    .packages
                    .iter()
                    .max_by_key(|(_, p)| p.total_bytes)
                    .map(|(k, _)| k.clone());
                victim_key.and_then(|k| {
                    let removed = st.packages.remove(&k)?;
                    st.total_bytes = st.total_bytes.saturating_sub(removed.total_bytes);
                    Some(removed)
                })
            } else {
                None
            }
        };
        if let Some(pkg) = to_spill {
            let paths: Vec<(PathBuf, u64)> = pkg
                .modules
                .values()
                .map(|m| (m.path.clone(), m.generation))
                .collect();
            let _ = flush_taken_package(pkg, COMPACT_THRESHOLD)?;
            self.evict_paths(&paths);
        }
        Ok(pack)
    }

    fn evict_paths(&self, flushed: &[(PathBuf, u64)]) {
        let mut st = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        for (path, generation) in flushed {
            if st.by_path.get(path).is_some_and(|(g, _)| g == generation) {
                st.by_path.remove(path);
            }
        }
    }

    /// Reads an in-memory module pack directly from RAM (zero disk I/O).
    pub fn get_module(&self, lib_dir: &Path, dotted: &str) -> Option<Arc<Pack>> {
        let st = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        st.packages
            .get(lib_dir)
            .and_then(|p| p.modules.get(dotted))
            .map(|m| m.pack.clone())
    }

    /// Returns whether `dotted` in `lib_dir` is currently held in memory.
    pub fn contains_module(&self, lib_dir: &Path, dotted: &str) -> bool {
        let st = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        st.packages
            .get(lib_dir)
            .is_some_and(|p| p.modules.contains_key(dotted))
    }

    /// Reads `PartHashes` for an in-memory module directly from RAM.
    pub fn get_part_hashes(
        &self,
        lib_dir: &Path,
        dotted: &str,
    ) -> Option<Vec<(&'static str, u64)>> {
        let pack = self.get_module(lib_dir, dotted)?;
        adapter::part_hashes_of(&pack, 0)
    }

    /// Records a Lake trace/hash entry (`rel`, e.g. `"lib/lean/A/B.trace"`) for an in-memory
    /// module in RAM (zero disk write during the build). Returns `true` if the module is buffered
    /// here.
    pub fn put_trace(&self, lib_dir: &Path, dotted: &str, rel: &str, record: Record) -> bool {
        let mut st = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        let Some(pkg) = st.packages.get_mut(lib_dir) else {
            return false;
        };
        if let Some(m) = pkg.modules.get_mut(dotted) {
            m.traces.insert(rel.to_owned(), record);
            return true;
        }
        false
    }

    /// Reads a Lake trace/hash entry from RAM if its module is buffered here.
    pub fn get_trace(&self, lib_dir: &Path, dotted: &str, rel: &str) -> Option<Record> {
        let st = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        st.packages
            .get(lib_dir)?
            .modules
            .get(dotted)?
            .traces
            .get(rel)
            .cloned()
    }

    /// Clears a Lake trace/hash entry in RAM if its module is buffered here.
    pub fn clear_trace(&self, lib_dir: &Path, dotted: &str, rel: &str) -> bool {
        let mut st = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        let Some(m) = st
            .packages
            .get_mut(lib_dir)
            .and_then(|p| p.modules.get_mut(dotted))
        else {
            return false;
        };
        m.traces.remove(rel);
        true
    }

    /// Flushes one buffered package to disk according to DEC-13 rules.
    pub fn flush_package(&self, lib_dir: &Path) -> Result<Option<FlushOutcome>, String> {
        let taken = {
            let mut st = self.inner.lock().unwrap_or_else(|e| e.into_inner());
            let removed = st.packages.remove(lib_dir);
            if let Some(ref p) = removed {
                st.total_bytes = st.total_bytes.saturating_sub(p.total_bytes);
            }
            removed
        };
        match taken {
            Some(pkg) => {
                let paths: Vec<(PathBuf, u64)> = pkg
                    .modules
                    .values()
                    .map(|m| (m.path.clone(), m.generation))
                    .collect();
                let res = flush_taken_package(pkg, COMPACT_THRESHOLD).map(Some);
                if res.is_ok() {
                    self.evict_paths(&paths);
                }
                res
            }
            None => Ok(None),
        }
    }

    /// Flushes every buffered package to disk (called once on build exit, error, or
    /// `SIGINT`/`SIGTERM`, spec 017 DEC-13). Safe to call multiple times (subsequent calls are
    /// no-ops).
    pub fn flush_all(&self) -> Result<Vec<FlushOutcome>, String> {
        let taken: Vec<MemPackage> = {
            let mut st = self.inner.lock().unwrap_or_else(|e| e.into_inner());
            st.total_bytes = 0;
            st.packages.drain().map(|(_, p)| p).collect()
        };
        let mut outcomes = Vec::with_capacity(taken.len());
        let mut first_err: Option<String> = None;
        for pkg in taken {
            let paths: Vec<(PathBuf, u64)> = pkg
                .modules
                .values()
                .map(|m| (m.path.clone(), m.generation))
                .collect();
            match flush_taken_package(pkg, COMPACT_THRESHOLD) {
                Ok(o) => {
                    self.evict_paths(&paths);
                    outcomes.push(o);
                }
                Err(e) => {
                    if first_err.is_none() {
                        first_err = Some(e);
                    }
                }
            }
        }
        match first_err {
            Some(e) => Err(e),
            None => Ok(outcomes),
        }
    }
}

fn flush_taken_package(pkg: MemPackage, threshold: usize) -> Result<FlushOutcome, String> {
    if pkg.modules.is_empty() {
        return Ok(FlushOutcome::WroteOverlays {
            lib_dir: pkg.lib_dir,
            overlays_written: 0,
            bytes_written: 0,
        });
    }
    let pkg_pack = local_pack::package_pack_path(&pkg.lib_dir, &pkg.pkg_name);
    let existing_overlays = local_pack::list_loose_overlays(&pkg.lib_dir);
    let incremental_small_edit =
        pkg_pack.is_file() && (existing_overlays.len() + pkg.modules.len() <= threshold);

    if incremental_small_edit {
        // DEC-13 item 2: small edit on top of an existing `<Pkg>.package.slean` writes only the
        // tiny `<Mod>.slean` overlay files (with their `LakeTraces` filled directly).
        let mut total = 0usize;
        let count = pkg.modules.len();
        for (dotted, m) in pkg.modules {
            let mut dst = pkg.lib_dir.clone();
            dst.extend(dotted.split('.'));
            let dst = dst.with_extension("slean");
            local_pack::atomic_write_then(&dst, m.pack.bytes(), |tmp| {
                if m.traces.is_empty() {
                    Ok(())
                } else {
                    lake_traces::fill_pack(tmp, &m.traces)
                }
            })?;
            total += m.bytes_len;
        }
        return Ok(FlushOutcome::WroteOverlays {
            lib_dir: pkg.lib_dir,
            overlays_written: count,
            bytes_written: total,
        });
    }

    // DEC-13 item 1 & 2 (cold build OR > threshold overlays): merge into one `<Pkg>.package.slean`.
    let mut all_traces = pkg.extra_traces;
    for m in pkg.modules.values() {
        for (rel, rec) in &m.traces {
            all_traces.insert(format!("{}/{rel}", pkg.pkg_name), rec.clone());
        }
    }
    let refs: Vec<&Pack> = pkg.modules.values().map(|m| &*m.pack).collect();
    let stats = local_pack::compact_package(&pkg.lib_dir, &pkg.pkg_name, &refs, &all_traces)?;
    Ok(FlushOutcome::Compacted(stats))
}

/// Global process-wide [`MemPackStore`] (1 GiB default spill budget).
pub fn global() -> &'static MemPackStore {
    static GLOBAL: OnceLock<MemPackStore> = OnceLock::new();
    GLOBAL.get_or_init(|| MemPackStore::with_budget(DEFAULT_MEM_BUDGET_BYTES))
}
