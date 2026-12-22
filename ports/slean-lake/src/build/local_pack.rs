//! spec 017 FR61, DEC-13: `slean-lake` driver for local package packs, flush-on-exit /
//! `SIGINT`/`SIGTERM` (spec 031 FR125), and automatic overlay compaction (`> 64` overlays -> `<Pkg>.package.slean`).

#![forbid(unsafe_code)]

use slean_base::sync::Mutex;
use slean_pack::local_pack::{self, CompactStats};
use slean_pack::mem_store;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};

static TOUCHED_PACKAGES: Mutex<Option<BTreeSet<(PathBuf, String)>>> = Mutex::new(None);
static FLUSHED: AtomicBool = AtomicBool::new(false);
static FLUSHING: Mutex<()> = Mutex::new(());
#[cfg(unix)]
static SIGNALS_INSTALLED: AtomicBool = AtomicBool::new(false);

/// Records that a module pack at `out_slean` (`<pkg>/.lake/build/lib/lean/<Mod>.slean`) was built
/// during this `lake` invocation.
pub fn note_module_built(out_slean: &Path) {
    let Some(entry) = local_pack::package_of_slean(out_slean) else {
        return;
    };
    TOUCHED_PACKAGES
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get_or_insert_with(BTreeSet::new)
        .insert(entry);
}

/// Takes and clears the set of `(lib_dir, pkg_name)` packages written during this invocation.
pub fn take_touched_packages() -> Vec<(PathBuf, String)> {
    TOUCHED_PACKAGES
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take()
        .map(|s| s.into_iter().collect())
        .unwrap_or_default()
}

/// Flushes any in-memory buffered build modules in [`mem_store::global()`] once on normal exit,
/// error or `IO.Process.exit` (`at_exit`) (spec 017 DEC-13), and compacts the packages built. Safe
/// to call multiple times: subsequent calls are no-ops once flushed.
pub fn flush_on_exit() {
    if FLUSHED.swap(true, Ordering::AcqRel) {
        return;
    }
    flush_in_memory();
    let _ = compact_touched_packages(local_pack::COMPACT_THRESHOLD);
}

/// Writes the modules buffered in [`mem_store::global()`]; while another thread does, waits for it.
fn flush_in_memory() {
    let _one = FLUSHING.lock().unwrap_or_else(|e| e.into_inner());
    if let Err(e) = mem_store::global().flush_all() {
        eprintln!("slean: warning: flushing in-memory package packs failed: {e}");
    }
}

/// Runs [`local_pack::maybe_auto_compact`] on every package recorded by [`note_module_built`]
/// whose loose overlays exceed `threshold`.
pub fn compact_touched_packages(threshold: usize) -> Vec<CompactStats> {
    let pkgs = take_touched_packages();
    let mut out = Vec::new();
    for (lib_dir, pkg_name) in pkgs {
        match local_pack::maybe_auto_compact(&lib_dir, &pkg_name, threshold) {
            Ok(Some(stats)) => out.push(stats),
            Ok(None) => {}
            Err(e) => {
                eprintln!("slean: warning: auto-compacting {}: {e}", lib_dir.display());
            }
        }
    }
    out
}

/// spec 044 FR40: the build's process is about to be replaced by one that goes on with it: after
/// `abandon` (it starts nothing more, its modules' processes killed), the modules compiled in memory
/// are written, so that they are not built again.
#[cfg(unix)]
pub fn before_replacement(abandon: fn()) {
    abandon();
    flush_in_memory();
    abandon();
}

/// spec 031 FR125: at `SIGINT` or `SIGTERM`, ends the process as that signal ends stock Lake: after
/// `abandon` (the build starts nothing more, its modules' processes killed) and once the modules
/// compiled in memory are written, so that a cold build's progress is never lost (spec 017 DEC-13).
/// The packages are not compacted: the next build does it. A second signal ends the process at once.
#[cfg(unix)]
pub fn end_at_signals(abandon: fn()) {
    use signal_hook::consts::{SIGINT, SIGTERM};
    if SIGNALS_INSTALLED.swap(true, Ordering::AcqRel) {
        return;
    }
    let ending = std::sync::Arc::new(AtomicBool::new(false));
    for sig in [SIGINT, SIGTERM] {
        // Not a Lean exception: without it a second signal waits for the first.
        let _ = signal_hook::flag::register_conditional_default(sig, ending.clone());
    }
    let mut signals = match signal_hook::iterator::Signals::new([SIGINT, SIGTERM]) {
        Ok(s) => s,
        Err(_) => return, // not a Lean exception
    };
    let _ = std::thread::Builder::new()
        .name("slean-lake-signals".into())
        .spawn(move || {
            if let Some(sig) = signals.forever().next() {
                ending.store(true, Ordering::Release);
                abandon();
                flush_in_memory();
                abandon();
                // Its parent sees the signal end it, as it ends stock Lake: a shell running
                // several builds stops there, where it goes on after an exit code.
                let _ = signal_hook::low_level::emulate_default_handler(sig);
                std::process::exit(128 + sig);
            }
        });
}
