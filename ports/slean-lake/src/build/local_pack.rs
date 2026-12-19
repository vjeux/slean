//! spec 017 FR61, DEC-13: `slean-lake` driver for local package packs, flush-on-exit /
//! `SIGINT`/`SIGTERM`, and automatic overlay compaction (`> 64` overlays -> `<Pkg>.package.slean`).

#![forbid(unsafe_code)]

use slean_pack::local_pack::{self, CompactStats};
use slean_pack::mem_store;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};

static TOUCHED_PACKAGES: Mutex<Option<BTreeSet<(PathBuf, String)>>> = Mutex::new(None);
static FLUSHED: AtomicBool = AtomicBool::new(false);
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
/// error, `IO.Process.exit` (`at_exit`), or `SIGINT`/`SIGTERM` (spec 017 DEC-13). Safe to call
/// multiple times: subsequent calls are no-ops once flushed.
pub fn flush_on_exit() {
    if FLUSHED.swap(true, Ordering::AcqRel) {
        return;
    }
    if let Err(e) = mem_store::global().flush_all() {
        eprintln!("slean: warning: flushing in-memory package packs failed: {e}");
    }
    let _ = compact_touched_packages(local_pack::COMPACT_THRESHOLD);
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

/// Installs a Unix `SIGINT`/`SIGTERM` handler thread that invokes `on_shutdown` (stopping build
/// workers), flushes any in-memory compiled modules to `<Pkg>.package.slean` so partial cold-build
/// progress is never lost (spec 017 DEC-13 item 1), and exits with `128 + sig`.
pub fn install_signal_flush(on_shutdown: fn()) {
    #[cfg(unix)]
    {
        if SIGNALS_INSTALLED.swap(true, Ordering::AcqRel) {
            return;
        }
        use signal_hook::consts::{SIGINT, SIGTERM};
        let mut signals = match signal_hook::iterator::Signals::new([SIGINT, SIGTERM]) {
            Ok(s) => s,
            Err(_) => return, // not a Lean exception
        };
        let _ = std::thread::Builder::new()
            .name("slean-dec13-signal-flush".into())
            .spawn(move || {
                if let Some(sig) = signals.forever().next() {
                    on_shutdown();
                    flush_on_exit();
                    std::process::exit(128 + sig);
                }
            });
    }
    #[cfg(not(unix))]
    let _ = on_shutdown;
}
