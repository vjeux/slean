//! Prebuilt dependencies from the CDN (spec 037 FR4, FR5), with `SLEAN_CDN` set (`1`: the
//! official vjeux/slean-cdn, DEC-6; any other value: a channel release URL): before a native
//! `lake build`, the modules a plan needs from the workspace's dependencies, when this workspace
//! never built them, come from the channel's object for the revisions its manifest pins, verified
//! and installed into the dependencies' build directories, never overwriting a file (slean-cdn's
//! `install`, DEC-4, DEC-5). The build then checks their traces as Lake would and replays them.
//! On a terminal, a fetch and a fallback because the CDN cannot be reached each print one line on
//! standard error (DEC-8). Everything else, and everything when standard error is not a terminal,
//! goes to `SLEAN_LOG=cdn=<file>`, and any failure leaves the build to build what it must, as stock Lean
//! does.

use super::build::{Plan, Toolchain};
use super::workspace::Workspace;
use std::path::Path;

/// The dependency modules `plan` needs that were never built here (no trace file): only those
/// make a fetch worth it, so that a build with its imports built stays offline (FR4).
pub fn unbuilt_dependency_modules(plan: &Plan) -> usize {
    plan.modules
        .iter()
        .filter(|m| m.pkg != 0 && !m.trace_file.exists())
        .count()
}

/// Before planning: installs the channel's object when `SLEAN_CDN` names a channel and some
/// dependency package of `ws` was never built here (no build directory: a fresh clone, which
/// Lake would otherwise build, or fetch from Reservoir first). Returns whether anything was
/// installed.
pub fn fill_workspace(ws: &Workspace, toolchain: &Toolchain) -> bool {
    let unbuilt = ws
        .packages
        .iter()
        .filter(|p| p.ws_idx != 0 && !p.build_dir().exists())
        .count();
    // The object for these revisions was installed already: what it lacked (a package none of its
    // modules is in) is Lake's to build, and a build stays offline (FR4).
    let root = &ws.root().dir;
    if unbuilt > 0 && installed_for(root).is_some_and(|k| Some(k) == pins_key(root)) {
        return false;
    }
    fill_if(unbuilt, "dependency packages never built", root, toolchain)
}

/// Where a workspace records the revisions whose object was installed into it.
fn marker(ws: &Path) -> std::path::PathBuf {
    ws.join(".lake").join("slean-cdn")
}

/// The revisions `lake-manifest.json` pins, one `name@rev` a line.
fn pins_key(ws: &Path) -> Option<String> {
    let pins = slean_cdn::install::pins(ws).ok()?;
    Some(
        pins.iter()
            .map(|p| format!("{}@{}\n", p.name, p.rev))
            .collect(),
    )
}

fn installed_for(ws: &Path) -> Option<String> {
    std::fs::read_to_string(marker(ws)).ok()
}

/// Before building: installs the channel's object when `SLEAN_CDN` names a channel and some
/// dependency module `plan` needs was never built (FR4); else does nothing. Returns whether
/// anything was installed.
pub fn fill(plan: &Plan) -> bool {
    let unbuilt = unbuilt_dependency_modules(plan);
    fill_if(
        unbuilt,
        "dependency modules unbuilt",
        &plan.ws.root().dir,
        &plan.toolchain,
    )
}

/// `lake --no-cdn` (spec 037 FR4): this process fetches nothing, whatever `SLEAN_CDN` says.
static DISABLED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Turns fetching off for this process (`lake --no-cdn`).
pub fn disable() {
    DISABLED.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// Removes `--no-cdn` from `lake`'s arguments (Lean's Lake does not know it), turning fetching
/// off when it was there; whether it was.
pub fn take_no_cdn(args: &mut Vec<String>) -> bool {
    let before = args.len();
    args.retain(|a| a != "--no-cdn");
    let found = args.len() != before;
    if found {
        disable();
    }
    found
}

fn fill_if(unbuilt: usize, what: &str, ws: &Path, toolchain: &Toolchain) -> bool {
    if unbuilt == 0 || DISABLED.load(std::sync::atomic::Ordering::Relaxed) {
        return false;
    }
    // The channel this toolchain reads (FR2): its Lean, this slean's database format and layout.
    let channel = slean_cdn::Channel {
        lean_version: toolchain.version.clone(),
        lean_githash: toolchain.githash.clone(),
        format: slean_db::format::VERSION,
        layout: slean_db::values::LAYOUT,
        revision: slean_cdn::REVISION,
    };
    // `SLEAN_CDN` (FR4, on by default): unset, empty or `1` the official repository; `0`, `off` or
    // `false` off; else a channel release URL.
    let Some(base) = slean_cdn::install::base_url(&channel) else {
        return false;
    };
    match fill_from(&base, ws, toolchain) {
        Ok(done) => {
            if let Some(k) = pins_key(ws) {
                let _ = std::fs::write(marker(ws), k);
            }
            slean_cdn::log(&format!(
                "slean-cdn: {}: {unbuilt} {what}; installed {} modules ({} files written, {} kept)",
                ws.display(),
                done.modules,
                done.written,
                done.kept
            ));
            done.written > 0
        }
        Err(e) => {
            // FR5: a missing or failing CDN is never an error; Lake's build goes on.
            if slean_cdn::unreachable(&e) {
                slean_cdn::notice(&format!(
                    "slean: {base} cannot be reached; building locally (`lake build --no-cdn` or SLEAN_CDN=0 skips the CDN)"
                ));
            }
            slean_cdn::log(&format!(
                "slean-cdn: {}: {unbuilt} {what}; not using {base}: {e}",
                ws.display()
            ));
            false
        }
    }
}

fn fill_from(
    base: &str,
    ws: &Path,
    toolchain: &Toolchain,
) -> Result<slean_cdn::install::Installed, String> {
    let fetcher = slean_cdn::Fetcher::new(base);
    let index = fetcher.fetch_index(slean_cdn::Known {
        formats: &[slean_db::format::VERSION],
        layouts: &[slean_db::values::LAYOUT],
    })?;
    let githash = &toolchain.githash;
    if !index.serves(githash) {
        return Err(format!(
            "the channel serves Lean {}, this toolchain is {githash}",
            index.channel.lean_githash
        ));
    }
    let pins = slean_cdn::install::pins(ws)?;
    let entry = index
        .for_pins(&pins)
        .ok_or("no object for the revisions lake-manifest.json pins")?
        .clone();
    if !fetcher.object_path(&entry).exists() {
        let bytes = entry.object().size + entry.lake_files.as_ref().map_or(0, |a| a.size);
        slean_cdn::notice(&format!(
            "slean: fetching the prebuilt {} ({} MiB) from {base} (`lake build --no-cdn` or SLEAN_CDN=0 builds it instead)",
            entry.project,
            bytes >> 20
        ));
    }
    let object = fetcher.fetch(&entry)?;
    let lake_files = fetcher
        .fetch_lake_files(&entry)?
        .ok_or_else(|| format!("{}: no Lake files in the index", entry.project))?;
    // A delta over the toolchain's own Lean core (FR8): its store, `lib/lean/.store.slean` (spec
    // 038 FR2), or, before spec 038, the store hydrated into lib/lean on first use.
    let over = entry.base.as_ref().map(|_| {
        let lib = toolchain.sysroot.join("lib").join("lean");
        let native = lib.join(slean_db::native::STORE_FILE);
        if native.is_file() {
            native
        } else {
            lib.join(slean_cdn::core::STORE)
        }
    });
    let packages = slean_cdn::install::packages(ws)?;
    // spec 038 FR2: a native build (slean-build's rule, `slean_files::from_env_for`) gets the object
    // as a package's `.store.slean`, nothing hydrated; otherwise its files are hydrated.
    let mode = if super::slean_files::from_env_for(&toolchain.sysroot) {
        slean_cdn::install::Mode::Store
    } else {
        slean_cdn::install::Mode::Hydrate
    };
    let done = slean_cdn::install::install(
        &object,
        &entry,
        &lake_files,
        over.as_deref(),
        &packages,
        mode,
    )?;
    // spec 038 DEC-2: a store's modules into the region cache before any `lean` imports them
    // (perf-db: so that no build pays for the fill, bounded, one process per store).
    slean_cdn::install::fill_store(&done, over.as_deref(), &packages)?;
    Ok(done)
}
