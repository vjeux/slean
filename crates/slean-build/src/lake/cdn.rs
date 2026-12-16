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
    // The channel was checked for these revisions already (FR4): what it did not provide (a
    // package no module imports, or one its object lacks) is Lake's to build, and a build stays
    // offline.
    let root = &ws.root().dir;
    if unbuilt > 0 && checked_already(root, &toolchain_key(toolchain)) {
        return false;
    }
    fill_if(unbuilt, "dependency packages never built", root, toolchain)
}

/// spec 037 FR4, spec 031 FR84: [`fill_workspace`] for slean-lake's `lake build`, `exe` and
/// `test` once their workspace is loaded: the workspace at `root` as its manifest lists its
/// packages (`slean_cdn::install::packages`), with `toolchain`'s Lean.
pub fn fill_root(root: &Path, toolchain: &Toolchain) -> bool {
    let Ok(packages) = slean_cdn::install::packages(root) else {
        return false;
    };
    let unbuilt = packages
        .iter()
        .skip(1)
        .filter(|(_, build)| !build.exists())
        .count();
    if unbuilt > 0 && checked_already(root, &toolchain_key(toolchain)) {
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

/// Where a workspace records that the channel could not be reached, and when (unix seconds), for
/// the revisions it then pinned.
fn offline_marker(ws: &Path) -> std::path::PathBuf {
    ws.join(".lake").join("slean-cdn-offline")
}

/// How long an unreachable channel is left alone before a build tries it again.
const OFFLINE_RETRY_SECS: u64 = 3600;

fn now_secs() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs())
}

/// The toolchain a check of the channel was for: its Lean and its Lean core's store (the base a
/// delta object installs over, FR8), so that another toolchain checks again.
fn toolchain_key(toolchain: &Toolchain) -> String {
    format!(
        "{} {}",
        toolchain.githash,
        slean_cdn::install::store_id_hex(&core_store(toolchain)).unwrap_or_else(|| "-".into())
    )
}

/// The toolchain's Lean core store: `lib/lean/.store.slean` (spec 038 FR2), or, before spec 038,
/// the store hydrated into lib/lean on first use.
fn core_store(toolchain: &Toolchain) -> std::path::PathBuf {
    let lib = toolchain.sysroot.join("lib").join("lean");
    let native = lib.join(slean_db::native::STORE_FILE);
    if native.is_file() {
        native
    } else {
        lib.join(slean_cdn::core::STORE)
    }
}

/// Whether the channel was checked already for the revisions the workspace's manifest pins and
/// for this toolchain (`toolchain`, [`toolchain_key`]; spec 037 FR4): its index was read for them
/// (an object installed, none for these revisions, a channel serving another Lean, or an object
/// that is a delta over another Lean core) and no dependency package is unbuilt that was built
/// then, or it could not be reached within the last hour. Every build of a workspace whose
/// dependency stays unbuilt (one no module imports: Mathlib's `Cli`) otherwise fetched the index
/// again; and a package built then and unbuilt now (`lake clean` removes every package's build
/// directory) is checked again, else Mathlib would be built from its sources.
fn checked_already(ws: &Path, toolchain: &str) -> bool {
    checked_already_at(ws, toolchain, now_secs())
}

/// The dependency packages of the workspace at `ws` without a build directory, by name, sorted
/// and comma-separated (`None` without a manifest).
fn unbuilt_names(ws: &Path) -> Option<String> {
    let packages = slean_cdn::install::packages(ws).ok()?;
    let mut names: Vec<&str> = packages
        .iter()
        .skip(1)
        .filter(|(_, build)| !build.exists())
        .map(|(n, _)| n.as_str())
        .collect();
    names.sort_unstable();
    Some(names.join(","))
}

/// [`checked_already`] at `now` (unix seconds).
fn checked_already_at(ws: &Path, toolchain: &str, now: u64) -> bool {
    let Some(pins) = pins_key(ws) else {
        return false;
    };
    // `{toolchain}\n{pins}unbuilt {names}\n`: the packages left unbuilt by the check; a marker
    // without them (written before they were recorded) is checked again.
    let checked = installed_for(ws).is_some_and(|text| {
        text.strip_prefix(format!("{toolchain}\n{pins}").as_str())
            .and_then(|rest| rest.strip_prefix("unbuilt "))
            .and_then(|rest| rest.strip_suffix('\n'))
            .is_some_and(|then| {
                let then: std::collections::BTreeSet<&str> =
                    then.split(',').filter(|n| !n.is_empty()).collect();
                unbuilt_names(ws).is_some_and(|now| {
                    now.split(',')
                        .filter(|n| !n.is_empty())
                        .all(|n| then.contains(n))
                })
            })
    });
    if checked {
        return true;
    }
    std::fs::read_to_string(offline_marker(ws)).is_ok_and(|text| {
        text.split_once('\n').is_some_and(|(at, rest)| {
            rest == pins
                && at
                    .parse::<u64>()
                    .is_ok_and(|at| now.saturating_sub(at) < OFFLINE_RETRY_SECS)
        })
    })
}

/// Records that the channel was checked for the revisions `ws` pins: `reached` (its index read,
/// for `toolchain`), or not reached (when, for a retry an hour later).
fn record_check(ws: &Path, toolchain: &str, reached: bool) {
    let Some(pins) = pins_key(ws) else {
        return;
    };
    let _ = if reached {
        let unbuilt = unbuilt_names(ws).unwrap_or_default();
        std::fs::write(
            marker(ws),
            format!("{toolchain}\n{pins}unbuilt {unbuilt}\n"),
        )
    } else {
        std::fs::write(offline_marker(ws), format!("{}\n{pins}", now_secs()))
    };
}

/// Before building: installs the channel's object when `SLEAN_CDN` names a channel and some
/// dependency module `plan` needs was never built (FR4); else does nothing. Returns whether
/// anything was installed.
pub fn fill(plan: &Plan) -> bool {
    let unbuilt = unbuilt_dependency_modules(plan);
    let root = &plan.ws.root().dir;
    // As in `fill_workspace`: the channel checked for these revisions already, what is still
    // unbuilt is Lake's to build (an object never writes a trace for a module it lacks).
    if unbuilt > 0 && checked_already(root, &toolchain_key(&plan.toolchain)) {
        return false;
    }
    fill_if(unbuilt, "dependency modules unbuilt", root, &plan.toolchain)
}

/// `lake --no-cdn` (spec 037 FR4): this process fetches nothing, whatever `SLEAN_CDN` says.
static DISABLED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// The prefetch [`prefetch`] started, until [`join_prefetch`] waits for it.
static PREFETCH: std::sync::Mutex<Option<std::thread::JoinHandle<()>>> =
    std::sync::Mutex::new(None);

/// spec 037 FR9: from the start of a `lake build` in `dir`, the channel's assets for the revisions
/// its manifest pins are fetched in the background, verified into the cache while the workspace
/// is described, so that the install finds them there. Only when the build would fetch them:
/// `SLEAN_CDN` on and no `--no-cdn`, a dependency package the manifest lists with no build
/// directory, and the channel not checked already for these revisions and this toolchain (FR4: a
/// no-op build stays offline). The prefetch never installs ([`fill_from`] still decides and
/// installs); a failure is logged and leaves the install to fetch, and report, as before.
pub fn prefetch(dir: &Path) -> Prefetching {
    if DISABLED.load(std::sync::atomic::Ordering::Relaxed) {
        return Prefetching;
    }
    let Ok(toolchain) = Toolchain::detect(dir) else {
        return Prefetching;
    };
    if !should_prefetch(dir, &toolchain_key(&toolchain)) {
        return Prefetching;
    }
    let Some(base) = slean_cdn::install::base_url(&channel_of(&toolchain)) else {
        return Prefetching;
    };
    let ws = dir.to_path_buf();
    let h = std::thread::spawn(move || {
        if let Err(e) = prefetch_from(&base, &ws, &toolchain) {
            slean_cdn::log(&format!("slean-cdn: {}: prefetch: {e}", ws.display()));
        }
    });
    *PREFETCH.lock().unwrap_or_else(|e| e.into_inner()) = Some(h);
    Prefetching
}

/// A build's prefetch ([`prefetch`]): waited for when the build ends ([`join_prefetch`]).
pub struct Prefetching;

impl Drop for Prefetching {
    fn drop(&mut self) {
        join_prefetch();
    }
}

/// Waits for the prefetch this process started, if any: before an install, and when the build
/// ends, so that no download outlives the build (a cut one stays a resumable `.part`).
pub fn join_prefetch() {
    let h = PREFETCH.lock().unwrap_or_else(|e| e.into_inner()).take();
    if let Some(h) = h {
        let _ = h.join();
    }
}

/// [`prefetch`]'s guards for the workspace at `dir`: some dependency package its manifest lists
/// has no build directory, and the channel was not checked for its revisions and `toolchain`.
fn should_prefetch(dir: &Path, toolchain: &str) -> bool {
    let Ok(packages) = slean_cdn::install::packages(dir) else {
        return false;
    };
    packages.iter().skip(1).any(|(_, build)| !build.exists()) && !checked_already(dir, toolchain)
}

/// The channel `toolchain` reads (FR2): its Lean, this slean's database format and layout.
fn channel_of(toolchain: &Toolchain) -> slean_cdn::Channel {
    slean_cdn::Channel {
        lean_version: toolchain.version.clone(),
        lean_githash: toolchain.githash.clone(),
        format: slean_db::format::VERSION,
        layout: slean_db::values::LAYOUT,
        revision: slean_cdn::REVISION,
    }
}

/// [`prefetch`]'s work: the index, then the object and its Lake files at once, when the channel
/// serves this toolchain an object for the workspace's revisions that installs over its Lean core.
fn prefetch_from(base: &str, ws: &Path, toolchain: &Toolchain) -> Result<(), String> {
    let fetcher = slean_cdn::Fetcher::new(base);
    let index = fetcher.fetch_index(slean_cdn::Known {
        formats: &[slean_db::format::VERSION],
        layouts: &[slean_db::values::LAYOUT],
    })?;
    if !index.serves(&toolchain.githash) {
        return Ok(());
    }
    let pins = slean_cdn::install::pins(ws)?;
    let Some(entry) = index.for_pins(&pins).cloned() else {
        return Ok(());
    };
    let over = entry.base.as_ref().map(|_| core_store(toolchain));
    if slean_cdn::install::base_matches(&entry, over.as_deref()).is_err() {
        return Ok(());
    }
    notice_fetch(base, &fetcher, &entry);
    slean_cdn::install::fetch_both(&fetcher, &entry)?;
    slean_cdn::log(&format!(
        "slean-cdn: {}: prefetched {}: its object and Lake files are in the cache",
        ws.display(),
        entry.project
    ));
    Ok(())
}

/// The one line a terminal gets when the prebuilt object is downloaded (DEC-8), unless it is in
/// the cache already.
fn notice_fetch(base: &str, fetcher: &slean_cdn::Fetcher, entry: &slean_cdn::Entry) {
    if !fetcher.object_path(entry).exists() {
        let bytes = entry.object().size + entry.lake_files.as_ref().map_or(0, |a| a.size);
        slean_cdn::notice(&format!(
            "slean: fetching the prebuilt {} ({} MiB) from {base} (`lake build --no-cdn` or SLEAN_CDN=0 builds it instead)",
            entry.project,
            bytes >> 20
        ));
    }
}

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
    let channel = channel_of(toolchain);
    // `SLEAN_CDN` (FR4, on by default): unset, empty or `1` the official repository; `0`, `off` or
    // `false` off; else a channel release URL.
    let Some(base) = slean_cdn::install::base_url(&channel) else {
        return false;
    };
    // FR9: a prefetch of the same assets finishes first (one download of each).
    join_prefetch();
    let key = toolchain_key(toolchain);
    match fill_from(&base, ws, toolchain) {
        Ok(done) => {
            record_check(ws, &key, true);
            slean_cdn::log(&format!(
                "slean-cdn: {}: {unbuilt} {what}; installed {} modules ({} files written, {} kept)",
                ws.display(),
                done.modules,
                done.written,
                done.kept
            ));
            done.written > 0
        }
        Err(FillError {
            message: e,
            checked,
        }) => {
            // FR5: a missing or failing CDN is never an error; Lake's build goes on.
            if checked {
                record_check(ws, &key, true);
            }
            if slean_cdn::unreachable(&e) {
                record_check(ws, &key, false);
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

/// Why nothing was installed: the message, and whether the channel's index was read for the
/// workspace's revisions (it serves another Lean, or holds no object for them: nothing to install
/// until they change).
struct FillError {
    message: String,
    checked: bool,
}

impl From<String> for FillError {
    fn from(message: String) -> FillError {
        FillError {
            message,
            checked: false,
        }
    }
}

fn fill_from(
    base: &str,
    ws: &Path,
    toolchain: &Toolchain,
) -> Result<slean_cdn::install::Installed, FillError> {
    let fetcher = slean_cdn::Fetcher::new(base);
    let index = fetcher.fetch_index(slean_cdn::Known {
        formats: &[slean_db::format::VERSION],
        layouts: &[slean_db::values::LAYOUT],
    })?;
    let githash = &toolchain.githash;
    if !index.serves(githash) {
        return Err(FillError {
            message: format!(
                "the channel serves Lean {}, this toolchain is {githash}",
                index.channel.lean_githash
            ),
            checked: true,
        });
    }
    let pins = slean_cdn::install::pins(ws)?;
    let entry = index
        .for_pins(&pins)
        .ok_or_else(|| FillError {
            message: "no object for the revisions lake-manifest.json pins".into(),
            checked: true,
        })?
        .clone();
    // A delta over another Lean core (FR8) is refused before its object is fetched: checked for
    // these revisions and this toolchain (FR4), not fetched and refused on every build.
    let over = entry.base.as_ref().map(|_| core_store(toolchain));
    slean_cdn::install::base_matches(&entry, over.as_deref()).map_err(|message| FillError {
        message,
        checked: true,
    })?;
    notice_fetch(base, &fetcher, &entry);
    let packages = slean_cdn::install::packages(ws)?;
    // spec 038 FR2: a native build (slean-build's rule, `slean_files::from_env_for`) gets the object
    // as a package's `.store.slean`, nothing hydrated; otherwise its files are hydrated.
    let mode = if super::slean_files::from_env_for(&toolchain.sysroot) {
        slean_cdn::install::Mode::Store
    } else {
        slean_cdn::install::Mode::Hydrate
    };
    // spec 037 FR9: both downloads at once, then the Lake files unpacked while the store's modules
    // fill the region cache (spec 038 DEC-2: before any `lean` imports them, so that no build pays
    // for the fill).
    Ok(slean_cdn::install::fetch_install(
        &fetcher,
        &entry,
        over.as_deref(),
        &packages,
        mode,
    )?)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 037 FR9, FR4: a build prefetches the channel's assets only when it would fetch them:
    /// a dependency package without a build directory, and the channel not checked already for
    /// the revisions and the toolchain; a no-op build stays offline.
    #[test]
    fn a_build_prefetches_only_what_it_would_fetch() {
        let ws = std::env::temp_dir().join(format!("slean-cdn-prefetch-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&ws);
        std::fs::create_dir_all(ws.join(".lake")).unwrap();
        std::fs::write(
            ws.join("lake-manifest.json"),
            r#"{"version": "1.1.0", "packagesDir": ".lake/packages", "name": "root", "packages": [{"type": "git", "name": "Cli", "rev": "aaa"}]}"#,
        )
        .unwrap();
        assert!(should_prefetch(&ws, "t"), "a fresh clone: Cli unbuilt");
        record_check(&ws, "t", true);
        assert!(!should_prefetch(&ws, "t"), "checked for these revisions");
        assert!(should_prefetch(&ws, "u"), "another toolchain checks again");
        std::fs::create_dir_all(ws.join(".lake/packages/Cli/.lake/build")).unwrap();
        assert!(!should_prefetch(&ws, "u"), "every dependency built");
        let _ = std::fs::remove_dir_all(&ws);
    }

    /// spec 037 FR4: the channel checked for a workspace's revisions and toolchain (its index read,
    /// or found unreachable within the hour) is not checked again until they change: a workspace
    /// whose dependency stays unbuilt (Mathlib's `Cli`, which no module imports) fetched the index
    /// on every build, and a toolchain whose Lean core the channel's delta is not over also fetched
    /// the object and the Lake files each time (Dec 15: a 3 s no-op); another toolchain checks
    /// again.
    #[test]
    fn a_checked_channel_is_not_checked_again_for_the_same_revisions() {
        let ws = std::env::temp_dir().join(format!("slean-cdn-checked-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&ws);
        std::fs::create_dir_all(ws.join(".lake")).unwrap();
        let manifest = |rev: &str| {
            format!(
                "{{\"version\": \"1.1.0\", \"packagesDir\": \".lake/packages\", \"packages\": [{{\"type\": \"git\", \"name\": \"Cli\", \"rev\": \"{rev}\"}}, {{\"type\": \"git\", \"name\": \"mathlib\", \"rev\": \"{rev}\"}}]}}"
            )
        };
        // Mathlib installed (its build directory), `Cli` never built.
        let mathlib_build = ws.join(".lake/packages/mathlib/.lake/build");
        std::fs::create_dir_all(&mathlib_build).unwrap();
        std::fs::write(ws.join("lake-manifest.json"), manifest("aaa")).unwrap();
        let now = now_secs();
        let tc = "githash core";
        assert!(!checked_already_at(&ws, tc, now));
        record_check(&ws, tc, true);
        assert!(checked_already_at(&ws, tc, now));
        // `lake clean`: Mathlib built when the channel was checked, unbuilt now: checked again.
        std::fs::remove_dir_all(&mathlib_build).unwrap();
        assert!(!checked_already_at(&ws, tc, now));
        std::fs::create_dir_all(&mathlib_build).unwrap();
        assert!(checked_already_at(&ws, tc, now));
        // A marker written before the unbuilt packages were recorded: checked again.
        let pins = pins_key(&ws).unwrap();
        std::fs::write(marker(&ws), format!("{tc}\n{pins}")).unwrap();
        assert!(!checked_already_at(&ws, tc, now));
        record_check(&ws, tc, true);
        // Another toolchain (a Lean core the channel's deltas are over, say): checked again.
        assert!(!checked_already_at(&ws, "githash other-core", now));
        // `lake update`: other revisions, checked again.
        std::fs::write(ws.join("lake-manifest.json"), manifest("bbb")).unwrap();
        assert!(!checked_already_at(&ws, tc, now));
        // Unreachable: left alone for an hour, then tried again.
        record_check(&ws, tc, false);
        assert!(checked_already_at(&ws, tc, now));
        assert!(checked_already_at(&ws, tc, now + OFFLINE_RETRY_SECS - 1));
        assert!(!checked_already_at(&ws, tc, now + OFFLINE_RETRY_SECS + 1));
        let _ = std::fs::remove_dir_all(&ws);
    }
}
