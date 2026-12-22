//! Prebuilt dependencies from the CDN (spec 035 FR16, FR17), with `SLEAN_CDN` set (`1`: the
//! official vjeux/slean-cdn, DEC-6; any other value: a channel release URL): before a native
//! `lake build`, the modules a plan needs from the workspace's dependencies, when this workspace
//! never built them, come from the channel's object for the revisions its manifest pins, verified
//! and installed into the dependencies' build directories, never overwriting a file (slean-cdn's
//! `install`, DEC-4, DEC-5). The build then checks their traces as Lake would and replays them.
//! On a terminal, a fetch and a fallback because the CDN cannot be reached each print one line on
//! standard error (DEC-8). Everything else, and everything when standard error is not a terminal,
//! goes to `SLEAN_LOG=cdn=<file>`, and any failure leaves the build to build what it must, as stock Lean
//! does.

use crate::toolchain::Toolchain;
use std::path::Path;

/// spec 035 FR16, spec 031 FR84: before slean-lake's `lake build`, `exe` and `test` build, once
/// their workspace is loaded: installs the channel's object when `SLEAN_CDN` names a channel and
/// some dependency package of the workspace at `root` (as its manifest lists them,
/// `slean_pack::cdn::install::packages`) was never built here (no build directory: a fresh clone, which
/// Lake would otherwise build, or fetch from Reservoir first), with `toolchain`'s Lean.
///
/// spec 035 FR21: the install (the prefetch joined, the index read, the staged install committed)
/// runs on a thread of its own while the build goes on: until it is in place or failed, whatever
/// this process reads under a dependency package's build directory waits for it
/// ([`slean_base::fsgate`]), so that Lake describes the build (its jobs, its modules' headers)
/// meanwhile and nothing sees the packages half installed. Dropping the [`Filling`] waits for it.
pub fn fill_root(root: &Path, toolchain: &Toolchain) -> Filling {
    let Ok(packages) = slean_pack::cdn::install::packages(root) else {
        return Filling(None);
    };
    let unbuilt = packages
        .iter()
        .skip(1)
        .filter(|(_, build)| !crate::plan::obs::exists(build))
        .count();
    if unbuilt == 0 || checked_already(root, &toolchain_key(toolchain)) {
        return Filling(None);
    }
    // Without a prefetch that found the channel's object for these revisions, the install runs
    // here, before the build.
    let Some(names) = prefetch_installs() else {
        fill_if(unbuilt, "dependency packages never built", root, toolchain);
        return Filling(None);
    };
    // The build directories of the packages the object goes into, made empty now: the build sees
    // the packages as having one (Lake fetches no other build cache for them), and waits for
    // anything inside until the install is in place. Those still empty afterwards (a failed
    // install) are removed before the gate opens.
    let canonical = root.canonicalize().unwrap_or_else(|_| root.to_path_buf());
    let (mut made, mut dirs) = (Vec::new(), Vec::new());
    for (name, build) in packages.iter().skip(1) {
        if !names.contains(name) || crate::plan::obs::exists(build) {
            continue;
        }
        if std::fs::create_dir_all(build).is_ok() {
            made.push(build.clone());
        }
        // As `packages` names it (from the canonical workspace directory) and as Lake does.
        if let Ok(rel) = build.strip_prefix(&canonical) {
            dirs.push(root.join(rel));
        }
        dirs.push(build.clone());
    }
    let gate = slean_base::fsgate::close(dirs);
    let (root, toolchain) = (root.to_path_buf(), toolchain.clone());
    Filling(Some(std::thread::spawn(move || {
        let _gate = gate;
        // The install's own reads never wait for it.
        let installed = slean_base::fsgate::exempt(|| {
            fill_if(
                unbuilt,
                "dependency packages never built",
                &root,
                &toolchain,
            )
        });
        for d in &made {
            let _ = std::fs::remove_dir(d);
        }
        installed
    })))
}

/// spec 035 FR21: what the build's prefetch decided, once it has (it reads the channel's index
/// first): the names of the packages the channel's object for the workspace's revisions goes into,
/// or `None` (no prefetch, nothing served, or a failure).
fn prefetch_installs() -> Option<Vec<String>> {
    let mut d = DECIDED.lock().unwrap_or_else(|e| e.into_inner());
    while matches!(*d, Decision::Pending) {
        d = DECIDED_CV.wait(d).unwrap_or_else(|e| e.into_inner());
    }
    match &*d {
        Decision::Packages(names, _) => Some(names.clone()),
        _ => None,
    }
}

/// spec 031 FR123: the packages the build's CDN install puts its object into and the content id
/// of its package pack, once the prefetch decided (it read the channel's index); `None` when no
/// install runs behind the build.
pub fn installing() -> Option<(Vec<String>, String)> {
    let mut d = DECIDED.lock().unwrap_or_else(|e| e.into_inner());
    while matches!(*d, Decision::Pending) {
        d = DECIDED_CV.wait(d).unwrap_or_else(|e| e.into_inner());
    }
    match &*d {
        Decision::Packages(names, id) => Some((names.clone(), id.clone())),
        _ => None,
    }
}

/// [`prefetch_installs`]'s answer, which the prefetch thread gives.
enum Decision {
    /// No prefetch, or it decided nothing would be installed.
    None,
    /// The prefetch runs and has not read the channel's index yet.
    Pending,
    /// The packages its object goes into, and the content id of its package pack.
    Packages(Vec<String>, String),
}

static DECIDED: slean_base::sync::Mutex<Decision> = slean_base::sync::Mutex::new(Decision::None);
static DECIDED_CV: std::sync::Condvar = std::sync::Condvar::new();

/// The prefetch's decision given ([`prefetch_installs`]).
fn decide(d: Decision) {
    *DECIDED.lock().unwrap_or_else(|e| e.into_inner()) = d;
    DECIDED_CV.notify_all();
}

/// spec 035 FR21: an install [`fill_root`] runs while the build goes on; dropping it waits for
/// the install.
pub struct Filling(Option<std::thread::JoinHandle<bool>>);

impl Drop for Filling {
    fn drop(&mut self) {
        if let Some(h) = self.0.take() {
            let _ = h.join();
        }
    }
}

/// Where a workspace records the revisions whose object was installed into it.
fn marker(ws: &Path) -> std::path::PathBuf {
    ws.join(".lake").join("slean-db")
}

/// The revisions `lake-manifest.json` pins, one `name@rev` a line.
fn pins_key(ws: &Path) -> Option<String> {
    let pins = slean_pack::cdn::install::pins(ws).ok()?;
    Some(
        pins.iter()
            .map(|p| format!("{}@{}\n", p.name, p.rev))
            .collect(),
    )
}

fn installed_for(ws: &Path) -> Option<String> {
    crate::plan::obs::read_to_string(marker(ws)).ok()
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

/// The toolchain a check of the channel was for: its Lean and the pack revision it reads (FR22),
/// so that another toolchain checks again.
fn toolchain_key(toolchain: &Toolchain) -> String {
    format!("{} pk{}", toolchain.githash, slean_pack::cdn::PACK)
}

/// Whether the channel was checked already for the revisions the workspace's manifest pins and
/// for this toolchain (`toolchain`, [`toolchain_key`]; spec 035 FR16): its index was read for them
/// (an object installed, none for these revisions, or a channel serving another Lean) and no
/// dependency package is unbuilt that was built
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
    let packages = slean_pack::cdn::install::packages(ws).ok()?;
    let mut names: Vec<&str> = packages
        .iter()
        .skip(1)
        .filter(|(_, build)| !crate::plan::obs::exists(build))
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
    crate::plan::obs::read_to_string(offline_marker(ws)).is_ok_and(|text| {
        text.split_once('\n').is_some_and(|(at, rest)| {
            rest == pins
                && at.parse::<u64>().is_ok_and(|at| {
                    let fresh = now.saturating_sub(at) < OFFLINE_RETRY_SECS;
                    // spec 031 FR106: this answer holds until the retry is due.
                    if fresh {
                        crate::plan::obs::deadline(at.saturating_add(OFFLINE_RETRY_SECS));
                    }
                    fresh
                })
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

/// `lake --no-cdn` (spec 035 FR16): this process fetches nothing, whatever `SLEAN_CDN` says.
static DISABLED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// The prefetch [`prefetch`] started, until [`join_prefetch`] waits for it.
static PREFETCH: slean_base::sync::Mutex<Option<std::thread::JoinHandle<()>>> =
    slean_base::sync::Mutex::new(None);

/// spec 035 FR21: the install the prefetch prepared (the entry's object digest, and what it
/// staged), until [`fill_from`] commits it or the build ends without it (dropped: its staging
/// removed).
static STAGED: slean_base::sync::Mutex<Option<(String, slean_pack::cdn::install::Staged)>> =
    slean_base::sync::Mutex::new(None);

/// spec 035 FR21: from the start of a `lake build` in `dir`, the channel's assets for the revisions
/// its manifest pins are fetched in the background, verified into the cache, and their install
/// prepared in the workspace's `.lake` while the workspace is described (the pack made raw, the
/// Lake files unpacked as each arrives: `slean_pack::cdn::install::fetch_stage`), so that the
/// install is the moves
/// alone. Only when the build would fetch them: `SLEAN_CDN` on and no `--no-cdn`, a dependency
/// package the manifest lists with no build directory, and the channel not checked already for
/// these revisions and this toolchain (FR4: a no-op build stays offline). The prefetch never
/// installs ([`fill_from`] still decides and commits what it staged); a failure is logged and
/// leaves the install to fetch, and report, as before.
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
    let Some(base) = slean_pack::cdn::install::base_url(&channel_of(&toolchain)) else {
        return Prefetching;
    };
    // spec 031 FR106: a download is in no plan.
    crate::plan::unrecordable("the CDN prefetch");
    let ws = dir.to_path_buf();
    decide(Decision::Pending);
    let h = std::thread::spawn(move || {
        // Nothing decided when the prefetch ends (nothing served, or a failure, a panic included,
        // before the decision): nothing installed behind the build.
        struct Undecided;
        impl Drop for Undecided {
            fn drop(&mut self) {
                let mut d = DECIDED.lock().unwrap_or_else(|e| e.into_inner());
                if matches!(*d, Decision::Pending) {
                    *d = Decision::None;
                    DECIDED_CV.notify_all();
                }
            }
        }
        let _undecided = Undecided;
        // spec 035 FR21: the install's own work, which the build's readers wait for.
        let r = slean_base::fsgate::exempt(|| prefetch_from(&base, &ws, &toolchain));
        if let Err(e) = r {
            slean_pack::cdn::log(&format!("slean-cdn: {}: prefetch: {e}", ws.display()));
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
        // An install the build did not commit: its staging removed.
        drop(STAGED.lock().unwrap_or_else(|e| e.into_inner()).take());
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
    let Ok(packages) = slean_pack::cdn::install::packages(dir) else {
        return false;
    };
    packages
        .iter()
        .skip(1)
        .any(|(_, build)| !crate::plan::obs::exists(build))
        && !checked_already(dir, toolchain)
}

/// The channel `toolchain` reads (FR2, FR22): its Lean, and this slean's pack revision.
fn channel_of(toolchain: &Toolchain) -> slean_pack::cdn::Channel {
    slean_pack::cdn::Channel::of(&toolchain.version, &toolchain.githash)
}

/// [`prefetch`]'s work: the index, then the object and its Lake files at once, when the channel
/// serves this toolchain an object for the workspace's revisions, its install staged as each
/// arrives (`slean_pack::cdn::install::fetch_stage`).
fn prefetch_from(base: &str, ws: &Path, toolchain: &Toolchain) -> Result<(), String> {
    let fetcher = slean_pack::cdn::Fetcher::new(base);
    let index = fetcher.fetch_index()?;
    if !index.serves(&toolchain.githash) {
        return Ok(());
    }
    let pins = slean_pack::cdn::install::pins(ws)?;
    let Some(entry) = index.for_pins(&pins).cloned() else {
        return Ok(());
    };
    decide(Decision::Packages(
        entry.packages.iter().map(|p| p.name.clone()).collect(),
        entry.content_id.clone(),
    ));
    notice_fetch(base, &fetcher, &entry, mode_of(toolchain));
    let packages = slean_pack::cdn::install::packages(ws)?;
    let staged =
        slean_pack::cdn::install::fetch_stage(&fetcher, &entry, &packages, mode_of(toolchain))?;
    slean_pack::cdn::log(&format!(
        "slean-cdn: {}: prefetched {}: its object and Lake files are in the cache, their install staged in .lake",
        ws.display(),
        entry.project
    ));
    *STAGED.lock().unwrap_or_else(|e| e.into_inner()) = Some((entry.digest, staged));
    Ok(())
}

/// spec 035 FR22, spec 017 FR45: a native build (slean-lake's rule, `slean_files::from_env_for`)
/// gets the object as the package pack of the packages it holds, nothing hydrated; otherwise
/// (`SLEAN_PACK=0`) its modules' `.olean` files.
fn mode_of(toolchain: &Toolchain) -> slean_pack::cdn::install::Mode {
    if crate::slean_files::from_env_for(&toolchain.sysroot) {
        slean_pack::cdn::install::Mode::Pack
    } else {
        slean_pack::cdn::install::Mode::Hydrate
    }
}

/// The one line a terminal gets when the prebuilt object is downloaded (DEC-8), unless it is in
/// the cache already: its size and its Lake files', but those an object holding them installs
/// without (spec 035 FR23).
fn notice_fetch(
    base: &str,
    fetcher: &slean_pack::cdn::Fetcher,
    entry: &slean_pack::cdn::Entry,
    mode: slean_pack::cdn::install::Mode,
) {
    if !fetcher.object_path(entry).exists() {
        let alone = mode == slean_pack::cdn::install::Mode::Pack && entry.lake_files_in_pack;
        let lake = if alone {
            0
        } else {
            entry.lake_files.as_ref().map_or(0, |a| a.size)
        };
        let bytes = entry.object().size + lake;
        slean_pack::cdn::notice(&format!(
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
    // The channel this toolchain reads (FR2, FR22): its Lean, this slean's pack revision.
    let channel = channel_of(toolchain);
    // `SLEAN_CDN` (FR4, on by default): unset, empty or `1` the official repository; `0`, `off` or
    // `false` off; else a channel release URL.
    let Some(base) = slean_pack::cdn::install::base_url(&channel) else {
        return false;
    };
    // FR9: a prefetch of the same assets finishes first (one download of each).
    join_prefetch();
    // spec 031 FR106: an install is in no plan.
    crate::plan::unrecordable("the CDN install");
    let key = toolchain_key(toolchain);
    match fill_from(&base, ws, toolchain) {
        Ok(done) => {
            record_check(ws, &key, true);
            slean_pack::cdn::log(&format!(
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
            if slean_pack::cdn::unreachable(&e) {
                record_check(ws, &key, false);
                slean_pack::cdn::notice(&format!(
                    "slean: {base} cannot be reached; building locally (`lake build --no-cdn` or SLEAN_CDN=0 skips the CDN)"
                ));
            }
            slean_pack::cdn::log(&format!(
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
) -> Result<slean_pack::cdn::install::Installed, FillError> {
    let fetcher = slean_pack::cdn::Fetcher::new(base);
    let index = fetcher.fetch_index()?;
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
    let pins = slean_pack::cdn::install::pins(ws)?;
    let entry = index
        .for_pins(&pins)
        .ok_or_else(|| FillError {
            message: "no object for the revisions lake-manifest.json pins".into(),
            checked: true,
        })?
        .clone();
    let packages = slean_pack::cdn::install::packages(ws)?;
    // spec 035 FR21: the install the prefetch staged for this object and these packages, committed.
    let staged = STAGED.lock().unwrap_or_else(|e| e.into_inner()).take();
    if let Some((digest, staged)) = staged
        && digest == entry.digest
        && staged
            .builds()
            .eq(packages.iter().map(|(_, b)| b.as_path()))
    {
        return Ok(staged.commit()?);
    }
    notice_fetch(base, &fetcher, &entry, mode_of(toolchain));
    // spec 035 FR21: both downloads at once, then the Lake files unpacked while the pack is made
    // raw, then put in place.
    Ok(slean_pack::cdn::install::fetch_install(
        &fetcher,
        &entry,
        &packages,
        mode_of(toolchain),
    )?)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR21, FR16: a build prefetches the channel's assets only when it would fetch them:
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

    /// spec 035 FR16: the channel checked for a workspace's revisions and toolchain (its index read,
    /// or found unreachable within the hour) is not checked again until they change: a workspace
    /// whose dependency stays unbuilt (Mathlib's `Cli`, which no module imports) fetched the index
    /// on every build (Dec 15: a 3 s no-op); another toolchain checks again.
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
        let tc = "githash pk2";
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
        // Another toolchain (another pack revision, say): checked again.
        assert!(!checked_already_at(&ws, "githash pk3", now));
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
