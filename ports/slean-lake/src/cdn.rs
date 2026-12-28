//! Prebuilt dependencies from the CDN (spec 035 FR16, FR17), with `SLEAN_CDN` set (`1`: the
//! official vjeux/slean-cdn, DEC-6; any other value: a channel release URL): before a native
//! `lake build`, the modules a plan needs from the workspace's dependencies, when this workspace
//! never built them, come from the channel's object for the revisions its manifest pins, verified
//! and installed into the dependencies' build directories, never overwriting a file (slean-cdn's
//! `install`, DEC-4, DEC-5). The build then checks their traces as Lake would and replays them.
//! On a terminal, a fetch and a fallback because the CDN could not be used each print one line on
//! standard error (DEC-8). Everything else, and everything when standard error is not a terminal,
//! goes to `SLEAN_LOG=cdn=<file>`, and any failure leaves the build to build what it must, as stock Lean
//! does.

use crate::toolchain::Release;
use slean_base::desks::{Kind, Later, later, promised};
use slean_base::layout::{Layout, Workspace, in_lake_dir};
use slean_pack::cdn::install::{Mode, expected};
use std::path::Path;

/// spec 035 FR16, spec 031 FR84: before slean-lake's `lake build`, `exe` and `test` build, once
/// their workspace is loaded: installs the channel's object when `SLEAN_CDN` names a channel and
/// some dependency package of the workspace `ws`, which keeps its files where Lake's configuration says (spec 031 FR135),
/// was never built here ([`unbuilt`]: a fresh clone, which
/// Lake would otherwise build, or fetch from Reservoir first), with `toolchain`'s Lean.
///
/// spec 035 FR21: the install (the prefetch joined, the index read, the staged install committed)
/// runs while the build goes on: until it is in place or failed, whatever
/// this process reads under a dependency package's build directory waits for it
/// ([`slean_base::fsgate`]), so that Lake describes the build (its jobs, its modules' headers)
/// meanwhile and nothing sees the packages half installed. Dropping the [`Filling`] waits for it.
pub fn fill_root(ws: Workspace, release: &Release) -> Filling {
    let missing = unbuilt(&ws).count();
    let checked = checked_already(&ws, &toolchain_key(release));
    if missing == 0 || checked {
        note_begun(&ws, release);
        // What's left has directories of its own. The next build, which starts from the manifest, takes it for never
        // built, and doesn't ask the channel for it once this is written down.
        if !checked && !left(&ws).is_empty() && channel_is_on(release) {
            record_check(&ws, &toolchain_key(release), Check::NotNeeded);
        }
        return Filling(None);
    }
    // Without a prefetch that found the channel's object for these revisions, the install runs
    // here, before the build.
    let Some(names) = prefetch_installs() else {
        // (what doesn't come is built, and who waits at a terminal has been told: FR5)
        let _ = fill_if(missing, For::Build, &ws, release);
        return Filling(None);
    };
    // The build directories of the packages the object goes into: the build waits for anything inside
    // until the install is in place, also in a package that an earlier build began to compile, whose
    // other modules come now. One that isn't there is made empty: the build sees the package as having
    // one (Lake fetches no other build cache for it). Those still empty afterwards (a failed install)
    // are removed before the gate opens.
    let (mut made, mut dirs) = (Vec::new(), Vec::new());
    for p in others(&ws).filter(|p| p.takes_an_install() && names.contains(&p.name)) {
        if never_built(&p.build) && std::fs::create_dir_all(&p.build).is_ok() {
            made.push(p.build.clone());
        }
        // (as Lake names it, and as it really is)
        dirs.extend(p.build.canonicalize());
        dirs.push(p.build.clone());
    }
    let gate = slean_base::fsgate::close(dirs);
    let release = release.clone();
    Filling(Some(begun(move || {
        let _gate = gate;
        // The install's own reads never wait for it.
        let installed = slean_base::fsgate::exempt(|| fill_if(missing, For::Build, &ws, &release));
        let installed = installed.is_ok();
        for d in &made {
            let _ = std::fs::remove_dir(d);
        }
        installed
    })))
}

/// `f`, a download or an install, begun as soon as somebody is free, before all else: a build can't do much before it. Others wait for what it opens or says, which isn't
/// waiting for it: so where the system gives slean no thread, it's done here, now.
fn begun<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> Later<T> {
    let all_wait_for_it = Kind::ranked(u64::MAX);
    let begun = later(all_wait_for_it, f);
    slean_base::desks::does_what_nobody_comes_for();
    begun
}

/// Whether this process asks a channel at all.
fn channel_is_on(release: &Release) -> bool {
    !DISABLED.load(std::sync::atomic::Ordering::Relaxed)
        && slean_pack::cdn::install::base_url(&channel_of(release)).is_some()
}

/// The packages of `ws` but its own.
fn others(ws: &Workspace) -> impl Iterator<Item = &Layout> {
    ws.packages.iter().skip(1)
}

/// The packages of `ws` that the channel could bring and that were never built here.
fn unbuilt(ws: &Workspace) -> impl Iterator<Item = &Layout> {
    others(ws).filter(|p| never_built(&p.build) && p.takes_an_install())
}

/// The packages that an earlier build began to compile without having heard from the channel, so that they
/// count as built and no build asks it for them ([`compiling`]).
static BEGUN: slean_base::sync::Mutex<Vec<String>> = slean_base::sync::Mutex::new(Vec::new());

/// Whether [`BEGUN`] has any.
static ANY_BEGUN: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Notes the packages of [`BEGUN`] in the workspace `ws`.
fn note_begun(ws: &Workspace, release: &Release) {
    if !channel_is_on(release) {
        return;
    }
    let pins = slean_pack::cdn::install::pins(&ws.dir);
    let (Some(key), Ok(pins)) = (pins_key(&ws.dir), pins) else {
        return;
    };
    let heard = format!("{}\n{key}", toolchain_key(release));
    let said = installed_for(&ws.dir);
    if said.is_some_and(|text| text.starts_with(&heard) && !text.ends_with(UNHEARD)) {
        return;
    }
    let pinned = |p: &&Layout| pins.iter().any(|pin| pin.name == p.name);
    let begun: Vec<String> = others(ws)
        .filter(|p| pinned(p) && !never_built(&p.build) && p.takes_an_install())
        .map(|p| p.name.clone())
        .collect();
    ANY_BEGUN.store(!begun.is_empty(), std::sync::atomic::Ordering::Relaxed);
    *BEGUN.lock().unwrap_or_else(|e| e.into_inner()) = begun;
}

/// spec 035 FR39: a module of the package `package` is about to be compiled. When an earlier build began to
/// compile it before anything came from the channel, a terminal gets one line, once a build: how to
/// have it from the channel after all.
pub fn compiling(package: &lean_types::init::prelude::Name) {
    if !ANY_BEGUN.load(std::sync::atomic::Ordering::Relaxed) {
        return;
    }
    let name = package.to_string();
    let mut begun = BEGUN.lock().unwrap_or_else(|e| e.into_inner());
    if !begun.contains(&name) {
        return;
    }
    begun.clear();
    ANY_BEGUN.store(false, std::sync::atomic::Ordering::Relaxed);
    slean_pack::cdn::notice(&format!(
        "slean: compiling {name}, as an earlier build began to (`lake clean {name}`, then `lake build`, downloads it instead if the CDN has it)"
    ));
}

/// Whether nothing was ever built in the package's build directory `build`: it is not there, or empty,
/// as a build killed while it downloaded leaves it (spec 035 FR39), or what is there is of another number,
/// so that it is built again (spec 017 FR73).
fn never_built(build: &Path) -> bool {
    crate::plan::obs::read_dir_names(build).map_or(true, |names| names.is_empty())
        || slean_pack::cdn::install::outdated(build)
}

/// spec 035 FR21: what the build's prefetch decided, once it has (it reads the channel's index
/// first): the names of the packages the channel's object for the workspace's revisions goes into,
/// or `None` (no prefetch, nothing served, or a failure).
fn prefetch_installs() -> Option<Vec<String>> {
    let mut begun = PREFETCH.lock().unwrap_or_else(|e| e.into_inner());
    let installs = begun.as_mut()?.installs.take();
    drop(begun);
    // (none where the prefetch ended in the middle: nothing is installed behind the build then)
    installs?.try_get()?
}

/// spec 035 FR21: an install [`fill_root`] runs while the build goes on; dropping it waits for
/// the install.
pub struct Filling(Option<Later<bool>>);

impl Drop for Filling {
    fn drop(&mut self) {
        if let Some(install) = self.0.take() {
            install.is_done();
        }
    }
}

/// Where a workspace records the revisions whose object was installed into it.
fn marker(ws: &Path) -> std::path::PathBuf {
    in_lake_dir(ws, "slean-db")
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

/// Where a workspace records that nothing came from the channel, for the revisions it then pinned, and
/// from when on (unix seconds) a build asks again.
fn offline_marker(ws: &Path) -> std::path::PathBuf {
    in_lake_dir(ws, "slean-cdn-offline")
}

/// How long such a channel is left alone: at once, so that builds one after the other do not each wait
/// for it, and after a build that ended well without it ([`ended_well`]).
const MISSED_SECS: u64 = 60;

/// See [`MISSED_SECS`].
const UNNEEDED_SECS: u64 = 3600;

fn now_secs() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs())
}

/// The toolchain a check of the channel was for: its Lean, and the pack revision (FR22) and the number (spec
/// 017 FR73) it reads, so that another toolchain checks again.
fn toolchain_key(release: &Release) -> String {
    let number = slean_base::made::hex();
    format!("{} pk{} {number}", release.githash, slean_pack::cdn::PACK)
}

/// Whether the channel was checked already for the revisions the workspace's manifest pins and
/// for this toolchain (`toolchain`, [`toolchain_key`]; spec 035 FR16): its index was read for them
/// (an object installed, none for these revisions, or a channel serving another Lean) and no
/// dependency package is unbuilt that was built
/// then, or nothing came from it a short while ago ([`MISSED_SECS`]). Every build of a workspace whose
/// dependency stays unbuilt (one no module imports: Mathlib's `Cli`) otherwise fetched the index
/// again; and a package built then and unbuilt now (`lake clean` removes every package's build
/// directory) is checked again, else Mathlib would be built from its sources.
fn checked_already(ws: &Workspace, toolchain: &str) -> bool {
    checked_already_at(ws, toolchain, now_secs())
}

/// The dependency packages of `ws` that a check of the channel leaves as they are, by name: those never built, and those
/// that it can't bring ([`Layout::takes_an_install`]). (To [`expected`], which can't know of these directories, such
/// a package is one that was never built.)
fn left(ws: &Workspace) -> std::collections::BTreeSet<&str> {
    let left = others(ws).filter(|p| !p.takes_an_install() || never_built(&p.build));
    left.map(|p| p.name.as_str()).collect()
}

/// [`checked_already`] at `now` (unix seconds).
fn checked_already_at(ws: &Workspace, toolchain: &str, now: u64) -> bool {
    let dir = &ws.dir;
    let Some(pins) = pins_key(dir) else {
        return false;
    };
    // `{toolchain}\n{pins}unbuilt {names}\n`, with [`UNHEARD`] after it or not: the packages left unbuilt by the check;
    // a marker without them (written before they were recorded) is checked again.
    let checked = installed_for(dir).is_some_and(|text| {
        let text = text.strip_suffix(UNHEARD).unwrap_or(&text);
        text.strip_prefix(format!("{toolchain}\n{pins}").as_str())
            .and_then(|rest| rest.strip_prefix("unbuilt "))
            .and_then(|rest| rest.strip_suffix('\n'))
            .is_some_and(|then| {
                let then: std::collections::BTreeSet<&str> = then.split(',').collect();
                left(ws).is_subset(&then)
            })
    });
    if checked {
        return true;
    }
    crate::plan::obs::read_to_string(offline_marker(dir)).is_ok_and(|text| {
        text.split_once('\n').is_some_and(|(until, rest)| {
            rest == pins
                && until.parse::<u64>().is_ok_and(|until| {
                    // (A later time than any this writes: the clock was wrong then, or is now.)
                    let alone = now < until && until - now <= UNNEEDED_SECS;
                    // spec 031 FR106: this answer holds until the retry is due.
                    if alone {
                        crate::plan::obs::deadline(until);
                    }
                    alone
                })
        })
    })
}

/// spec 035 FR39: the build this process ran ended well: what it left unbuilt it does not need. When
/// nothing came from the channel, the workspace's next builds leave it alone for longer than after a
/// build that failed or was stopped ([`UNNEEDED_SECS`]).
pub fn ended_well() {
    let missed = MISSED.lock().unwrap_or_else(|e| e.into_inner()).take();
    if let Some((ws, toolchain)) = missed {
        record_check(&ws, &toolchain, Check::Missed(UNNEEDED_SECS));
    }
}

/// The workspace, and its toolchain, for which nothing came from the channel ([`ended_well`]).
static MISSED: slean_base::sync::Mutex<Option<(Workspace, String)>> =
    slean_base::sync::Mutex::new(None);

/// What a build had from the channel.
enum Check {
    /// Its index was read.
    Heard,
    /// It wasn't asked, since it can't bring what isn't built.
    NotNeeded,
    /// Nothing: it's left alone for so many seconds.
    Missed(u64),
}

/// The end of a marker that a build wrote without asking ([`Check::NotNeeded`]).
const UNHEARD: &str = "unheard\n";

/// Records what `check` says for the revisions that `ws` pins and for `toolchain`: the next build asks the channel no
/// more for them, or not until later.
fn record_check(ws: &Workspace, toolchain: &str, check: Check) {
    let dir = &ws.dir;
    let Some(pins) = pins_key(dir) else {
        return;
    };
    let marked = |end: &str| {
        let left = Vec::from_iter(left(ws)).join(",");
        (
            marker(dir),
            format!("{toolchain}\n{pins}unbuilt {left}\n{end}"),
        )
    };
    let (marker, says) = match check {
        Check::Heard => marked(""),
        Check::NotNeeded => marked(UNHEARD),
        Check::Missed(secs) => (
            offline_marker(dir),
            format!("{}\n{pins}", now_secs() + secs),
        ),
    };
    let _ = slean_base::replace::replace_file(&marker, says.as_bytes());
}

/// `lake --no-cdn` (spec 035 FR16): this process fetches nothing, whatever `SLEAN_CDN` says.
static DISABLED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// The prefetch [`prefetch`] started, until [`fetched`] waits for it.
static PREFETCH: slean_base::sync::Mutex<Option<Begun>> = slean_base::sync::Mutex::new(None);

/// A prefetch.
struct Begun {
    /// What [`prefetch_installs`] gives, which asks once.
    installs: Option<Later<Option<Vec<String>>>>,
    /// spec 035 FR21, FR39: what it got for the revisions it then read, until [`fill_from`] takes it or the build ends without it (dropped: its
    /// staging removed).
    got: Later<Option<Fetched>>,
}

/// See [`Begun`]: the revisions the workspace pinned, and the install staged for them or why none is.
type Fetched = (
    Vec<slean_pack::cdn::PackageRev>,
    Result<slean_pack::cdn::install::Staged, FillError>,
);

/// spec 035 FR21: from the start of a `lake build` in `dir`, the channel's assets for the revisions
/// its manifest pins are fetched in the background, verified into the cache, and their install
/// prepared in the workspace's `.lake` while the workspace is described (the pack made raw, the
/// Lake files unpacked as each arrives: `slean_pack::cdn::install::fetch_stage`), so that the
/// install is the moves
/// alone. Only when the build would fetch them: `SLEAN_CDN` on and no `--no-cdn`, a dependency
/// package the manifest lists with no build directory, and the channel not checked already for
/// these revisions and this toolchain (FR4: a no-op build stays offline). The prefetch never
/// installs: [`fill_from`] commits what it staged, or reports its failure. It goes by the manifest ([`expected`]), since
/// Lake has yet to read the configuration; where that says otherwise, what was staged isn't used.
pub fn prefetch(dir: &Path) -> Prefetching {
    if DISABLED.load(std::sync::atomic::Ordering::Relaxed) {
        return Prefetching;
    }
    let Ok(release) = Release::of_workspace(dir) else {
        return Prefetching;
    };
    let Ok(ws) = expected(dir) else {
        return Prefetching;
    };
    if !should_prefetch(&ws, &toolchain_key(&release)) {
        return Prefetching;
    }
    let Some(base) = slean_pack::cdn::install::base_url(&channel_of(&release)) else {
        return Prefetching;
    };
    // spec 031 FR106: a download is in no plan.
    crate::plan::unrecordable("the CDN prefetch");
    let (says, installs) = promised();
    let got = begun(move || {
        let Ok(pins) = slean_pack::cdn::install::pins(&ws.dir) else {
            says.is(None);
            return None;
        };
        // spec 035 FR21: the install's own work, which the build's readers wait for.
        let got = slean_base::fsgate::exempt(|| {
            stage_from_channel(For::Build, &base, &ws, &release, &pins, |entry| {
                says.is(Some(
                    entry.packages.iter().map(|p| p.name.clone()).collect(),
                ));
            })
        });
        // (where it was said already, that holds: else nothing was served, or it failed before that)
        says.is(None);
        slean_pack::cdn::log(&match &got {
            Ok(_) => format!(
                "slean-cdn: {}: prefetched: its object and Lake files are in the cache, their install staged in .lake",
                ws.dir.display()
            ),
            Err(e) => format!("slean-cdn: {}: prefetch: {}", ws.dir.display(), e.message),
        });
        Some((pins, got))
    });
    let installs = Some(installs);
    *PREFETCH.lock().unwrap_or_else(|e| e.into_inner()) = Some(Begun { installs, got });
    Prefetching
}

/// A build's prefetch ([`prefetch`]): waited for when the build ends ([`fetched`]).
pub struct Prefetching;

impl Drop for Prefetching {
    fn drop(&mut self) {
        // An install the build did not commit: its staging removed.
        drop(fetched());
    }
}

/// What the prefetch this process started got, if there was one, which is waited for: before an install, and when the build
/// ends, so that no download outlives the build (a cut one stays a resumable `.part`).
fn fetched() -> Option<Fetched> {
    let begun = PREFETCH.lock().unwrap_or_else(|e| e.into_inner()).take();
    begun?.got.try_get()?
}

/// [`prefetch`]'s guards for the workspace `ws`: some dependency package was never built, and the channel was not checked
/// for its revisions and `toolchain`.
fn should_prefetch(ws: &Workspace, toolchain: &str) -> bool {
    unbuilt(ws).next().is_some() && !checked_already(ws, toolchain)
}

/// The channel `toolchain` reads (FR2, FR22): its Lean, and this slean's pack revision.
fn channel_of(release: &Release) -> slean_pack::cdn::Channel {
    slean_pack::cdn::Channel::of(&release.version, &release.githash)
}

/// The channel's index, then the object of the packages at `pins` and its Lake files at once, when the
/// channel serves this toolchain one, and their install staged as each arrives
/// (`slean_pack::cdn::install::fetch_stage`); `found` is told of the object before it is fetched.
fn stage_from_channel(
    who: For,
    base: &str,
    ws: &Workspace,
    release: &Release,
    pins: &[slean_pack::cdn::PackageRev],
    found: impl FnOnce(&slean_pack::cdn::Entry),
) -> Result<slean_pack::cdn::install::Staged, FillError> {
    let fetcher = slean_pack::cdn::Fetcher::new(base)?;
    let index = fetcher.fetch_index()?;
    let githash = &release.githash;
    if !index.serves(githash) {
        return Err(FillError {
            message: format!(
                "the channel serves Lean {}, this toolchain is {githash}",
                index.channel.lean_githash
            ),
            checked: true,
        });
    }
    let entry = index.for_pins(pins).ok_or_else(|| FillError {
        message: "no object for the revisions lake-manifest.json pins".into(),
        checked: true,
    })?;
    found(entry);
    let mode = mode_of(release);
    notice_fetch(who, base, &fetcher, entry, mode);
    Ok(slean_pack::cdn::install::fetch_stage(
        &fetcher, entry, ws, mode,
    )?)
}

/// spec 035 FR22, spec 017 FR45: a native build (slean-lake's rule, `slean_files::from_env_for`)
/// gets the object as the package pack of the packages it holds; otherwise
/// (`SLEAN_PACK=0`) its modules' `.olean` files.
fn mode_of(release: &Release) -> Mode {
    if crate::slean_files::from_env_for(&release.toolchain) {
        Mode::Pack
    } else {
        Mode::Hydrate
    }
}

/// Who needs what the channel has, for the two lines that a terminal gets (spec 035 FR17).
#[derive(Clone, Copy)]
enum For {
    /// A build, which compiles what doesn't come.
    Build,
    /// A package's post-update hooks, which download it themselves then ([`before_hooks`]).
    Hooks,
    /// `lake exe cache get`, whose own program runs then ([`instead_of_cache_get`]).
    CacheGet,
}

impl For {
    /// What comes of it without the CDN.
    fn without(self) -> &'static str {
        match self {
            For::Build => "`lake build --no-cdn` or SLEAN_CDN=0 builds it instead",
            For::Hooks => "with `--no-cdn` or SLEAN_CDN=0 its own hook downloads it instead",
            For::CacheGet => "SLEAN_CDN=0 runs its own program instead",
        }
    }

    /// What's done now that nothing came.
    fn goes_on(self) -> &'static str {
        match self {
            For::Build => "building locally (`lake build --no-cdn` or SLEAN_CDN=0 skips the CDN)",
            For::Hooks => {
                "running the package's own hook (`--no-cdn` or SLEAN_CDN=0 skips the CDN)"
            }
            For::CacheGet => "running the package's own program (SLEAN_CDN=0 skips the CDN)",
        }
    }
}

/// The package whose post-update hook downloads all its `.olean` files, and the variable, with what it has to say, by which a user tells it not to.
const MATHLIB: &str = "mathlib";
const NO_CACHE_ON_UPDATE: (&str, &str) = ("MATHLIB_NO_CACHE_ON_UPDATE", "1");

/// spec 035 FR53: `run`, the post-update hooks of `package` in the workspace `ws` (Lake's objects). Where the channel has Mathlib for the revisions that the
/// manifest pins now, slean has that, or brings it first, as a build would, and tells Mathlib's hook that nothing is to be downloaded
/// ([`NO_CACHE_ON_UPDATE`]): nobody else hears of it, no program that the hook starts either. In any other case it runs as in stock Lake: where the user has
/// said something themselves, fetching is off or fails, or the build is to have `.olean` files.
pub fn before_hooks<R>(ws: &lean_obj::Obj, package: &lean_obj::Obj, run: impl FnOnce() -> R) -> R {
    let (variable, says) = NO_CACHE_ON_UPDATE;
    let is_there = || {
        let ws = crate::config::workspace::layouts(ws);
        let release = Release::of_workspace(&ws.dir)?;
        let asks = channel_is_on(&release) && mode_of(&release) == Mode::Pack;
        let there = match asks {
            true => bring(MATHLIB, true, For::Hooks, &ws, &release)?,
            false => None,
        };
        Ok::<bool, String>(there.is_some_and(|there| there.others.is_empty()))
    };
    let is_there = || {
        is_there().unwrap_or_else(|e| {
            slean_pack::cdn::log(&format!("slean-cdn: before {MATHLIB}'s own hook: {e}"));
            false
        })
    };
    let is_asked = crate::config::package::layout(package).name == MATHLIB
        && slean_base::env::any(variable.as_ref()).is_none();
    match is_asked && is_there() {
        true => slean_base::env::telling(variable, says, run),
        false => run(),
    }
}

/// What a workspace has now of an object of the channel's ([`bring`]).
struct There {
    /// Whether some of its packages came just now.
    brought: bool,
    /// Those of its packages of which some module is something else than what the object holds: built here, by stock Lake, or of other revisions.
    others: Vec<String>,
}

/// Has the packages of the channel's object with the dependency `name`, for the revisions that `ws` pins now, brought into `ws` where nothing was ever built of
/// them; with `whole` only where all the others are the object's already, so that all of it is there or nothing. `None` where the channel has no such object.
fn bring(
    name: &str,
    whole: bool,
    who: For,
    ws: &Workspace,
    release: &Release,
) -> Result<Option<There>, String> {
    let pins = slean_pack::cdn::install::pins(&ws.dir)?;
    let base = slean_pack::cdn::install::base_url(&channel_of(release));
    let Some(base) = base.filter(|_| pins.iter().any(|p| p.name == name)) else {
        return Ok(None);
    };
    let index = slean_pack::cdn::Fetcher::new(&base)?.fetch_index()?;
    let has = |e: &slean_pack::cdn::Entry, name: &str| e.packages.iter().any(|p| p.name == name);
    let entry = index.for_pins(&pins).filter(|e| has(e, name));
    let Some(entry) = entry.filter(|_| index.serves(&release.githash)) else {
        return Ok(None);
    };
    // (a pack stays where it is when the manifest changes, so one that's there may be of other revisions; and what somebody built since is read in its place)
    let another_s = |p: &&&Layout| !slean_pack::held::is_as_installed(&p.lib, &entry.content_id);
    let (missing, there): (Vec<_>, Vec<_>) = others(ws)
        .filter(|p| has(entry, &p.name))
        .partition(|p| never_built(&p.build) && p.takes_an_install());
    let names = |of: &[&Layout]| -> Vec<String> {
        let names = of.iter().filter(another_s).map(|p| p.name.clone());
        names.collect()
    };
    let mut others = names(&there);
    let brought = !missing.is_empty() && (!whole || others.is_empty());
    if brought {
        fill_if(missing.len(), who, ws, release)?;
        // (`.olean` files have nothing by which they're known)
        if mode_of(release) == Mode::Pack {
            others.extend(names(&missing));
        }
    }
    Ok(Some(There { brought, others }))
}

/// spec 035 FR55: `lake exe cache get`, of Mathlib's own program, in the workspace `ws` (Lake's object), done without it: what it's run for is Mathlib compiled, and
/// that comes from the channel, as for a build. What the user is told then, or why it isn't done so.
///
/// `it_works`: whether the program itself could do it. It can't where the project's `lean-toolchain` names slean, since it compares that file with Mathlib's,
/// letter for letter. Where it can, it's the better one for what `.olean` files are there, whosoever, and where the build is to have such files.
pub fn instead_of_cache_get(ws: &lean_obj::Obj, it_works: bool) -> Result<String, String> {
    let ws = crate::config::workspace::layouts(ws);
    let release = Release::of_workspace(&ws.dir)?;
    let base = slean_pack::cdn::install::base_url(&channel_of(&release));
    let Some(base) = base.filter(|_| channel_is_on(&release)) else {
        return Err("slean's CDN is switched off".to_string());
    };
    if it_works && mode_of(&release) != Mode::Pack {
        return Err("the build is to have `.olean` files".to_string());
    }
    let there = bring(MATHLIB, it_works, For::CacheGet, &ws, &release);
    let there = there.map_err(|e| why_not(&base, &e))?;
    let Some(There { brought, others }) = there else {
        return Err("slean's CDN has no Mathlib for this revision".to_string());
    };
    if others.is_empty() {
        let when = if brought { "now" } else { "already" };
        let or = match it_works {
            true => " (`SLEAN_CDN=0 lake exe cache get` brings Lean's own `.olean` files)",
            false => "",
        };
        return Ok(format!("Mathlib is here {when}, from slean's CDN{or}"));
    }
    let named = others.join(", ");
    match it_works {
        true => Err(format!(
            "there's something else than slean's CDN has of {named}"
        )),
        false => Ok(format!(
            "here before, built or downloaded, and left as they are: {named} (`lake clean {}`, then this command, has them from slean's CDN)",
            others.join(" ")
        )),
    }
}

/// The one line a terminal gets when the prebuilt object is downloaded (DEC-8), unless it is in
/// the cache already: its size and its Lake files', but those an object holding them installs
/// without (spec 035 FR23).
fn notice_fetch(
    who: For,
    base: &str,
    fetcher: &slean_pack::cdn::Fetcher,
    entry: &slean_pack::cdn::Entry,
    mode: Mode,
) {
    if !fetcher.object_path(entry).exists() {
        let alone = mode == Mode::Pack && entry.lake_files_in_pack;
        let lake = if alone {
            0
        } else {
            entry.lake_files.as_ref().map_or(0, |a| a.size)
        };
        let bytes = entry.object().size + lake;
        slean_pack::cdn::notice(&format!(
            "slean: fetching the prebuilt {} ({} MiB) from {base} ({})",
            entry.project,
            bytes >> 20,
            who.without()
        ));
    }
}

/// Turns fetching off for this process (`lake --no-cdn`, among Lake's options: `cli::main`'s `lake_long_option`).
pub fn disable() {
    DISABLED.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// Brings what the channel has for the `unbuilt` packages of `ws`, so that all of it is in its place now, or says why not.
fn fill_if(unbuilt: usize, who: For, ws: &Workspace, release: &Release) -> Result<(), String> {
    if unbuilt == 0 || DISABLED.load(std::sync::atomic::Ordering::Relaxed) {
        return Err("nothing is asked for".to_string());
    }
    // The channel this toolchain reads (FR2, FR22): its Lean, this slean's pack revision.
    let channel = channel_of(release);
    // `SLEAN_CDN` (FR4, on by default): unset, empty or `1` the official repository; `0`, `off` or
    // `false` off; else a channel release URL.
    let Some(base) = slean_pack::cdn::install::base_url(&channel) else {
        return Err("nothing is asked for".to_string());
    };
    // FR9: a prefetch of the same assets finishes first (one download of each).
    let fetched = fetched();
    // spec 031 FR106: an install is in no plan.
    crate::plan::unrecordable("the CDN install");
    let key = toolchain_key(release);
    let what = "dependency packages never built";
    match fill_from(who, &base, ws, release, fetched) {
        Ok(done) => {
            record_check(ws, &key, Check::Heard);
            slean_pack::cdn::log(&format!(
                "slean-cdn: {}: {unbuilt} {what}; installed {} modules ({} files written, {} kept)",
                ws.dir.display(),
                done.modules,
                done.written,
                done.kept
            ));
            Ok(())
        }
        Err(FillError {
            message: e,
            checked,
        }) => {
            // FR5: a missing or failing CDN is never an error; Lake's build goes on.
            if checked {
                record_check(ws, &key, Check::Heard);
            } else {
                record_check(ws, &key, Check::Missed(MISSED_SECS));
                *MISSED.lock().unwrap_or_else(|e| e.into_inner()) = Some((ws.clone(), key));
            }
            if !checked {
                slean_pack::cdn::notice(&not_used(who, &base, &e));
            }
            slean_pack::cdn::log(&format!(
                "slean-cdn: {}: {unbuilt} {what}; not using {base}: {e}",
                ws.dir.display()
            ));
            Err(e)
        }
    }
}

/// spec 035 FR17: what a terminal is told when nothing could be had from `base`, by the error `e`: one line, whatever curl said.
fn not_used(who: For, base: &str, e: &str) -> String {
    format!("slean: {}; {}", why_not(base, e), who.goes_on())
}

/// Why nothing could be had from `base`, by the error `e`.
fn why_not(base: &str, e: &str) -> String {
    match slean_pack::cdn::unreachable(e) {
        true => format!("{base} cannot be reached"),
        false => format!(
            "{base} can't be used: {}",
            e.lines().next().unwrap_or_default()
        ),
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

/// The install from the channel: what the prefetch staged, or its failure (spec 035 FR39: not asked for a
/// second time), when it was for the packages as they are now; else fetched here.
fn fill_from(
    who: For,
    base: &str,
    ws: &Workspace,
    release: &Release,
    fetched: Option<Fetched>,
) -> Result<slean_pack::cdn::install::Installed, FillError> {
    let pins = slean_pack::cdn::install::pins(&ws.dir)?;
    let fetched =
        fetched.filter(|(then, got)| *then == pins && got.as_ref().map_or(true, |s| s.is_for(ws)));
    let staged = match fetched {
        Some((_, got)) => got,
        None => stage_from_channel(who, base, ws, release, &pins, |_| ()),
    };
    Ok(staged?.commit()?)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR17: whoever waits at a terminal is told in one line why nothing came from the CDN, in curl's words where the
    /// server was there. (Up to 1.12.0 only that it couldn't be reached: a full disk, or a file that curl couldn't open, was
    /// a build of an hour without a word.)
    #[test]
    fn a_terminal_is_told_why_nothing_came() {
        let at = "https://x/v4";
        let end = "; building locally (`lake build --no-cdn` or SLEAN_CDN=0 skips the CDN)";
        let curl = |said: &str| format!("curl {at}/index.json: exit {said}");
        for (e, why) in [
            (
                curl("6: curl: (6) Could not resolve host: x"),
                "cannot be reached".to_owned(),
            ),
            (
                curl("23: curl: (23) Failure writing output to destination"),
                format!(
                    "can't be used: {}",
                    curl("23: curl: (23) Failure writing output to destination")
                ),
            ),
            (
                curl(
                    "60: curl: (60) SSL certificate problem\nMore details here: https://curl.se/docs/sslcerts.html\n",
                ),
                format!(
                    "can't be used: {}",
                    curl("60: curl: (60) SSL certificate problem")
                ),
            ),
        ] {
            assert_eq!(
                not_used(For::Build, at, &e),
                format!("slean: {at} {why}{end}")
            );
        }
    }

    /// spec 035 FR21, FR16, FR39: a build prefetches the channel's assets only when it would fetch them:
    /// a dependency package without a build directory, or with the empty one a killed build left, and
    /// the channel not checked already for the revisions and the toolchain; a no-op build stays offline.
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
        let at = || expected(&ws).unwrap();
        assert!(should_prefetch(&at(), "t"), "a fresh clone: Cli unbuilt");
        record_check(&at(), "t", Check::Heard);
        assert!(!should_prefetch(&at(), "t"), "checked for these revisions");
        assert!(
            should_prefetch(&at(), "u"),
            "another toolchain checks again"
        );
        std::fs::create_dir_all(ws.join(".lake/packages/Cli/.lake/build")).unwrap();
        assert!(
            should_prefetch(&at(), "u"),
            "nothing in its build directory"
        );
        std::fs::create_dir_all(ws.join(".lake/packages/Cli/.lake/build/lib")).unwrap();
        assert!(!should_prefetch(&at(), "u"), "every dependency built");
        let _ = std::fs::remove_dir_all(&ws);
    }

    /// spec 031 FR135: a package with directories of its own, which the channel can't bring, has it asked once: not again by
    /// the next build, which starts from the manifest and doesn't know of them.
    #[test]
    fn a_package_with_directories_of_its_own_is_asked_for_once() {
        let ws = std::env::temp_dir().join(format!("slean-cdn-own-dirs-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&ws);
        std::fs::create_dir_all(in_lake_dir(&ws, "packages/dep/out/lib")).unwrap();
        std::fs::write(
            ws.join("lake-manifest.json"),
            r#"{"version": "1.1.0", "name": "root", "packages": [{"type": "git", "name": "dep", "rev": "aaa"}]}"#,
        )
        .unwrap();
        let by_manifest = || expected(&ws).unwrap();
        let mut by_lake = by_manifest();
        by_lake.packages[1].build = by_lake.packages[1].dir.join("out");
        assert_eq!(unbuilt(&by_lake).count(), 0, "nothing to bring");
        for check in [Check::NotNeeded, Check::Heard] {
            assert!(should_prefetch(&by_manifest(), "t"));
            record_check(&by_lake, "t", check);
            assert!(!should_prefetch(&by_manifest(), "t"));
            std::fs::remove_file(marker(&ws)).unwrap();
        }
        let _ = std::fs::remove_dir_all(&ws);
    }

    /// spec 035 FR16, FR39: the channel checked for a workspace's revisions and toolchain (its index read,
    /// or nothing had from it a short while ago) is not checked again until they change: a workspace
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
        let at = || expected(&ws).unwrap();
        // Mathlib installed (its build directory), `Cli` never built.
        let mathlib_build = ws.join(".lake/packages/mathlib/.lake/build/lib");
        std::fs::create_dir_all(&mathlib_build).unwrap();
        std::fs::write(ws.join("lake-manifest.json"), manifest("aaa")).unwrap();
        let now = now_secs();
        let tc = "githash pk2";
        assert!(!checked_already_at(&at(), tc, now));
        record_check(&at(), tc, Check::Heard);
        assert!(checked_already_at(&at(), tc, now));
        // `lake clean`: Mathlib built when the channel was checked, unbuilt now: checked again.
        std::fs::remove_dir_all(&mathlib_build).unwrap();
        assert!(!checked_already_at(&at(), tc, now));
        std::fs::create_dir_all(&mathlib_build).unwrap();
        assert!(checked_already_at(&at(), tc, now));
        // A marker written before the unbuilt packages were recorded: checked again.
        let pins = pins_key(&ws).unwrap();
        std::fs::write(marker(&ws), format!("{tc}\n{pins}")).unwrap();
        assert!(!checked_already_at(&at(), tc, now));
        record_check(&at(), tc, Check::Heard);
        // Another toolchain (another pack revision, say): checked again.
        assert!(!checked_already_at(&at(), "githash pk3", now));
        // `lake update`: other revisions, checked again.
        std::fs::write(ws.join("lake-manifest.json"), manifest("bbb")).unwrap();
        assert!(!checked_already_at(&at(), tc, now));
        // Nothing came: left alone for a while, longer once a build ended well without it, then asked
        // again; also when the clock was far ahead as that was written.
        for secs in [MISSED_SECS, UNNEEDED_SECS] {
            record_check(&at(), tc, Check::Missed(secs));
            let then = now_secs();
            assert!(checked_already_at(&at(), tc, then));
            assert!(checked_already_at(&at(), tc, then + secs - 2));
            assert!(!checked_already_at(&at(), tc, then + secs + 1));
            assert!(!checked_already_at(&at(), tc, then - UNNEEDED_SECS));
        }
        let _ = std::fs::remove_dir_all(&ws);
    }

    /// spec 010 FR91, spec 035 FR21: where the system gives slean no thread, an install that readers wait for, and a download whose decision `lake` waits for, are done by who
    /// began them. (Left in the queue, nobody would open the directories that the one has closed, or say what the other was to say.)
    #[cfg(target_os = "linux")]
    #[test]
    fn an_install_that_no_thread_comes_for_is_done_by_who_began_it() {
        use nix::sys::resource::{Resource, getrlimit, setrlimit};
        let alone = slean_base::env::SLEAN_INTERNAL_TEST_ALONE;
        if !alone.is_set() {
            let test = "cdn::tests::an_install_that_no_thread_comes_for_is_done_by_who_began_it";
            let mut child = std::process::Command::new(std::env::current_exe().unwrap());
            child.args(["--exact", test, "--nocapture", "--test-threads=1"]);
            child.env(alone.name, "1").env("LEAN_NUM_THREADS", "4");
            let mut child = child.stdout(std::process::Stdio::piped()).spawn().unwrap();
            let start = std::time::Instant::now();
            while child.try_wait().unwrap().is_none() {
                if start.elapsed() > std::time::Duration::from_secs(60) {
                    child.kill().unwrap();
                    panic!("it stands still");
                }
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
            let out = child.wait_with_output().unwrap();
            let said = String::from_utf8_lossy(&out.stdout);
            assert!(out.status.success() && said.contains("all well"), "{said}");
            return;
        }
        let dir = std::env::temp_dir().join(format!("slean-cdn-alone-{}", std::process::id()));
        // (2 MiB more of addresses than there are now is no thread's stack)
        let statm = std::fs::read_to_string("/proc/self/statm").unwrap();
        let pages: u64 = statm.split(' ').next().unwrap().parse().unwrap();
        let (_, hard) = getrlimit(Resource::RLIMIT_AS).unwrap();
        setrlimit(Resource::RLIMIT_AS, pages * 4096 + (2 << 20), hard).unwrap();
        let gate = slean_base::fsgate::close(vec![dir.join("build")]);
        let install = begun(move || drop(gate));
        slean_base::fsgate::wait(&dir.join("build/lib/lean/M.trace"));
        let (says, said) = promised();
        let download = begun(move || says.is(7));
        assert_eq!(said.try_get(), Some(7));
        assert!(install.is_done() && download.is_done());
        println!("all well");
    }
}
