//! Putting a fetched object to use in a Lake workspace (spec 035 FR16, DEC-13, DEC-14, FR20): the
//! workspace's packages by Lake's names, the revisions it pins, and the install of an object's
//! modules into its packages' build directories, never overwriting a file, so that `lake build` replays
//! what the object holds. `xtask cdn get` and lake's own use share it.

use crate::cdn::{Entry, PackageRev};
use crate::raw::Pack;
use slean_base::desks::{Kind, Later, both, later};
use slean_base::hash::hex;
use slean_base::json::Tree;
use slean_base::layout::{LEAN_LIB, Layout, Workspace, in_lake_dir};
use slean_base::part::Part;
use slean_base::replace::{place, replace_with};
use slean_olean::file;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// The CDN repository on GitHub (live since Dec 13 2026), whose releases are the channels.
pub const OFFICIAL_REPO: &str = crate::cdn::CDN_REPO;

/// The download URL of `channel`'s release on the official repository.
pub fn official_base_url(channel: &crate::cdn::Channel) -> String {
    format!(
        "https://github.com/{OFFICIAL_REPO}/releases/download/{}",
        channel.tag()
    )
}

/// Where to fetch `channel`'s objects from, as [`SLEAN_CDN`](slean_base::env::SLEAN_CDN) says (spec 035 FR16, on by default): the
/// official repository's channel release when unset, empty or `1`; `None` (off) for `0`, `off` or
/// `false`; any other value is a channel release's URL.
pub fn base_url(channel: &crate::cdn::Channel) -> Option<String> {
    base_url_for(slean_base::env::SLEAN_CDN.text().as_deref(), channel)
}

fn base_url_for(value: Option<&str>, channel: &crate::cdn::Channel) -> Option<String> {
    match value.map(str::trim) {
        None | Some("" | "1") => Some(official_base_url(channel)),
        Some(v)
            if ["0", "off", "false"]
                .iter()
                .any(|o| v.eq_ignore_ascii_case(o)) =>
        {
            None
        }
        Some(url) => Some(url.trim_end_matches('/').to_string()),
    }
}

/// The package a lakefile declares, for a workspace Lake has not resolved yet: `name = "..."` in
/// `lakefile.toml`, else the first `package <name>` (`«name»`) of `lakefile.lean`.
fn lakefile_name(ws: &Path) -> Option<String> {
    if let Ok(t) = std::fs::read_to_string(ws.join("lakefile.toml")) {
        for l in t.lines() {
            if let Some(v) = l.trim().strip_prefix("name")
                && let Some(v) = v.trim_start().strip_prefix('=')
            {
                return Some(v.trim().trim_matches('"').to_string());
            }
        }
    }
    let t = std::fs::read_to_string(ws.join("lakefile.lean")).ok()?;
    t.lines().find_map(|l| {
        let rest = l.trim_start().strip_prefix("package ")?;
        let name = rest.split_whitespace().next()?;
        Some(
            name.trim_start_matches('«')
                .trim_end_matches('»')
                .to_string(),
        )
    })
}

/// What the packages of the workspace at `ws` are before Lake has read its configuration: those of its manifest, each where
/// a package lies that sets no directory of its own (spec 031 FR135), by Lake's names (DEC-4). Without a manifest, the
/// lakefile's name and what is in the packages directory; the workspace's directory name last of all. Lake may
/// know better once it has read it all: what's fetched by this is put in place only where Lake says the same.
pub fn expected(ws: &Path) -> Result<Workspace, String> {
    let ws = ws
        .canonicalize()
        .map_err(|e| format!("{}: {e}", ws.display()))?;
    let dir_name = ws
        .file_name()
        .map(|n| n.to_string_lossy().to_string())
        .ok_or("a workspace is a directory")?;
    let text = std::fs::read_to_string(ws.join("lake-manifest.json")).ok();
    let m = text.as_deref().and_then(|t| Tree::of(t).ok());
    let root = m
        .as_ref()
        .and_then(|m| m.get("name")?.as_str())
        .map(str::to_string)
        .or_else(|| lakefile_name(&ws))
        .unwrap_or(dir_name);
    let elsewhere = m.as_ref().and_then(|m| m.get("packagesDir")?.as_str());
    let elsewhere = elsewhere.map_or_else(
        || in_lake_dir(&ws, slean_base::layout::PACKAGES),
        |dir| ws.join(dir),
    );
    let mut packages = vec![Layout::by_default(&root, &ws)];
    match m.as_ref().and_then(|m| m.get("packages")?.as_array()) {
        Some(deps) => {
            for d in deps {
                let says = |key: &str| d.get(key)?.as_str();
                let Some(name) = says("name") else {
                    continue;
                };
                let dir = match says("dir") {
                    Some(dir) if says("type") == Some("path") => ws.join(dir),
                    _ => elsewhere.join(slean_base::layout::directory_of(name)),
                };
                packages.push(Layout::by_default(name, &dir));
            }
        }
        None => {
            let mut names: Vec<String> = std::fs::read_dir(&elsewhere)
                .into_iter()
                .flatten()
                .flatten()
                .map(|e| e.file_name().to_string_lossy().to_string())
                .collect();
            names.sort();
            for n in names {
                packages.push(Layout::by_default(&n, &elsewhere.join(&n)));
            }
        }
    }
    Ok(Workspace { dir: ws, packages })
}

/// The packages of `ws` whose files can come from the channel ([`Layout::takes_an_install`]).
fn served(ws: &Workspace) -> Vec<&Layout> {
    let packages = ws.packages.iter();
    packages.filter(|p| p.takes_an_install()).collect()
}

/// The package that the file `key` of an object is of, and the file's path in its build directory. Refused is one that
/// would lie elsewhere: each of its parts has to be a name.
fn placed(key: &str) -> Result<(&str, &str), String> {
    let name = |part: &str| {
        let mut parts = Path::new(part).components();
        let first = parts.next();
        first == Some(std::path::Component::Normal(part.as_ref())) && parts.next().is_none()
    };
    let parts = key.split_once('/').filter(|_| key.split('/').all(name));
    parts.ok_or_else(|| format!("{key}: not the path of a package's file"))
}

/// The packages a workspace pins (DEC-5): each of `lake-manifest.json`'s packages at its `rev`.
pub fn pins(ws: &Path) -> Result<Vec<PackageRev>, String> {
    let text = std::fs::read_to_string(ws.join("lake-manifest.json")).ok();
    let m = text.as_deref().and_then(|t| Tree::of(t).ok());
    let m = m.ok_or_else(|| format!("{}: no lake-manifest.json", ws.display()))?;
    let packages = m.get("packages").and_then(Tree::as_array);
    let pin = |p: &Tree<'_>| {
        Some(PackageRev {
            name: p.get("name")?.as_str()?.into(),
            rev: p.get("rev")?.as_str()?.into(),
        })
    };
    Ok(packages
        .unwrap_or_default()
        .iter()
        .filter_map(pin)
        .collect())
}

/// What [`install`] did.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Installed {
    /// Modules whose Lake files the object brought.
    pub modules: usize,
    pub written: usize,
    /// Files already there, kept.
    pub kept: usize,
    /// With [`Mode::Pack`], where the object now is: a package's `lib/lean/cdn.package.slean`.
    pub pack: Option<PathBuf>,
}

/// How [`install`] puts an object's modules in place (spec 035 FR22, spec 017 FR45).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// Each module's `.olean` files written back beside its trace, straight from the object, for a build that reads
    /// them (stock Lake, `SLEAN_PACK=0`).
    Hydrate,
    /// The object itself, as the pack of every package that it holds modules of, `<lib dir>/cdn.package.slean` ([`PACK_FILE`]): each a link to the one copy
    /// in the cache. `lean` finds the modules there by name (spec 017 FR54).
    Pack,
}

/// spec 035 FR22: the file an object is in a package's `lib/lean`.
pub const PACK_FILE: &str = slean_base::part::PACKAGE_PACK;

/// spec 017 FR45: the mode a fetch installs in unless its caller says otherwise: [`Mode::Pack`] when
/// Lake builds natively (the default), else [`Mode::Hydrate`] (`SLEAN_PACK=0`: slean-lake's native
/// rule, without its check that the toolchain writes `.slean` files).
pub fn mode_from_env() -> Mode {
    if slean_base::olean_only() {
        Mode::Hydrate
    } else {
        Mode::Pack
    }
}

/// The packages that `entry`'s object is installed into (spec 017 FR45): those of the workspace that it names, or the
/// workspace's own when it names none. Their indexes in `packages`, those that can take an install ([`served`]).
fn holders(entry: &Entry, ws: &Workspace, packages: &[&Layout]) -> Vec<usize> {
    let named: std::collections::HashSet<&str> =
        entry.packages.iter().map(|p| p.name.as_str()).collect();
    let takes = |p: &Layout| {
        let own = p.dir == ws.dir;
        own == named.is_empty() && (own || named.contains(p.name.as_str()))
    };
    let holders = packages.iter().enumerate().filter(|(_, p)| takes(p));
    holders.map(|(i, _)| i).collect()
}

/// The object `at`, fetched for `entry`, open: what the index names, by its digest, whatever it was when it was fetched, and by the content id of its pack.
fn open(at: &Path, entry: &Entry) -> Result<(file::Opened, Arc<Pack>), String> {
    let of = |e: &dyn std::fmt::Display| format!("{}: {e}", at.display());
    let file = file::open(at).map_err(|e| of(&e))?;
    let digest = hex(&file.digest().map_err(|e| of(&e))?);
    if digest != entry.digest {
        let e = format!("its digest is {digest}, the index names {}", entry.digest);
        return Err(of(&e));
    }
    let pack = crate::install::open(at).map_err(|e| e.to_string())?;
    let id = hex(&pack.content_id);
    if !id.starts_with(&entry.content_id) {
        let e = format!("the pack is {id}, the index names {}", entry.content_id);
        return Err(format!("{}: {e}", entry.project));
    }
    Ok((file, pack))
}

/// spec 035 FR22, FR24: the object `at`, which `file` is, as [`PACK_FILE`] in the `lib/lean` of each staging directory of `holders`: a link to it, or on another
/// file system a copy, one for all of them. Nobody writes into such a file ([`crate::lake_traces`] writes a module's own alone), so all that have it share it.
fn link(at: &Path, file: &file::Opened, entry: &Entry, holders: &[&Path]) -> Result<(), String> {
    let of = |p: &Path, e: &dyn std::fmt::Display| format!("{}: {e}", p.display());
    let another = || of(at, &"it became another file while it was installed");
    let mut from = at.to_path_buf();
    for staging in holders {
        let lib = staging.join(LEAN_LIB);
        std::fs::create_dir_all(&lib).map_err(|e| of(&lib, &e))?;
        let to = lib.join(PACK_FILE);
        if std::fs::hard_link(&from, &to).is_err() {
            std::fs::copy(&from, &to).map_err(|e| of(&to, &e))?;
            let copy = file::open(&to).and_then(|copy| copy.digest());
            if hex(&copy.map_err(|e| of(&to, &e))?) != entry.digest {
                return Err(another());
            }
            from = to;
            continue;
        }
        // (the file that was looked at, and no other that has come to its place meanwhile)
        let same = |to: &Path| file::place_at(to).is_ok_and(|its| its == file.place());
        if from == at && !same(&to) {
            return Err(another());
        }
    }
    Ok(())
}

/// spec 035 FR22: the files of `pack`'s modules, as stock Lean has them, each module's beside its trace in the package
/// of `targets` that `traced` names for it; none for a module without a trace. One at a time, as the adapter gives
/// them back. Adds to `files` how many went to each target.
fn write_modules(
    pack: &crate::raw::Pack,
    traced: &std::collections::HashMap<String, usize>,
    targets: &[(String, PathBuf)],
    files: &mut [usize],
) -> Result<(), crate::adapter::Error> {
    let names = crate::adapter::module_names(pack)?;
    crate::adapter::for_each_module_file(pack, |info, bytes| {
        let name = names.get(info.module as usize);
        let Some((name, part)) = name.zip(Part::of_level(info.level)) else {
            return Ok(());
        };
        let stem = slean_base::modname::stem(name);
        let Some(&t) = traced.get(&stem) else {
            return Ok(());
        };
        let to = part.at(targets[t].1.join(LEAN_LIB).join(stem));
        std::fs::write(&to, bytes)
            .map_err(|e| crate::adapter::Error::Write(format!("{}: {e}", to.display())))?;
        files[t] += 1;
        Ok(())
    })
}

/// spec 035 FR21: an install prepared in the workspace's `.lake` ([`stage`]): each package's
/// files (the pack of a package that the object holds modules of, or its `.olean` files and Lake's)
/// in a staging directory of `.lake/slean-cdn.<pid>`, which Lake never
/// reads (nor clones a package into: a package Lake has yet to clone gets nothing before its
/// clone), until [`Staged::commit`] puts them where Lake wrote them. Dropped uncommitted, it
/// removes what it staged.
pub struct Staged {
    /// `.lake/slean-cdn.<pid>`, holding each package's staging directory.
    root: PathBuf,
    dirs: Vec<StagedDir>,
    modules: usize,
    pack: Option<PathBuf>,
    /// Held as long as this is there ([`staging_in`]).
    lock: std::fs::File,
}

/// One package's part of a [`Staged`] install.
struct StagedDir {
    /// The package's build directory.
    build: PathBuf,
    /// Where its files are staged.
    staging: PathBuf,
    /// How many files are staged there, the pack aside.
    files: usize,
}

/// The staging directories' names in the workspace's `.lake`, and those of their locks with `.lock` after
/// them.
const STAGING: &str = "slean-cdn.";

/// spec 035 FR39: a staging directory of this process's own in `lake_dir` (a workspace's `.lake`), not
/// made yet, and its lock, held until the install is in place or given up. Those whose lock nobody
/// holds, which killed builds left, are removed.
fn staging_in(lake_dir: &Path) -> Result<(PathBuf, std::fs::File), String> {
    let lock_of = |root: &Path| root.with_added_extension("lock");
    for e in std::fs::read_dir(lake_dir).into_iter().flatten().flatten() {
        let path = e.path();
        if !e.file_name().to_string_lossy().starts_with(STAGING) || !path.is_dir() {
            continue;
        }
        // (The lock is there before the directory, and goes after it.)
        let lock = std::fs::File::options().write(true).open(lock_of(&path));
        if lock.is_ok_and(|l| l.try_lock().is_err()) {
            continue;
        }
        let _ = std::fs::remove_dir_all(&path);
        let _ = std::fs::remove_file(lock_of(&path));
    }
    let root = lake_dir.join(format!("{STAGING}{}", std::process::id()));
    let at = lock_of(&root);
    std::fs::create_dir_all(lake_dir).map_err(|e| format!("{}: {e}", lake_dir.display()))?;
    let lock = std::fs::File::create(&at).map_err(|e| format!("{}: {e}", at.display()))?;
    // (On a file system without locks another build may take this one's staging for a killed one's: the
    // install then fails, and the packages are built.)
    let _ = lock.try_lock();
    Ok((root, lock))
}

/// `from` moved to `to`: renamed, else (another file system) copied and removed.
fn move_file(from: &Path, to: &Path) -> std::io::Result<()> {
    if place(from, to).is_ok() {
        return Ok(());
    }
    replace_with(to, |part| std::fs::copy(from, part).map(|_| ()))?;
    std::fs::remove_file(from)
}

impl Staged {
    /// Whether it's prepared for the packages that `ws` has, where that has them.
    pub fn is_for(&self, ws: &Workspace) -> bool {
        // (a manifest may have them in another order)
        use std::collections::BTreeSet;
        let into: BTreeSet<&PathBuf> = served(ws).into_iter().map(|p| &p.build).collect();
        into == self.dirs.iter().map(|d| &d.build).collect()
    }

    /// Puts the staged files in place: a package's whole staging directory renamed to its build
    /// directory when it has none (one rename, so that its pack and its traces appear together),
    /// else its pack first (replacing the one there), then each file moved where Lake wrote it
    /// unless one is there (a local build wins).
    pub fn commit(self) -> Result<Installed, String> {
        let mut done = Installed {
            modules: self.modules,
            pack: self.pack.clone(),
            ..Installed::default()
        };
        for d in &self.dirs {
            if !d.staging.exists() {
                continue;
            }
            // One whose modules are of another number goes: nothing in it would be read again.
            if outdated(&d.build) {
                let old = d.staging.with_added_extension("old");
                if place(&d.build, &old).is_ok() {
                    let _ = std::fs::remove_dir_all(&old);
                }
            }
            // A build directory missing, or empty (made first so that a build going on sees the
            // package as having one): the staging renamed over it.
            let empty = std::fs::read_dir(&d.build).map_or(true, |mut rd| rd.next().is_none());
            if empty
                && d.build
                    .parent()
                    .is_some_and(|p| std::fs::create_dir_all(p).is_ok())
                && place(&d.staging, &d.build).is_ok()
            {
                done.written += d.files;
                continue;
            }
            let (written, kept) = merge(&d.staging, &d.build)?;
            done.written += written;
            done.kept += kept;
        }
        Ok(done)
    }
}

impl Drop for Staged {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.root);
        let _ = std::fs::remove_file(self.root.with_added_extension("lock"));
        let _ = self.lock.unlock();
    }
}

/// A staging directory's files moved into the build directory `build`, which exists: the pack
/// first, replacing the one there, then each other file unless one is there. The files moved and
/// the ones kept.
fn merge(staging: &Path, build: &Path) -> Result<(usize, usize), String> {
    let err = |p: &Path, e: &dyn std::fmt::Display| format!("{}: {e}", p.display());
    let pack = Path::new(LEAN_LIB).join(PACK_FILE);
    if staging.join(&pack).exists() {
        let to = build.join(&pack);
        if let Some(parent) = to.parent() {
            std::fs::create_dir_all(parent).map_err(|e| err(parent, &e))?;
        }
        crate::install::let_go(&to);
        move_file(&staging.join(&pack), &to).map_err(|e| err(&to, &e))?;
        // (still there where the one there is this one: a rename of a file over itself does nothing)
        let _ = std::fs::remove_file(staging.join(&pack));
    }
    let (mut written, mut kept) = (0, 0);
    let mut made = std::collections::HashSet::new();
    let mut stack = vec![staging.to_path_buf()];
    while let Some(dir) = stack.pop() {
        for e in std::fs::read_dir(&dir).map_err(|e| err(&dir, &e))? {
            let e = e.map_err(|e| err(&dir, &e))?;
            let path = e.path();
            if e.file_type().map_err(|e| err(&path, &e))?.is_dir() {
                stack.push(path);
                continue;
            }
            let Ok(rel) = path.strip_prefix(staging) else {
                continue;
            };
            let to = build.join(rel);
            if to.symlink_metadata().is_ok() {
                kept += 1;
                continue;
            }
            if let Some(parent) = to.parent()
                && made.insert(parent.to_path_buf())
            {
                std::fs::create_dir_all(parent).map_err(|e| err(parent, &e))?;
            }
            move_file(&path, &to).map_err(|e| err(&to, &e))?;
            written += 1;
        }
    }
    Ok((written, kept))
}

/// spec 035 FR21: prepares the install of `object` (fetched for `entry`) into the packages of `ws`, in its `.lake` ([`Staged`]), nothing Lake reads changed
/// until it is committed: with [`Mode::Pack`] the object as the pack of the packages that it holds modules of; with [`Mode::Hydrate`] its Lake files
/// (`<package>/lib/lean/...`, `<package>/ir/...`, DEC-4), and each module whose trace these hold gets its `.olean` files beside it.
pub fn stage(
    object: &Path,
    entry: &Entry,
    lake_files: Option<&Path>,
    ws: &Workspace,
    mode: Mode,
) -> Result<Staged, String> {
    stage_from(
        entry,
        ws,
        mode,
        || Ok(object.to_path_buf()),
        || {
            lake_files
                .map(Path::to_path_buf)
                .ok_or_else(|| format!("{}: no Lake files", entry.project))
        },
    )
}

/// spec 035 FR21: [`stage`] of `entry`'s object fetched with `fetcher` (reused when a verified copy is in the cache), and with [`Mode::Hydrate`] of its Lake
/// files, both downloads at once, each staged once it is verified. Nothing is staged from a download not verified, and nothing is in place before the
/// [`Staged`] is committed, so that a failed download installs nothing (a trace without its module would claim it built).
pub fn fetch_stage(
    fetcher: &crate::cdn::Fetcher,
    entry: &Entry,
    ws: &Workspace,
    mode: Mode,
) -> Result<Staged, String> {
    stage_from(
        entry,
        ws,
        mode,
        || fetcher.fetch(entry),
        || {
            fetcher
                .fetch_lake_files(entry)?
                .ok_or_else(|| format!("{}: no Lake files in the index", entry.project))
        },
    )
}

/// [`stage`] of the object that `object` gives, and of the Lake files that `lake_files` does, which are asked for only where the modules' `.olean` files are.
fn stage_from(
    entry: &Entry,
    ws: &Workspace,
    mode: Mode,
    object: impl FnOnce() -> Result<PathBuf, String> + Send,
    lake_files: impl FnOnce() -> Result<PathBuf, String> + Send,
) -> Result<Staged, String> {
    let packages = &served(ws)[..];
    let holders = holders(entry, ws, packages);
    if holders.is_empty() {
        let project = &entry.project;
        return Err(format!(
            "no package of the workspace takes what {project} has: each sets a directory of its own, or is in one of another name"
        ));
    }
    let (root, lock) = staging_in(&ws.dir.join(slean_base::layout::LAKE_DIR))?;
    let mut staged = Staged {
        dirs: packages
            .iter()
            .enumerate()
            .map(|(k, p)| StagedDir {
                build: p.build.clone(),
                staging: root.join(k.to_string()),
                files: 0,
            })
            .collect(),
        root,
        modules: 0,
        pack: None,
        lock,
    };
    let targets: Vec<(String, PathBuf)> = packages
        .iter()
        .zip(&staged.dirs)
        .map(|(p, d)| (p.key(), d.staging.clone()))
        .collect();
    if mode == Mode::Pack {
        let object = object()?;
        let (file, _) = open(&object, entry)?;
        let traces = traces_of(&object, &targets)?;
        let stagings: Vec<&Path> = holders.iter().map(|&i| targets[i].1.as_path()).collect();
        link(&object, &file, entry, &stagings)?;
        staged.pack = holders.first().map(|&i| packages[i].lib.join(PACK_FILE));
        staged.modules = traces;
        return Ok(staged);
    }
    let targets = &targets;
    // (the Lake files are unpacked while the object still comes)
    let (lake, pack) = both(
        || unpack_lake_files(&lake_files()?, targets),
        || open(&object()?, entry).map(|(_, pack)| pack),
    );
    let (mut lake, pack) = (lake?, pack?);
    write_modules(&pack, &lake.traced, targets, &mut lake.files)
        .map_err(|e| format!("{}: {e}", entry.project))?;
    staged.modules = lake.modules;
    for (d, n) in staged.dirs.iter_mut().zip(lake.files) {
        d.files = n;
    }
    Ok(staged)
}

/// How many modules of the packages of `targets` the object `at` has Lake's traces of. An error where it has none of Lake's records, or one that isn't the path of a
/// package's file.
fn traces_of(at: &Path, targets: &[(String, PathBuf)]) -> Result<usize, String> {
    let of = |e: &dyn std::fmt::Display| format!("{}: {e}", at.display());
    let records = crate::lake_traces::read_pack(at).filter(|r| !r.is_empty());
    let records = records.ok_or_else(|| of(&"the object holds no Lake files (spec 035 FR23)"))?;
    let mut traces = 0;
    for key in records.keys() {
        let (package, rel) = placed(key).map_err(|e| of(&e))?;
        let its = rel.strip_prefix("lib/lean/").and_then(Part::split);
        let is_a_trace = matches!(its, Some((_, Part::Trace)));
        traces += usize::from(is_a_trace && targets.iter().any(|(name, _)| name == package));
    }
    Ok(traces)
}

/// Installs `object` (fetched for `entry`) and its Lake files into the packages of `ws`: [`stage`], then
/// [`Staged::commit`]. Then `lake build` replays them.
pub fn install(
    object: &Path,
    entry: &Entry,
    lake_files: Option<&Path>,
    ws: &Workspace,
    mode: Mode,
) -> Result<Installed, String> {
    stage(object, entry, lake_files, ws, mode)?.commit()
}

/// spec 035 FR21: fetches `entry`'s object and Lake files with `fetcher` and installs them as
/// [`install`] does: [`fetch_stage`], then [`Staged::commit`]; everything in place when it returns.
pub fn fetch_install(
    fetcher: &crate::cdn::Fetcher,
    entry: &Entry,
    ws: &Workspace,
    mode: Mode,
) -> Result<Installed, String> {
    fetch_stage(fetcher, entry, ws, mode)?.commit()
}

/// What [`unpack_lake_files`] unpacked: the modules whose traces it holds, and how many files went to each target.
struct Unpacked {
    modules: usize,
    files: Vec<usize>,
    /// The modules with a trace, each by its path in `lib/lean` without the extension, and which target that is in.
    traced: std::collections::HashMap<String, usize>,
}

/// One file of the Lake files: its bytes, its modification time and mode (as tar's own unpack sets them).
struct Job {
    to: PathBuf,
    bytes: Vec<u8>,
    mtime: Option<u64>,
    mode: Option<u32>,
}

impl Job {
    fn run(&self) -> Result<(), String> {
        let Job {
            to,
            bytes,
            mtime,
            mode,
        } = self;
        let err = |e: std::io::Error| format!("{}: {e}", to.display());
        use std::io::Write as _;
        let mut f = std::fs::File::create(to).map_err(err)?;
        f.write_all(bytes).map_err(err)?;
        if let &Some(m) = mtime {
            let t = std::time::UNIX_EPOCH + std::time::Duration::from_secs(m);
            f.set_modified(t).map_err(err)?;
        }
        if let &Some(mode) = mode {
            #[cfg(unix)]
            let perms = {
                use std::os::unix::fs::PermissionsExt as _;
                std::fs::Permissions::from_mode(mode & 0o777)
            };
            #[cfg(not(unix))]
            let perms = {
                let mut p = f.metadata().map_err(err)?.permissions();
                p.set_readonly(mode & 0o200 == 0);
                p
            };
            f.set_permissions(perms).map_err(err)?;
        }
        Ok(())
    }
}

/// The bytes of a block of the Lake files: so much of them is read at once, and written by whoever is free.
const BLOCK: usize = 1 << 20;

/// What becomes of a block's files: the first error.
type Written = Result<(), String>;

/// The blocks that were read, in the archive's order, whose results nobody has fetched yet.
#[derive(Default)]
struct Read(std::collections::VecDeque<Later<Written>>);

impl Drop for Read {
    /// After an error nobody writes any more once this is gone: what was staged is removed then.
    fn drop(&mut self) {
        self.0.drain(..).for_each(|its| _ = its.gives_up());
    }
}

/// The Lake files unpacked into `targets` (a package's [`Layout::key`], the directory its files go into),
/// each where Lake wrote it under its package's. The archive is read in order, on this thread, and each block's files
/// are written by whoever is free (a Mathlib install's 91 173 files). No more blocks are read and not written than there are threads to write them.
fn unpack_lake_files(lake_files: &Path, targets: &[(String, PathBuf)]) -> Result<Unpacked, String> {
    unpack_by_blocks(lake_files, targets, BLOCK)
}

/// [`unpack_lake_files`], in blocks of `size` bytes.
fn unpack_by_blocks(
    lake_files: &Path,
    targets: &[(String, PathBuf)],
    size: usize,
) -> Result<Unpacked, String> {
    let err = |p: &Path, e: &dyn std::fmt::Display| format!("{}: {e}", p.display());
    let f = std::fs::File::open(lake_files).map_err(|e| err(lake_files, &e))?;
    let mut z =
        zstd::stream::read::Decoder::with_buffer(std::io::BufReader::with_capacity(BLOCK, f))
            .map_err(|e| err(lake_files, &e))?;
    // Any window `zstd --long` writes.
    z.window_log_max(31).map_err(|e| err(lake_files, &e))?;
    let mut archive = tar::Archive::new(std::io::BufReader::with_capacity(BLOCK, z));
    let mut entries = archive.entries().map_err(|e| err(lake_files, &e))?;
    let mut out = Unpacked {
        modules: 0,
        files: vec![0; targets.len()],
        traced: Default::default(),
    };
    let mut made = std::collections::HashSet::new();
    // (none behind the archive's end: a block of it may have nothing to write)
    let mut is_read = false;
    let mut read = |out: &mut Unpacked| -> Result<Option<Vec<Job>>, String> {
        if is_read {
            return Ok(None);
        }
        let (mut block, mut held) = (vec![], 0);
        while held < size {
            let Some(e) = entries.next() else {
                is_read = true;
                break;
            };
            let mut e = e.map_err(|e| err(lake_files, &e))?;
            if !e.header().entry_type().is_file() {
                continue;
            }
            let path = e.path().map_err(|e| err(lake_files, &e))?.into_owned();
            let s = path.to_string_lossy();
            let (pkg, rel) = placed(&s).map_err(|e| err(lake_files, &e))?;
            // A package the workspace does not have: nothing of it is installed.
            let Some(t) = targets.iter().position(|(n, _)| n == pkg) else {
                continue;
            };
            if is_setup(rel) {
                continue;
            }
            let base = &targets[t].1;
            let to = base.join(rel);
            if let Some(parent) = to.parent()
                && made.insert(parent.to_path_buf())
            {
                std::fs::create_dir_all(parent).map_err(|e| err(parent, &e))?;
            }
            // A module's trace names its module: its `.olean` files go beside it ([`write_modules`]).
            if let Some((stem, Part::Trace)) = rel.strip_prefix("lib/lean/").and_then(Part::split) {
                out.modules += 1;
                out.traced.insert(stem.to_string(), t);
            }
            let mut bytes = Vec::with_capacity(e.size() as usize);
            e.read_to_end(&mut bytes).map_err(|e| err(&to, &e))?;
            let (mtime, bits) = (e.header().mtime().ok(), e.header().mode().ok());
            held += bytes.len();
            block.push(Job {
                to,
                bytes,
                mtime,
                mode: bits,
            });
            out.files[t] += 1;
        }
        Ok(Some(block))
    };
    let write = |block: Vec<Job>| -> Written { block.iter().try_for_each(Job::run) };
    let mut ahead = Read::default();
    // (in the archive's order, and so is the error that comes out)
    let fetch = |ahead: &mut Read| -> Result<bool, String> {
        let first = ahead.0.pop_front();
        let is_one = first.is_some();
        first.map_or(Ok(()), Later::get)?;
        Ok(is_one)
    };
    while let Some(block) = read(&mut out)? {
        let written = later(Kind::default(), move || write(block));
        ahead.0.push_back(written);
        // (a block more than there are threads to write them would only lie there)
        if ahead.0.len() >= slean_base::concurrency::budget() {
            fetch(&mut ahead)?;
        }
    }
    while fetch(&mut ahead)? {}
    Ok(out)
}

/// Whether the file `rel` of a build directory is what Lake gave a run of `lean` or `leanir`. No install writes one (an
/// object of before Dec 2026 holds them): beside a pack it would say that stock Lake has run `lean` there since
/// ([`crate::held::own_by`]).
fn is_setup(rel: &str) -> bool {
    Part::Setup.is(rel.as_ref()) || Part::IrSetup.is(rel.as_ref())
}

/// spec 017 FR73: whether what was built in the build directory `build` is of another number, and will be
/// built again or come from the channel: the pack an install left, else the first module there.
pub fn outdated(build: &Path) -> bool {
    use crate::held::{Is, is, is_another_s};
    use slean_base::observe;
    let mut dir = build.join(LEAN_LIB);
    let installed = dir.join(PACK_FILE);
    if observe::is_file(&installed) {
        return is_another_s(&installed);
    }
    loop {
        let mut names = observe::read_dir_names(&dir).unwrap_or_default();
        names.sort();
        for path in names.iter().map(|n| dir.join(n)) {
            match path.to_str().and_then(Part::split) {
                Some((_, Part::Slean)) if observe::is_file(&path) => match is(&path) {
                    // (no module: one that holds nothing, `crate::held::hide`, or a package's)
                    Is::None | Is::Package => {}
                    other => return other == Is::Other,
                },
                Some((stem, Part::Olean)) => {
                    let trace = observe::read_to_string(Part::Trace.at(stem));
                    return trace
                        .is_ok_and(|t| slean_base::made::by(&t) == slean_base::made::By::Another);
                }
                _ => {}
            }
        }
        let Some(below) = names
            .iter()
            .map(|n| dir.join(n))
            .find(|p| observe::is_dir(p))
        else {
            return false;
        };
        dir = below;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_base::names::Name;

    /// These modules' own files, each with its package, and nothing in them.
    fn modules<'a>(all: &[(&'a str, &str)]) -> Vec<(&'a str, Pack)> {
        let one = |module: &str| {
            let name: Name = slean_base::names::printed(module).collect();
            Pack::of_bytes(crate::adapter::empty_module(&name, Vec::new())).unwrap()
        };
        all.iter()
            .map(|(package, module)| (*package, one(module)))
            .collect()
    }

    /// Lake's files `all`, by their paths.
    fn of_lake(all: &[(&str, &str)]) -> Vec<(String, Vec<u8>)> {
        let one = |(key, text): &(&str, &str)| (key.to_string(), text.as_bytes().to_vec());
        all.iter().map(one).collect()
    }

    /// The object of `dep`'s modules `Dep` and `Dep.Sub` and `dep2`'s module `Two`, with what Lake wrote for them.
    fn object() -> Vec<u8> {
        let modules = modules(&[("dep", "Dep"), ("dep", "Dep.Sub"), ("dep2", "Two")]);
        let files = of_lake(&[
            ("dep/lib/lean/Dep.trace", "{}"),
            ("dep/lib/lean/Dep.olean.hash", "7"),
            ("dep/lib/lean/Dep.ilean", "i"),
            ("dep/ir/Dep.c", "c"),
            ("dep/ir/Dep.c.hash", "1"),
            ("dep/lib/lean/Dep/Sub.trace", "{\"sub\":1}"),
            ("dep/lib/lean/Dep/Sub.ilean", "s"),
            ("dep2/lib/lean/Two.trace", "{\"two\":2}"),
        ]);
        crate::cdn::object::make(modules, files).unwrap()
    }

    /// The index's entry of the object `bytes`, of the packages of the workspace that [`workspace`] makes.
    fn entry_of(bytes: &[u8]) -> Entry {
        let rev = |name: &str, rev: &str| PackageRev {
            name: name.into(),
            rev: rev.into(),
        };
        Entry {
            project: "dep".into(),
            digest: hex(&slean_base::hash::digest(bytes)),
            size: bytes.len() as u64,
            content_id: hex(&Pack::of_bytes(bytes.to_vec()).unwrap().content_id)[..32].into(),
            roots: vec![],
            modules: vec!["Dep".into(), "Dep.Sub".into(), "Two".into()],
            modules_asset: None,
            lake_files: None,
            files: None,
            packages: vec![rev("dep", "abc"), rev("dep2", "def")],
        }
    }

    /// The object `bytes` in the new directory `cache`, as a fetch leaves it there, and its entry.
    fn cached(cache: &Path, bytes: &[u8]) -> (PathBuf, Entry) {
        let entry = entry_of(bytes);
        std::fs::create_dir_all(cache).unwrap();
        let at = cache.join(entry.file_name());
        std::fs::write(&at, bytes).unwrap();
        (at, entry)
    }

    /// A new directory for the test `name`.
    fn scratch(name: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("slean-cdn-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    /// The workspace `name` in `d`, which requires `dep`, `dep2` and `other`.
    fn workspace(d: &Path, name: &str) -> PathBuf {
        let ws = d.join(name);
        std::fs::create_dir_all(&ws).unwrap();
        std::fs::write(
            ws.join("lake-manifest.json"),
            r#"{"name": "root", "packages": [{"name": "dep", "type": "git", "rev": "abc"}, {"name": "dep2", "type": "git", "rev": "def"}, {"name": "other", "type": "git", "rev": "ghi"}]}"#,
        )
        .unwrap();
        ws.canonicalize().unwrap()
    }

    /// Where the workspace `ws` has the modules of its package `package`.
    fn lib(ws: &Path, package: &str) -> PathBuf {
        ws.join(".lake/packages")
            .join(package)
            .join(".lake/build/lib/lean")
    }

    /// What Lake reads of the record `file`, and the language server of an `.ilean`, where a pack has it.
    fn says(file: &Path) -> Option<String> {
        let its = match Part::Ilean.is(file) {
            true => crate::ilean::get(file),
            false => crate::lake_traces::get_now(file).map(|record| record.data),
        };
        its.map(|bytes| String::from_utf8(bytes).unwrap())
    }

    /// Everything in `dir`, by the paths below it.
    fn listed(dir: &Path) -> Vec<String> {
        let (mut all, mut stack) = (Vec::new(), vec![dir.to_path_buf()]);
        while let Some(d) = stack.pop() {
            for e in std::fs::read_dir(d).into_iter().flatten().flatten() {
                match e.path().is_dir() {
                    true => stack.push(e.path()),
                    false => all.push(e.path().strip_prefix(dir).unwrap().display().to_string()),
                }
            }
        }
        all.sort();
        all
    }

    /// The Lake files of `dep`'s module `Dep` as an archive, for an install of `.olean` files.
    fn lake_files(d: &Path) -> PathBuf {
        archive(
            d,
            &[
                ("dep/lib/lean/Dep.trace", "{}"),
                ("dep/lib/lean/Dep.ilean", "i"),
                ("dep/ir/Dep.c", "c"),
                ("dep/ir/Dep.c.hash", "1"),
            ],
        )
    }

    fn archive(d: &Path, files: &[(&str, &str)]) -> PathBuf {
        let mut tar = tar::Builder::new(Vec::new());
        for (path, bytes) in files {
            let mut h = tar::Header::new_gnu();
            h.set_size(bytes.len() as u64);
            h.set_mode(0o644);
            // (by hand: `append_data` refuses a path that leads out)
            h.as_gnu_mut().unwrap().name[..path.len()].copy_from_slice(path.as_bytes());
            h.set_cksum();
            tar.append(&h, bytes.as_bytes()).unwrap();
        }
        let to = d.join("lake.tar.zst");
        let bytes = zstd::encode_all(&tar.into_inner().unwrap()[..], 1).unwrap();
        std::fs::write(&to, bytes).unwrap();
        to
    }

    /// spec 010 FR116: what the Lake files are unpacked to is the same whatever is read at once, down to one file: each file's bytes, also where a block has
    /// nothing to write; and an error of a file that can't be written comes out.
    #[test]
    fn the_lake_files_are_unpacked_block_by_block() {
        let d = scratch("blocks");
        let of = |m: usize| {
            [
                (format!("lib/lean/M{m}.trace"), format!("{{\"m\": {m}}}")),
                (format!("lib/lean/M{m}.ilean"), format!("ilean {m}")),
                (format!("ir/M{m}.c"), "c".repeat(m)),
                (format!("lib/lean/M{m}.other"), "x".repeat(m * 7 % 50)),
            ]
        };
        let wanted: Vec<(String, String)> = (0..40).flat_map(of).collect();
        let in_dep: Vec<(String, &str)> = (wanted.iter())
            .map(|(rel, text)| (format!("dep/{rel}"), &**text))
            .collect();
        let in_dep: Vec<(&str, &str)> = in_dep.iter().map(|(at, text)| (&**at, *text)).collect();
        let lake = archive(&d, &in_dep);
        for size in [1, 100, BLOCK] {
            let to = d.join(size.to_string());
            let out = unpack_by_blocks(&lake, &[("dep".into(), to.clone())], size).unwrap();
            assert_eq!((out.files[0], out.modules), (160, 40));
            for (rel, text) in &wanted {
                assert_eq!(
                    &std::fs::read_to_string(to.join(rel)).unwrap(),
                    text,
                    "{rel}"
                );
            }
        }
        let to = d.join("in-the-way");
        std::fs::create_dir_all(to.join("lib/lean/M7.other")).unwrap();
        for size in [1, BLOCK] {
            let to = [("dep".to_string(), to.clone())];
            let wrong = unpack_by_blocks(&lake, &to, size).err().unwrap();
            assert!(wrong.contains("M7.other"), "{wrong}");
        }
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 FR23: an object is a library's file, whose modules each have their package and their `.ilean`, with Lake's traces and hashes behind it: no module's C, nor
    /// its hash. What the file is, by its content id, doesn't depend on what Lake wrote. It's the same file whenever it's made, and refuses what it has no place for.
    #[test]
    fn an_object_is_a_library_s_file_with_what_lake_wrote() {
        let d = scratch("object");
        let bytes = object();
        assert_eq!(bytes, object());
        let (at, _) = cached(&d, &bytes);
        let records = crate::lake_traces::read_pack(&at).unwrap();
        let keys: Vec<&str> = records.keys().map(String::as_str).collect();
        assert_eq!(
            keys,
            [
                "dep/lib/lean/Dep.olean.hash",
                "dep/lib/lean/Dep.trace",
                "dep/lib/lean/Dep/Sub.trace",
                "dep2/lib/lean/Two.trace",
            ]
        );
        let pack = crate::install::open(&at).unwrap();
        let ilean = |row| crate::ilean::of_row(&pack, row).map(|b| String::from_utf8(b).unwrap());
        let of = |row| (pack.package_of(row).unwrap().to_string(), ilean(row));
        let i = |package: &str, ilean: Option<&str>| (package.to_string(), ilean.map(Into::into));
        assert_eq!(
            [0, 1, 2].map(of),
            [i("dep", Some("i")), i("dep", Some("s")), i("dep2", None)]
        );
        let modules = modules(&[("dep", "Dep"), ("dep", "Dep.Sub"), ("dep2", "Two")]);
        let ileans = [
            ("dep/lib/lean/Dep.ilean", "i"),
            ("dep/lib/lean/Dep/Sub.ilean", "s"),
        ];
        let make = |more: &[(&str, &str)]| {
            let modules = modules.iter().map(|(package, pack)| (*package, pack));
            crate::cdn::object::make(modules, of_lake(&[&ileans[..], more].concat()))
        };
        let id = |bytes: Vec<u8>| Pack::of_bytes(bytes).unwrap().content_id;
        assert_eq!(id(make(&[]).unwrap()), pack.content_id);
        assert_ne!(make(&[]).unwrap(), bytes);
        let wrong = make(&[("dep/lib/lean/Dep.other", "?")]).unwrap_err();
        assert!(wrong.starts_with("dep/lib/lean/Dep.other: "), "{wrong}");
        // (a file for a module that isn't in it)
        assert!(make(&[("dep/lib/lean/Nobody.ilean", "n")]).is_err());
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 FR22 to FR24, spec 017 FR45: with [`Mode::Pack`] an object is put into each package that it holds modules of, as it came: every project has the one
    /// copy that's in the cache, and nothing else is written. Lake's records and the `.ilean`s are read there. One that isn't what the index names, or that's
    /// another by now, isn't put anywhere.
    #[test]
    fn every_project_has_the_copy_that_is_in_the_cache() {
        let d = scratch("one-copy");
        let bytes = object();
        let (at, entry) = cached(&d.join("cache"), &bytes);
        let install_in = |name: &str| {
            let ws = workspace(&d, name);
            let done = install(&at, &entry, None, &expected(&ws).unwrap(), Mode::Pack);
            done.map(|done| (ws, done))
        };
        for name in ["one", "two"] {
            let (ws, done) = install_in(name).unwrap();
            assert_eq!((done.modules, done.written, done.kept), (3, 0, 0));
            assert_eq!(done.pack, Some(lib(&ws, "dep").join(PACK_FILE)));
            let packages = ["dep", "dep2"].map(|package| lib(&ws, package));
            for lib in &packages {
                assert_eq!(listed(lib), [PACK_FILE]);
                assert!(file::same_file(&lib.join(PACK_FILE), &at), "one copy");
            }
            assert!(!lib(&ws, "other").exists() && !ws.join(".lake/build").exists());
            assert_eq!(says(&packages[0].join("Dep.trace")).as_deref(), Some("{}"));
            assert_eq!(says(&packages[0].join("Dep.ilean")).as_deref(), Some("i"));
            assert_eq!(
                says(&packages[1].join("Two.trace")).as_deref(),
                Some("{\"two\":2}")
            );
            assert_eq!(
                says(&packages[1].join("Dep.trace")),
                None,
                "another's module"
            );
        }
        assert_eq!(listed(&d.join("cache")), [entry.file_name()]);
        // What another file system has is a copy, one for all packages.
        #[cfg(target_os = "linux")]
        {
            use std::os::unix::fs::MetadataExt as _;
            let shm = Path::new("/dev/shm").join(d.file_name().unwrap());
            let device = |p: &Path| std::fs::metadata(p).map(|m| m.dev()).ok();
            if device(Path::new("/dev/shm")).is_some_and(|its| Some(its) != device(&d)) {
                let (at, entry) = cached(&shm, &bytes);
                let ws = workspace(&d, "elsewhere");
                install(&at, &entry, None, &expected(&ws).unwrap(), Mode::Pack).unwrap();
                let packs = ["dep", "dep2"].map(|package| lib(&ws, package).join(PACK_FILE));
                assert!(file::same_file(&packs[0], &packs[1]) && !file::same_file(&packs[0], &at));
                assert_eq!(std::fs::read(&packs[0]).unwrap(), bytes);
                std::fs::remove_dir_all(&shm).unwrap();
            }
        }
        // Another file than the index names, by its digest or by its content id; and one that a byte was changed in, whatever its time says.
        let mut other = entry.clone();
        other.content_id = "1".repeat(32);
        let ws = workspace(&d, "three");
        let packages = expected(&ws).unwrap();
        let e = install(&at, &other, None, &packages, Mode::Pack).unwrap_err();
        assert!(e.contains("the index names"), "{e}");
        let time = std::fs::metadata(&at).unwrap().modified().unwrap();
        let mut changed = bytes.clone();
        *changed.last_mut().unwrap() ^= 1;
        slean_test_env::store_over(&at, &changed);
        let of = std::fs::File::options().write(true).open(&at).unwrap();
        of.set_modified(time).unwrap();
        let e = install(&at, &entry, None, &packages, Mode::Pack).unwrap_err();
        assert!(e.contains("its digest is"), "{e}");
        assert!(!lib(&ws, "dep").exists());
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 FR21: where a local build has built a module, its files are that module, in whichever order the two came: neither a record nor an `.ilean` of the
    /// object's is given for it, and the object's are for the others.
    #[test]
    fn what_a_local_build_built_is_its_own() {
        let d = scratch("local");
        let (at, entry) = cached(&d.join("cache"), &object());
        for before in [true, false] {
            let ws = workspace(&d, if before { "before" } else { "after" });
            let lib = lib(&ws, "dep");
            let build = || {
                std::fs::create_dir_all(lib.join("Dep")).unwrap();
                for file in ["Sub.olean", "Sub.trace", "Sub.ilean"] {
                    std::fs::write(lib.join("Dep").join(file), "local").unwrap();
                }
            };
            if before {
                build();
            }
            let packages = expected(&ws).unwrap();
            let done = install(&at, &entry, None, &packages, Mode::Pack).unwrap();
            assert_eq!((done.modules, done.written, done.kept), (3, 0, 0));
            if !before {
                build();
            }
            for file in ["Dep/Sub.trace", "Dep/Sub.ilean"] {
                assert_eq!(says(&lib.join(file)), None, "{file}");
                assert_eq!(std::fs::read(lib.join(file)).unwrap(), b"local");
            }
            assert_eq!(says(&lib.join("Dep.trace")).as_deref(), Some("{}"));
        }
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 FR21, FR22: a fetch and install of `.olean` files downloads the object and its Lake files at once, and installs both; nothing is installed when either
    /// download fails, so no trace claims a module that isn't there. An install of the pack asks for the object alone.
    #[test]
    fn fetch_install_overlaps_and_installs_nothing_half_fetched() {
        let d = scratch("fetchinst");
        let (ws, release) = (workspace(&d, "ws"), d.join("release"));
        std::fs::create_dir_all(&release).unwrap();
        let (object, mut entry) = cached(&d.join("made"), &object());
        let lake = lake_files(&d);
        let (size, digest) = crate::cdn::digest_file(&lake).unwrap();
        entry.lake_files = Some(crate::cdn::Asset {
            name: entry.lake_files_name(),
            size,
            digest,
        });
        let fetcher = |cache: &str| crate::cdn::Fetcher {
            base_url: format!("file://{}", release.display()),
            cache: d.join(cache),
            curl: "curl".into(),
        };
        let packages = expected(&ws).unwrap();
        let lib = lib(&ws, "dep");
        // Only the Lake files on the channel: staged while the object's download fails, then
        // nothing in place and nothing of the staging left.
        std::fs::copy(&lake, release.join(entry.lake_files_name())).unwrap();
        for mode in [Mode::Hydrate, Mode::Pack] {
            assert!(fetch_install(&fetcher("cache"), &entry, &packages, mode).is_err());
            assert!(!lib.exists(), "a trace without its module");
            let left = listed(&ws.join(".lake"));
            assert!(!left.iter().any(|f| f.starts_with(STAGING)), "{left:?}");
        }
        // Both: the module's files beside its Lake files.
        std::fs::copy(&object, release.join(entry.file_name())).unwrap();
        let done = fetch_install(&fetcher("cache"), &entry, &packages, Mode::Hydrate).unwrap();
        assert_eq!((done.modules, done.written, done.pack), (1, 5, None));
        assert_eq!(listed(&lib), ["Dep.ilean", "Dep.olean", "Dep.trace"]);
        assert!(!says(&lib.join("Dep.trace")).is_some());
        // The object alone, without the Lake files.
        std::fs::remove_file(release.join(entry.lake_files_name())).unwrap();
        let ws = workspace(&d, "pack");
        let packages = expected(&ws).unwrap();
        let fetcher = fetcher("another");
        let done = fetch_install(&fetcher, &entry, &packages, Mode::Pack).unwrap();
        assert_eq!((done.modules, done.written), (3, 0));
        let pack = done.pack.unwrap();
        assert!(file::same_file(&pack, &fetcher.object_path(&entry)));
        #[cfg(unix)]
        assert!(std::fs::metadata(&pack).unwrap().permissions().readonly());
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 FR21: a staged install changes nothing Lake reads until it is committed (nothing
    /// in a package Lake has yet to clone), and dropped it leaves nothing; committed into a
    /// package with no build directory, or an empty one, its staging directory becomes it, into
    /// one with files each file moves in unless one is there (a local build's kept) and the pack
    /// replaces the one there; a staging directory another process left over an hour ago is
    /// removed by the next install in the workspace.
    #[test]
    fn a_staged_install_is_in_place_only_once_committed() {
        let d = scratch("stage");
        let ws = workspace(&d, "ws");
        let (object, entry) = cached(&d.join("cache"), &object());
        let packages = expected(&ws).unwrap();
        let lib = lib(&ws, "dep");
        let build = lib.parent().unwrap().parent().unwrap().to_path_buf();
        let staged = stage(&object, &entry, None, &packages, Mode::Pack).unwrap();
        // (not the workspace's own package, `root`, which isn't in a directory of that name)
        let its = staged.dirs.iter().find(|its| its.build == build).unwrap();
        assert_eq!(staged.dirs.len(), 3);
        let staging = its.staging.clone();
        assert!(staging.starts_with(ws.join(".lake")));
        assert!(
            !build.parent().unwrap().exists(),
            "nothing in a package Lake has yet to clone"
        );
        assert!(staging.join("lib/lean").join(PACK_FILE).is_file());
        drop(staged);
        assert!(!staging.exists(), "an uncommitted install leaves nothing");
        let staged = stage(&object, &entry, None, &packages, Mode::Pack).unwrap();
        assert!(staged.is_for(&packages));
        // An empty build directory (made first while a build goes on) is renamed over whole.
        std::fs::create_dir_all(&build).unwrap();
        let done = staged.commit().unwrap();
        assert_eq!((done.modules, done.written, done.kept), (3, 0, 0));
        assert_eq!(done.pack.as_deref(), Some(lib.join(PACK_FILE).as_path()));
        assert!(says(&lib.join("Dep.trace")).is_some() && !staging.exists());
        // Into a build directory a local build wrote files into: its files kept, the pack replaced.
        let there = [
            ("Dep.ilean", "local"),
            ("Dep.trace", "local trace"),
            (PACK_FILE, "old"),
        ];
        for (file, text) in there {
            let _ = std::fs::remove_file(lib.join(file));
            std::fs::write(lib.join(file), text).unwrap();
        }
        #[cfg(unix)]
        let stale = {
            let stale = ws.join(".lake/slean-cdn.1");
            std::fs::create_dir_all(stale.join("lib")).unwrap();
            let hours_ago = std::time::SystemTime::now() - std::time::Duration::from_secs(7200);
            std::fs::File::open(&stale)
                .unwrap()
                .set_modified(hours_ago)
                .unwrap();
            stale
        };
        let lake = lake_files(&d);
        let done = install(&object, &entry, Some(&lake), &packages, Mode::Pack).unwrap();
        assert_eq!((done.written, done.kept), (0, 0));
        assert_eq!(std::fs::read(lib.join("Dep.ilean")).unwrap(), b"local");
        assert_eq!(
            std::fs::read(lib.join("Dep.trace")).unwrap(),
            b"local trace"
        );
        assert!(file::same_file(&lib.join(PACK_FILE), &object));
        assert!(!staging.exists() && !staging.parent().unwrap().exists());
        #[cfg(unix)]
        assert!(!stale.exists(), "a stale staging directory removed");
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 FR16: fetching is on by default: `SLEAN_CDN` unset, empty or `1` is the official
    /// repository's channel release, `0`, `off` or `false` (any case) is off, anything else a
    /// channel release's URL (a mirror).
    #[test]
    fn fetching_is_on_by_default_with_opt_out() {
        let ch = crate::cdn::Channel {
            lean_version: slean_base::lean_release::VERSION.into(),
            lean_githash: "0".repeat(40),
            revision: 1,
            pack: 2,
            made: "0123456789abcdef0123456789abcdef".into(),
        };
        for off in [
            Some("0"),
            Some("off"),
            Some("false"),
            Some(" OFF "),
            Some("False"),
        ] {
            assert_eq!(base_url_for(off, &ch), None, "{off:?}");
        }
        for on in [None, Some(""), Some(" "), Some("1")] {
            assert_eq!(
                base_url_for(on, &ch).as_deref(),
                Some(
                    format!(
                        "https://github.com/{OFFICIAL_REPO}/releases/download/v{}-pk2.1.01234567",
                        slean_base::lean_release::VERSION
                    )
                    .as_str()
                ),
                "{on:?}"
            );
        }
        assert_eq!(
            base_url_for(Some("file:///srv/mirror/v4.36.0-pk2.1/"), &ch).as_deref(),
            Some("file:///srv/mirror/v4.36.0-pk2.1")
        );
    }

    /// spec 031 FR135: a package whose configuration sets a directory of its own gets nothing from an object, neither there
    /// nor where Lake's defaults would have it; the others get theirs. And an install prepared for what a manifest says
    /// is known not to be for such a workspace. Where that leaves none of an object's packages, nothing is installed: not
    /// in the workspace's own package either, which the object has nothing of.
    #[test]
    fn a_package_with_directories_of_its_own_gets_nothing() {
        let d = scratch("own-dirs");
        let (object, entry) = cached(&d.join("cache"), &object());
        let by_manifest = expected(&workspace(&d, "root")).unwrap();
        let mut by_lake = by_manifest.clone();
        let dep = &mut by_lake.packages[1];
        dep.build = dep.dir.join("out");
        dep.lib = dep.build.join(LEAN_LIB);
        dep.ir = dep.build.join("ir");
        let early = stage(&object, &entry, None, &by_manifest, Mode::Pack).unwrap();
        assert!(early.is_for(&by_manifest) && !early.is_for(&by_lake));
        drop(early);
        let done = install(&object, &entry, None, &by_lake, Mode::Pack).unwrap();
        let [_, dep, dep2, _] = &by_lake.packages[..] else {
            panic!("four packages")
        };
        assert!(!dep.dir.exists(), "{}", dep.dir.display());
        assert_eq!(done.modules, 1);
        assert_eq!(done.pack, Some(dep2.lib.join(PACK_FILE)));
        assert!(dep2.lib.join(PACK_FILE).is_file());
        let mut none = by_lake.clone();
        none.packages[2].lib = none.packages[2].build.join("modules");
        assert!(none.packages[0].takes_an_install());
        let nobody = install(&object, &entry, None, &none, Mode::Pack).unwrap_err();
        assert!(
            nobody.starts_with("no package of the workspace takes what dep has"),
            "{nobody}"
        );
        assert!(!none.packages[0].build.exists());
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 FR39: an object with a file that would lie outside of its package's build directory is refused, whatever it
    /// calls it, and nothing of it is put in place.
    #[test]
    fn a_file_stays_in_its_package() {
        for (key, is) in [
            ("dep/lib/lean/A.trace", Some(("dep", "lib/lean/A.trace"))),
            (
                "dep/lib/lean/b.c.trace",
                Some(("dep", "lib/lean/b.c.trace")),
            ),
            ("dep//tmp/x", None),
            ("dep/lib/lean//tmp/x.trace", None),
            ("dep/../../x", None),
            ("dep/./x", None),
            ("dep/ir/", None),
            ("/dep/x", None),
            ("dep", None),
        ] {
            assert_eq!(placed(key).ok(), is, "{key}");
        }
        let d = scratch("plain");
        let ws = workspace(&d, "ws");
        let packages = expected(&ws).unwrap();
        let outside = d.join("outside");
        let refused = |object: &Path, entry: &Entry, lake: Option<&Path>, mode| {
            let e = install(object, entry, lake, &packages, mode).unwrap_err();
            assert!(e.contains("not the path"), "{e}");
            assert!(!outside.exists() && !lib(&ws, "dep").exists());
        };
        let (object, entry) = cached(&d.join("cache"), &object());
        let out = format!("dep/{}", outside.display());
        let lake = archive(&d, &[("dep/lib/lean/Dep.trace", "{}"), (&out, "{}")]);
        refused(&object, &entry, Some(&lake), Mode::Hydrate);
        let files = of_lake(&[
            ("dep/lib/lean/Dep.trace", "{}"),
            ("dep/../../x.trace", "{}"),
        ]);
        let made = crate::cdn::object::make(modules(&[("dep", "Dep")]), files).unwrap();
        let (object, entry) = cached(&d.join("another"), &made);
        refused(&object, &entry, None, Mode::Pack);
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 DEC-13, DEC-14: a workspace's packages are Lake's names (the manifest's, else the
    /// lakefile's), path dependencies at their `dir`; its pins are the manifest's revisions.
    #[test]
    fn packages_are_named_as_lake_names_them() {
        let d = std::env::temp_dir().join(format!("slean-cdn-ws-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let ws = d.join("checkout-dir");
        std::fs::create_dir_all(&ws).unwrap();
        std::fs::write(
            ws.join("lakefile.lean"),
            "import Lake\npackage «e2e» where\n",
        )
        .unwrap();
        let own = &expected(&ws).unwrap().packages[0];
        assert_eq!(own.name, "e2e", "the lakefile's name, not the directory's");
        let manifest = |more: &str| {
            let text = format!(
                r#"{{"name": "root", {more}"packages": [
                {{"name": "mathlib", "type": "git", "rev": "abc"}},
                {{"name": "«doc-gen4»", "type": "git", "rev": "123"}},
                {{"name": "local", "type": "path", "dir": "../local", "rev": "def"}}]}}"#
            );
            std::fs::write(ws.join("lake-manifest.json"), text).unwrap();
        };
        let real = ws.canonicalize().unwrap();
        // (spec 031 FR135: `packagesDir` is in the manifest, and a package's directory has no quotes)
        for (more, elsewhere) in [
            ("", ".lake/packages"),
            (r#""packagesDir": ".lake/packages", "#, ".lake/packages"),
            (r#""packagesDir": "deps", "#, "deps"),
        ] {
            manifest(more);
            let elsewhere = real.join(elsewhere);
            let packages = [
                Layout::by_default("root", &real),
                Layout::by_default("mathlib", &elsewhere.join("mathlib")),
                Layout::by_default("«doc-gen4»", &elsewhere.join("doc-gen4")),
                Layout::by_default("local", &real.join("../local")),
            ];
            let found = expected(&ws).unwrap();
            assert_eq!((found.dir, found.packages), (real.clone(), packages.into()));
        }
        assert_eq!(
            pins(&ws).unwrap(),
            [
                PackageRev {
                    name: "mathlib".into(),
                    rev: "abc".into()
                },
                PackageRev {
                    name: "«doc-gen4»".into(),
                    rev: "123".into()
                },
                PackageRev {
                    name: "local".into(),
                    rev: "def".into()
                }
            ]
        );
        let _ = std::fs::remove_dir_all(d);
    }
}
