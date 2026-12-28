//! Putting a fetched object to use in a Lake workspace (spec 035 FR16, DEC-13, DEC-14, FR20): the
//! workspace's packages by Lake's names, the revisions it pins, and the install of an object's
//! modules and Lake files into its packages' build directories, never overwriting a file, so that
//! `lake build` replays what the object holds. `xtask cdn get` and lake's own use share it.

use crate::cdn::{Entry, PackageRev};
use crate::install::Source;
use slean_base::desks::{Kind, Later, both, later};
use slean_base::hash::Digest;
use slean_base::json::Tree;
use slean_base::layout::{LEAN_LIB, Layout, Workspace, in_lake_dir};
use slean_base::part::Part;
use slean_base::replace::{New, place, replace_with};
use slean_olean::archive::WritableMap;
use slean_olean::{file, seal};
use std::io::Read as _;
use std::path::{Path, PathBuf};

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
    /// The object, a compact package pack, as a package pack of every package it holds modules
    /// of, `<lib dir>/cdn.package.slean` ([`PACK_FILE`]), raw: made raw once (spec 017 FR52), the
    /// other packages' files links to it; `lean` finds the modules there by name (spec 017 FR54).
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

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// The packages that `entry`'s object is installed into (spec 017 FR45): those of the workspace that it names, or the
/// workspace's own when it names none. The first is where the object is installed, the others link to it. Their indexes in
/// `packages`, those that can take an install ([`served`]).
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

/// spec 017 FR67: the raw pack that `object`, a compact one fetched for `entry`, decodes to, with `slots` laid out with its
/// DEC-10 slots ([`crate::install::decode_into`]): the new file that it was written into, which is to stand at `to` or to go
/// once the bytes are read, and the mapping of it that they were written through (which keeps its pages). Neither the object
/// nor the raw pack is read into the process's memory: a 447 MB object decoded in memory held 6.35 GB to make its 2.65 GB
/// raw pack.
///
/// What's read is what the index names, by its digest and by its content id, whatever it was when it was fetched. Nobody
/// else can open the new file, which has the bytes that were checked.
fn raw_of(
    object: &Path,
    entry: &Entry,
    to: &Path,
    slots: bool,
) -> Result<(WritableMap, New), String> {
    use crate::install::{Unpack, decode_into};
    let at = |p: &Path, e: &dyn std::fmt::Display| format!("{}: {e}", p.display());
    let bytes = file::open(object).and_then(|f| f.mapped());
    let bytes = bytes.map_err(|e| at(object, &e))?;
    let digest = slean_base::hash::hex(&slean_base::hash::digest(&bytes));
    if digest != entry.digest {
        let e = format!("its digest is {digest}, the index names {}", entry.digest);
        return Err(at(object, &e));
    }
    let bytes: crate::raw::Backing = bytes;
    let new = New::private(to).map_err(|e| at(to, &e))?;
    let raw = decode_into(&bytes, &new, slots).map_err(|e| match e {
        Unpack::Decode(e) => at(object, &e),
        Unpack::Io(e) => at(to, &e),
    })?;
    let id = raw.get(48..64).map(hex).unwrap_or_default();
    if id != entry.content_id {
        let e = format!("the pack is {id}, the index names {}", entry.content_id);
        return Err(format!("{}: {e}", entry.project));
    }
    Ok((raw, new))
}

/// spec 035 FR22: `object` (a compact package pack fetched for `entry`) as [`PACK_FILE`] in the
/// `lib/lean` of every staging directory of `holders` ([`holders`]): made raw in the first (spec
/// 017 FR52; the cache keeps the compact object), then linked into the others. To be `kept` too ([`KeptRaw::keep`]), it's
/// read-only, and what stands for its bytes is given back: of those that were checked, not of what its path leads to by now.
fn stage_pack(
    object: &Path,
    entry: &Entry,
    holders: &[&Path],
    kept: bool,
) -> Result<Option<Digest>, String> {
    let primary = holders.first().ok_or("no package takes it")?;
    let err = |p: &Path, e: &dyn std::fmt::Display| format!("{}: {e}", p.display());
    let lib_of = |staging: &Path| -> Result<PathBuf, String> {
        let lib = staging.join(LEAN_LIB);
        std::fs::create_dir_all(&lib).map_err(|e| err(&lib, &e))?;
        Ok(lib.join(PACK_FILE))
    };
    let dst = lib_of(primary)?;
    // spec 017 FR67: a compact object decoded beside the pack it becomes, through a mapping of
    // its file, with its slots (which [`stage_from`] fills), then renamed into place: its raw bytes never in the
    // process's memory, nor copied a second time.
    let (raw, new) = raw_of(object, entry, &dst, true)?;
    let digest = kept.then(|| slean_base::hash::digest(&raw));
    // Unmapped first (Windows renames no mapped file).
    drop(raw);
    open_to_others(&new, dst.parent(), kept).map_err(|e| err(&dst, &e))?;
    new.put().map_err(|e| err(&dst, &e))?;
    for staging in &holders[1..] {
        let to = lib_of(staging)?;
        if std::fs::hard_link(&dst, &to).is_err() {
            std::fs::copy(&dst, &to).map_err(|e| err(&to, &e))?;
        }
    }
    Ok(digest)
}

/// Gives the private file `new` the rights that a file made in the directory `dir`, itself made a moment ago, has; none to
/// write it when it's `kept`. (Not on Windows, where a read-only file cannot be deleted: `lake clean` must.)
fn open_to_others(new: &New, dir: Option<&Path>, kept: bool) -> std::io::Result<()> {
    #[cfg(unix)]
    if let Some(dir) = dir {
        use std::os::unix::fs::PermissionsExt as _;
        let most = if kept { 0o444 } else { 0o666 };
        let mode = std::fs::metadata(dir)?.permissions().mode() & most;
        new.set_permissions(std::fs::Permissions::from_mode(mode))?;
    }
    let _ = (new, dir, kept);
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
/// files (its Lake files, the raw pack of a package the object holds modules of, or its
/// `.olean` files) in a staging directory of `.lake/slean-cdn.<pid>`, which Lake never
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
/// holds, which killed builds left (a raw pack of gigabytes in each), are removed.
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

/// spec 035 FR21: prepares the install of `object` (fetched for `entry`) and its Lake files
/// (`<package>/lib/lean/...`, `<package>/ir/...`, DEC-4) into the packages of `ws`, in its `.lake` ([`Staged`]), nothing
/// Lake reads changed
/// until it is committed: with [`Mode::Pack`] the object made raw as the package pack of the
/// packages it holds modules of while the Lake files are unpacked; with [`Mode::Hydrate`], each
/// module whose trace the Lake files hold gets its `.olean` files beside it.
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
        object.parent(),
        || Ok(object.to_path_buf()),
        || {
            lake_files
                .map(Path::to_path_buf)
                .ok_or_else(|| format!("{}: no Lake files", entry.project))
        },
    )
}

/// spec 035 FR21: [`stage`] of `entry`'s object and Lake files fetched with `fetcher`, both
/// downloads at once (each reused when a verified copy is in the cache), each staged once it is
/// verified: with [`Mode::Pack`] the Lake files are unpacked while the object still downloads.
/// Nothing is staged from a download not verified, and nothing is in place before the [`Staged`]
/// is committed, so that a failed download installs nothing (a trace without its module would
/// claim it built).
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
        Some(&fetcher.cache),
        || fetcher.fetch(entry),
        || {
            fetcher
                .fetch_lake_files(entry)?
                .ok_or_else(|| format!("{}: no Lake files in the index", entry.project))
        },
    )
}

/// [`stage`] of the object and Lake files `object` and `lake_files` give, on a thread each, each staged
/// as soon as it is given; with [`Mode::Hydrate`] the modules' `.olean` files go beside their traces after that.
fn stage_from(
    entry: &Entry,
    ws: &Workspace,
    mode: Mode,
    cache: Option<&Path>,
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
    let stagings: Vec<&Path> = holders.iter().map(|&i| targets[i].1.as_path()).collect();
    // spec 035 FR23: an object holding its Lake files installs as a package pack on its own.
    if mode == Mode::Pack && entry.lake_files_in_pack {
        // FR24: with no local build, the raw pack an earlier install made, from the cache (the
        // object neither fetched nor decoded again); else the object made raw, kept for the next.
        let fresh = local_builds(packages).is_empty();
        let kept = cache
            .filter(|_| fresh)
            .zip(slean_base::Cache::Cdn.key().ok());
        let kept = kept.map(|(cache, key)| KeptRaw::of(cache, entry, key));
        if !kept.as_ref().is_some_and(|k| k.link(&stagings)) {
            let digest = stage_pack(&object()?, entry, &stagings, kept.is_some())?;
            if let Some((kept, digest)) = kept.zip(digest) {
                kept.keep(stagings[0], &digest);
            }
        }
        let (modules, files) = lake_files_from_pack(packages, &targets, &stagings)?;
        staged.pack = holders.first().map(|&i| packages[i].lib.join(PACK_FILE));
        staged.modules = modules;
        for (d, n) in staged.dirs.iter_mut().zip(files) {
            d.files = n;
        }
        return Ok(staged);
    }
    let targets = &targets;
    let unpacked = staged.root.join("object.raw");
    // The Lake files are staged beside the object's decoding.
    let (lake, placed) = both(
        move || -> Result<_, String> {
            let mut lake = unpack_lake_files(&lake_files()?, targets, mode)?;
            // The `.ilean` files encoded here, while the object is decoded; none for a
            // file a local build left in the build directory itself (a local build wins).
            let local = local_builds(packages);
            let mut ileans = std::mem::take(&mut lake.ileans);
            ileans.retain(|(key, _, _)| unbuilt(key, &local));
            Ok((lake, crate::ilean::encode_prepared(ileans)))
        },
        || {
            let object = object()?;
            if mode == Mode::Pack {
                return stage_pack(&object, entry, &stagings, false).map(|_| None);
            }
            let made = unpacked.parent().map_or(Ok(()), std::fs::create_dir_all);
            made.map_err(|e| format!("{}: {e}", unpacked.display()))?;
            // (its file goes at the end of this, or with the rest on Windows, which removes no mapped one)
            let (raw, _new) = raw_of(&object, entry, &unpacked, false)?;
            let pack = crate::raw::Pack::open(std::sync::Arc::new(raw));
            pack.map(Some)
                .map_err(|e| format!("{}: {e}", object.display()))
        },
    );
    let (lake, pack) = (lake?, placed?);
    let (
        Unpacked {
            modules,
            mut files,
            mut records,
            ileans: _,
            traced,
        },
        ilean_section,
    ) = lake;
    if let Some(pack) = pack {
        write_modules(&pack, &traced, targets, &mut files)
            .map_err(|e| format!("{}: {e}", entry.project))?;
    } else {
        staged.pack = holders.first().map(|&i| packages[i].lib.join(PACK_FILE));
        // spec 017 DEC-10: Lake's records into the pack's slot, but none for a file Lake left in
        // the build directory itself (a local build wins).
        let local = local_builds(packages);
        records.retain(|key, _| unbuilt(key, &local));
        if let Some(&first) = stagings.first() {
            let pack = first.join(LEAN_LIB).join(PACK_FILE);
            // The `Ilean` section first: `LakeTraces` comes after it.
            let rows = crate::ilean::open(&ilean_section).map_or(0, |s| s.keys().count() as u64);
            crate::lake_traces::fill_slot(
                &pack,
                crate::format::SectionKind::Ilean,
                &ilean_section,
                rows,
            )?;
            crate::lake_traces::fill_pack(&pack, &records)?;
        }
    }
    staged.modules = modules;
    for (d, n) in staged.dirs.iter_mut().zip(files) {
        d.files = n;
    }
    Ok(staged)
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

/// What [`unpack_lake_files`] unpacked: the modules whose traces it holds, how many files went to
/// each target, and, for a package pack, Lake's records (keyed by package: [`crate::lake_traces`]).
struct Unpacked {
    modules: usize,
    files: Vec<usize>,
    records: crate::lake_traces::Records,
    /// For a package pack, each module's `.ilean`, parsed as it was read (spec 017 FR62).
    ileans: Vec<(String, Vec<u8>, crate::ilean::Prepared)>,
    /// For loose files, the modules with a trace, each by its path in `lib/lean` without the extension, and which
    /// target that is in.
    traced: std::collections::HashMap<String, usize>,
}

/// One file of the Lake files.
enum Job {
    /// An archive entry's bytes, its modification time and mode (as tar's own unpack sets them).
    Write {
        to: PathBuf,
        bytes: Vec<u8>,
        mtime: Option<u64>,
        mode: Option<u32>,
    },
    /// A module's `.ilean` for the package pack's `Ilean` section, which is parsed ([`crate::ilean::prepare`]).
    Ilean { key: String, bytes: Vec<u8> },
}

impl Job {
    fn run(&self) -> Result<Option<crate::ilean::Prepared>, String> {
        let err = |p: &Path, e: &dyn std::fmt::Display| format!("{}: {e}", p.display());
        match self {
            Job::Ilean { bytes, .. } => Ok(Some(crate::ilean::prepare(bytes))),
            Job::Write {
                to,
                bytes,
                mtime,
                mode,
            } => {
                use std::io::Write as _;
                let mut f = std::fs::File::create(to).map_err(|e| err(to, &e))?;
                f.write_all(bytes).map_err(|e| err(to, &e))?;
                if let &Some(m) = mtime {
                    let t = std::time::UNIX_EPOCH + std::time::Duration::from_secs(m);
                    f.set_modified(t).map_err(|e| err(to, &e))?;
                }
                if let &Some(mode) = mode {
                    #[cfg(unix)]
                    let perms = {
                        use std::os::unix::fs::PermissionsExt as _;
                        std::fs::Permissions::from_mode(mode & 0o777)
                    };
                    #[cfg(not(unix))]
                    let perms = {
                        let mut p = f.metadata().map_err(|e| err(to, &e))?.permissions();
                        p.set_readonly(mode & 0o200 == 0);
                        p
                    };
                    f.set_permissions(perms).map_err(|e| err(to, &e))?;
                }
                Ok(None)
            }
        }
    }
}

/// The bytes of a block of the Lake files: so much of them is read at once, and written by whoever is free.
const BLOCK: usize = 1 << 20;

/// What becomes of a block's files: each `.ilean`, parsed, or the first error.
type Written = Result<Vec<(String, Vec<u8>, crate::ilean::Prepared)>, String>;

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
/// are written by whoever is free (a Mathlib install's 91 173 files), who parses its `.ilean` files, too: with a package pack that's most of the work. No more
/// blocks are read and not written than there are threads to write them.
fn unpack_lake_files(
    lake_files: &Path,
    targets: &[(String, PathBuf)],
    mode: Mode,
) -> Result<Unpacked, String> {
    unpack_by_blocks(lake_files, targets, mode, BLOCK)
}

/// [`unpack_lake_files`], in blocks of `size` bytes.
fn unpack_by_blocks(
    lake_files: &Path,
    targets: &[(String, PathBuf)],
    mode: Mode,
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
        records: crate::lake_traces::Records::new(),
        ileans: Vec::new(),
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
                if mode == Mode::Hydrate {
                    out.traced.insert(stem.to_string(), t);
                }
            }
            // spec 017 FR63 (DEC-10 slice 3): with the package pack, no module's C (nor its
            // hash): a target that compiles C has its modules' C compiled.
            if mode == Mode::Pack && is_c(rel) {
                continue;
            }
            let mut bytes = Vec::with_capacity(e.size() as usize);
            e.read_to_end(&mut bytes).map_err(|e| err(&to, &e))?;
            let (mtime, bits) = (e.header().mtime().ok(), e.header().mode().ok());
            held += bytes.len();
            // spec 017 DEC-10: with the package pack (no `.olean` files), each module's
            // `.ilean` goes to the pack's `Ilean` (FR62), and its trace and its artifacts'
            // hashes to its `LakeTraces` (FR60), not files of their own.
            if mode == Mode::Pack && Part::Ilean.is(rel.as_ref()) {
                let key = format!("{pkg}/{rel}");
                block.push(Job::Ilean { key, bytes });
                continue;
            }
            if mode == Mode::Pack && crate::lake_traces::is_record_path(rel) {
                out.records.insert(
                    format!("{pkg}/{rel}"),
                    crate::lake_traces::Record {
                        data: bytes,
                        mtime: (mtime.map_or(0, |m| m as i64), 0),
                    },
                );
                continue;
            }
            block.push(Job::Write {
                to,
                bytes,
                mtime,
                mode: bits,
            });
            out.files[t] += 1;
        }
        Ok(Some(block))
    };
    let write = |block: Vec<Job>| -> Written {
        let mut ileans = vec![];
        for job in block {
            let prepared = job.run()?;
            if let (Job::Ilean { key, bytes }, Some(prepared)) = (job, prepared) {
                ileans.push((key, bytes, prepared));
            }
        }
        Ok(ileans)
    };
    let mut ahead = Read::default();
    // (in the archive's order, and so is the error that comes out)
    let fetch = |out: &mut Unpacked, ahead: &mut Read| -> Result<bool, String> {
        let first = ahead.0.pop_front();
        let is_one = first.is_some();
        out.ileans.extend(first.map_or(Ok(vec![]), Later::get)?);
        Ok(is_one)
    };
    while let Some(block) = read(&mut out)? {
        let written = later(Kind::default(), move || write(block));
        ahead.0.push_back(written);
        // (a block more than there are threads to write them would only lie there)
        if ahead.0.len() >= slean_base::concurrency::budget() {
            fetch(&mut out, &mut ahead)?;
        }
    }
    while fetch(&mut out, &mut ahead)? {}
    Ok(out)
}

/// Whether the file `rel` of a build directory is a module's C, or its hash.
fn is_c(rel: &str) -> bool {
    Part::C.is(rel.strip_suffix(".hash").unwrap_or(rel).as_ref())
}

/// Whether the file `rel` of a build directory is what Lake gave a run of `lean` or `leanir`. No install writes one (an
/// object of before Dec 2026 holds them): beside a pack it would say that stock Lake has run `lean` there since
/// ([`crate::held::own_by`]).
fn is_setup(rel: &str) -> bool {
    Part::Setup.is(rel.as_ref()) || Part::IrSetup.is(rel.as_ref())
}

/// spec 035 FR23: the raw package pack `raw` holding `files`, the Lake files of its modules
/// (each `<package>/<path in its build directory>` and its bytes, as the publisher collects them
/// for the Lake files asset), in sections of its own, last (spec 017 DEC-10, outside its content
/// id): each `.ilean` in its `Ilean` section (FR62), every other file in its `LakeTraces` (FR60:
/// the traces and hashes, and the few other files Lake wrote, which an install writes out), but no
/// module's C nor its hash (FR63). Laid out as a pack's writer lays it out, so that the compact
/// encoding takes it.
pub fn with_lake_files(
    raw: &[u8],
    files: impl IntoIterator<Item = (String, Vec<u8>)>,
) -> Result<Vec<u8>, String> {
    use crate::format::SectionKind;
    let mut ileans = std::collections::BTreeMap::new();
    let mut records = crate::lake_traces::Records::new();
    for (key, data) in files {
        let rel = key.split_once('/').map_or("", |(_, rel)| rel);
        if is_c(rel) {
            continue;
        }
        if Part::Ilean.is(rel.as_ref()) {
            ileans.insert(key, data);
            continue;
        }
        records.insert(
            key,
            crate::lake_traces::Record {
                data,
                mtime: (0, 0),
            },
        );
    }
    let ilean = crate::ilean::encode(&ileans);
    let ilean_rows = crate::ilean::open(&ilean).map_or(0, |s| s.keys().count() as u64);
    let traces = crate::lake_traces::encode(&records);
    with_trailing(
        raw,
        &[
            (SectionKind::Ilean, ilean_rows, &ilean),
            (SectionKind::LakeTraces, records.len() as u64, &traces),
        ],
    )
}

/// The raw pack `raw` with `trailing` (each section's kind, rows and bytes) as its last sections,
/// in place of the trailing sections it had (spec 017 DEC-10: outside its content id), laid out
/// as a pack's writer lays it out, so that the compact encoding takes it.
pub(crate) fn with_trailing(
    raw: &[u8],
    trailing: &[(crate::format::SectionKind, u64, &[u8])],
) -> Result<Vec<u8>, String> {
    use crate::format::Codec;
    let pack =
        crate::raw::Pack::of_bytes(raw.to_vec()).map_err(|e| format!("not a raw pack: {e}"))?;
    let bytes = pack.bytes();
    let mut placed: Vec<crate::write::Placed<'_>> = pack
        .sections
        .iter()
        .filter(|s| !crate::lake_traces::TRAILING.contains(&s.kind))
        .map(|s| crate::write::Placed {
            kind: s.kind,
            level: s.level,
            codec: Codec::Raw,
            rows: s.rows,
            logical: s.logical,
            id: s.id,
            bytes: &bytes[s.range.clone()],
        })
        .collect();
    for &(kind, rows, b) in trailing {
        placed.push(crate::write::Placed {
            kind,
            level: 0,
            codec: Codec::Raw,
            rows,
            logical: b.len() as u64,
            id: crate::write::section_id(b),
            bytes: b,
        });
    }
    Ok(crate::write::container(
        pack.profile,
        Codec::Raw,
        &pack.toolchain,
        &pack.content_id,
        &placed,
    ))
}

/// spec 035 FR23: the Lake files the package pack staged in `stagings`' first holds ([`with_lake_files`]),
/// made what installing the Lake files asset as a package pack makes them: each record that is not
/// a trace or a hash (nor a setup file) written out where Lake wrote it, in `targets` (the pack keeps
/// it, which nothing reads: only traces and hashes are served from a pack), and, only when a local
/// build left files in the build directory itself, no record nor `.ilean` kept for those (a local
/// build wins: the pack filled again, never one [`KeptRaw::link`] linked). Returns how many modules it
/// holds the traces of and how many files went to each target.
fn lake_files_from_pack(
    packages: &[&Layout],
    targets: &[(String, PathBuf)],
    stagings: &[&Path],
) -> Result<(usize, Vec<usize>), String> {
    let err = |p: &Path, e: &dyn std::fmt::Display| format!("{}: {e}", p.display());
    let mut files = vec![0; targets.len()];
    let Some(first) = stagings.first() else {
        return Ok((0, files));
    };
    let pack = first.join(LEAN_LIB).join(PACK_FILE);
    let mut records = crate::lake_traces::read_pack(&pack)
        .ok_or_else(|| err(&pack, &"the object holds no Lake files (spec 035 FR23)"))?;
    let local = local_builds(packages);
    let mut modules = 0;
    let mut changed = false;
    let mut made = std::collections::HashSet::new();
    let keys: Vec<String> = records.keys().cloned().collect();
    for key in &keys {
        placed(key).map_err(|e| err(&pack, &e))?;
    }
    for key in keys {
        let (pkg, rel) = placed(&key)?;
        // A package the workspace does not have: nothing of it is installed.
        let Some(t) = targets.iter().position(|(n, _)| n == pkg) else {
            continue;
        };
        if matches!(
            rel.strip_prefix("lib/lean/").and_then(Part::split),
            Some((_, Part::Trace))
        ) {
            modules += 1;
        }
        if !unbuilt(&key, &local) {
            records.remove(&key);
            changed = true;
            continue;
        }
        if crate::lake_traces::is_record_path(rel) || is_setup(rel) {
            continue;
        }
        let r = &records[&key];
        let to = targets[t].1.join(rel);
        if let Some(parent) = to.parent()
            && made.insert(parent.to_path_buf())
        {
            std::fs::create_dir_all(parent).map_err(|e| err(parent, &e))?;
        }
        std::fs::write(&to, &r.data).map_err(|e| err(&to, &e))?;
        let at = std::time::UNIX_EPOCH
            + std::time::Duration::new(u64::try_from(r.mtime.0).unwrap_or(0), r.mtime.1);
        std::fs::File::options()
            .write(true)
            .open(&to)
            .and_then(|f| f.set_modified(at))
            .map_err(|e| err(&to, &e))?;
        files[t] += 1;
    }
    if !local.is_empty()
        && let Some(section) =
            crate::lake_traces::read_slot(&pack, crate::format::SectionKind::Ilean)
        && let Some(s) = crate::ilean::open(&section)
        && s.keys().any(|k| !unbuilt(k, &local))
    {
        let kept: std::collections::BTreeMap<String, Vec<u8>> = s
            .keys()
            .filter(|k| unbuilt(k, &local))
            .filter_map(|k| Some((k.to_string(), s.get(k)?)))
            .collect();
        let bytes = crate::ilean::encode(&kept);
        crate::lake_traces::fill_slot(
            &pack,
            crate::format::SectionKind::Ilean,
            &bytes,
            kept.len() as u64,
        )?;
        // (Filling `Ilean` empties the `LakeTraces` after it.)
        changed = true;
    }
    if changed {
        crate::lake_traces::fill_pack(&pack, &records)?;
    }
    Ok((modules, files))
}

/// spec 035 FR24: the raw package pack that an install made of an object, kept in the cache beside it:
/// `<digest>.raw.slean`. It's believed by its seal alone (spec 003 FR14), which says that this user's slean made it of
/// that object, and what it holds: Lake's records too, which its content id leaves out.
struct KeptRaw {
    at: PathBuf,
    of: Source,
    key: seal::Key,
}

impl KeptRaw {
    /// The one of `entry`'s object in `cache`.
    fn of(cache: &Path, entry: &Entry, key: seal::Key) -> KeptRaw {
        KeptRaw {
            at: cache.join(Part::Slean.name(&format!("{}.raw", entry.digest))),
            of: Source::object(&entry.digest, &entry.content_id),
            key,
        }
    }

    /// Links it as [`PACK_FILE`] into the staging directories of `holders`, the first from the
    /// cache and the others from the first, as [`stage_pack`] links them; false (nothing linked) when
    /// none is kept, it isn't what its seal says, or the cache is on another file system than the workspace. All of it is
    /// read for that: a link is a change to a file, so that its version says nothing afterwards.
    fn link(&self, holders: &[&Path]) -> bool {
        let lib_of = |staging: &Path| {
            let lib = staging.join(LEAN_LIB);
            std::fs::create_dir_all(&lib)
                .ok()
                .map(|()| lib.join(PACK_FILE))
        };
        let Some(dst) = holders.first().and_then(|first| lib_of(first)) else {
            return false;
        };
        let Ok(kept) = file::open(&self.at) else {
            return false;
        };
        let read = seal::read(
            &self.key,
            &self.at,
            &kept,
            std::slice::from_ref(self.of.line()),
        );
        // (the file that was read, and no other that came to its place meanwhile)
        let linked = read.is_ok()
            && std::fs::hard_link(&self.at, &dst).is_ok()
            && file::open(&dst).is_ok_and(|f| f.place() == kept.place());
        if !linked {
            let _ = std::fs::remove_file(&dst);
            return false;
        }
        slean_base::cache::mark_used(&self.at);
        holders[1..].iter().all(|staging| {
            lib_of(staging).is_some_and(|to| {
                std::fs::hard_link(&dst, &to).is_ok() || std::fs::copy(&dst, &to).is_ok()
            })
        })
    }

    /// Keeps the raw package pack that [`stage_pack`] has just made in the staging directory `first`, of the digest
    /// `digest`, in the place of one that isn't what its seal says: a link to it, put there whole. The workspaces linking
    /// it share its one copy (a package pack is never written once installed). Nothing when the cache is on another file
    /// system. (The seal notes no version of it: it isn't on the disk yet, and would be another after a link anyway.)
    fn keep(&self, first: &Path, digest: &Digest) {
        let pack = first.join(LEAN_LIB).join(PACK_FILE);
        if replace_with(&self.at, |part| std::fs::hard_link(&pack, part)).is_ok() {
            let said = [seal::holds(digest), self.of.line().clone()];
            let _ = seal::seal(&self.key, &self.at, &said);
        }
    }
}

/// The packages whose build directory a local build wrote into (it is not empty), and whose files are read.
fn local_builds<'a>(packages: &[&'a Layout]) -> Vec<&'a Layout> {
    let built = |build: &Path| std::fs::read_dir(build).is_ok_and(|mut rd| rd.next().is_some());
    let packages = packages.iter().copied();
    packages
        .filter(|p| built(&p.build) && !outdated(&p.build))
        .collect()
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

/// Whether the file `key` (`<package>/<path in its build directory>`) is not in the build
/// directory of a package of `local` ([`local_builds`]), whose files win.
fn unbuilt(key: &str, local: &[&Layout]) -> bool {
    key.split_once('/').is_none_or(|(pkg, rel)| {
        local
            .iter()
            .find(|p| p.key() == pkg)
            .is_none_or(|p| p.build.join(rel).symlink_metadata().is_err())
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The `.ilean` of `Dep` the package pack in the build (or staging) directory `dir` holds
    /// (spec 017 FR62).
    fn ilean_of(dir: &Path) -> Option<Vec<u8>> {
        let pack = dir.join("lib/lean").join(PACK_FILE);
        let section = crate::lake_traces::read_slot(&pack, crate::format::SectionKind::Ilean)?;
        crate::ilean::decode_one(&section, "dep/lib/lean/Dep.ilean")
    }

    /// Whether the package pack in the build (or staging) directory `dir` holds the record `rel`
    /// of package `dep` (spec 017 DEC-10), and `dir` no file of its own for it.
    fn traced(dir: &Path, rel: &str) -> bool {
        let pack = dir.join("lib/lean").join(PACK_FILE);
        crate::lake_traces::read_pack(&pack).is_some_and(|r| r.contains_key(&format!("dep/{rel}")))
            && !dir.join(rel).exists()
    }

    /// A compact package pack (no modules) and its content id, standing for an object.
    fn compact_object() -> (Vec<u8>, String) {
        use crate::format::{Profile, Ref, value_kind};
        let mut v = crate::tables::ValueTable::default();
        let a = v
            .intern(value_kind::CTOR, 0, &[Ref::Scalar(1), Ref::Scalar(2)], &[])
            .unwrap();
        v.intern(value_kind::ARRAY, 0, &[Ref::Value(a)], &[3; 9])
            .unwrap();
        let sections: Vec<crate::write::Section> = crate::write::value_sections(&v)
            .unwrap()
            .into_iter()
            .collect();
        let raw = crate::write::to_bytes(Profile::Package, "lean v4.36.0", &sections).0;
        let id = hex(&raw[48..64]);
        let pack = crate::raw::Pack::of_bytes(raw).unwrap();
        (crate::compact::encode(&pack, 3).unwrap(), id)
    }

    /// What names the object `bytes`.
    fn digest_of(bytes: &[u8]) -> String {
        hex(&slean_base::hash::digest(bytes))
    }

    /// The project `dep`'s object in `d`'s cache, which holds its Lake files, and its entry.
    fn object_with_its_lake_files(d: &Path) -> (PathBuf, Entry) {
        let (compact, id) = compact_object();
        let raw = crate::compact::decode_owned(compact).unwrap();
        let held = with_lake_files(
            &raw,
            [
                ("dep/lib/lean/Dep.trace", &b"{}"[..]),
                ("dep/lib/lean/Dep.ilean", b"i"),
                ("dep/lib/lean/Dep.trace.nobuild", b"{}"),
            ]
            .map(|(k, v)| (k.to_string(), v.to_vec())),
        )
        .unwrap();
        let pack = crate::raw::Pack::of_bytes(held).unwrap();
        let compact = crate::compact::encode(&pack, 3).unwrap();
        let entry = Entry {
            project: "dep".into(),
            digest: digest_of(&compact),
            size: compact.len() as u64,
            content_id: id,
            roots: vec![],
            modules: vec!["Dep".into()],
            modules_asset: None,
            lake_files: None,
            lake_files_in_pack: true,
            files: None,
            packages: vec![PackageRev {
                name: "dep".into(),
                rev: "abc".into(),
            }],
        };
        let cache = d.join("cache");
        std::fs::create_dir_all(&cache).unwrap();
        let object = cache.join(entry.file_name());
        std::fs::write(&object, &compact).unwrap();
        (object, entry)
    }

    /// The workspace `name` in `d`, which requires `dep`, and where an install puts `dep`'s pack.
    fn workspace(d: &Path, name: &str) -> (PathBuf, PathBuf) {
        let ws = d.join(name);
        std::fs::create_dir_all(&ws).unwrap();
        std::fs::write(
            ws.join("lake-manifest.json"),
            r#"{"name": "root", "packages": [{"name": "dep", "type": "git", "rev": "abc"}]}"#,
        )
        .unwrap();
        let ws = ws.canonicalize().unwrap();
        let pack = ws.join(".lake/packages/dep/.lake/build/lib/lean");
        (ws, pack.join(PACK_FILE))
    }

    /// Lake files holding `dep`'s module `Dep`: its trace and `.ilean`.
    fn lake_files(d: &Path) -> PathBuf {
        let mut tar = tar::Builder::new(Vec::new());
        for (path, bytes) in [
            ("dep/lib/lean/Dep.trace", &b"{}"[..]),
            ("dep/lib/lean/Dep.ilean", b"i"),
            ("dep/ir/Dep.c", b"c"),
            ("dep/ir/Dep.c.hash", b"1"),
        ] {
            let mut h = tar::Header::new_gnu();
            h.set_size(bytes.len() as u64);
            h.set_mode(0o644);
            h.set_cksum();
            tar.append_data(&mut h, path, bytes).unwrap();
        }
        let lake = d.join("lake.tar.zst");
        std::fs::write(
            &lake,
            zstd::encode_all(&tar.into_inner().unwrap()[..], 1).unwrap(),
        )
        .unwrap();
        lake
    }

    /// spec 010 FR116: what the Lake files are unpacked to is the same whatever is read at once, down to one file: each file's bytes, the records and
    /// the `.ilean` files, in the archive's order, also where a block has nothing to write; and an error of a file that can't be written comes out.
    #[test]
    fn the_lake_files_are_unpacked_block_by_block() {
        let d = std::env::temp_dir().join(format!("slean-cdn-blocks-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        let mut tar = tar::Builder::new(Vec::new());
        let mut wanted = vec![];
        for m in 0..40 {
            for (rel, bytes) in [
                (format!("lib/lean/M{m}.trace"), format!("{{\"m\": {m}}}")),
                (format!("lib/lean/M{m}.ilean"), format!("ilean {m}")),
                (format!("ir/M{m}.c"), "c".repeat(m)),
                (format!("lib/lean/M{m}.other"), "x".repeat(m * 7 % 50)),
            ] {
                let mut h = tar::Header::new_gnu();
                h.set_size(bytes.len() as u64);
                h.set_mode(0o644);
                h.set_cksum();
                let path = format!("dep/{rel}");
                tar.append_data(&mut h, path, bytes.as_bytes()).unwrap();
                wanted.push((rel, bytes));
            }
        }
        let lake = d.join("lake.tar.zst");
        let tar = tar.into_inner().unwrap();
        std::fs::write(&lake, zstd::encode_all(&tar[..], 1).unwrap()).unwrap();
        let unpacked = |mode: Mode, size: usize| -> (Vec<String>, Unpacked) {
            let to = d.join(format!("{}-{size}", mode == Mode::Pack));
            let out = unpack_by_blocks(&lake, &[("dep".into(), to.clone())], mode, size).unwrap();
            let there = |(rel, bytes): &(String, String)| {
                (std::fs::read(to.join(rel)).ok()? == bytes.as_bytes()).then(|| rel.clone())
            };
            (wanted.iter().filter_map(there).collect(), out)
        };
        for size in [1, 100, BLOCK] {
            let (files, out) = unpacked(Mode::Hydrate, size);
            assert_eq!((files.len(), out.files[0], out.modules), (160, 160, 40));
            let (files, out) = unpacked(Mode::Pack, size);
            assert!(files.iter().all(|f| f.ends_with(".other")), "{files:?}");
            assert_eq!((files.len(), out.files[0], out.modules), (40, 40, 40));
            assert_eq!(out.records.len(), 40);
            let ileans = out
                .ileans
                .iter()
                .map(|(key, bytes, _)| (key.clone(), bytes.clone()));
            let all = (0..40).map(|m| {
                let bytes = format!("ilean {m}").into_bytes();
                (format!("dep/lib/lean/M{m}.ilean"), bytes)
            });
            assert!(ileans.eq(all));
        }
        let to = d.join("in-the-way");
        std::fs::create_dir_all(to.join("lib/lean/M7.other")).unwrap();
        for size in [1, BLOCK] {
            let to = [("dep".to_string(), to.clone())];
            let wrong = unpack_by_blocks(&lake, &to, Mode::Hydrate, size)
                .err()
                .unwrap();
            assert!(wrong.contains("M7.other"), "{wrong}");
        }
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 FR22, spec 017 FR45: with [`Mode::Pack`], an object becomes the package pack of
    /// every dependency it pins, `lib/lean/cdn.package.slean`, made raw in the first and linked
    /// into the others (the cache's compact copy kept as it is), its Lake files go where Lake wrote
    /// them but its modules' C (FR63), and no `.olean` file is written; an object that is not the content id its entry names is
    /// refused.
    #[test]
    fn objects_install_as_a_package_pack_for_native_builds() {
        let d = std::env::temp_dir().join(format!("slean-cdn-pack-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let ws = d.join("ws");
        std::fs::create_dir_all(&ws).unwrap();
        std::fs::write(
            ws.join("lake-manifest.json"),
            r#"{"name": "root", "packages": [{"name": "dep", "type": "git", "rev": "abc"}, {"name": "dep2", "type": "git", "rev": "def"}, {"name": "other", "type": "git", "rev": "ghi"}]}"#,
        )
        .unwrap();
        let (compact, id) = compact_object();
        let object = d.join("object.slean");
        std::fs::write(&object, &compact).unwrap();
        let lake = lake_files(&d);
        let mut entry = Entry {
            project: "dep".into(),
            digest: digest_of(&compact),
            size: compact.len() as u64,
            content_id: id,
            roots: vec![],
            modules: vec!["Dep".into()],
            modules_asset: None,
            lake_files: None,
            lake_files_in_pack: false,
            files: None,
            packages: vec![
                PackageRev {
                    name: "dep".into(),
                    rev: "abc".into(),
                },
                PackageRev {
                    name: "dep2".into(),
                    rev: "def".into(),
                },
            ],
        };
        let packages = expected(&ws).unwrap();
        let done = install(&object, &entry, Some(&lake), &packages, Mode::Pack).unwrap();
        let pkgs = ws.canonicalize().unwrap().join(".lake/packages");
        let lib = pkgs.join("dep/.lake/build/lib/lean");
        assert_eq!(done.pack.as_deref(), Some(lib.join(PACK_FILE).as_path()));
        let raw = std::fs::read(lib.join(PACK_FILE)).unwrap();
        assert!(crate::raw::is_pack(&raw) && !crate::compact::is_compact(&raw));
        assert_eq!(std::fs::read(&object).unwrap(), compact, "the cache's copy");
        assert_eq!(
            ilean_of(&pkgs.join("dep/.lake/build")).as_deref(),
            Some(&b"i"[..])
        );
        assert!(traced(&pkgs.join("dep/.lake/build"), "lib/lean/Dep.trace"));
        // spec 017 FR63: no module's C, nor its hash.
        assert!(!pkgs.join("dep/.lake/build/ir/Dep.c").exists(), "no C");
        assert!(!traced(&pkgs.join("dep/.lake/build"), "ir/Dep.c.hash"));
        assert!(!lib.join("Dep.olean").exists(), "no `.olean` file");
        assert_eq!((done.modules, done.written), (1, 0));
        // Every pinned package holds it too, so that `lake env lean` finds its modules by the
        // search path's per-directory rule; a package the object does not hold has none.
        let dep2 = pkgs.join("dep2/.lake/build/lib/lean").join(PACK_FILE);
        assert_eq!(std::fs::read(&dep2).unwrap(), raw);
        assert!(
            !pkgs
                .join("other/.lake/build/lib/lean")
                .join(PACK_FILE)
                .exists()
        );
        // Another content id than the entry's is refused.
        entry.content_id = "1".repeat(32);
        let e = install(&object, &entry, Some(&lake), &packages, Mode::Pack).unwrap_err();
        assert!(e.contains("the index names"), "{e}");
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 035 FR23: an object whose package pack holds its Lake files installs as a package
    /// pack on its own, the Lake files asset never read: the publisher puts each `.ilean` in the
    /// pack's `Ilean`, the other files in its `LakeTraces` but the modules' C and its hash; the
    /// install keeps the traces and hashes there, writes the other files out where Lake wrote them
    /// (a record of a build that `--no-build` ended, with the time the asset gives its files), and keeps neither a record nor an
    /// `.ilean` for a file a local build left in the build directory.
    #[test]
    fn an_object_holding_its_lake_files_installs_alone() {
        let d = std::env::temp_dir().join(format!("slean-cdn-inpack-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        let (compact, id) = compact_object();
        let raw = crate::compact::decode_owned(compact).unwrap();
        let held = with_lake_files(
            &raw,
            [
                ("dep/lib/lean/Dep.trace", &b"{}"[..]),
                ("dep/lib/lean/Dep.olean.hash", b"7"),
                ("dep/lib/lean/Dep.ilean", b"i"),
                ("dep/lib/lean/Dep/Sub.trace", b"{}"),
                ("dep/lib/lean/Dep/Sub.ilean", b"s"),
                ("dep/ir/Dep.c", b"c"),
                ("dep/ir/Dep.c.hash", b"1"),
                ("dep/ir/Dep.setup.json", b"{\"name\":\"Dep\"}"),
                ("dep/lib/lean/Dep.trace.nobuild", b"{\"depHash\":\"0\"}"),
            ]
            .map(|(k, v)| (k.to_string(), v.to_vec())),
        )
        .unwrap();
        let held = std::sync::Arc::new(held);
        let pack = crate::raw::Pack::open(held.clone()).unwrap();
        assert_eq!(pack.content_id[..], raw[48..80], "the content id unchanged");
        let traces = pack
            .sections
            .iter()
            .find(|s| s.kind == crate::format::SectionKind::LakeTraces)
            .unwrap()
            .range
            .clone();
        let records = crate::lake_traces::decode(&held[traces]).unwrap();
        assert_eq!(
            records.keys().map(String::as_str).collect::<Vec<_>>(),
            [
                "dep/ir/Dep.setup.json",
                "dep/lib/lean/Dep.olean.hash",
                "dep/lib/lean/Dep.trace",
                "dep/lib/lean/Dep.trace.nobuild",
                "dep/lib/lean/Dep/Sub.trace"
            ],
            "no C nor its hash"
        );
        let compact = crate::compact::encode(&pack, 3).unwrap();
        let object = d.join("object.slean");
        std::fs::write(&object, &compact).unwrap();
        let entry = |id: &str| Entry {
            project: "dep".into(),
            digest: digest_of(&compact),
            size: compact.len() as u64,
            content_id: id.to_string(),
            roots: vec![],
            modules: vec!["Dep".into(), "Dep.Sub".into()],
            modules_asset: None,
            lake_files: None,
            lake_files_in_pack: true,
            files: None,
            packages: vec![PackageRev {
                name: "dep".into(),
                rev: "abc".into(),
            }],
        };
        let workspace = |name: &str| {
            let ws = d.join(name);
            std::fs::create_dir_all(&ws).unwrap();
            std::fs::write(
                ws.join("lake-manifest.json"),
                r#"{"name": "root", "packages": [{"name": "dep", "type": "git", "rev": "abc"}]}"#,
            )
            .unwrap();
            ws
        };
        // A fresh workspace.
        let ws = workspace("fresh");
        let done = install(
            &object,
            &entry(&id),
            None,
            &expected(&ws).unwrap(),
            Mode::Pack,
        )
        .unwrap();
        let build = ws
            .canonicalize()
            .unwrap()
            .join(".lake/packages/dep/.lake/build");
        assert_eq!(ilean_of(&build).as_deref(), Some(&b"i"[..]));
        assert!(traced(&build, "lib/lean/Dep.trace"));
        assert!(traced(&build, "lib/lean/Dep.olean.hash"));
        assert!(!traced(&build, "ir/Dep.c.hash") && !build.join("ir/Dep.c").exists());
        let other = build.join("lib/lean/Dep.trace.nobuild");
        assert_eq!(std::fs::read(&other).unwrap(), b"{\"depHash\":\"0\"}");
        assert_eq!(
            std::fs::metadata(&other).unwrap().modified().unwrap(),
            std::time::UNIX_EPOCH
        );
        assert!(
            crate::lake_traces::read_pack(&build.join("lib/lean").join(PACK_FILE))
                .unwrap()
                .contains_key("dep/lib/lean/Dep.trace.nobuild"),
            "written out, the pack unchanged (only traces and hashes are served from it)"
        );
        // spec 017 FR81: the module would be stock Lake's.
        assert!(!build.join("ir/Dep.setup.json").exists());
        assert_eq!((done.modules, done.written), (2, 1));
        // A workspace where a local build left `Dep/Sub`'s files: theirs win.
        let ws = workspace("local");
        let local = ws.join(".lake/packages/dep/.lake/build/lib/lean/Dep");
        std::fs::create_dir_all(&local).unwrap();
        std::fs::write(local.join("Sub.trace"), "{}").unwrap();
        std::fs::write(local.join("Sub.ilean"), "local").unwrap();
        install(
            &object,
            &entry(&id),
            None,
            &expected(&ws).unwrap(),
            Mode::Pack,
        )
        .unwrap();
        let build = ws
            .canonicalize()
            .unwrap()
            .join(".lake/packages/dep/.lake/build");
        let pack = build.join("lib/lean").join(PACK_FILE);
        let records = crate::lake_traces::read_pack(&pack).unwrap();
        assert!(records.contains_key("dep/lib/lean/Dep.trace"));
        assert!(!records.contains_key("dep/lib/lean/Dep/Sub.trace"));
        let section =
            crate::lake_traces::read_slot(&pack, crate::format::SectionKind::Ilean).unwrap();
        assert_eq!(
            crate::ilean::decode_one(&section, "dep/lib/lean/Dep.ilean").as_deref(),
            Some(&b"i"[..])
        );
        assert_eq!(
            crate::ilean::decode_one(&section, "dep/lib/lean/Dep/Sub.ilean"),
            None
        );
        // An object whose content id is not the entry's is refused, as any.
        let e = install(
            &object,
            &entry(&"1".repeat(32)),
            None,
            &expected(&ws).unwrap(),
            Mode::Pack,
        )
        .unwrap_err();
        assert!(e.contains("the index names"), "{e}");
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 035 FR24: the first install of an object holding its Lake files, with no local
    /// build, keeps the raw pack it made in the cache beside the object, read-only; the next such
    /// install links it (one copy for both workspaces) without reading the object, its other Lake
    /// files written out as before; an install with a local build decodes the object into a pack
    /// of its own, which it fills, the kept one untouched; a kept pack that is not the one the
    /// entry names is not linked.
    #[cfg(unix)]
    #[test]
    fn a_second_install_links_the_raw_pack_the_first_kept() {
        use std::os::unix::fs::MetadataExt as _;
        let d = std::env::temp_dir().join(format!("slean-cdn-rawkept-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let (object, entry) = object_with_its_lake_files(&d);
        let cache = object.parent().unwrap();
        let inode = |p: &Path| std::fs::metadata(p).unwrap().ino();
        let kept = cache.join(format!("{}.raw.slean", entry.digest));
        // The first: made raw, kept.
        let (one, of_one) = workspace(&d, "one");
        install(&object, &entry, None, &expected(&one).unwrap(), Mode::Pack).unwrap();
        assert_eq!(inode(&kept), inode(&of_one), "kept, a link");
        assert!(std::fs::metadata(&kept).unwrap().permissions().readonly());
        // The second: linked, the object not read (gone).
        std::fs::rename(&object, d.join("away.slean")).unwrap();
        let (two, of_two) = workspace(&d, "two");
        let done = install(&object, &entry, None, &expected(&two).unwrap(), Mode::Pack).unwrap();
        assert_eq!(inode(&kept), inode(&of_two), "linked");
        assert_eq!((done.modules, done.written), (1, 1));
        let build = two.join(".lake/packages/dep/.lake/build");
        assert_eq!(
            std::fs::read(build.join("lib/lean/Dep.trace.nobuild")).unwrap(),
            b"{}"
        );
        assert_eq!(ilean_of(&build).as_deref(), Some(&b"i"[..]));
        assert!(traced(&build, "lib/lean/Dep.trace"));
        // With a local build: a pack of its own, filled; the kept one untouched.
        std::fs::rename(d.join("away.slean"), &object).unwrap();
        let before = std::fs::read(&kept).unwrap();
        let (three, of_three) = workspace(&d, "three");
        let local = three.join(".lake/packages/dep/.lake/build/lib/lean");
        std::fs::create_dir_all(&local).unwrap();
        std::fs::write(local.join("Dep.trace"), "{}").unwrap();
        install(
            &object,
            &entry,
            None,
            &expected(&three).unwrap(),
            Mode::Pack,
        )
        .unwrap();
        assert_ne!(inode(&kept), inode(&of_three), "its own");
        assert!(
            !crate::lake_traces::read_pack(&of_three)
                .unwrap()
                .contains_key("dep/lib/lean/Dep.trace"),
            "the local build's trace wins"
        );
        assert_eq!(
            std::fs::read(&kept).unwrap(),
            before,
            "the kept pack untouched"
        );
        // A kept pack that is not the entry's is not linked.
        let mut other = entry.clone();
        other.content_id = "2".repeat(32);
        let (four, _) = workspace(&d, "four");
        let e = install(&object, &other, None, &expected(&four).unwrap(), Mode::Pack).unwrap_err();
        assert!(e.contains("the index names"), "{e}");
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 035 FR24, spec 003 FR14: a kept raw pack is linked only while it is what this user's slean made of the
    /// object: not with one of Lake's records in it changed, in place and with its time put back or in another file, nor
    /// without its seal, nor with one that another key made. The object is made raw again then, and that is kept. What
    /// somebody puts at its path before it's kept isn't sealed, and nobody else can write to it from the start.
    #[cfg(unix)]
    #[test]
    fn a_kept_raw_pack_is_believed_by_its_seal_alone() {
        use std::os::unix::fs::PermissionsExt as _;
        let d = std::env::temp_dir().join(format!("slean-cdn-forged-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let (object, entry) = object_with_its_lake_files(&d);
        let kept = object.with_file_name(format!("{}.raw.slean", entry.digest));
        let install_in = |name: &str| {
            let (ws, pack) = workspace(&d, name);
            install(&object, &entry, None, &expected(&ws).unwrap(), Mode::Pack).unwrap();
            std::fs::read(pack).unwrap()
        };
        let right = install_in("first");
        assert_eq!(std::fs::read(&kept).unwrap(), right);
        // The same but for a byte of Lake's records: its header, its directory and its content id are the right one's.
        let mut other = right.clone();
        let pack = crate::raw::Pack::of_bytes(right.clone()).unwrap();
        let of_lake =
            |s: &&crate::raw::SectionEntry| s.kind == crate::format::SectionKind::LakeTraces;
        other[pack.sections.iter().find(of_lake).unwrap().range.end - 1] ^= 1;
        let seal = seal::seal_path(&kept);
        let in_place = || {
            std::fs::set_permissions(&kept, std::fs::Permissions::from_mode(0o644)).unwrap();
            slean_test_env::store_over(&kept, &other);
        };
        let replaced = || {
            std::fs::write(d.join("other"), &other).unwrap();
            std::fs::rename(d.join("other"), &kept).unwrap();
        };
        let harms: [(&str, &dyn Fn()); 4] = [
            ("in-place", &in_place),
            ("replaced", &replaced),
            ("unsealed", &|| std::fs::remove_file(&seal).unwrap()),
            ("another-s-key", &|| {
                replaced();
                let of = Source::object(&entry.digest, &entry.content_id);
                let said = [
                    seal::holds(&slean_base::hash::digest(&other)),
                    of.line().clone(),
                ];
                seal::seal(&[9; 32], &kept, &said).unwrap();
            }),
        ];
        for (name, harm) in harms {
            harm();
            assert!(install_in(name) == right, "{name}");
            assert!(std::fs::read(&kept).unwrap() == right, "{name}: kept again");
        }
        let staged = |name: &str, kept: bool| {
            let staging = d.join(name);
            let digest = stage_pack(&object, &entry, &[&staging], kept).unwrap();
            let at = staging.join("lib/lean").join(PACK_FILE);
            let mode = |p: &Path| std::fs::metadata(p).unwrap().permissions().mode() & 0o777;
            std::fs::write(d.join("usual"), "").unwrap();
            let usual = mode(&d.join("usual"));
            assert_eq!(mode(&at), if kept { usual & 0o444 } else { usual });
            (staging, at, digest)
        };
        assert!(staged("not kept", false).2.is_none());
        let (staging, at, digest) = staged("kept", true);
        std::fs::write(d.join("other"), &other).unwrap();
        std::fs::rename(d.join("other"), &at).unwrap();
        let by = KeptRaw::of(
            kept.parent().unwrap(),
            &entry,
            slean_base::Cache::Cdn.key().unwrap(),
        );
        by.keep(&staging, &digest.unwrap());
        assert!(!by.link(&[&d.join("next")]));
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 035 FR21: a fetch and install downloads the object and its Lake files at once and
    /// installs both, each staged once verified (the Lake files unpacked while the object still
    /// downloads, then while the pack is made raw); nothing is installed when either download
    /// fails, so no trace claims a module whose pack is missing.
    #[test]
    fn fetch_install_overlaps_and_installs_nothing_half_fetched() {
        let d = std::env::temp_dir().join(format!("slean-cdn-fetchinst-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let (ws, release) = (d.join("ws"), d.join("release"));
        std::fs::create_dir_all(&ws).unwrap();
        std::fs::create_dir_all(&release).unwrap();
        std::fs::write(
            ws.join("lake-manifest.json"),
            r#"{"name": "root", "packages": [{"name": "dep", "type": "git", "rev": "abc"}]}"#,
        )
        .unwrap();
        let (compact, id) = compact_object();
        let object = d.join("object.slean");
        std::fs::write(&object, &compact).unwrap();
        let (size, digest) = crate::cdn::digest_file(&object).unwrap();
        let lake = lake_files(&d);
        let (lake_size, lake_digest) = crate::cdn::digest_file(&lake).unwrap();
        let mut entry = Entry {
            project: "dep".into(),
            digest,
            size,
            content_id: id,
            roots: vec![],
            modules: vec!["Dep".into()],
            modules_asset: None,
            lake_files: None,
            lake_files_in_pack: false,
            files: None,
            packages: vec![PackageRev {
                name: "dep".into(),
                rev: "abc".into(),
            }],
        };
        entry.lake_files = Some(crate::cdn::Asset {
            name: entry.lake_files_name(),
            size: lake_size,
            digest: lake_digest,
        });
        let fetcher = crate::cdn::Fetcher {
            base_url: format!("file://{}", release.display()),
            cache: d.join("cache"),
            curl: "curl".into(),
        };
        let packages = expected(&ws).unwrap();
        let lib = ws
            .canonicalize()
            .unwrap()
            .join(".lake/packages/dep/.lake/build/lib/lean");
        // Only the Lake files on the channel: staged while the object's download fails, then
        // nothing in place and nothing of the staging left.
        std::fs::copy(&lake, release.join(entry.lake_files_name())).unwrap();
        assert!(fetch_install(&fetcher, &entry, &packages, Mode::Pack).is_err());
        assert!(!lib.join("Dep.trace").exists(), "a trace without its pack");
        assert!(!lib.join(PACK_FILE).exists());
        let lake_dir = ws.canonicalize().unwrap().join(".lake");
        assert!(
            !std::fs::read_dir(&lake_dir)
                .unwrap()
                .flatten()
                .any(|e| e.file_name().to_string_lossy().starts_with(STAGING)),
            "no staging left"
        );
        // Both: the pack placed and the Lake files unpacked.
        std::fs::copy(&object, release.join(entry.file_name())).unwrap();
        let done = fetch_install(&fetcher, &entry, &packages, Mode::Pack).unwrap();
        assert_eq!((done.modules, done.written), (1, 0));
        assert_eq!(done.pack.as_deref(), Some(lib.join(PACK_FILE).as_path()));
        assert!(crate::raw::is_pack(
            &std::fs::read(lib.join(PACK_FILE)).unwrap()
        ));
        assert_eq!(ilean_of(&lib.join("../..")).as_deref(), Some(&b"i"[..]));
        assert!(traced(&lib.join("../.."), "lib/lean/Dep.trace"));
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 035 FR21: a staged install changes nothing Lake reads until it is committed (nothing
    /// in a package Lake has yet to clone), and dropped it leaves nothing; committed into a
    /// package with no build directory, or an empty one, its staging directory becomes it, into
    /// one with files each file moves in unless one is there (a local build's kept) and the pack
    /// replaces the one there; a staging directory another process left over an hour ago is
    /// removed by the next install in the workspace.
    #[test]
    fn a_staged_install_is_in_place_only_once_committed() {
        let d = std::env::temp_dir().join(format!("slean-cdn-stage-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let ws = d.join("ws");
        std::fs::create_dir_all(&ws).unwrap();
        std::fs::write(
            ws.join("lake-manifest.json"),
            r#"{"name": "root", "packages": [{"name": "dep", "type": "git", "rev": "abc"}]}"#,
        )
        .unwrap();
        let (compact, id) = compact_object();
        let object = d.join("object.slean");
        std::fs::write(&object, &compact).unwrap();
        let lake = lake_files(&d);
        let entry = Entry {
            project: "dep".into(),
            digest: digest_of(&compact),
            size: compact.len() as u64,
            content_id: id,
            roots: vec![],
            modules: vec!["Dep".into()],
            modules_asset: None,
            lake_files: None,
            lake_files_in_pack: false,
            files: None,
            packages: vec![PackageRev {
                name: "dep".into(),
                rev: "abc".into(),
            }],
        };
        let packages = expected(&ws).unwrap();
        let build = ws
            .canonicalize()
            .unwrap()
            .join(".lake/packages/dep/.lake/build");
        let lib = build.join("lib/lean");
        let staged = stage(&object, &entry, Some(&lake), &packages, Mode::Pack).unwrap();
        // (`dep`'s alone: the workspace's own package, `root`, isn't in a directory of that name)
        let [dir] = &staged.dirs[..] else {
            panic!("one package")
        };
        let staging = dir.staging.clone();
        assert!(staging.starts_with(ws.canonicalize().unwrap().join(".lake")));
        assert!(!build.exists(), "nothing in place before the commit");
        assert!(
            !build.parent().unwrap().exists(),
            "nothing in a package Lake has yet to clone"
        );
        assert!(staging.join("lib/lean").join(PACK_FILE).is_file());
        assert!(traced(&staging, "lib/lean/Dep.trace"));
        drop(staged);
        assert!(!staging.exists(), "an uncommitted install leaves nothing");
        let staged = stage(&object, &entry, Some(&lake), &packages, Mode::Pack).unwrap();
        assert!(staged.is_for(&packages));
        // An empty build directory (made first while a build goes on) is renamed over whole.
        std::fs::create_dir_all(&build).unwrap();
        let done = staged.commit().unwrap();
        assert_eq!((done.modules, done.written, done.kept), (1, 0, 0));
        assert_eq!(done.pack.as_deref(), Some(lib.join(PACK_FILE).as_path()));
        assert!(traced(&build, "lib/lean/Dep.trace") && !staging.exists());
        assert_eq!(ilean_of(&build).as_deref(), Some(&b"i"[..]));
        // Into a build directory a local build wrote files into (its own trace among them): its
        // files kept, the pack replaced, with no record for the trace it has.
        std::fs::write(lib.join("Dep.ilean"), b"local").unwrap();
        std::fs::write(lib.join("Dep.trace"), b"local trace").unwrap();
        std::fs::write(lib.join(PACK_FILE), b"old").unwrap();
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
        let done = install(&object, &entry, Some(&lake), &packages, Mode::Pack).unwrap();
        assert_eq!((done.written, done.kept), (0, 0));
        assert_eq!(std::fs::read(lib.join("Dep.ilean")).unwrap(), b"local");
        assert_eq!(ilean_of(&build), None, "none for the local one");
        assert_eq!(
            std::fs::read(lib.join("Dep.trace")).unwrap(),
            b"local trace"
        );
        let held = crate::lake_traces::read_pack(&lib.join(PACK_FILE));
        assert_eq!(
            held.map(|r| r.len()),
            Some(0),
            "no record for the local trace"
        );
        assert!(crate::raw::is_pack(
            &std::fs::read(lib.join(PACK_FILE)).unwrap()
        ));
        assert!(!staging.exists() && !staging.parent().unwrap().exists());
        #[cfg(unix)]
        assert!(!stale.exists(), "a stale staging directory removed");
        let _ = std::fs::remove_dir_all(d);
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
            base_url_for(Some("file:///srv/mirror/v4.37.0-pk2.1/"), &ch).as_deref(),
            Some("file:///srv/mirror/v4.37.0-pk2.1")
        );
    }

    /// spec 031 FR135: a package whose configuration sets a directory of its own gets nothing from an object, neither there
    /// nor where Lake's defaults would have it; the others get theirs. And an install prepared for what a manifest says
    /// is known not to be for such a workspace. Where that leaves none of an object's packages, nothing is installed: not
    /// in the workspace's own package either, which the object has nothing of.
    #[test]
    fn a_package_with_directories_of_its_own_gets_nothing() {
        let d = std::env::temp_dir().join(format!("slean-cdn-own-dirs-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("ws")).unwrap();
        std::fs::write(
            d.join("ws/lake-manifest.json"),
            r#"{"name": "ws", "packages": [{"name": "dep", "type": "git", "rev": "abc"}, {"name": "dep2", "type": "git", "rev": "def"}]}"#,
        )
        .unwrap();
        let (compact, id) = compact_object();
        let object = d.join("object.slean");
        std::fs::write(&object, &compact).unwrap();
        let lake = lake_files(&d);
        let pin = |name: &str, rev: &str| PackageRev {
            name: name.into(),
            rev: rev.into(),
        };
        let entry = Entry {
            project: "dep".into(),
            digest: digest_of(&compact),
            size: compact.len() as u64,
            content_id: id,
            roots: vec![],
            modules: vec!["Dep".into()],
            modules_asset: None,
            lake_files: None,
            lake_files_in_pack: false,
            files: None,
            packages: vec![pin("dep", "abc"), pin("dep2", "def")],
        };
        let by_manifest = expected(&d.join("ws")).unwrap();
        let mut by_lake = by_manifest.clone();
        let dep = &mut by_lake.packages[1];
        dep.build = dep.dir.join("out");
        dep.lib = dep.build.join(LEAN_LIB);
        dep.ir = dep.build.join("ir");
        let early = stage(&object, &entry, Some(&lake), &by_manifest, Mode::Pack).unwrap();
        assert!(early.is_for(&by_manifest) && !early.is_for(&by_lake));
        drop(early);
        let done = install(&object, &entry, Some(&lake), &by_lake, Mode::Pack).unwrap();
        let [_, dep, dep2] = &by_lake.packages[..] else {
            panic!("three packages")
        };
        assert!(!dep.dir.exists(), "{}", dep.dir.display());
        assert_eq!(done.modules, 0);
        assert_eq!(done.pack, Some(dep2.lib.join(PACK_FILE)));
        assert!(dep2.lib.join(PACK_FILE).is_file());
        let mut none = by_lake.clone();
        none.packages[2].lib = none.packages[2].build.join("modules");
        assert!(none.packages[0].takes_an_install());
        let nobody = install(&object, &entry, Some(&lake), &none, Mode::Pack).unwrap_err();
        assert!(
            nobody.starts_with("no package of the workspace takes what dep has"),
            "{nobody}"
        );
        assert!(!none.packages[0].build.exists());
        let _ = std::fs::remove_dir_all(&d);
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
        let d = std::env::temp_dir().join(format!("slean-cdn-plain-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("ws")).unwrap();
        std::fs::write(
            d.join("ws/lake-manifest.json"),
            r#"{"name": "root", "packages": [{"name": "dep", "type": "git", "rev": "abc"}]}"#,
        )
        .unwrap();
        let outside = d.join("outside");
        let mut tar = tar::Builder::new(Vec::new());
        for path in [
            "dep/lib/lean/Dep.trace",
            &format!("dep/{}", outside.display()),
        ] {
            let mut h = tar::Header::new_gnu();
            h.set_size(2);
            h.set_mode(0o644);
            h.as_gnu_mut().unwrap().name[..path.len()].copy_from_slice(path.as_bytes());
            h.set_cksum();
            tar.append(&h, &b"{}"[..]).unwrap();
        }
        let lake = d.join("lake.tar.zst");
        let bytes = zstd::encode_all(&tar.into_inner().unwrap()[..], 1).unwrap();
        std::fs::write(&lake, bytes).unwrap();
        let (compact, id) = compact_object();
        let object = d.join("object.slean");
        std::fs::write(&object, &compact).unwrap();
        let entry = Entry {
            project: "dep".into(),
            digest: digest_of(&compact),
            size: compact.len() as u64,
            content_id: id,
            roots: vec![],
            modules: vec!["Dep".into()],
            modules_asset: None,
            lake_files: None,
            lake_files_in_pack: false,
            files: None,
            packages: vec![PackageRev {
                name: "dep".into(),
                rev: "abc".into(),
            }],
        };
        let ws = expected(&d.join("ws")).unwrap();
        let e = install(&object, &entry, Some(&lake), &ws, Mode::Pack).unwrap_err();
        assert!(e.contains("outside") && e.contains("not the path"), "{e}");
        assert!(!outside.exists() && !ws.packages[1].build.exists());
        let _ = std::fs::remove_dir_all(&d);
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
