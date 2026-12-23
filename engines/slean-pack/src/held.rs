//! spec 017 FR54 (DEC-9, DEC-12): **where a module is**, the one answer to it: for an import and `leanchecker`, for a
//! program's code, for Lake and for a program that asks for a module's file.
//!
//! Of the directories searched, a module is in the first that has its package ([`directory`]), and nowhere else, as in stock
//! Lean's `findOLean`. There it's the last written of the files that may hold it ([`own_by`]): its `.olean` files, its own
//! `.slean`, or a package's pack, as far as that stands for files of the directory ([`Here`]). Whoever asks brings their own
//! view of the file system ([`View`]).
//!
//! And what Lake's native builds read of a module: its part files, its content id and Lake's hashes of its parts.

use crate::format::Profile;
use crate::raw::Pack;
use crate::terms::TermTables;
use crate::{adapter, install};
use slean_base::file::written;
use slean_base::modname;
use slean_base::part::Part;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// How whoever looks for a module sees the file system.
pub trait View {
    /// Whether there's something at `path`.
    fn exists(&self, path: &Path) -> bool;
    /// Whether there's a directory at `path`.
    fn is_dir(&self, path: &Path) -> bool;
    /// What the file at `path` is.
    fn is(&self, path: &Path) -> Is;
    /// The pack in the file at `path`.
    fn pack(&self, path: &Path) -> Result<Arc<Pack>, Unread>;
    /// The real path of the directory at `path`.
    fn real(&self, path: &Path) -> Option<PathBuf>;
}

/// Why a pack that's there can't be read. It may have the module that's looked for, so whoever looks can't say where that is.
pub type Unread = Arc<install::Error>;

/// As the file system is now.
pub struct Now;

impl View for Now {
    fn exists(&self, path: &Path) -> bool {
        path.exists()
    }
    fn is_dir(&self, path: &Path) -> bool {
        path.is_dir()
    }
    fn is(&self, path: &Path) -> Is {
        is(path)
    }
    fn pack(&self, path: &Path) -> Result<Arc<Pack>, Unread> {
        install::open(path)
    }
    fn real(&self, path: &Path) -> Option<PathBuf> {
        path.canonicalize().ok()
    }
}

/// The same, what's asked observed (spec 031 FR106: what a recorded `lake build` looked for, absent files included).
pub struct Observed;

impl View for Observed {
    fn exists(&self, path: &Path) -> bool {
        slean_base::observe::exists(path)
    }
    fn is_dir(&self, path: &Path) -> bool {
        slean_base::observe::is_dir(path)
    }
    fn is(&self, path: &Path) -> Is {
        match slean_base::observe::is_file(path) {
            true => is(path),
            false => Is::None,
        }
    }
    fn pack(&self, path: &Path) -> Result<Arc<Pack>, Unread> {
        install::open(path)
    }
    fn real(&self, path: &Path) -> Option<PathBuf> {
        slean_base::observe::canonicalize(path).ok()
    }
}

/// Where a module is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Found {
    /// In its `.olean` files, of which this is the first.
    Files(PathBuf),
    /// In a pack.
    Held(Held),
    /// In its own `.slean`, which a slean with another number made (spec 017 FR73): a build makes it again, and nothing
    /// else can read it.
    Other(PathBuf),
}

impl Found {
    /// The first of its `.olean` files, when it's in such files.
    pub fn files(self) -> Option<PathBuf> {
        match self {
            Found::Files(olean) => Some(olean),
            Found::Held(_) | Found::Other(_) => None,
        }
    }
}

/// The pack that a module is in.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Held {
    /// Its package's, or Lean's own library (`lib/lean/core.slean`, a CDN install's), at this module row.
    Package(PathBuf, u32),
    /// Its own `.slean`, a module pack (`lean -o M.slean`).
    Own(PathBuf),
}

impl Held {
    /// The pack's file.
    pub fn path(&self) -> &Path {
        match self {
            Held::Package(p, _) | Held::Own(p) => p,
        }
    }

    /// The module's row in the pack.
    pub fn row(&self) -> u32 {
        match self {
            Held::Package(_, row) => *row,
            Held::Own(_) => 0,
        }
    }
}

/// A pack that holds the modules of a whole directory, in that directory: its file, and which of its modules are the
/// directory's.
///
/// Lean's own library ([`install::CORE`]) is all of a directory. What an install brought ([`crate::cdn::install::PACK_FILE`])
/// holds the modules of several packages and lies in the directory of each: there it stands for that one's modules, and for
/// no other's. (Until Dec 23, 2026 it stood for all of them in each. So Mathlib was found in the first directory of the
/// search path, another package's, and what had been built in its own since was never looked at: `lake env leanchecker`
/// accepted a module of Mathlib's that had been edited, a proof of `False` in it, having checked the one installed.)
pub struct Here {
    pub path: PathBuf,
    pub pack: Arc<Pack>,
    /// None for Lean's own library.
    package: String,
}

impl Here {
    /// The pack that an install left at `path` in the directory `dir`. Whose modules it stands for, there or at all, may be
    /// more than anybody can say: then it can't be read there.
    fn installed(
        view: &impl View,
        path: PathBuf,
        pack: Arc<Pack>,
        dir: &Path,
    ) -> Result<Here, install::Error> {
        let package = slean_base::layout::library_of(dir, |dir| view.real(dir));
        let Some(package) = package else {
            return Err(install::Error::Place(path));
        };
        match pack.below("") {
            Ok(None) => Ok(Here {
                path,
                pack,
                package,
            }),
            Ok(Some(_)) => Err(install::Error::Pack(path, crate::raw::Error::NoPackage)),
            Err(e) => Err(install::Error::Pack(path, e)),
        }
    }

    /// The row of the module of the components `parts`, if it's one of the directory's.
    pub fn row_of<S: AsRef<str>>(&self, parts: &[S]) -> Option<u32> {
        row_of(&self.pack, parts).filter(|&row| self.has(row))
    }

    /// The keys of the directory's modules ([`slean_base::modname`]).
    pub fn modules(&self) -> Result<Vec<String>, adapter::Error> {
        let names = (0..).zip(adapter::module_names(&self.pack)?);
        let ours = names.filter(|(row, _)| self.has(*row));
        Ok(ours.map(|(_, name)| name).collect())
    }

    fn has(&self, row: u32) -> bool {
        self.pack.package_of(row) == Ok(&self.package)
    }

    /// Whether modules of the directory are below `name`: it would have the directory `name` if they were files.
    fn has_directory(&self, name: &str) -> Result<bool, Unread> {
        match self.pack.below(&self.package) {
            Ok(below) => Ok(below.is_some_and(|names| names.contains(name))),
            Err(e) => Err(Arc::new(install::Error::Pack(self.path.clone(), e))),
        }
    }
}

/// The packs of the directory `dir` that hold its modules ([`Here`]), Lean's own library first, but for one that a slean with
/// another number made ([`another_s_package`]).
pub fn packages(view: &impl View, dir: &Path) -> impl Iterator<Item = Result<Here, Unread>> {
    let packs = [install::CORE, crate::cdn::install::PACK_FILE].into_iter();
    packs.filter_map(move |name| {
        let path = dir.join(name);
        if !view.exists(&path) {
            return None;
        }
        match view.pack(&path) {
            Ok(pack) if pack.profile != Profile::Package as u8 => None,
            Ok(pack) if name == install::CORE => Some(Ok(Here {
                path,
                pack,
                package: String::new(),
            })),
            Ok(pack) => Some(Here::installed(view, path, pack, dir).map_err(Arc::new)),
            // (a module may be called `core`, and hidden)
            Err(e) => {
                let ours = !matches!(e.of_pack(), Some(crate::raw::Error::Made));
                (ours && view.is(&path) == Is::Package).then_some(Err(e))
            }
        }
    })
}

/// A package's pack in `dir` that a slean with another number made: whatever isn't found there may be in it.
pub fn another_s_package(dir: &Path) -> Option<PathBuf> {
    let packs = [install::CORE, crate::cdn::install::PACK_FILE].map(|name| dir.join(name));
    let is = |p: &PathBuf| is(p) == Is::Package && is_another_s(p);
    packs.into_iter().find(is)
}

/// Whether `dir` has the directory `name`, or would have it if the modules of its package packs were files.
pub fn has_directory(view: &impl View, dir: &Path, name: &str) -> Result<bool, Unread> {
    Ok(view.is_dir(&dir.join(name)) || packs_have_directory(view, dir, name)?)
}

fn packs_have_directory(view: &impl View, dir: &Path, name: &str) -> Result<bool, Unread> {
    for here in packages(view, dir) {
        if here?.has_directory(name)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether `dir` has the package `root`: a directory of that name or the module `root`, as files or in a pack. (The packs
/// are asked last: one that can't be read is no matter where the files say it.)
pub fn has_package(view: &impl View, dir: &Path, root: &str) -> Result<bool, Unread> {
    Ok(view.is_dir(&dir.join(root))
        || module_in(view, dir, &[root])?.is_some()
        || packs_have_directory(view, dir, root)?)
}

/// The directory of `dirs` that an import finds the modules of the package `root` in: the first that [`has_package`],
/// whether or not it has the module that's asked for (stock Lean's `findRoot`).
pub fn directory<'a, D: AsRef<Path>>(
    view: &impl View,
    dirs: &'a [D],
    root: &str,
) -> Result<Option<&'a Path>, Unread> {
    for dir in dirs.iter().map(AsRef::as_ref) {
        if has_package(view, dir, root)? {
            return Ok(Some(dir));
        }
    }
    Ok(None)
}

/// The module of the components `parts` in the directory `dir`.
pub fn module_in<S: AsRef<str>>(
    view: &impl View,
    dir: &Path,
    parts: &[S],
) -> Result<Option<Found>, Unread> {
    let olean = modname::file(dir, parts, Part::Olean);
    Ok(match own_by(&olean, view) {
        Own::Files => Some(Found::Files(olean)),
        Own::Pack(own) => Some(Found::Held(Held::Own(own))),
        Own::Other(own) => Some(Found::Other(own)),
        Own::Nothing => None,
        Own::Unsaid => {
            for here in packages(view, dir) {
                let here = here?;
                if let Some(row) = here.row_of(parts) {
                    return Ok(Some(Found::Held(Held::Package(here.path, row))));
                }
            }
            None
        }
    })
}

/// The module of the components `parts` on the search path `dirs`: [`module_in`] its package's [`directory`].
pub fn module_on<D: AsRef<Path>, S: AsRef<str>>(
    view: &impl View,
    dirs: &[D],
    parts: &[S],
) -> Result<Option<Found>, Unread> {
    let Some(root) = parts.first() else {
        return Ok(None);
    };
    match directory(view, dirs, root.as_ref())? {
        Some(dir) => module_in(view, dir, parts),
        None => Ok(None),
    }
}

/// The module that the file at `path`, one of its parts or its `.ilean`, would be of if it was there, whichever directory it was
/// looked for in: `stem` is `path` without the extension.
pub(crate) fn module_at(stem: &Path) -> Option<Held> {
    match own_by(&Part::Olean.at(stem), &Now) {
        Own::Pack(own) => return Some(Held::Own(own)),
        Own::Files | Own::Nothing | Own::Other(_) => return None,
        Own::Unsaid => {}
    }
    stem.ancestors().skip(1).find_map(|dir| {
        let parts = stem.strip_prefix(dir).ok()?.iter();
        let parts: Vec<&str> = parts.map(|c| c.to_str()).collect::<Option<_>>()?;
        let mut packs = packages(&Now, dir).flatten();
        packs.find_map(|here| {
            let row = here.row_of(&parts)?;
            Some(Held::Package(here.path, row))
        })
    })
}

/// The row of the module of the components `parts` in the package's pack `pack`, by its index.
pub fn row_of<S: AsRef<str>>(pack: &Pack, parts: &[S]) -> Option<u32> {
    let modules = pack.modules().ok()?;
    let tt = TermTables::of(pack).ok()?;
    let index = crate::index::Index::of(pack).ok()?;
    let is = |row: &u32| {
        let name = modules.get(*row).ok().map(|m| m.name);
        name.is_some_and(|name| is_named(&tt, name, parts) == Some(true))
    };
    index.modules(modname::hash(parts)).find(is)
}

/// Whether the name at row `id` has the components `parts`.
fn is_named<S: AsRef<str>>(tt: &TermTables<'_>, mut id: u32, parts: &[S]) -> Option<bool> {
    use slean_term::NameView;
    for part in parts.iter().rev() {
        match tt.name(id).ok()?.view() {
            NameView::Str(p, s) if tt.str(s.0).ok()? == part.as_ref() => id = p.0,
            _ => return Some(false),
        }
    }
    Some(matches!(tt.name(id).ok()?.view(), NameView::Anonymous))
}

/// What the files beside a module's `.olean` path say of where it is ([`own_by`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Own {
    /// The module is its `.olean` files.
    Files,
    /// It's its own `.slean`, a module pack.
    Pack(PathBuf),
    /// It's its own `.slean`, but one that a slean with another number made (spec 017 FR73).
    Other(PathBuf),
    /// It has no outputs: a `.slean` that holds nothing says so ([`hide`]).
    Nothing,
    /// Nothing: a package's pack in its directory may hold it.
    Unsaid,
}

/// What a `.slean` is ([`own_by`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Is {
    /// A module's own pack, which this slean reads.
    Pack,
    /// A module's own pack of another number (spec 017 FR73).
    Other,
    /// A package's pack, whoever made it: no module's own file, whatever it is called.
    Package,
    /// No pack, or no file.
    None,
}

impl Is {
    /// What the file that begins with `head` (104 bytes, or the whole file) is.
    pub fn of(head: &[u8]) -> Is {
        match head {
            h if !crate::raw::is_pack(h) => Is::None,
            h if crate::raw::is_package(h) => Is::Package,
            h if crate::raw::is_ours(h) => Is::Pack,
            _ => Is::Other,
        }
    }
}

/// Which of the files that may hold a module is the module: the last written.
/// - Its `.olean` files, `olean` the first: a build that writes a pack removes them, so they are a
///   later build's, stock Lean's or one under `SLEAN_PACK=0`.
/// - Else its own `.slean`, which its last build wrote, or nothing, while it has no outputs
///   ([`hide`]).
/// - Else ([`Own::Unsaid`]) a package's pack, which holds the version its install brought, whatever its name:
///   `core.slean` is no module `core`.
///
/// (Dec 21: slean-ir had the package's first: programs and native code kept the code from before
/// every edit. All readers had it before the `.olean` files: what stock Lean had built since was
/// never read.)
pub fn own_by(olean: &Path, view: &impl View) -> Own {
    let own = Part::Slean.beside(olean);
    if view.exists(olean) {
        return Own::Files;
    }
    match view.is(&own) {
        Is::Pack => Own::Pack(own),
        Is::Other => Own::Other(own),
        Is::None if view.exists(&own) => Own::Nothing,
        Is::None | Is::Package => Own::Unsaid,
    }
}

/// What the file at `path` is, by its header.
pub fn is(path: &Path) -> Is {
    head(path).map_or(Is::None, |head| Is::of(&head))
}

/// Whether the file at `path` is a pack that a slean with another number made (spec 017 FR73).
pub fn is_another_s(path: &Path) -> bool {
    head(path).is_some_and(|head| crate::raw::is_pack(&head) && !crate::raw::is_ours(&head))
}

/// The first bytes of the file at `path`, which say what kind of pack it is and whose; `None` of one that has fewer.
fn head(path: &Path) -> Option<[u8; crate::format::MADE_AT + 16]> {
    let mut head = [0; _];
    let mut file = std::fs::File::open(path).ok()?;
    std::io::Read::read_exact(&mut file, &mut head).ok()?;
    Some(head)
}

/// The pack that the module with the key `name` ([`slean_base::modname`]) of the directory `dir` is in, if it's in one, for
/// Lake's builds ([`Observed`]). (One in a pack that can't be read is built again.)
pub fn find(dir: &Path, name: &str) -> Option<Held> {
    match module_in(&Observed, dir, &modname::split(name)).ok()?? {
        Found::Held(held) => Some(held),
        Found::Files(_) | Found::Other(_) => None,
    }
}

/// spec 017 DEC-12: takes the module `name` of `dir` out of the package pack holding it, which
/// nothing removes a module from: a `.slean` of its own that holds nothing hides it, from the
/// removal of the module's outputs, before Lake builds it again, until the build writes the module
/// there. (Its version before stayed there to be imported once the build had failed, beside the new
/// version of what it imports: `False` followed from the two, with no axiom, Dec 21.)
pub fn hide(dir: &Path, name: &str) -> std::io::Result<()> {
    let parts = modname::split(name);
    let mut packs = packages(&Now, dir).flatten();
    if !packs.any(|here| here.row_of(&parts).is_some()) {
        return Ok(());
    }
    let own = modname::file(dir, &parts, Part::Slean);
    if let Some(parent) = own.parent() {
        std::fs::create_dir_all(parent)?;
    }
    slean_base::observe::mutate("write", &own);
    // (a new file: one there may be mapped)
    match std::fs::File::create_new(&own) {
        Err(e) if e.kind() != std::io::ErrorKind::AlreadyExists => Err(e),
        _ => Ok(()),
    }
}

/// spec 017 FR73: takes the packs of whole packages in `dir` away that have another number, once a build has built
/// modules there and ended well: nobody reads them. (Until 1.9.0, `lake build` put the modules of a large package into such
/// a pack, and only `lake clean` took it away: 2.4 GB of a Mathlib built from source.) What an install left stays until
/// the next install puts its own there ([`crate::cdn::install::PACK_FILE`]).
pub fn remove_others(dir: &Path) {
    let installed = Path::new(crate::cdn::install::PACK_FILE);
    let files = std::fs::read_dir(dir).into_iter().flatten().flatten();
    for path in files.map(|f| f.path()) {
        let is_pack = path.extension() == installed.extension() && !path.ends_with(installed);
        if is_pack && head(&path).is_some_and(|h| is_others_package(&h)) {
            slean_base::observe::mutate("remove", &path);
            let _ = std::fs::remove_file(&path);
        }
    }
}

fn is_others_package(head: &[u8]) -> bool {
    crate::raw::is_package(head) && !crate::raw::is_ours(head)
}

/// Whether stock Lake has tried to build the module whose `.olean` path is `olean` since `pack`,
/// which holds it, was written: before it runs `lean`, it writes the module's `.setup.json`. With no
/// `.olean` files there, that build failed, and stock Lean then has no such module: it removes
/// every output it knows of first, and a pack is none. (An install writes setup files too, as old
/// as the publisher's build.) A copy that keeps no times may say so of any module: only an import
/// that also reads `.olean` files asks, and [`settle`] takes it back.
pub fn tried_since(olean: &Path, pack: &Path) -> bool {
    // (observed: a `lake build` that says what an earlier one said settles nothing, so it has to see a newer time)
    let at = |p: &Path| written(&slean_base::observe::metadata(p).ok()?).ok();
    match (setup_file(olean).and_then(|s| at(&s)), at(pack)) {
        (Some(tried), Some(written)) => tried > written,
        _ => false,
    }
}

/// The module whose `.olean` path is `olean` is `pack`'s after all, its build up to date with its
/// source and imports: its setup file, when it is newer ([`tried_since`]), is made as old.
pub fn settle(olean: &Path, pack: &Path) -> std::io::Result<()> {
    if tried_since(olean, pack)
        && let Some(setup) = setup_file(olean)
    {
        let written = written(&std::fs::metadata(pack)?)?;
        slean_base::observe::mutate("touch", &setup);
        std::fs::File::options()
            .append(true)
            .open(setup)?
            .set_modified(written)?;
    }
    Ok(())
}

/// Lake's `.setup.json` of the module whose `.olean` path is `olean`: `<build>/ir/A/B.setup.json`
/// for `<build>/lib/lean/A/B.olean`.
fn setup_file(olean: &Path) -> Option<PathBuf> {
    let (ir, module) = slean_base::layout::ir_beside(olean)?;
    Some(Part::Setup.beside(&ir.join(module)))
}

/// The part files of the module that is in the pack `held`, made from the pack's rows, in chain order.
pub fn module_files(held: &Held) -> Result<Vec<(Part, Vec<u8>)>, String> {
    let fail = |m: String| format!("{}: {m}", held.path().display());
    let pack = &install::open(held.path()).map_err(|e| e.to_string())?;
    let files = match held {
        Held::Own(_) => adapter::module_files(pack),
        Held::Package(_, row) => adapter::module_files_of(pack, *row),
    }
    .map_err(|e| fail(e.to_string()))?;
    files
        .into_iter()
        .map(|(info, b)| {
            let part = Part::of_level(info.level)
                .ok_or_else(|| fail(format!("a part of level {}", info.level)))?;
            Ok((part, b))
        })
        .collect()
}

/// spec 017 FR54: what identifies the module that is in the pack `held` in what is kept for other processes: the pack's
/// content id (its first 16 bytes, in hex), and in a package's pack the module's row after a colon. A pack's modules change
/// only with its content id (Lean's `core.slean` has no `.hash` file of Lake's beside it).
pub fn identity(held: &Held) -> Result<String, String> {
    let pack = install::open(held.path()).map_err(|e| e.to_string())?;
    let id = slean_base::hash::hex(&pack.content_id);
    let id = &id[..32];
    Ok(match held {
        Held::Own(_) => id.into(),
        Held::Package(_, row) => format!("{id}:{row}"),
    })
}

/// The content id of the module where it is held: a module pack's own (a package pack's module
/// has none of its own: `None`).
pub fn module_id(held: &Held) -> Option<[u8; 16]> {
    match held {
        Held::Own(p) => {
            let pack = install::open(p).ok()?;
            adapter::module_identity(&pack).ok().map(|(_, id)| id)
        }
        Held::Package(..) => None,
    }
}

/// spec 017 FR50: Lake's hashes of the module's part files as its module pack records them, read
/// each time (every rebuild of the module rewrites it); `None` for a package pack's module (a CDN
/// install's traces record them) or a module pack written before the record.
pub fn part_hashes(held: &Held) -> Option<Vec<(Part, u64)>> {
    let Held::Own(p) = held else {
        return None;
    };
    let pack = install::open(p).ok()?;
    let own = pack.profile == crate::format::Profile::Module as u8;
    own.then(|| adapter::part_hashes(&pack))?
}

/// spec 017 FR48: what a module's own pack records of its content, for its key ([`slean_base::modname`]):
/// Lake's hashes of its part files ([`part_hashes_bytes`]), as `lean -o` recorded them. A proof-term
/// cache entry that names an import by them is still good when the same module is written again.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Content {
    /// The module's key.
    pub name: String,
    /// Its part hashes.
    pub hashes: Vec<u8>,
}

/// The part hashes `hashes` as bytes: each part's ending, a 0, and its hash (little-endian).
pub fn part_hashes_bytes(hashes: &[(Part, u64)]) -> Vec<u8> {
    let mut b = Vec::with_capacity(hashes.len() * 24);
    for (p, h) in hashes {
        b.push(b'.');
        b.extend_from_slice(p.ext().as_bytes());
        b.push(0);
        b.extend_from_slice(&h.to_le_bytes());
    }
    b
}

/// The [`Content`] of the module whose own pack is `id`, which its reader read at `path`, asked of the
/// file once; `None` when the file there is another pack or none by now, a package's pack, or one
/// without the record.
pub fn content(path: &Path, id: crate::raw::Key) -> Option<Content> {
    type Memo = slean_base::hash::table::FxHashMap<crate::raw::Key, Option<Content>>;
    static MEMO: slean_base::sync::OnceLock<slean_base::sync::Mutex<Memo>> =
        slean_base::sync::OnceLock::new();
    let memo = MEMO.get_or_init(Default::default);
    if let Some(c) = memo.lock().unwrap_or_else(|e| e.into_inner()).get(&id) {
        return c.clone();
    }
    let pack = install::open(path).ok().filter(|pack| pack.key() == id)?;
    let c = content_in(&pack);
    memo.lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(id, c.clone());
    c
}

fn content_in(pack: &crate::raw::Pack) -> Option<Content> {
    let hashes = part_hashes_bytes(&adapter::part_hashes(pack)?);
    let (name, _) = adapter::module_identity(pack).ok()?;
    Some(Content { name, hashes })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR45: a module whose `.olean` exists is held by no pack of its own; one without it
    /// is held by its own `.slean` only when that is a pack.
    #[test]
    fn a_module_is_held_by_its_own_pack_only() {
        let d = std::env::temp_dir().join(format!("slean-pack-held-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("A")).unwrap();
        std::fs::write(d.join("A/B.slean"), b"SLEANDB1 not a pack").unwrap();
        assert_eq!(find(&d, "A.B"), None, "a value store is no pack");
        std::fs::write(d.join("A/C.olean"), b"").unwrap();
        std::fs::write(d.join("A/C.slean"), b"").unwrap();
        assert_eq!(find(&d, "A.C"), None, "the .olean is read");
        assert_eq!(find(&d, "A.D"), None);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR74: a package's pack is no module's own file, whatever its name: of the module `core` the file
    /// `core.slean` of a package says nothing, and one of a module's own is it.
    #[test]
    fn a_package_s_pack_is_no_module_s_own() {
        use crate::format::Profile;
        let d = std::env::temp_dir().join(format!("slean-pack-own-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        let (core, olean) = (d.join("core.slean"), d.join("core.olean"));
        for (profile, says) in [
            (Profile::Package, Own::Unsaid),
            (Profile::Module, Own::Pack(core.clone())),
        ] {
            std::fs::write(&core, crate::write::to_bytes(profile, "t", &[]).0).unwrap();
            assert_eq!(own_by(&olean, &Now), says);
            assert_eq!(own_by(&olean, &Observed), says);
        }
        let _ = std::fs::remove_dir_all(&d);
    }
}
