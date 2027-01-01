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
use slean_base::file::FileId;
use slean_base::hash::table::FxHashMap;
use slean_base::modname;
use slean_base::names::{self, Name};
use slean_base::part::Part;
use slean_base::sync::Mutex;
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
    /// How the file at `path` begins, if there's one: with nothing if it can't be read ([`start`]).
    fn start(&self, path: &Path) -> Option<Vec<u8>>;
    /// Whether Lake's trace at `path`, of a module kept as `.olean` files, says that a slean with another number made them: nothing where
    /// there's none, or where it can't be read ([`says_another`]).
    fn says_another(&self, path: &Path) -> Option<bool>;
}

/// Why a pack that's there can't be read. It may have the module that's looked for, so whoever looks can't say where that is.
pub type Unread = Arc<install::Error>;

/// As the file system is now. (What's found of a trace is kept: [`asked_once`].)
pub struct Now;

impl View for Now {
    fn exists(&self, path: &Path) -> bool {
        path.exists()
    }
    fn is_dir(&self, path: &Path) -> bool {
        path.is_dir()
    }
    fn is(&self, path: &Path) -> Is {
        match path.is_file() {
            true => is(path),
            false => Is::None,
        }
    }
    fn pack(&self, path: &Path) -> Result<Arc<Pack>, Unread> {
        install::open(path)
    }
    fn real(&self, path: &Path) -> Option<PathBuf> {
        path.canonicalize().ok()
    }
    fn start(&self, path: &Path) -> Option<Vec<u8>> {
        start(std::fs::metadata(path), || std::fs::File::open(path))
    }
    fn says_another(&self, path: &Path) -> Option<bool> {
        asked_once(path, &FileId::at(path, true)?)
    }
}

/// The same for one who looks for many modules in one go, all of Lean's for the link of a program, say: each pack is opened once, and of a directory that isn't there nobody asks for a
/// file. So he sees each of these as it was when he first asked. (Lean's own library is one pack. A link asked thousands of times what that is, and for thousands of files that no
/// toolchain has.)
#[derive(Default)]
pub struct InOneGo {
    packs: Mutex<FxHashMap<PathBuf, Arc<Pack>>>,
    /// Whether there's a directory at the path.
    dirs: Mutex<FxHashMap<PathBuf, bool>>,
}

impl InOneGo {
    /// The pack at `path`, if it was opened in this go: a package's, since a module's own is told by its head.
    pub fn opened(&self, path: &Path) -> Option<Arc<Pack>> {
        let packs = self.packs.lock().unwrap_or_else(|e| e.into_inner());
        packs.get(path).cloned()
    }

    /// Whether the directory that `path` would be in is there. (Windows takes a `..` away with the name before it, which needn't be there: such a path is asked for by itself.)
    fn is_place(&self, path: &Path) -> bool {
        let goes_up = path
            .components()
            .any(|c| c == std::path::Component::ParentDir);
        let Some(dir) = path
            .parent()
            .filter(|dir| *dir != Path::new("") && !goes_up)
        else {
            return true;
        };
        if let Some(is) = self.dirs.lock().unwrap_or_else(|e| e.into_inner()).get(dir) {
            return *is;
        }
        let is = self.is_place(dir) && dir.is_dir();
        let mut dirs = self.dirs.lock().unwrap_or_else(|e| e.into_inner());
        *dirs.entry(dir.to_path_buf()).or_insert(is)
    }
}

impl View for InOneGo {
    fn exists(&self, path: &Path) -> bool {
        self.opened(path).is_some() || self.is_place(path) && Now.exists(path)
    }
    fn is_dir(&self, path: &Path) -> bool {
        self.is_place(path) && Now.is_dir(path)
    }
    fn is(&self, path: &Path) -> Is {
        match self.is_place(path) {
            true => Now.is(path),
            false => Is::None,
        }
    }
    fn pack(&self, path: &Path) -> Result<Arc<Pack>, Unread> {
        if let Some(pack) = self.opened(path) {
            return Ok(pack);
        }
        let pack = Now.pack(path)?;
        let mut packs = self.packs.lock().unwrap_or_else(|e| e.into_inner());
        Ok(packs.entry(path.to_path_buf()).or_insert(pack).clone())
    }
    fn real(&self, path: &Path) -> Option<PathBuf> {
        Now.real(path)
    }
    fn start(&self, path: &Path) -> Option<Vec<u8>> {
        self.is_place(path).then(|| Now.start(path)).flatten()
    }
    fn says_another(&self, path: &Path) -> Option<bool> {
        self.is_place(path)
            .then(|| Now.says_another(path))
            .flatten()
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
    fn start(&self, path: &Path) -> Option<Vec<u8>> {
        use slean_base::observe;
        start(observe::metadata(path), || observe::open(path))
    }
    fn says_another(&self, path: &Path) -> Option<bool> {
        says_another(slean_base::observe::open(path))
    }
}

/// The first bytes of the file that `open` opens, all that's asked of what Lake writes beside a module
/// ([`is_stock_lake_s`]). One that's there and can't be read has none, nor one of which nobody can say whether it's there. `is`: a look at it, by which nothing is opened where
/// there's none, as mostly.
fn start(
    is: std::io::Result<std::fs::Metadata>,
    open: impl FnOnce() -> std::io::Result<std::fs::File>,
) -> Option<Vec<u8>> {
    use std::io::ErrorKind::{IsADirectory, NotADirectory, NotFound};
    let mut start = vec![0; 4096];
    let read = is.and_then(|_| open());
    let read = read.and_then(|mut file| std::io::Read::read(&mut file, &mut start));
    match read {
        Ok(n) => start.truncate(n),
        Err(e) if matches!(e.kind(), NotFound | NotADirectory | IsADirectory) => return None,
        Err(_) => start.clear(),
    }
    Some(start)
}

/// Whether the trace in the file that was `opened` says that a slean with another number made its module (`slean_base::made::by`).
fn says_another(opened: std::io::Result<std::fs::File>) -> Option<bool> {
    use slean_base::made::{By, by};
    let says = std::io::read_to_string(opened.ok()?).ok()?;
    Some(by(&says) == By::Another)
}

/// [`says_another`] of the trace at `path`, a file of the identity `id`: read once for each version of it. That it names no other is kept with the
/// record of valid files (spec 017 FR73), for whoever asks next, in this process and others: an import, which goes from module to module on one thread,
/// takes what the threads ahead of it have found (FR28).
pub fn asked_once(path: &Path, id: &FileId) -> Option<bool> {
    use slean_olean::valid_cache::{NO_DIGEST, Policy, known, note};
    if known(id, Policy::NOT_ANOTHER_S) {
        return Some(false);
    }
    let file = std::fs::File::open(path).ok()?;
    // (before it's read, and by the descriptor that it's read with)
    let told = slean_olean::file::told_of(&file);
    let says = says_another(Ok(file));
    if says == Some(false) && told.is_ok_and(|(now, told)| now == *id && told.lasts()) {
        note(id, Policy::NOT_ANOTHER_S, &NO_DIGEST);
    }
    says
}

/// Where a module is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Found {
    /// In its `.olean` files, of which this is the first.
    Files(PathBuf),
    /// In a pack.
    Held(Held),
    /// In a file of its own that a slean with another number made (spec 017 FR73), its `.slean` or the first of its `.olean` files: a
    /// build makes it again, and nothing else can read it.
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

    /// The row of `module`, if it's one of the directory's.
    pub fn row_of(&self, module: &Name) -> Result<Option<u32>, Unread> {
        let row = row_of(&self.pack, module);
        let row = row.map_err(|e| Arc::new(install::Error::Pack(self.path.clone(), e)))?;
        Ok(row.filter(|&row| self.has(row)))
    }

    /// Those of the directory's modules that are what this pack holds of them: no file has what somebody has built since
    /// ([`own_by`]).
    pub fn modules(&self, view: &impl View) -> Result<Vec<Name>, adapter::Error> {
        Ok(self.all()?.filter(|m| self.is_said_here(m, view)).collect())
    }

    /// Whether each of them is.
    pub(crate) fn is_whole(&self, view: &impl View) -> Result<bool, adapter::Error> {
        Ok(self.all()?.all(|m| self.is_said_here(&m, view)))
    }

    /// The directory's modules.
    fn all(&self) -> Result<impl Iterator<Item = Name>, adapter::Error> {
        let names = (0..).zip(adapter::module_names(&self.pack)?);
        Ok(names.filter(|(row, _)| self.has(*row)).map(|(_, m)| m))
    }

    fn is_said_here(&self, module: &Name, view: &impl View) -> bool {
        let dir = self.path.parent().unwrap_or(Path::new(""));
        own_by(&modname::path(dir, module, Part::Olean), view) == Own::Unsaid
    }

    /// Whether it's Lean's own library.
    pub fn is_lean_s_own(&self) -> bool {
        self.package.is_empty()
    }

    fn has(&self, row: u32) -> bool {
        self.pack.package_of(row) == Ok(&self.package)
    }

    /// Whether modules of the directory are below `name`: it would have the directory `name` if they were files.
    fn has_directory(&self, name: names::Part<'_>) -> Result<bool, Unread> {
        // (a pack has its modules' names as their files say them, `modname::of_files`: each part a text)
        let number;
        let name = match name {
            names::Part::Str(text) => text,
            names::Part::NoText(_) => return Ok(false),
            names::Part::Num(_) | names::Part::Big(_) => {
                number = name.to_string();
                &number
            }
        };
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

/// Whether the modules of the package whose directory of modules is `dir` are, each of them, what an install of the pack whose content id begins with `id`, in
/// hexadecimal, brought: that pack is there, and nothing beside it that's read in its place ([`own_by`]).
pub fn is_as_installed(dir: &Path, id: &str) -> bool {
    packages(&Now, dir).flatten().any(|here| {
        let is_it = || slean_base::hash::hex(&here.pack.content_id).starts_with(id);
        !here.is_lean_s_own() && is_it() && here.is_whole(&Now).unwrap_or(false)
    })
}

/// A package's pack in `dir` that a slean with another number made: whatever isn't found there may be in it.
pub fn another_s_package(dir: &Path) -> Option<PathBuf> {
    let packs = [install::CORE, crate::cdn::install::PACK_FILE].map(|name| dir.join(name));
    let is = |p: &PathBuf| is(p) == Is::Package && is_another_s(p);
    packs.into_iter().find(is)
}

/// Whether `dir` has the directory `name`, or would have it if the modules of its package packs were files.
pub fn has_directory(view: &impl View, dir: &Path, name: names::Part<'_>) -> Result<bool, Unread> {
    Ok(view.is_dir(&dir.join(modname::file_name(name))) || packs_have_directory(view, dir, name)?)
}

fn packs_have_directory(
    view: &impl View,
    dir: &Path,
    name: names::Part<'_>,
) -> Result<bool, Unread> {
    for here in packages(view, dir) {
        if here?.has_directory(name)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether `dir` has the package `root`: a directory of that name or the module `root`, as files or in a pack. (The packs
/// are asked last: one that can't be read is no matter where the files say it.)
pub fn has_package(view: &impl View, dir: &Path, root: names::Part<'_>) -> Result<bool, Unread> {
    let module: Name = [root].into_iter().collect();
    Ok(view.is_dir(&dir.join(modname::file_name(root)))
        || module_in(view, dir, &module)?.is_some()
        || packs_have_directory(view, dir, root)?)
}

/// The directory of `dirs` that an import finds the modules of the package `root` in: the first that [`has_package`],
/// whether or not it has the module that's asked for (stock Lean's `findRoot`).
pub fn directory<'a, D: AsRef<Path>>(
    view: &impl View,
    dirs: &'a [D],
    root: names::Part<'_>,
) -> Result<Option<&'a Path>, Unread> {
    Ok(place(view, dirs, root)?.map(|at| dirs[at].as_ref()))
}

/// [`directory`], by its place in `dirs`.
pub fn place(
    view: &impl View,
    dirs: &[impl AsRef<Path>],
    root: names::Part<'_>,
) -> Result<Option<usize>, Unread> {
    for (at, dir) in dirs.iter().enumerate() {
        if has_package(view, dir.as_ref(), root)? {
            return Ok(Some(at));
        }
    }
    Ok(None)
}

/// Where `module` is in the directory `dir`.
pub fn module_in(view: &impl View, dir: &Path, module: &Name) -> Result<Option<Found>, Unread> {
    let olean = modname::path(dir, module, Part::Olean);
    Ok(match own_by(&olean, view) {
        Own::Files if is_another_s_module(&olean, view) => Some(Found::Other(olean)),
        Own::Files => Some(Found::Files(olean)),
        Own::Pack(own) => Some(Found::Held(Held::Own(own))),
        Own::Other(own) => Some(Found::Other(own)),
        Own::Nothing => None,
        Own::Unsaid => {
            for here in packages(view, dir) {
                let here = here?;
                if let Some(row) = here.row_of(module)? {
                    return Ok(Some(Found::Held(Held::Package(here.path, row))));
                }
            }
            None
        }
    })
}

/// A search path for whoever looks for many modules on it: the [`directory`] of a package is looked for once. (Asked for each
/// module of Mathlib's again, its eight packages took 80 questions a module, half a million in all.)
pub struct SearchPath<'a, V, D> {
    view: &'a V,
    dirs: Vec<D>,
    /// Which of them has a package, by its name, which has one part.
    found: Mutex<FxHashMap<Name, Option<usize>>>,
}

impl<'a, V: View, D: AsRef<Path>> SearchPath<'a, V, D> {
    pub fn new(view: &'a V, dirs: Vec<D>) -> Self {
        let found = Mutex::default();
        SearchPath { view, dirs, found }
    }

    /// Which of its directories has the package `root` ([`place`]).
    fn place(&self, root: names::Part<'_>) -> Result<Option<usize>, Unread> {
        let package = Name::ANONYMOUS.with(root);
        let mut found = self.found.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(at) = found.get(&package) {
            return Ok(*at);
        }
        let at = place(self.view, &self.dirs, root)?;
        found.insert(package, at);
        Ok(at)
    }

    /// Where `module` is: [`module_in`] its package's directory.
    pub fn module(&self, module: &Name) -> Result<Option<Found>, Unread> {
        let Some(root) = module.parts().next() else {
            return Ok(None);
        };
        match self.place(root)? {
            Some(at) => module_in(self.view, self.dirs[at].as_ref(), module),
            None => Ok(None),
        }
    }
}

/// A [`SearchPath`] for each import in turn: what one was told is known to no other (proofs/PackageOnce.lean).
pub struct OnceAnImport<V: 'static>(Mutex<Option<(u64, Arc<SearchPath<'static, V, PathBuf>>)>>);

impl<V> Default for OnceAnImport<V> {
    fn default() -> Self {
        OnceAnImport(Mutex::default())
    }
}

impl<V: View> OnceAnImport<V> {
    /// Which of the directories `dirs` has the package `root` ([`place`]), as the import that began at `since` sees them, which `view`
    /// shows: asked once. That none has it is asked again: one may have it since, and stock Lean finds it then. (Stock Lean asks each
    /// directory for each module up to v4.35, and so did these. With 44,000 modules in a build that was an eighth of its processor time.)
    pub fn place(
        &self,
        view: &'static V,
        since: u64,
        dirs: &[impl AsRef<Path>],
        root: names::Part<'_>,
    ) -> Result<Option<usize>, Unread> {
        let known = {
            let mut known = self.0.lock().unwrap_or_else(|e| e.into_inner());
            let same = |p: &[PathBuf]| {
                p.iter()
                    .map(PathBuf::as_path)
                    .eq(dirs.iter().map(AsRef::as_ref))
            };
            match &*known {
                Some((of, p)) if *of == since && same(&p.dirs) => p.clone(),
                _ => {
                    let dirs = dirs.iter().map(|dir| dir.as_ref().to_path_buf());
                    let new = Arc::new(SearchPath::new(view, dirs.collect()));
                    *known = Some((since, new.clone()));
                    new
                }
            }
        };
        match known.place(root)? {
            Some(at) => Ok(Some(at)),
            None => place(view, dirs, root),
        }
    }
}

/// The module that the file at `path`, one of its parts or its `.ilean`, would be of if it was there, whichever directory it was
/// looked for in: `stem` is `path` without the extension. (Whoever records what a build looks at hears of each place where that looks for a pack: a program was told that the file isn't there, and a later
/// build of the module makes no file of that name.)
pub(crate) fn module_at(stem: &Path) -> Option<Held> {
    match own_by(&Part::Olean.at(stem), &Observed) {
        Own::Pack(own) => return Some(Held::Own(own)),
        Own::Files | Own::Nothing | Own::Other(_) => return None,
        Own::Unsaid => {}
    }
    stem.ancestors().skip(1).find_map(|dir| {
        let module = modname::of_path(stem.strip_prefix(dir).ok()?)?;
        let mut packs = packages(&Observed, dir).flatten();
        packs.find_map(|here| {
            let row = here.row_of(&module).ok()??;
            Some(Held::Package(here.path, row))
        })
    })
}

/// The row of `module` in the package's pack `pack`, by its index, or `at`, if that's its row: none where it has no such module, or no index.
pub fn row_at(
    pack: &Pack,
    module: &Name,
    at: Option<u32>,
) -> Result<Option<u32>, crate::raw::Error> {
    let module = modname::of_files(module);
    let (modules, names) = (pack.modules()?, TermTables::of(pack)?);
    let is = |row: u32| names.is_name(modules.get(row)?.name, &module);
    if let Some(at) = at.filter(|at| *at < modules.len())
        && is(at)?
    {
        return Ok(Some(at));
    }
    let index = match crate::index::Index::of(pack) {
        Err(crate::raw::Error::Missing(_)) => return Ok(None),
        index => index?,
    };
    for row in index.modules(module.lean_hash()) {
        if is(row)? {
            return Ok(Some(row));
        }
    }
    Ok(None)
}

/// The row of `module` in the package's pack `pack`.
pub fn row_of(pack: &Pack, module: &Name) -> Result<Option<u32>, crate::raw::Error> {
    row_at(pack, module, None)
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
///   ([`hide`]); nothing too when stock Lake has taken the module over since ([`is_stock_lake_s`]).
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
        // (nobody reads it, whoever built the module since)
        Is::Other => Own::Other(own),
        Is::None if view.exists(&own) => Own::Nothing,
        _ if is_stock_lake_s(olean, view) => Own::Nothing,
        Is::Pack => Own::Pack(own),
        Is::None | Is::Package => Own::Unsaid,
    }
}

/// Stock Lean's error for the module file `path`, which another version wrote.
pub fn made_by_another(path: &Path) -> String {
    let e = crate::raw::Error::Made;
    format!("failed to read file '{}', {e}", path.display())
}

/// Whether a slean with another number made the module whose `.olean` files are there, `olean` the first of them (spec 017 FR73). They
/// have no place for the number, but Lake's trace beside them has it. Without a trace nobody can say, and the module is read as stock
/// Lean reads it: `lean -o` made it, or somebody put it there. Nobody asks of the toolchain's own library, which no Lake builds.
fn is_another_s_module(olean: &Path, view: &impl View) -> bool {
    !slean_base::toolchain::is_in_own_library(olean)
        && view.says_another(&Part::Trace.beside(olean)) == Some(true)
}

/// Whether stock Lake has taken over the module whose `.olean` files aren't there, `olean` the first of them: no pack that
/// holds the module says what it is then, and stock Lean has no such module. Stock Lake removes every output that it knows
/// of, and a pack is none, and then
/// - it builds the module, for which it writes its setup file first: the build failed, or its files are gone since;
/// - or it takes the module from its artifact cache, and writes its trace: the files stay in the cache, and only the
///   `lean`s that it runs are told where.
///
/// Both files are stock Lake's when they aren't signed (`slean_base::made::signed`), or can't be read: slean's Lake signs its
/// own, removes stock Lake's before it writes a pack, and an install brings none. Their times say nothing, which a copy may
/// not keep. (Stock Lake writes neither when it's ended after it has removed the outputs, to unpack a module's archive. Then
/// it has removed its own `.olean` files too, and an older module that imports this one stands there as with stock Lean.)
///
/// (Until Dec 23, 2026 only an import that also read `.olean` files asked, of the setup file alone, and went by the times. So
/// `lake env lean` read a module's older version beside a newer one of what it imports, and proved `False` with no axiom,
/// once stock Lake had taken the module from its cache; and `leanchecker` checked the older version of one whose build had
/// failed.)
fn is_stock_lake_s(olean: &Path, view: &impl View) -> bool {
    use slean_base::made::after_the_number;
    if slean_base::toolchain::is_in_own_library(olean) {
        return false;
    }
    let signed = |file: &Path| Some(after_the_number(&view.start(file)?).is_some());
    let trace = Part::Trace.beside(olean);
    if view.exists(&trace) && signed(&trace) == Some(false) {
        return true;
    }
    let Some(setup) = view.start(&setup_file(olean, view)) else {
        return false;
    };
    let Some(says) = after_the_number(&setup) else {
        return true;
    };
    let elsewhere = || {
        let place = std::str::from_utf8(says.strip_prefix(SETUP_AT.as_bytes())?).ok()?;
        let place = slean_base::json::P::of_text(place, 0).string().ok()?;
        signed(Path::new(&*place))
    };
    elsewhere() == Some(false)
}

/// Where the setup file of the module whose `.olean` path is `olean` is looked for: where Lake has it by default,
/// `<build>/ir/A/B.setup.json` for `<build>/lib/lean/A/B.olean`, and beside the `.olean` in a library directory called
/// otherwise, by its path and where it really is. A package that has them elsewhere has a file there that says where
/// ([`setup_at`]).
fn setup_file(olean: &Path, view: &impl View) -> PathBuf {
    let beside = |olean: &Path| {
        let (ir, module) = slean_base::layout::ir_beside(olean)?;
        Some(ir.join(module))
    };
    let really = || beside(&view.real(olean.parent()?)?.join(olean.file_name()?));
    let module = beside(olean).or_else(really);
    Part::Setup.beside(module.as_deref().unwrap_or(olean))
}

/// How a setup file begins that names another one.
const SETUP_AT: &str = "\"setup\": ";

/// For Lake, before it runs `lean` for the module whose `.olean` path is `olean`, with the setup file `setup`: where that isn't
/// what readers look for ([`setup_file`]), the file there and what it says, which leads them to it.
pub fn setup_at(olean: &Path, setup: &Path) -> Option<(PathBuf, String)> {
    let looked_for = setup_file(olean, &Observed);
    if looked_for == setup {
        return None;
    }
    let place = slean_base::json::quoted(&setup.to_string_lossy());
    let says = slean_base::made::signed(&format!("{{{SETUP_AT}{place}}}"));
    Some((looked_for, says))
}

/// What the file at `path` is, by its header.
pub fn is(path: &Path) -> Is {
    head(path).map_or(Is::None, |head| Is::of(&head))
}

/// spec 017 FR77: whether the `.slean` at `path` says that there's no such module: a build has ended it ([`crate::lake_traces::end`]), or it holds nothing, since the module was hidden ([`hide`])
/// or was to be made again and couldn't be. (One that holds anything else and is no pack is damaged.)
pub fn says_none(path: &Path) -> bool {
    let mut head = Vec::new();
    let first = std::fs::File::open(path).map(|file| std::io::Read::take(file, 8));
    let read = first.and_then(|mut first| std::io::Read::read_to_end(&mut first, &mut head));
    read.is_ok() && (head.is_empty() || crate::lake_traces::is_ended(&head))
}

/// Whether the file at `path` is a pack that a slean with another number made (spec 017 FR73).
pub fn is_another_s(path: &Path) -> bool {
    head(path).is_some_and(|head| crate::raw::is_pack(&head) && !crate::raw::is_ours(&head))
}

/// The first bytes of the file at `path`, which say what kind of pack it is and whose; `None` of one that has fewer.
fn head(path: &Path) -> Option<[u8; crate::raw::MADE_AT + 16]> {
    let mut head = [0; _];
    let mut file = std::fs::File::open(path).ok()?;
    std::io::Read::read_exact(&mut file, &mut head).ok()?;
    Some(head)
}

/// The pack that `module` of the directory `dir` is in, if it's in one, for Lake's builds ([`Observed`]). (One in a pack
/// that can't be read is built again.)
pub fn find(dir: &Path, module: &Name) -> Option<Held> {
    match module_in(&Observed, dir, module).ok()?? {
        Found::Held(held) => Some(held),
        Found::Files(_) | Found::Other(_) => None,
    }
}

/// spec 017 DEC-12: takes `module` of `dir` out of the package pack holding it, which
/// nothing removes a module from: a `.slean` of its own that holds nothing hides it, from the
/// removal of the module's outputs, before Lake builds it again, until the build writes the module
/// there. (Its version before stayed there to be imported once the build had failed, beside the new
/// version of what it imports: `False` followed from the two, with no axiom, Dec 21.)
pub fn hide(dir: &Path, module: &Name) -> std::io::Result<()> {
    let mut packs = packages(&Now, dir).flatten();
    // (one that nobody can read may have it)
    if !packs.any(|here| !matches!(here.row_of(module), Ok(None))) {
        return Ok(());
    }
    let own = modname::path(dir, module, Part::Slean);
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

/// A number for each part file of a module, and the content id of the pack that has the module.
pub type PartHashes = (Vec<(Part, u64)>, [u8; 32]);

/// spec 017 FR50: what the module's own pack at `path` says itself for each of its part files ([`adapter::part_hashes`]), read each time.
pub fn part_sums_of(path: &Path) -> Option<PartHashes> {
    let pack = install::open(path).ok()?;
    let own = pack.profile == crate::format::Profile::Module as u8;
    let sums = own.then(|| adapter::part_hashes(&pack))??;
    Some((sums, pack.key().content_id()))
}

/// spec 017 FR50: what stands for each part file of the module whose own pack is at `path` in Lake's traces: Lake's hash of the official file, once a build of Lake's has
/// written that down there ([`crate::grown::Hashes`]), which all of slean's do. So it's what the trace of a module above says that official Lean made. Else, where `lean -o`
/// was run by itself, what the pack says ([`part_sums_of`]).
pub fn part_hashes_of(path: &Path) -> Option<PartHashes> {
    let (sums, id) = part_sums_of(path)?;
    // (of another pack they say nothing: a build may have put its own there since)
    let hashes = crate::lake_traces::hashes_in(path).filter(|its| its.of == id);
    Some((hashes.map_or(sums, |its| its.each), id))
}

/// spec 017 FR50: [`part_hashes_of`] for whoever believes nothing that's written down: all of the pack is read, and what it says and what was written there is worked out
/// again.
pub fn part_hashes_looked_at(path: &Path) -> Result<PartHashes, String> {
    let at = |e: &dyn std::fmt::Display| format!("{}: {e}", path.display());
    let pack = install::open(path).map_err(|e| at(&e))?;
    if !pack.form().part_sums_are_right() {
        return Err(at(&crate::raw::Error::Altered));
    }
    let id = pack.key().content_id();
    if crate::lake_traces::hashes_in(path).is_some_and(|its| its.of == id) {
        return official_hashes(path).map(|its| (its.each, its.of));
    }
    let sums = adapter::part_hashes(&pack).ok_or_else(|| at(&"no module's own pack"))?;
    Ok((sums, id))
}

/// spec 017 FR50: Lake's hash of each official file that the module's own pack at `path` gives, worked out of these files.
pub fn official_hashes(path: &Path) -> Result<crate::grown::Hashes, String> {
    let at = |e: &dyn std::fmt::Display| format!("{}: {e}", path.display());
    let pack = install::open(path).map_err(|e| at(&e))?;
    let (mut each, mut of_no_part) = (Vec::new(), None);
    let files = adapter::for_each_module_file(&pack, |info, bytes| {
        match Part::of_level(info.level) {
            Some(part) => each.push((part, crate::records::lake_hash(&bytes))),
            None => of_no_part = Some(info.level),
        }
        Ok(())
    });
    files.map_err(|e| at(&e))?;
    match (of_no_part, each.is_empty()) {
        (Some(level), _) => Err(at(&format!("a part of level {level}"))),
        (None, true) => Err(at(&"no module's own pack")),
        (None, false) => Ok(crate::grown::Hashes {
            of: pack.key().content_id(),
            each,
        }),
    }
}

/// spec 017 FR48: what a module's own pack says of its content: what stands for its part files ([`part_hashes_bytes`]). A proof-term cache entry that names an import by them is still good when the same module is
/// written again.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Content {
    /// The module.
    pub name: Name,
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
    use slean_base::name;

    /// spec 017 FR45: a module whose `.olean` exists is held by no pack of its own; one without it
    /// is held by its own `.slean` only when that is a pack.
    #[test]
    fn a_module_is_held_by_its_own_pack_only() {
        let d = std::env::temp_dir().join(format!("slean-pack-held-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("A")).unwrap();
        std::fs::write(d.join("A/B.slean"), b"SLEANDB1 not a pack").unwrap();
        assert_eq!(
            find(&d, &name!("A.B").into()),
            None,
            "a value store is no pack"
        );
        std::fs::write(d.join("A/C.olean"), b"").unwrap();
        std::fs::write(d.join("A/C.slean"), b"").unwrap();
        assert_eq!(find(&d, &name!("A.C").into()), None, "the .olean is read");
        assert_eq!(find(&d, &name!("A.D").into()), None);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR54: whoever looks for many modules in one go finds each where one finds it who asks for that alone; a pack he opens once, and what's put into a directory that wasn't there he
    /// doesn't see.
    #[test]
    fn many_modules_in_one_go_are_found_where_each_is() {
        let d = std::env::temp_dir().join(format!("slean-pack-go-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("A/C")).unwrap();
        let module = |m: &names::Name| crate::adapter::empty_module(m, Vec::new());
        let its = Pack::of_bytes(module(&name!("A.P").into())).unwrap();
        std::fs::write(
            d.join(install::CORE),
            crate::merge::package(&[&its]).unwrap(),
        )
        .unwrap();
        std::fs::write(d.join("A/B.slean"), module(&name!("A.B").into())).unwrap();
        std::fs::write(d.join("A/C/D.olean"), b"").unwrap();
        let go = InOneGo::default();
        let modules = ["A.B", "A.C.D", "A.P", "A.C.No", "B.No", "B.C.No", "core"];
        let modules = modules.map(|m| m.split('.').map(names::Part::Str).collect::<Name>());
        let of = |view: &dyn Fn(&Name) -> Result<Option<Found>, Unread>| {
            modules.each_ref().map(|m| view(m).unwrap())
        };
        let alone = of(&|m| module_in(&Now, &d, m));
        assert_eq!(alone.iter().filter(|found| found.is_some()).count(), 3);
        for _ in 0..2 {
            assert_eq!(of(&|m| module_in(&go, &d, m)), alone);
        }
        std::fs::remove_file(d.join(install::CORE)).unwrap();
        std::fs::create_dir_all(d.join("B/C")).unwrap();
        std::fs::write(d.join("B/C/No.olean"), b"").unwrap();
        std::fs::write(d.join("A/C/No.olean"), b"").unwrap();
        assert!(go.exists(&d.join(install::CORE)) && go.pack(&d.join(install::CORE)).is_ok());
        // (Windows finds the first, and Linux doesn't: as each says to one who asks for that alone)
        for up in ["Z/../A/B.slean", "A/../A/B.slean"] {
            assert_eq!(go.exists(&d.join(up)), Now.exists(&d.join(up)), "{up}");
        }
        assert_eq!(module_in(&go, &d, &modules[5]).unwrap(), None);
        assert!(module_in(&go, &d, &modules[3]).unwrap().is_some());
        assert!(
            module_in(&InOneGo::default(), &d, &modules[5])
                .unwrap()
                .is_some()
        );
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
            let bytes = match profile {
                Profile::Module => crate::adapter::empty_module(&name!("core").into(), Vec::new()),
                _ => crate::merge::package(&[]).unwrap(),
            };
            std::fs::write(&core, bytes).unwrap();
            assert_eq!(own_by(&olean, &Now), says);
            assert_eq!(own_by(&olean, &Observed), says);
        }
        let _ = std::fs::remove_dir_all(&d);
    }
}
