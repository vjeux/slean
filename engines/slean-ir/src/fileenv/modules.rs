//! spec 015 FR107: the modules that a build's objects are made of, each found and read once for all of them.
//!
//! An object holds code of the modules that its own imports, so whoever makes one opens thousands of others, and a build makes thousands
//! of objects. An environment takes a module as another one has read it, and once everything's made of it, it looks whether the module's
//! files are still what they were for that reading ([`FileEnv::is_as_its_files`]). If all are, it's what one makes who reads the files
//! himself (`proofs/SharedReading.lean`). Which of the modules an environment has, it says itself ([`FileEnv`]).

use super::*;
use slean_base::file::{FileId, Kind};
use slean_base::sync::Mutex;
use slean_olean::file::{Told, Version};
use slean_pack::held::{InOneGo, Is, Unread, View};
use slean_pack::raw::Pack;
use std::cell::RefCell;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering::SeqCst};

/// The number of a module in [`Declared`].
pub(super) type Number = u32;

/// A moment, by how many environments of the table had begun then.
pub(super) type Time = u64;

/// Modules, each read once from its files for all environments that take it, while these stay as they are ([`Modules::shared`]). The other
/// kind is one environment's own: that reads each module itself, and has it here for nobody.
pub struct Modules {
    /// How an environment whose own this is sees the files, which looks for all of its modules at once.
    alone: Option<InOneGo>,
    begun: AtomicU64,
    /// The directory that the modules of each package are in, of each search path that they're looked for in.
    dirs: Slots<Vec<PathBuf>, PathBuf>,
    /// Each module, by its name and the directory that it's in.
    modules: Slots<PathBuf, (Number, Arc<Module>)>,
    declared: Declared,
    /// The packs that were looked in for a module, held for as long as the table is (spec 015 FR55): of those that nobody has, the
    /// process keeps eight, and looked each up again for each module otherwise.
    packs: Mutex<FxMap<usize, Arc<Pack>>>,
}

/// The declarations of some modules by the hash of their names (`Name.hash`, cached in each name object): the module and the
/// place in its `decls`. A name is looked up by its hash and only the names of equal hash are compared, so no
/// declaration's name is decoded to index it (spec 015 FR34: decoding and hashing `Lean`'s 180,000 names was most of a
/// shim's time).
pub(super) struct Declared {
    count: AtomicU32,
    by_hash: [RwLock<FxMap<u64, Places>>; SHARDS],
    /// The hashes that more than one declaration has.
    twice: Mutex<Vec<u64>>,
}

const SHARDS: usize = 64;

/// Where the declarations of a hash are.
enum Places {
    One(Number, u32),
    More(Vec<(Number, u32)>),
}

/// What was read under a name, by where it was looked for.
type Slots<K, T> = RwLock<FxMap<Name, Vec<(K, Slot<T>)>>>;

/// The last reading, once there's one; who reads has the lock.
type Slot<T> = Arc<Mutex<Option<Arc<Kept<T>>>>>;

/// A module that an environment gets of a table: with its number there, or read for itself, with the hashes of the names it declares.
pub(super) type GotModule = Got<(Number, Arc<Module>), (Module, Vec<u64>)>;

/// What an environment gets of a table.
pub(super) enum Got<T, U> {
    /// What others have too: for whoever looks at its files later ([`Modules::is_since`]).
    Kept(Arc<Kept<T>>),
    /// What it has read for itself, now.
    Own(U),
}

/// What was read of files, for all who ask.
pub(super) struct Kept<T> {
    pub is: T,
    files: Vec<Noted>,
    /// Whether nobody has seen a change of any file. (Each would show: [`Noted::shows`].)
    lasts: AtomicBool,
    /// The last moment that's known to be before all of the reading, or before a look that found the files as they were.
    at: AtomicU64,
}

/// What a path was, right before it was asked for more.
struct Noted {
    path: PathBuf,
    id: Option<FileId>,
    /// What that tells of later changes, and which version of the file it was.
    told: Told,
    version: Option<Version>,
    /// Whether all of the file counts, and nothing in its first 4 KiB says what the rest is: Lean's own files.
    whole: bool,
    /// Where the directory really is, if that was asked.
    real: Option<Option<PathBuf>>,
}

impl Noted {
    fn of(path: &Path) -> Noted {
        let id = FileId::at(path, true);
        let file = match id.map(|id| id.kind()) {
            // (that's all that's asked)
            None | Some(Kind::Dir) => None,
            Some(Kind::File) => Some(slean_olean::file::open(path).ok()),
            Some(Kind::Link | Kind::Other) => Some(None),
        };
        let (id, told, version) = match file {
            None => (id, Told::All, None),
            Some(None) => (id, Told::None, None),
            Some(Some(file)) => (Some(file.id()), file.told(), Some(file.number())),
        };
        Noted {
            path: path.to_path_buf(),
            id,
            told,
            version,
            whole: false,
            real: None,
        }
    }

    /// Whether a later change of it shows (spec 011 FR32, FR33).
    fn shows(&self) -> bool {
        self.told == Told::All || !self.whole && self.told.lasts()
    }

    /// Whether it's still that.
    fn is_same(&self) -> bool {
        let now = FileId::at(&self.path, true);
        let is_dir = |id: &Option<FileId>| id.is_some_and(|id| id.kind() == Kind::Dir);
        if is_dir(&self.id) {
            // (no more is asked of one; its times say what came into it)
            let real = |real: &Option<PathBuf>| Now.real(&self.path) == *real;
            return is_dir(&now) && self.real.as_ref().is_none_or(real);
        }
        let version = || {
            slean_olean::file::open(&self.path)
                .ok()
                .map(|file| file.number())
        };
        now == self.id && (self.told == Told::All || version() == self.version)
    }
}

/// The file system as it is, with a list of what it's asked for, where somebody else may take what comes of it.
#[derive(Default)]
struct Asked {
    notes: RefCell<Vec<Noted>>,
    packs: RefCell<Vec<Arc<Pack>>>,
}

impl Asked {
    /// What's at `path`.
    fn note(&self, path: &Path) -> Option<FileId> {
        self.noted(path, |noted| noted.id)
    }

    /// Whether there's a file at `path`, which may be asked for more.
    fn is_file(&self, path: &Path) -> bool {
        let id = self.note(path);
        id.is_some_and(|id| id.kind() != Kind::Dir)
    }

    /// Notes that the file at `path` wasn't read, though it's there: that may be so for a moment only.
    fn note_unread(&self, path: &Path) {
        self.noted(path, |noted| noted.told = Told::None);
    }

    /// Notes that all of the file at `path` counts.
    fn note_whole(&self, path: &Path) {
        self.noted(path, |noted| noted.whole = true);
    }

    fn noted<T>(&self, path: &Path, k: impl FnOnce(&mut Noted) -> T) -> T {
        let mut notes = self.notes.borrow_mut();
        let at = notes.iter().position(|noted| noted.path == path);
        let at = at.unwrap_or_else(|| {
            notes.push(Noted::of(path));
            notes.len() - 1
        });
        k(&mut notes[at])
    }
}

impl View for Asked {
    fn exists(&self, path: &Path) -> bool {
        self.note(path).is_some()
    }
    fn is_dir(&self, path: &Path) -> bool {
        self.note(path).is_some_and(|id| id.kind() == Kind::Dir)
    }
    fn is(&self, path: &Path) -> Is {
        if !self.is_file(path) {
            return Is::None;
        }
        let is = Now.is(path);
        if is == Is::None {
            self.note_unread(path);
        }
        is
    }
    fn pack(&self, path: &Path) -> Result<Arc<Pack>, Unread> {
        self.note(path);
        let pack = Now.pack(path);
        match &pack {
            Ok(pack) => self.packs.borrow_mut().push(pack.clone()),
            Err(_) => self.note_unread(path),
        }
        pack
    }
    fn real(&self, path: &Path) -> Option<PathBuf> {
        let real = || Now.real(path);
        self.noted(path, |noted| noted.real.get_or_insert_with(real).clone())
    }
    fn start(&self, path: &Path) -> Option<Vec<u8>> {
        if !self.is_file(path) {
            return None;
        }
        let start = Now.start(path);
        if start.as_ref().is_none_or(Vec::is_empty) {
            self.note_unread(path);
        }
        start
    }
    fn says_another(&self, path: &Path) -> Option<bool> {
        if !self.is_file(path) {
            return None;
        }
        let says = Now.says_another(path);
        if says.is_none() {
            self.note_unread(path);
        }
        says
    }
}

impl Default for Modules {
    fn default() -> Modules {
        Modules {
            alone: Some(InOneGo::default()),
            begun: AtomicU64::new(0),
            dirs: Slots::default(),
            modules: Slots::default(),
            declared: Declared::default(),
            packs: Mutex::default(),
        }
    }
}

impl Modules {
    /// Modules that many environments take.
    pub fn shared() -> Modules {
        Modules {
            alone: None,
            ..Modules::default()
        }
    }

    /// A moment for an environment that begins now.
    pub(super) fn begin(&self) -> Time {
        self.begun.fetch_add(1, SeqCst) + 1
    }

    /// What the modules declare that it has.
    pub(super) fn declared(&self) -> &Declared {
        &self.declared
    }

    /// The module `m`, which an import finds in the directory `dir`: as it was read last, for whoever looks at its files later; or with
    /// `since`, as they are after that. One that a later change may not show of, whoever asks reads for himself: with the hashes of the names
    /// it declares. (One that isn't there or can't be read isn't kept: whoever asks next looks again.)
    pub(super) fn module(
        &self,
        dir: &Path,
        m: &Name,
        since: Option<Time>,
    ) -> Result<GotModule, String> {
        let not_found = || format!("module {m} not found in {}", dir.display());
        let read = |place: Place, (img, olean): (Src, Olean)| {
            Module::read(m.clone(), Some(place.dir), img, olean, &mut Decoder::new())
        };
        if let Some(go) = &self.alone {
            let place = Place::in_dir(go, dir, m)?.ok_or_else(not_found)?;
            let opened = place.read(&mut |p| match go.opened(p) {
                Some(pack) => PackSrc::of(p, pack),
                None => PackSrc::open(p),
            })?;
            return Ok(Got::Own(read(place, opened)?));
        }
        let find = |asked: &Asked| {
            let place = Place::in_dir(asked, dir, m)?.ok_or_else(not_found)?;
            // (each of Lean's own files that's read then, or later on for the module's attributes)
            if let Some(ir) = &place.ir {
                for file in [&Part::IrSig.beside(ir), ir] {
                    asked.note_whole(file);
                }
            }
            if let Some(Found::Files(olean)) = &place.data {
                for part in [Part::Olean, Part::Server, Part::Private] {
                    asked.note_whole(&part.beside(olean));
                }
            }
            Ok(place)
        };
        let open = |place: &Place| place.read(&mut |p| PackSrc::open(p));
        let share = |place: Place, before: Option<&(Number, Arc<Module>)>| {
            let opened = open(&place)?;
            let is_same = |(_, m): &&(Number, Arc<Module>)| m.is_in(&opened.0, &opened.1);
            if let Some(before) = before.filter(is_same) {
                // (Lake writes its records into a module's pack, which stays the one it is)
                return Ok(before.clone());
            }
            let (module, hashes) = read(place, opened)?;
            Ok((self.declared.add(hashes), Arc::new(module)))
        };
        let slot = || self.slot_of(dir, m);
        Ok(match self.get(slot, since, is_whole, find, share)? {
            Got::Kept(kept) => Got::Kept(kept),
            Got::Own(place) => {
                let opened = open(&place)?;
                Got::Own(read(place, opened)?)
            }
        })
    }

    fn slot_of(&self, dir: &Path, m: &Name) -> Slot<(Number, Arc<Module>)> {
        slot(&self.modules, m, |of| *of == *dir, || dir.to_path_buf())
    }

    /// The module `m` as [`Modules::module`] gives it, if somebody has read it.
    pub(super) fn known(&self, dir: &Path, m: &Name, since: Option<Time>) -> Option<GotModule> {
        if self.alone.is_some() {
            return None;
        }
        let slot = self.slot_of(dir, m);
        let last = slot.lock().unwrap();
        self.will_do(last.as_ref(), since, is_whole).map(Got::Kept)
    }

    /// What was read `last`, if that `is_whole` and will do for whoever asks `since` then.
    fn will_do<T>(
        &self,
        last: Option<&Arc<Kept<T>>>,
        since: Option<Time>,
        is_whole: impl Fn(&T) -> bool,
    ) -> Option<Arc<Kept<T>>> {
        let is_so = |kept: &&Arc<Kept<T>>| match since {
            None => kept.lasts.load(SeqCst),
            Some(since) => self.is_since(kept, since),
        };
        last.filter(|kept| is_whole(&kept.is))
            .filter(is_so)
            .cloned()
    }

    /// The directory of `dirs` that an import looks for the module `m` in, as [`Modules::module`] says a module.
    pub(super) fn dir(
        &self,
        dirs: &[PathBuf],
        m: &Name,
        since: Option<Time>,
    ) -> Result<Got<PathBuf, PathBuf>, String> {
        let root = m.parts().next().unwrap_or(names::Part::Str(""));
        let package = Name::from(names::Name::ANONYMOUS.with(root));
        let of = |found: Result<Option<&Path>, Unread>| {
            let found = found.map_err(|e| e.to_string())?;
            let found = found.ok_or_else(|| format!("module {m} not found in {dirs:?}"))?;
            Ok::<_, String>(found.to_path_buf())
        };
        if let Some(go) = &self.alone {
            return Ok(Got::Own(of(directory(go, dirs, root))?));
        }
        let find = |asked: &Asked| of(directory(asked, dirs, root));
        let slot = || slot(&self.dirs, &package, |of| of == dirs, || dirs.to_vec());
        self.get(slot, since, |_| true, find, |dir, _| Ok(dir))
    }

    /// What the `slot` has if that `is_whole` and will do for whoever asks `since` then; else what `find` finds. If a change of each file that
    /// was asked for it would show, that's kept for all, as what `share` makes of it and of what was there before. Else it's for whoever asks
    /// alone, who has let go of the slot then: nobody waits for what he won't get.
    fn get<T, U>(
        &self,
        slot: impl FnOnce() -> Slot<T>,
        since: Option<Time>,
        is_whole: impl Fn(&T) -> bool,
        find: impl FnOnce(&Asked) -> Result<U, String>,
        share: impl FnOnce(U, Option<&T>) -> Result<T, String>,
    ) -> Result<Got<T, U>, String> {
        let slot = slot();
        let mut last = slot.lock().unwrap();
        if let Some(kept) = self.will_do(last.as_ref(), since, &is_whole) {
            return Ok(Got::Kept(kept));
        }
        let before = last.as_ref().filter(|kept| is_whole(&kept.is)).cloned();
        let at = AtomicU64::new(self.begun.load(SeqCst));
        let asked = Asked::default();
        let found = find(&asked)?;
        let packs = asked.packs.into_inner().into_iter();
        let packs = packs.map(|pack| (Arc::as_ptr(&pack) as usize, pack));
        self.packs.lock().unwrap().extend(packs);
        let files = asked.notes.into_inner();
        if !files.iter().all(Noted::shows) {
            return Ok(Got::Own(found));
        }
        let new = Arc::new(Kept {
            is: share(found, before.as_ref().map(|before| &before.is))?,
            files,
            lasts: true.into(),
            at,
        });
        *last = Some(new.clone());
        Ok(Got::Kept(new))
    }

    /// Whether what was read of `kept`'s files is what they said at a moment after `since`: it was read then, or somebody has looked at them
    /// then, or does now, and each is what it was.
    pub(super) fn is_since<T>(&self, kept: &Kept<T>, since: Time) -> bool {
        if kept.at.load(SeqCst) >= since {
            return true;
        }
        let now = self.begun.load(SeqCst);
        let same = kept.lasts.load(SeqCst) && kept.files.iter().all(Noted::is_same);
        match same {
            true => drop(kept.at.fetch_max(now, SeqCst)),
            false => kept.lasts.store(false, SeqCst),
        }
        same
    }
}

/// Whether nothing of the module's files was found damaged.
fn is_whole((_, m): &(Number, Arc<Module>)) -> bool {
    !m.has_failed()
}

impl Default for Declared {
    fn default() -> Declared {
        Declared {
            count: AtomicU32::new(0),
            by_hash: std::array::from_fn(|_| RwLock::default()),
            twice: Mutex::default(),
        }
    }
}

impl Declared {
    /// Adds a module, whose declarations' names have these hashes, in their order.
    pub(super) fn add(&self, hashes: Vec<u64>) -> Number {
        let number = self.count.fetch_add(1, SeqCst);
        let mut twice = Vec::new();
        let mut of_shard: [Vec<(u64, u32)>; SHARDS] = std::array::from_fn(|_| Vec::new());
        for (k, h) in hashes.into_iter().enumerate() {
            of_shard[shard(h)].push((h, k as u32));
        }
        for (its, by_hash) in of_shard.into_iter().zip(&self.by_hash) {
            if its.is_empty() {
                continue;
            }
            let mut by_hash = by_hash.write().unwrap();
            for (h, k) in its {
                use std::collections::hash_map::Entry;
                match by_hash.entry(h) {
                    Entry::Vacant(e) => drop(e.insert(Places::One(number, k))),
                    Entry::Occupied(mut e) => match e.get_mut() {
                        Places::More(all) => all.push((number, k)),
                        Places::One(n, j) => {
                            let both = vec![(*n, *j), (number, k)];
                            e.insert(Places::More(both));
                            twice.push(h);
                        }
                    },
                }
            }
        }
        self.twice.lock().unwrap().extend(twice);
        number
    }

    /// The declarations whose names have the hash `h`, of the modules that have a `place`: that, and the declaration's in the module.
    pub(super) fn with_hash(
        &self,
        h: u64,
        place: impl Fn(Number) -> Option<usize>,
    ) -> Vec<(usize, u32)> {
        let by_hash = self.by_hash[shard(h)].read().unwrap();
        let here = |&(n, k): &(Number, u32)| Some((place(n)?, k));
        match by_hash.get(&h) {
            None => Vec::new(),
            Some(Places::One(n, k)) => here(&(*n, *k)).into_iter().collect(),
            Some(Places::More(all)) => all.iter().filter_map(here).collect(),
        }
    }

    /// The hashes that more than one declaration has, of its modules' and `other`'s; in order, each once.
    pub(super) fn more_than_once(&self, other: &Declared) -> Vec<u64> {
        let mut twice = self.twice.lock().unwrap().clone();
        twice.extend(&*other.twice.lock().unwrap());
        for (a, b) in self.by_hash.iter().zip(&other.by_hash) {
            let (a, b) = (a.read().unwrap(), b.read().unwrap());
            let (few, many) = match a.len() < b.len() {
                true => (&a, &b),
                false => (&b, &a),
            };
            twice.extend(few.keys().filter(|h| many.contains_key(h)));
        }
        twice.sort_unstable();
        twice.dedup();
        twice
    }
}

fn shard(h: u64) -> usize {
    (h >> 58) as usize
}

/// The slot under `name` of the place that `is` it, made for the place `of` if there's none.
fn slot<K, T>(
    all: &Slots<K, T>,
    name: &Name,
    is: impl Fn(&K) -> bool,
    of: impl FnOnce() -> K,
) -> Slot<T> {
    let its = |all: &Vec<(K, Slot<T>)>| {
        let its = all.iter().find(|(of, _)| is(of));
        its.map(|(_, slot)| slot.clone())
    };
    let known = all.read().unwrap().get(name).and_then(its);
    known.unwrap_or_else(|| {
        let mut all = all.write().unwrap();
        let all = all.entry(name.clone()).or_default();
        its(all).unwrap_or_else(|| {
            let slot = Slot::default();
            all.push((of(), slot.clone()));
            slot
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A directory with modules of a test's, each what a module of `Init` is, in packs of their own.
    struct Packed {
        dir: PathBuf,
        lib: PathBuf,
        /// A directory that's looked in first.
        before: Option<PathBuf>,
    }

    impl Packed {
        fn new(test: &str) -> Packed {
            let lib = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
            let dir = format!("slean-ir-{test}-{}", std::process::id());
            let dir = std::env::temp_dir().join(dir);
            let _ = std::fs::remove_dir_all(&dir);
            let packed = Packed {
                dir,
                lib: lib.join("lib/lean"),
                before: None,
            };
            std::fs::create_dir_all(packed.dir.join("P")).unwrap();
            packed
        }

        fn file(&self, m: &str) -> PathBuf {
            self.dir.join(format!("P/{m}.slean"))
        }

        /// `P.<m>` with what `Init/<olean>` has, put in the place of what's there, as Lake does.
        fn write(&self, m: &str, olean: &str) {
            let img = Image::open_module(&self.lib.join("Init").join(olean)).unwrap();
            let name = Name::from_dotted(&format!("P.{m}"));
            let pack = slean_pack::adapter::module_pack(&name, &img, None, vec![]).unwrap();
            let new = self.dir.join("new");
            std::fs::write(&new, pack).unwrap();
            std::fs::rename(new, self.file(m)).unwrap();
        }

        /// Until the system says of the files that a change would show.
        fn settle(&self) {
            let tells = |entry: std::io::Result<std::fs::DirEntry>| {
                Noted::of(&entry.unwrap().path()).shows()
            };
            while !std::fs::read_dir(self.dir.join("P")).unwrap().all(tells) {
                std::thread::sleep(std::time::Duration::from_millis(50));
            }
        }

        /// The environment of `P.<m>` that takes its modules of `table`.
        fn open(&self, table: &Arc<Modules>, m: &str) -> Result<FileEnv, String> {
            self.opened(FileEnv::among(table), m)
        }

        /// The one that looks at each as it takes it.
        fn open_now(&self, table: &Arc<Modules>, m: &str) -> Result<FileEnv, String> {
            self.opened(FileEnv::among_as_they_are(table), m)
        }

        fn opened(&self, env: FileEnv, m: &str) -> Result<FileEnv, String> {
            let dirs = [&self.dir, &self.lib].into_iter();
            let dirs: Vec<PathBuf> = self.before.iter().chain(dirs).cloned().collect();
            env.with(&[Name::from_dotted(&format!("P.{m}"))], &dirs[..])
        }
    }

    impl Drop for Packed {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.dir);
        }
    }

    /// Which reading of its last module an environment has.
    fn reading(env: &FileEnv) -> *const Module {
        Arc::as_ptr(env.mods.last().unwrap())
    }

    fn declares(env: &FileEnv, f: &str) -> bool {
        env.find(&Name::from_dotted(f)).is_some()
    }

    /// spec 015 FR107: an environment whose modules were read on several threads has them in the order of the imports, each once, as one that reads one after the other: the first of a table, one that
    /// finds some of them there, and one that looks at each as it takes it. What's wrong with one is said as that one says it.
    #[test]
    fn modules_read_on_several_threads_come_in_the_order_of_the_imports() {
        let packed = Packed::new("threads");
        packed.write("M", "Data/List/Lemmas.olean");
        packed.settle();
        fn in_order(dirs: &[&Path], m: &Name, all: &mut Vec<String>) {
            let file = |of: &Path| Part::Olean.at(of.join(m.to_string().replace('.', "/")));
            if all.contains(&m.to_string()) {
                return;
            }
            let at = all.len();
            all.push(m.to_string());
            let file = dirs.iter().map(|dir| file(dir)).find(|file| file.is_file());
            let img = Image::open_module(&file.unwrap()).unwrap();
            let md = ModuleData::read(&img, img.root()).unwrap();
            let own = all.remove(at);
            for import in slean_olean::module::import_statements(&img, img.root()).unwrap() {
                in_order(dirs, &img.name(import.module).unwrap().into(), all);
            }
            assert!(md.is_module);
            all.push(own);
        }
        let mut stock = Vec::new();
        for m in ["Init.Data.List.Lemmas"] {
            in_order(&[&packed.lib], &Name::from_dotted(m), &mut stock);
        }
        *stock.last_mut().unwrap() = "P.M".into();
        let names = |env: FileEnv| -> Vec<String> {
            assert!(env.read.is_empty() && env.is_as_its_files());
            env.mods.iter().map(|m| m.name.to_string()).collect()
        };
        assert!(stock.len() > 50, "{}", stock.len());
        let table = Arc::new(Modules::shared());
        assert_eq!(names(packed.open(&table, "M").unwrap()), stock);
        assert_eq!(names(packed.open(&table, "M").unwrap()), stock);
        assert_eq!(names(packed.open_now(&table, "M").unwrap()), stock);
        let own = Arc::new(Modules::default());
        assert_eq!(names(packed.open(&own, "M").unwrap()), stock);
        // one whose imports aren't there
        let (mut lost, lib) = (Packed::new("lost"), packed.lib.clone());
        lost.write("N", "Data/List/Lemmas.olean");
        lost.settle();
        lost.lib = lost.dir.join("nowhere");
        let table = Arc::new(Modules::shared());
        let why = || lost.open(&table, "N").err().unwrap();
        let first = why();
        assert!(first.contains("module Init"), "{first}");
        assert_eq!(why(), first);
        // and are, by the next time that somebody asks
        lost.lib = lib;
        lost.write("M", "Data/List/Lemmas.olean");
        lost.settle();
        assert_eq!(names(lost.open(&table, "M").unwrap()), stock);
    }

    /// spec 015 FR107: a module is read once for all the environments of a table; one that was written since isn't taken for what it
    /// was, whether that was before an environment took it or after.
    #[test]
    fn a_module_is_taken_only_while_its_files_are_as_they_were() {
        let packed = Packed::new("taken");
        packed.write("M", "Coe.olean");
        packed.settle();
        let table = Arc::new(Modules::shared());
        let open = || packed.open(&table, "M").unwrap();
        let (a, b) = (open(), open());
        assert_eq!(reading(&a), reading(&b));
        assert!(a.is_as_its_files() && b.is_as_its_files());
        assert!(!declares(&a, "Fin.add"));
        // written before `c` begins, which finds it out at its end; the next one has the new module
        packed.write("M", "Data/Fin/Basic.olean");
        packed.settle();
        let c = open();
        assert!(!c.is_as_its_files());
        let d = open();
        assert!(d.is_as_its_files() && declares(&d, "Fin.add"));
        assert_ne!(reading(&c), reading(&d));
        // written after `e` has taken it; and who looks as he takes it has the new one at once
        let e = open();
        packed.write("M", "Coe.olean");
        packed.settle();
        let f = packed.open_now(&table, "M").unwrap();
        assert!(!e.is_as_its_files() && f.is_as_its_files());
        assert!(declares(&e, "Fin.add") && !declares(&f, "Fin.add"));
        // the records that Lake writes into a module's pack leave it the module it was
        slean_pack::lake_traces::fill_pack(&packed.file("M"), &Default::default()).unwrap();
        packed.settle();
        assert!(!open().is_as_its_files());
        let g = open();
        assert!(g.is_as_its_files());
        assert_eq!(reading(&f), reading(&g));
    }

    /// spec 015 FR107: a module that isn't there is looked for again by the next environment, which finds it once it's built.
    #[test]
    fn a_module_that_isn_t_built_yet_is_looked_for_again() {
        let packed = Packed::new("not-yet");
        let table = Arc::new(Modules::shared());
        let missing = packed.open(&table, "M").err().unwrap();
        assert!(missing.contains("not found"), "{missing}");
        packed.write("M", "Coe.olean");
        packed.settle();
        let env = packed.open(&table, "M").unwrap();
        assert!(env.is_as_its_files() && !declares(&env, "Fin.add"));
        // the directory of its package is the first that has it, once that is there
        let mut packed = packed;
        packed.before = Some(packed.dir.join("first"));
        let env = packed.open(&table, "M").unwrap();
        assert!(env.is_as_its_files() && !declares(&env, "Fin.add"));
        let first = packed.dir.join("first/P");
        std::fs::create_dir_all(&first).unwrap();
        packed.write("N", "Data/Fin/Basic.olean");
        std::fs::rename(packed.file("N"), first.join("M.slean")).unwrap();
        assert!(!packed.open(&table, "M").unwrap().is_as_its_files());
        let env = packed.open(&table, "M").unwrap();
        assert!(env.is_as_its_files() && declares(&env, "Fin.add"));
        // and one that's gone is gone
        std::fs::remove_file(first.join("M.slean")).unwrap();
        assert!(packed.open_now(&table, "M").is_err());
    }

    /// spec 015 FR107, spec 011 FR33: Lean's own files say at their start nothing of the rest. Where the system doesn't tell of every change
    /// to one, it's read anew for each environment. (Red first: with `Told::Most` for all files.)
    #[cfg(target_os = "linux")]
    #[test]
    fn a_loose_file_is_shared_only_where_every_change_shows() {
        let memory = Path::new("/dev/shm");
        let dir = memory.join(format!("slean-ir-loose-{}", std::process::id()));
        if !memory.is_dir() {
            return;
        }
        let lib = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
        let lib = lib.join("lib/lean");
        std::fs::create_dir_all(dir.join("Init")).unwrap();
        for file in ["Prelude.ir", "Prelude.ir.sig", "Prelude.olean"] {
            std::fs::copy(lib.join("Init").join(file), dir.join("Init").join(file)).unwrap();
        }
        std::thread::sleep(slean_base::file::SETTLED + std::time::Duration::from_millis(100));
        let file = slean_olean::file::open(&dir.join("Init/Prelude.ir")).unwrap();
        let table = Arc::new(Modules::shared());
        let open = || {
            let prelude = Name::from_dotted("Init.Prelude");
            let env = FileEnv::among(&table);
            env.with(&[prelude], std::slice::from_ref(&dir)).unwrap()
        };
        let (a, b) = (open(), open());
        assert!(a.is_as_its_files() && b.is_as_its_files());
        let is_shared = file.told() == Told::All;
        assert_eq!(reading(&a) == reading(&b), is_shared);
        assert_eq!(table.declared.count.load(SeqCst), u32::from(is_shared));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 015 FR107: a module that somebody may be writing is read by each environment for itself, and the table has nothing of it, however
    /// many come (perf-jit: each reading stayed there, and each object went through all of them); what's beside it is shared. An environment
    /// finds the declarations of both.
    #[test]
    fn a_module_that_may_be_changing_is_its_environment_s_alone() {
        let packed = Packed::new("own");
        packed.write("M", "Coe.olean");
        packed.settle();
        packed.write("N", "Coe.olean");
        let writer = std::fs::File::options().write(true).open(packed.file("N"));
        let table = Arc::new(Modules::shared());
        let roots = ["P.M", "P.N"].map(Name::from_dotted);
        let dirs = [packed.dir.clone(), packed.lib.clone()];
        let open = || FileEnv::among(&table).with(&roots, &dirs[..]).unwrap();
        let of = |env: &FileEnv, m: &Name| {
            let at = env.mods.iter().position(|its| its.name == *m).unwrap();
            (at, Arc::as_ptr(&env.mods[at]))
        };
        let a = open();
        let count = table.declared.count.load(SeqCst);
        let b = open();
        assert_eq!(table.declared.count.load(SeqCst), count);
        assert!(a.is_as_its_files() && b.is_as_its_files());
        assert_eq!(of(&a, &roots[0]), of(&b, &roots[0]));
        assert_ne!(of(&a, &roots[1]).1, of(&b, &roots[1]).1);
        // both declare the same, and the first one's counts
        let twice = a.declared_twice().unwrap();
        let (f, by) = &twice[0];
        assert_eq!(*by, roots);
        assert_eq!(a.find(f).unwrap().0, of(&a, &roots[0]).0);
        drop(writer);
    }

    /// spec 015 FR107: many threads take modules of one table while somebody writes them: whoever's environment is as its files has what
    /// they said at a moment while it was made, one version of each module, which is what the version says that was there.
    #[test]
    fn an_environment_has_what_the_files_said_while_it_was_made() {
        let packed = Packed::new("written-meanwhile");
        let versions = [("Coe.olean", false), ("Data/Fin/Basic.olean", true)];
        packed.write("M", versions[0].0);
        // how often it has been written, twice each time: before (odd), and after
        let written = AtomicU32::new(0);
        let table = Arc::new(Modules::shared());
        let took = AtomicU32::new(0);
        slean_base::sync::scope(|s| {
            for _ in 0..4 {
                s.spawn(|| {
                    while written.load(SeqCst) < 40 {
                        let before = written.load(SeqCst);
                        let Ok(env) = packed.open(&table, "M") else {
                            continue;
                        };
                        if !env.is_as_its_files() {
                            continue;
                        }
                        let after = written.load(SeqCst);
                        let is = declares(&env, "Fin.add");
                        // the versions that were there from `before` to `after`
                        let there = before / 2..=after.div_ceil(2);
                        assert!(
                            there.clone().any(|n| versions[n as usize % 2].1 == is),
                            "{is}: {there:?}"
                        );
                        took.fetch_add(1, SeqCst);
                    }
                });
            }
            for n in 1..=20 {
                std::thread::sleep(std::time::Duration::from_millis(20));
                written.fetch_add(1, SeqCst);
                packed.write("M", versions[n % 2].0);
                written.fetch_add(1, SeqCst);
            }
        });
        assert!(took.load(SeqCst) > 20);
    }
}
