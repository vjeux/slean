//! spec 015 FR77: the libraries a run of `lean` loads as native code, loaded in memory.
//!
//! Stock Lake links a library it precompiles (`precompileModules`) into a shared library. The `lean` of
//! a module that imports from it loads that library whole, with those it was linked with, before it
//! imports anything. Every module of it then does what its C initializer says, once: its `[init]` and
//! `[builtin_init]` declarations run and its constants are computed, in the order they were compiled.
//! Its code calls what it was linked to, whatever the importer gives those names.
//!
//! A library of Lean code alone slean neither links nor loads as code. Lake writes down what the run loads
//! ([`LoadList`]); the run reads those modules' IR into an environment of their own ([`Library`]) and does the
//! same initializers there ([`Library::load`]). Their code then runs in that environment, in the interpreter and
//! compiled just in time, whoever calls it ([`crate::interp::with_library`]). The code is the process's; each
//! session has its own values.
//!
//! One that needs C code is a shared library, and so is all that it was linked with. In one run each module is in one
//! place: its code, its constants and what its initializers set are there for every caller. A library in memory
//! that imports one of a shared library calls that one's native code, reads its variables and runs its
//! initializers.

use slean_base::file::FileId;
use slean_base::part::Part;
use slean_base::sync::{Arc, Mutex, OnceLock, RwLock, Weak};
use std::collections::VecDeque;
use std::collections::hash_map::Entry;
use std::path::{Path, PathBuf};

use crate::abi::{self, Obj};
use crate::code::{Code, FnId, FxMap, FxSet, intern};
use crate::fileenv::Linked;
use crate::init_order::{self, Step};
use crate::interp;
use crate::name::{IrPhases, Name};
use slean_base::names;

/// A module of the libraries a run loads.
#[derive(Clone, Debug, PartialEq)]
pub struct ModuleAt {
    pub name: Name,
    /// The pack that holds it (a `.slean`), or the files of its data, wherever they are: its `.olean`, and
    /// of one of the module system its `.olean.server` and `.olean.private`.
    pub files: Vec<PathBuf>,
    /// The `.ir.sig` and the `.ir` of one of the module system that no pack holds, or whose code `leanir`
    /// generated later, which writes them beside the pack (`compiler.postponeCompile`, spec 017 FR46).
    pub ir: Vec<PathBuf>,
    /// What tells this build of its files from any other ([`ModuleAt::current`]).
    pub version: Version,
    /// The file its C is in, if its build wrote one and its pack does not hold it.
    pub c: Option<PathBuf>,
    /// What its initializers do, as its C says: that of its runtime phase and that of its `meta` one,
    /// or its only one. `None` without its C: its other files say it then, if they do
    /// ([`init_order::listed`]).
    pub steps: Option<Steps>,
}

/// What tells one build of a module's files from another.
pub type Version = [u8; 32];

/// What tells a pack from another in this process: a digest of its whole key, the file it was
/// read from with what it says of itself (spec 017 FR74). A content id alone is a number in a
/// header, which opening a pack does not compare with its contents, so two files can claim one.
/// A load list still carries the content id, as another process reads it: it names the exact
/// file too, and a byte-identical reinstall is the same build.
pub(crate) fn pack_version(key: slean_pack::raw::Key) -> Version {
    slean_base::hash::digest(format!("{key:?}").as_bytes())
}

/// The steps of a module's initializers: its runtime phase's (or its only one's), its `meta` one's.
pub type Steps = [Vec<Step>; 2];

impl ModuleAt {
    /// The module `name` of the package `package` (`Package.id?`), as its files are now.
    pub fn new(
        name: Name,
        package: Option<&str>,
        (files, ir): (Vec<PathBuf>, Vec<PathBuf>),
        c: Option<PathBuf>,
    ) -> Result<ModuleAt, String> {
        let mut m = ModuleAt {
            name,
            files,
            ir,
            version: Version::default(),
            c,
            steps: None,
        };
        m.version = m.current()?;
        let c = m.c_text().and_then(|t| String::from_utf8(t).ok());
        // (C that says something else than Lean's does is none: its files are asked then)
        m.steps = c.and_then(|c| steps_in_c(&m, package, &c).ok());
        Ok(m)
    }

    /// Its C, as Lean's compiler writes it, where the build that it's of has it: in a file, or in its pack.
    pub fn c_text(&self) -> Option<Vec<u8>> {
        match &self.c {
            Some(c) => std::fs::read(c).ok(),
            None => self.pack().and_then(|p| slean_pack::c_text::of(p)),
        }
    }

    /// The module `name`, without what its initializers do: what else is asked of it goes by its files
    /// ([`ModuleAt::in_c`]), or a shared library has its code and runs them.
    pub fn by_files(
        name: Name,
        (files, ir): (Vec<PathBuf>, Vec<PathBuf>),
    ) -> Result<ModuleAt, String> {
        let mut m = ModuleAt {
            name,
            files,
            ir,
            version: Version::default(),
            c: None,
            steps: None,
        };
        m.version = m.current()?;
        Ok(m)
    }

    /// What its initializers do, as bytes: the same wherever its files are.
    pub fn what_it_does(&self) -> Vec<u8> {
        let m = ModuleAt {
            files: Vec::new(),
            ir: Vec::new(),
            version: Version::default(),
            c: None,
            ..self.clone()
        };
        let list = LoadList {
            modules: vec![m],
            ..LoadList::default()
        };
        list.encode()
    }

    /// The pack that holds it, if one does.
    pub(crate) fn pack(&self) -> Option<&PathBuf> {
        let is_pack = |f: &&PathBuf| Part::Slean.is(f);
        self.files.first().filter(is_pack)
    }

    /// [`ModuleAt::current`] of a module in the pack of the key `key`.
    pub(crate) fn version_in(&self, key: slean_pack::raw::Key) -> Version {
        self.with_leanirs(key.content_id())
    }

    /// [`ModuleAt::identity`] of a module in the pack of the key `key`.
    pub(crate) fn identity_in(&self, key: slean_pack::raw::Key) -> Version {
        self.with_leanirs(pack_version(key))
    }

    /// `pack`, which says what the module's pack is, with what the files are that `leanir` wrote beside it.
    fn with_leanirs(&self, pack: Version) -> Version {
        if self.ir.is_empty() {
            return pack;
        }
        let ids: Vec<_> = self.ir.iter().map(|f| FileId::at(f, true)).collect();
        slean_base::hash::digest(format!("{pack:?} {ids:?}").as_bytes())
    }

    /// Which build its files are of: their pack's content id, or a digest of what each file is and when it
    /// was written.
    pub(crate) fn current(&self) -> Result<Version, String> {
        if let Some(pack) = self.pack() {
            let e = |e: String| format!("{}: {e}", pack.display());
            let key = crate::packobj::PackSrc::open(pack).map_err(e)?.pack_key();
            return Ok(self.version_in(key));
        }
        let files = self.files.iter().chain(&self.ir);
        let ids: Vec<_> = files.map(|f| FileId::at(f, true)).collect();
        Ok(slean_base::hash::digest(format!("{ids:?}").as_bytes()))
    }

    /// What tells this module's files from another module's in this process ([`pack_version`]):
    /// its pack's whole key, or its version, which for loose files already says what each file is.
    pub(crate) fn identity(&self) -> Result<Version, String> {
        match self.pack() {
            Some(pack) => {
                let e = |e: String| format!("{}: {e}", pack.display());
                let key = crate::packobj::PackSrc::open(pack).map_err(e)?.pack_key();
                Ok(self.identity_in(key))
            }
            None => Ok(self.version),
        }
    }
}

/// What a run loads, in the order stock Lean loads it.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct LoadList {
    /// The shared library that stock Lake makes of them.
    pub library: PathBuf,
    /// Whether the run loads that one, which is there: the modules are not loaded in memory then, and their code is in
    /// it.
    pub shared: bool,
    /// Every module of the libraries.
    pub modules: Vec<ModuleAt>,
    /// The root modules of the libraries loaded as plugins, whose initializers run at once, with those
    /// of all they import. The other libraries' modules are initialized as an import reaches them.
    pub plugins: Vec<Name>,
    /// spec 031 FR18: why its shared library isn't there, though the modules need C code of it: a downloaded archive's, which
    /// couldn't be made here. "" for any other library. A call of that code is an error with these words
    /// ([`interp::Env::lacks_code`]).
    pub lacks: String,
}

/// The first bytes of a load list's file.
const MAGIC: [u8; 8] = *b"SLNLOAD4";

impl LoadList {
    /// The name of the file of `bytes`: their hash, so that whoever is given the name has the list that it is of,
    /// whatever was written to the file since.
    pub fn file_name(bytes: &[u8]) -> String {
        let digest = slean_base::hash::hex(&slean_base::hash::digest(bytes));
        format!("{digest}.{}", slean_base::natives::LOAD_LIST)
    }

    /// The list in the file `file`, if it has that name.
    pub fn read(file: &Path) -> Result<LoadList, String> {
        let e = |e: &dyn std::fmt::Display| format!("{}: {e}", file.display());
        let bytes = std::fs::read(file).map_err(|x| e(&x))?;
        let is_its = file
            .file_name()
            .is_some_and(|n| *n == *Self::file_name(&bytes));
        let list = LoadList::decode(&bytes).filter(|_| is_its);
        list.ok_or_else(|| e(&"not the list of modules that Lake wrote: run Lake again"))
    }

    /// The bytes of its file.
    pub fn encode(&self) -> Vec<u8> {
        let mut w = Writer(MAGIC.to_vec());
        w.bytes(self.library.as_os_str().as_encoded_bytes());
        w.number(self.shared.into());
        w.number(self.modules.len() as u64);
        for m in &self.modules {
            w.name(&m.name);
            for files in [m.files.as_slice(), &m.ir, m.c.as_slice()] {
                w.number(files.len() as u64);
                for file in files {
                    w.bytes(file.as_os_str().as_encoded_bytes());
                }
            }
            w.0.extend(m.version);
            w.number(m.steps.is_some().into());
            for steps in m.steps.iter().flatten() {
                w.number(steps.len() as u64);
                for s in steps {
                    let (decl, by) = match s {
                        Step::Run { decl, by } => (decl, Some(by)),
                        Step::Compute(decl) => (decl, None),
                    };
                    w.name(decl);
                    w.number(by.is_some().into());
                    by.into_iter().for_each(|by| w.name(by));
                }
            }
        }
        w.number(self.plugins.len() as u64);
        self.plugins.iter().for_each(|p| w.name(p));
        w.bytes(self.lacks.as_bytes());
        w.0
    }

    /// The list its file's bytes hold; `None` when they are no such file's.
    pub fn decode(bytes: &[u8]) -> Option<LoadList> {
        let mut r = Reader(bytes.strip_prefix(&MAGIC)?);
        let mut list = LoadList {
            library: r.path()?,
            shared: r.flag()?,
            ..LoadList::default()
        };
        for _ in 0..r.number()? {
            let name = r.name()?;
            let mut paths = || {
                (0..r.number()?)
                    .map(|_| r.path())
                    .collect::<Option<Vec<_>>>()
            };
            let (files, ir) = (paths()?, paths()?);
            let c = match r.flag()? {
                true => Some(r.path()?),
                false => None,
            };
            let (version, rest) = r.0.split_first_chunk()?;
            r.0 = rest;
            let steps = match r.flag()? {
                true => Some([r.steps()?, r.steps()?]),
                false => None,
            };
            list.modules.push(ModuleAt {
                name,
                files,
                ir,
                version: *version,
                c,
                steps,
            });
        }
        for _ in 0..r.number()? {
            list.plugins.push(r.name()?);
        }
        list.lacks = std::str::from_utf8(r.bytes()?).ok()?.to_string();
        r.0.is_empty().then_some(list)
    }
}

struct Writer(Vec<u8>);

impl Writer {
    fn number(&mut self, n: u64) {
        self.0.extend(n.to_le_bytes());
    }

    fn bytes(&mut self, b: &[u8]) {
        self.number(b.len() as u64);
        self.0.extend(b);
    }

    fn name(&mut self, n: &Name) {
        self.number(n.parts().len() as u64);
        for part in n.parts() {
            match part {
                names::Part::Num(n) => {
                    self.number(0);
                    self.number(n);
                }
                names::Part::Big(digits) => {
                    self.number(2);
                    self.bytes(digits.as_bytes());
                }
                string => {
                    self.number(1);
                    self.bytes(string.as_bytes().unwrap_or_default());
                }
            }
        }
    }
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn number(&mut self) -> Option<u64> {
        let (n, rest) = self.0.split_first_chunk::<8>()?;
        self.0 = rest;
        Some(u64::from_le_bytes(*n))
    }

    fn flag(&mut self) -> Option<bool> {
        self.number().filter(|n| *n < 2).map(|n| n == 1)
    }

    fn bytes(&mut self) -> Option<&'a [u8]> {
        let n = usize::try_from(self.number()?).ok()?;
        let (b, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(b)
    }

    fn path(&mut self) -> Option<PathBuf> {
        Some(PathBuf::from(std::str::from_utf8(self.bytes()?).ok()?))
    }

    fn name(&mut self) -> Option<Name> {
        let mut parts = Vec::new();
        for _ in 0..self.number()? {
            parts.push(match self.number()? {
                0 => names::Part::Num(self.number()?),
                1 => names::Part::of_bytes(self.bytes()?),
                2 => names::Part::Big(std::str::from_utf8(self.bytes()?).ok()?),
                _ => return None,
            });
        }
        Some(parts.into_iter().collect())
    }

    fn steps(&mut self) -> Option<Vec<Step>> {
        let mut steps = Vec::new();
        for _ in 0..self.number()? {
            let decl = self.name()?;
            steps.push(match self.flag()? {
                true => Step::Run {
                    decl,
                    by: self.name()?,
                },
                false => Step::Compute(decl),
            });
        }
        Some(steps)
    }
}

/// What the initializers of the module `m`, of the package `package` (`Package.id?`), do, by its C.
pub fn steps_in_c(m: &ModuleAt, package: Option<&str>, c: &str) -> Result<Steps, String> {
    let init = |phase| crate::name::module_init_fn_name(&m.name, package, phase);
    let (runtime, meta) = (init(IrPhases::Runtime), init(IrPhases::Comptime));
    let of_module = init_order::has_initializer(c, &runtime);
    let done = match of_module {
        true => [init_order::in_c(c, &runtime)?, init_order::in_c(c, &meta)?],
        false => [init_order::in_c(c, &init(IrPhases::All))?, Vec::new()],
    };
    if done.iter().all(Vec::is_empty) {
        return Ok(Steps::default());
    }
    let env = Linked::open(0, std::slice::from_ref(m), &[Vec::new()], &[])?;
    let names = env.c_names(0)?;
    let by = env.initializers(0)?;
    let named = |steps: Vec<_>| {
        let by = |d: &Name| by.get(d).cloned();
        init_order::named(&steps, &|c| names.get(c).cloned(), &by)
    };
    let [first, second] = done.map(named);
    Ok([first?, second?])
}

/// The libraries a run loads, whole, in an environment of their own.
pub struct Library {
    /// Which of the process's it is, from 1.
    pub number: u32,
    pub(crate) env: Arc<Linked>,
    /// What the initializers of each module do, by its place among the environment's modules.
    steps: Vec<Steps>,
    /// The places of the plugins' root modules, of each list it was made of.
    plugins: Vec<Vec<usize>>,
}

/// Why a library is not loaded.
pub enum Failed {
    /// An initializer failed: the (owned) `IO.Error`.
    Io(Obj),
    Message(String),
}

impl From<String> for Failed {
    fn from(e: String) -> Failed {
        Failed::Message(e)
    }
}

/// The libraries of this process. Each is there while a session that loaded it is: a build runs each of
/// its modules in one, and each module of a precompiled library loads another set of them.
#[derive(Default)]
struct Opened {
    /// The number given last: none is given twice.
    last: u32,
    by_number: FxMap<u32, Weak<Library>>,
    /// Each by the files that say it, locked while one opens it.
    by_lists: FxMap<Vec<PathBuf>, Arc<Mutex<Weak<Library>>>>,
    /// Those loaded last, for the next session that loads the same.
    recent: VecDeque<Arc<Library>>,
}

/// How many libraries stay without a session.
const RECENT: usize = 2;

fn opened() -> &'static Mutex<Opened> {
    static O: OnceLock<Mutex<Opened>> = OnceLock::new();
    O.get_or_init(Default::default)
}

/// The library of number `number`, while a session has it.
pub fn numbered(number: u32) -> Option<Arc<Library>> {
    opened().lock().unwrap().by_number.get(&number)?.upgrade()
}

/// A library in a session that loaded it.
struct InSession {
    /// It stays as long as the session.
    library: Arc<Library>,
    /// Its modules that were initialized, by their places, with the phase of each.
    done: Mutex<FxSet<(usize, IrPhases)>>,
}

/// Each library in each session.
fn sessions() -> &'static RwLock<FxMap<(u64, u32), Arc<InSession>>> {
    static S: OnceLock<RwLock<FxMap<(u64, u32), Arc<InSession>>>> = OnceLock::new();
    S.get_or_init(Default::default)
}

/// A number no other process has.
pub(crate) fn process() -> u64 {
    static P: OnceLock<u64> = OnceLock::new();
    *P.get_or_init(|| {
        use std::hash::BuildHasher as _;
        std::collections::hash_map::RandomState::new().hash_one(std::process::id())
    })
}

/// What a closure over the function `f` of the library `number` holds of it: which function it is, `id` in
/// this process; and in any other, by its module, the build of it (none for Lean's own library) and its name.
pub(crate) fn closure_object(number: u32, id: FnId, of: Option<(&Name, Version)>, f: &Name) -> Obj {
    let mut w = Writer(Vec::new());
    w.number(of.is_some().into());
    if let Some((m, version)) = of {
        w.name(m);
        w.0.extend(version);
    }
    w.name(f);
    let digit = |b: u8| char::from(b"0123456789abcdef"[usize::from(b)]);
    let digits = w.0.iter().flat_map(|b| [digit(b >> 4), digit(b & 15)]);
    let hex: String = digits.collect();
    // SAFETY: a fresh constructor of one object and two words after it.
    unsafe {
        let o = abi::lean_alloc_ctor(0, 1, 16);
        abi::lean_ctor_set(o, 0, abi::mk_string(&hex));
        abi::lean_ctor_set_uint64(o, 8, process());
        abi::lean_ctor_set_uint64(o, 16, u64::from(number) << 32 | u64::from(id));
        abi::lean_mark_mt(o);
        o
    }
}

type Closures = RwLock<FxMap<(u64, String), (u32, FnId)>>;

/// What closures that other processes made are in each session ([`closure_of`]).
fn closures() -> &'static Closures {
    static C: OnceLock<Closures> = OnceLock::new();
    C.get_or_init(Default::default)
}

/// The function that [`closure_object`] made `o` for: the library the bound session has it in, and its id.
///
/// # Safety
/// `o` is one of those objects, or what was read back of one that was saved.
pub(crate) unsafe fn closure_of(o: Obj) -> Result<(u32, FnId), String> {
    // SAFETY: the caller's object: a string and two words.
    let (hex, made_by, made) = unsafe {
        let hex = abi::lean_string_bytes(abi::lean_ctor_get(o, 0));
        (
            hex,
            abi::lean_ctor_get_uint64(o, 8),
            abi::lean_ctor_get_uint64(o, 16),
        )
    };
    let made = ((made >> 32) as u32, made as FnId);
    if made_by == process() && interp::has_library(made.0) {
        return Ok(made);
    }
    let hex = std::str::from_utf8(hex).unwrap_or_default();
    let session = abi::session_id();
    let key = (session, hex.to_string());
    let known = closures().read().unwrap().get(&key).copied();
    if let Some(known) = known.filter(|(library, _)| interp::has_library(*library)) {
        return Ok(known);
    }
    let bytes = (0..hex.len() / 2).map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16));
    let bytes: Vec<u8> = bytes.collect::<Result<_, _>>().unwrap_or_default();
    let mut r = Reader(&bytes);
    let mut read = || {
        let of = match r.flag()? {
            false => None,
            true => {
                let m = r.name()?;
                let (version, rest) = r.0.split_first_chunk()?;
                r.0 = rest;
                Some((m, *version))
            }
        };
        Some((of, r.name()?))
    };
    let (of, f) = read().ok_or("(interpreter) a closure of no function")?;
    let of = of.as_ref().map(|(m, version)| (m, *version));
    let all = sessions().read().unwrap();
    let its = all.iter().filter(|(k, _)| k.0 == session);
    // (of the first of them that has it, not of the one that a table gives first: spec 010 FR81)
    let found = its.filter_map(|((_, n), l)| Some((*n, l.library.env.function(of, &f)?)));
    let found = found.min();
    drop(all);
    let found = found.ok_or_else(|| {
        let m = of.map_or_else(|| f.to_string(), |(m, _)| m.to_string());
        format!(
            "(interpreter) a closure of a build of the precompiled module `{m}` that is not loaded"
        )
    })?;
    closures().write().unwrap().insert(key, found);
    Ok(found)
}

/// Forgets what the session `session`, which has ended, loaded.
pub(crate) fn forget_session(session: u64) {
    let ended: Vec<_> = {
        let mut all = sessions().write().unwrap();
        let of: Vec<_> = all.keys().filter(|k| k.0 == session).copied().collect();
        of.iter().filter_map(|k| all.remove(k)).collect()
    };
    if ended.is_empty() {
        return;
    }
    // (outside the locks: the last of a library's is its end)
    drop(ended);
    closures().write().unwrap().retain(|k, _| k.0 != session);
    let mut opened = opened().lock().unwrap();
    opened.by_number.retain(|_, l| l.strong_count() > 0);
    let gone = |l: &Mutex<Weak<Library>>| l.try_lock().is_ok_and(|l| l.strong_count() == 0);
    opened
        .by_lists
        .retain(|_, l| Arc::strong_count(l) > 1 || !gone(l));
}

impl Library {
    /// Lean's own library alone, in the bound session: what native code calls by its symbols ([`crate::jit::plugin`]). It's
    /// one for the process.
    pub fn leans() -> Result<Arc<Library>, String> {
        static LEANS: OnceLock<Result<Arc<Library>, String>> = OnceLock::new();
        let of = || Library::of(Vec::new(), &crate::jit::shim::search_path());
        let leans = LEANS.get_or_init(of).clone()?;
        leans.in_session();
        Ok(leans)
    }

    /// The library that Lake's files `lists` say, in this order: one for all that load it at once, as a
    /// file is named after its contents, which are others when a module was built again. `dirs`: the
    /// directories of the search path, where Lean's own library is.
    pub fn open(lists: &[PathBuf], dirs: &[PathBuf]) -> Result<Arc<Library>, String> {
        let slot = {
            let mut opened = opened().lock().unwrap();
            opened.by_lists.entry(lists.to_vec()).or_default().clone()
        };
        let mut slot = slot.lock().unwrap_or_else(|e| e.into_inner());
        let library = match slot.upgrade() {
            Some(library) => library,
            None => {
                let lists = lists.iter().map(|file| LoadList::read(file));
                let lists = lists.collect::<Result<_, _>>()?;
                Library::of(lists, dirs)?
            }
        };
        *slot = Arc::downgrade(&library);
        let mut opened = opened().lock().unwrap();
        opened.recent.retain(|l| l.number != library.number);
        opened.recent.push_back(library.clone());
        let old = (opened.recent.len() > RECENT).then(|| opened.recent.pop_front());
        drop(opened);
        drop(old);
        Ok(library)
    }

    /// The library of the modules `lists` name.
    pub fn of(lists: Vec<LoadList>, dirs: &[PathBuf]) -> Result<Arc<Library>, String> {
        let start = std::time::Instant::now();
        let mut places: FxMap<Name, usize> = FxMap::default();
        let mut modules: Vec<ModuleAt> = Vec::new();
        // (one that a shared library contains too is there, whichever library it was imported from)
        let mut shared: Vec<Vec<PathBuf>> = Vec::new();
        let mut lacks: Vec<Arc<str>> = Vec::new();
        let mut roots = Vec::new();
        for list in lists {
            let why: Arc<str> = list.lacks.into();
            for m in list.modules {
                let its = list.shared.then_some(&list.library).into_iter().cloned();
                match places.entry(m.name.clone()) {
                    Entry::Vacant(place) => {
                        place.insert(modules.len());
                        modules.push(m);
                        shared.push(its.collect());
                        lacks.push(why.clone());
                    }
                    Entry::Occupied(place) => {
                        let first = &modules[*place.get()];
                        // (two files can claim one content id: their whole keys decide here)
                        if first.version != m.version || first.identity()? != m.identity()? {
                            return Err(format!(
                                "two builds of the module `{}` are among the precompiled libraries to load",
                                m.name
                            ));
                        }
                        shared[*place.get()].extend(its);
                    }
                }
            }
            roots.push(list.plugins);
        }
        let place = |p: Name| {
            let place = places.get(&p).copied();
            place.ok_or_else(|| format!("{p}: not among the modules to load"))
        };
        let of_list = |roots: Vec<Name>| roots.into_iter().map(place).collect();
        let plugins = roots.into_iter().map(of_list).collect::<Result<_, _>>()?;
        let number = {
            let mut opened = opened().lock().unwrap();
            opened.last += 1;
            opened.last
        };
        let mut env = Linked::open(number, &modules, &shared, dirs)?;
        env.lacks = lacks;
        if let Some(why) = env.wrong_in_c()? {
            return Err(format!("cannot load the precompiled libraries: {why}"));
        }
        let mut steps = Vec::with_capacity(modules.len());
        for (i, m) in modules.iter().enumerate() {
            steps.push(match &m.steps {
                _ if env.is_shared(i) => Steps::default(),
                Some(steps) => steps.clone(),
                None => env.listed_steps(i)?,
            });
        }
        let library = Arc::new(Library {
            number,
            env: env.shared(),
            steps,
            plugins,
        });
        let by_number = |o: &mut Opened| o.by_number.insert(number, Arc::downgrade(&library));
        by_number(&mut opened().lock().unwrap());
        if let Some(t) = slean_base::log("library") {
            t.write(&format!(
                "slean-ir: library {number}: {} modules opened in {:.1} ms\n",
                modules.len(),
                start.elapsed().as_secs_f64() * 1e3
            ));
        }
        Ok(library)
    }

    /// Loads the plugins of its list `list` for the bound session, once: runs their initializers, as
    /// stock Lean's `loadPlugin` does.
    pub fn load(self: &Arc<Self>, list: usize) -> Result<(), Failed> {
        let start = std::time::Instant::now();
        let loaded = self.in_session();
        let mut roots = self.plugins.get(list).into_iter().flatten();
        let r = roots.try_for_each(|&i| self.initialize(&loaded, i, IrPhases::All));
        if let Some(t) = slean_base::log("library") {
            t.write(&format!(
                "slean-ir: library {}: list {list} loaded in {:.1} ms\n",
                self.number,
                start.elapsed().as_secs_f64() * 1e3
            ));
        }
        r
    }

    /// What `runModInitCore` does for an imported module `m` stock Lean finds the initializer of
    /// among what it loaded: runs that of `phase`, if it did not run yet. `false` when the module is
    /// none of those in memory.
    pub fn run_mod_init(self: &Arc<Self>, m: &Name, phase: IrPhases) -> Result<bool, Failed> {
        match self.env.place(m).filter(|i| !self.env.is_shared(*i)) {
            Some(i) => self.initialize(&self.in_session(), i, phase).map(|()| true),
            None => Ok(false),
        }
    }

    /// It in the bound session, which has it from now on.
    fn in_session(self: &Arc<Self>) -> Arc<InSession> {
        let key = (abi::session_id(), self.number);
        if let Some(loaded) = sessions().read().unwrap().get(&key) {
            return loaded.clone();
        }
        let loaded = || InSession {
            library: self.clone(),
            done: Default::default(),
        };
        let mut all = sessions().write().unwrap();
        all.entry(key).or_insert_with(|| Arc::new(loaded())).clone()
    }

    /// The code of the function `f` (or of `f._boxed`) that its module `m` declares.
    pub fn code(&self, m: &Name, f: &Name, boxed: bool) -> Option<Arc<Code>> {
        let i = self.env.place(m)?;
        let f = self.env.owned(i, f);
        let f = match boxed {
            true => f.str("_boxed"),
            false => f,
        };
        interp::Env::code(&*self.env, intern(&f))
    }

    /// Whether `m` is one of the modules in memory, whose code runs here.
    pub fn has(&self, m: &Name) -> bool {
        self.env.place(m).is_some_and(|i| !self.env.is_shared(i))
    }

    /// Of a module `m` of a shared library, the object of this process that has its code, if one has: every caller
    /// has the function there. `None` for any other module.
    pub fn object(&self, m: &Name) -> Option<Option<abi::Object>> {
        let i = self.env.place(m).filter(|i| self.env.is_shared(*i))?;
        Some(self.env.object(i))
    }

    /// The id its environment has for the function `f` that module `i` declares.
    fn id_in(&self, i: usize, f: &Name) -> FnId {
        intern(&self.env.owned(i, f))
    }

    /// Runs what initializes `m` for `phase` in C, a module that one in memory imports and that's none of the libraries', where nothing did:
    /// `Init`, `Std` and `Lean` were initialized as the process began, and a package that this tool hides was not, Lake's in `lean`. From
    /// then on its initializers are found (`runModInit`), as in stock Lean, which has loaded Lake's library with any precompiled one.
    fn initialize_a_tools(&self, m: &Name, phase: IrPhases) -> Result<(), Failed> {
        let initializer = crate::name::module_init_fn_name(m, None, phase);
        let is_a_tools = abi::is_a_tools(&initializer) || abi::is_hidden(&initializer);
        if !is_a_tools || self.env.core_initializes(m)?.is_none() {
            return Ok(());
        }
        // (in Lake's process it's Lake's own, and was initialized in Lake's session: spec 044 FR45)
        if let Some(hooks) = abi::session_hooks() {
            (hooks.own_process)("a module of Lake's", "loads a library that imports Lake")?;
        }
        abi::reveal_package_of(m);
        abi::note_initializers_changed();
        let f = abi::lookup_initializer(&initializer);
        if f.is_null() {
            return Err(format!("the module `{m}` of Lean's library isn't initialized").into());
        }
        // SAFETY: a module's initializer, of slean's own program.
        unsafe { abi::initialize(f) }.map_err(Failed::Io)
    }

    /// The C function that initializes module `i` for `phase` (`EmitC.emitInitFn`,
    /// `emitLegacyInitFn`): what it does, once in a session. One of the module system has three: one
    /// for each phase, and the one that a module outside it, or a plugin's loading, calls, which
    /// initializes the imports and then runs both.
    fn initialize(&self, loaded: &InSession, i: usize, phase: IrPhases) -> Result<(), Failed> {
        if !loaded.done.lock().unwrap().insert((i, phase)) {
            return Ok(());
        }
        // (a shared library's own function does the rest, once in the process)
        if self.env.is_shared(i) {
            return self.env.initialize_shared(i, phase);
        }
        let (is_module, imports) = self.env.header(i);
        for (import, [_, _, meta]) in imports {
            let wanted = match phase {
                IrPhases::All => IrPhases::All,
                _ if *meta != (phase == IrPhases::Comptime) => continue,
                _ => IrPhases::Runtime,
            };
            match self.env.place(import) {
                Some(import) => self.initialize(loaded, import, wanted)?,
                None => self.initialize_a_tools(import, wanted)?,
            }
        }
        if is_module && phase == IrPhases::All {
            self.initialize(loaded, i, IrPhases::Runtime)?;
            return self.initialize(loaded, i, IrPhases::Comptime);
        }
        let steps = &self.steps[i][(phase == IrPhases::Comptime) as usize];
        if steps.is_empty() {
            return Ok(());
        }
        interp::with_library(self.number, |interp| {
            for s in steps {
                let of = |f: &Name| self.id_in(i, f);
                match s {
                    // (one that cannot be computed, as the C code that it calls is not here, is an error where
                    // it is read)
                    Step::Compute(c) => {
                        let _ = interp.catch(|| interp.compute_const(of(c)));
                    }
                    Step::Run { decl, by } => {
                        let named = || self.env.named(i, by);
                        let by = (!by.is_anonymous()).then(named).transpose()?;
                        let by = by.map(|by| intern(&by));
                        let ran = interp.catch(|| interp.run_initializer(of(decl), by))?;
                        ran.map_err(Failed::Io)?;
                    }
                }
            }
            Ok(())
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn name(s: &str) -> Name {
        Name::from_dotted(s)
    }

    /// spec 015 FR77: a library is one for all that load it at once, and ends with the last of them, but
    /// for the few loaded last; its number is no other's.
    #[test]
    fn a_library_ends_with_its_last_session() {
        let dir = std::env::temp_dir().join(format!("slean-ir-library-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let of = |n: usize| {
            let library = PathBuf::from(format!("{n}.so"));
            let list = LoadList {
                library,
                ..LoadList::default()
            };
            list.encode()
        };
        let open = |n: usize| {
            let file = dir.join(LoadList::file_name(&of(n)));
            std::fs::write(&file, of(n)).unwrap();
            Library::open(&[file], &[]).unwrap_or_else(|e| panic!("{e}"))
        };
        let first = open(0);
        let number = first.number;
        assert_eq!(open(0).number, number);
        for n in 1..=RECENT {
            open(n);
        }
        assert!(numbered(number).is_some_and(|l| Arc::ptr_eq(&l, &first)));
        drop(first);
        assert!(numbered(number).is_none());
        assert!(open(0).number > number);
        // Another list in its file is none that Lake wrote.
        let file = dir.join(LoadList::file_name(&of(RECENT + 1)));
        std::fs::write(&file, of(0)).unwrap();
        let e = Library::open(&[file], &[]).err().unwrap_or_default();
        assert!(
            e.ends_with("not the list of modules that Lake wrote: run Lake again"),
            "{e}"
        );
        let _ = std::fs::remove_dir_all(dir);
    }

    /// spec 015 FR77: a list comes back from its file's bytes; what is cut short is no list.
    #[test]
    fn a_load_list_comes_back_from_its_bytes() {
        let made = Name::printed("_private.7.18446744073709551616");
        let steps = [
            vec![
                Step::Run {
                    decl: name("P.r"),
                    by: made.clone(),
                },
                Step::Compute(name("P.c")),
            ],
            vec![Step::Run {
                decl: made,
                by: Name::anonymous(),
            }],
        ];
        let module = |n: &str, ir: &[&str], steps| ModuleAt {
            name: name(n),
            files: vec!["/p/é.slean".into(), "/p/b".into()],
            ir: ir.iter().map(PathBuf::from).collect(),
            version: [9; 32],
            c: (n == "P.B").then(|| "/p/B.c".into()),
            steps,
        };
        let list = LoadList {
            library: "/p/libP.so".into(),
            shared: true,
            modules: vec![
                module("P", &[], Some(steps)),
                module("P.A", &["/p/A.ir.sig", "/p/A.ir"], None),
                module("P.B", &[], Some(Steps::default())),
            ],
            plugins: vec![name("P")],
            lacks: "no `clang`: é".into(),
        };
        let bytes = list.encode();
        assert_eq!(LoadList::decode(&bytes).unwrap(), list);
        for end in 0..bytes.len() {
            assert_eq!(LoadList::decode(&bytes[..end]), None, "{end}");
        }
    }
}
