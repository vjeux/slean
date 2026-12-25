//! Which constant a name in an imported constant means (spec 014 FR102).
//!
//! In a file with `module` an import can hand on a constant without the constants that it names. A name `n` in a constant of
//! the module `M` means what `M` itself declares or got by `n`, whatever the file being checked has under `n`. This says
//! whether the two are the same. The kernel reads an `n` that isn't shown to be the file's as a name of its own
//! ([`slean_term::NameNumber::Of`]), which nothing else is equal to.
//!
//! It goes by what the import loaded alone, as that was when it was made ([`Loaded`]), and by no other file: a build makes a module
//! again when what its imports show was changed, and not for what they keep to themselves.

use crate::environment::Imports;
use crate::headers::{ImportRead, Module};
use crate::records::{self, name_of};
use lean_obj::session::SessionLocal;
use lean_obj::{Obj, Shared, Value as _};
use lean_types::init::prelude::Name;
use lean_types::lean::compacted_region::{CompactedRegion, CompactedRegionApi as _};
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::environment::ModuleData;
use lean_types::lean::expr::{Expr, ExprView, LiteralView};
use lean_types::names::is_kept;
use lean_types::prelude::*;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::names::Part;
use slean_base::sync::{Mutex, MutexGuard, OnceLock};
use slean_base::toolchain::LIBRARY;
use slean_rt::containers::regions;
use std::sync::Arc;

/// The data of the modules that an import loaded, in their order: taken when it's made, before any code of theirs runs.
pub struct Loaded {
    /// What the import has of each: all of it for one that is `import all`, else what it shows to its importers.
    pub data: Vec<Shared<ModuleData>>,
    /// What those show that it has all of, by their places, where that's less. `None`: nobody knows.
    shown: FxHashMap<usize, Option<Shared<ModuleData>>>,
    /// Some module is loaded without what it keeps to itself.
    hides: bool,
    /// Which of them are of Lean's library, each of its files as this slean's toolchain has it, by their places. (Only where some module hides
    /// something.)
    lean_s: Vec<bool>,
}

impl Loaded {
    /// Of the import that read `modules`, whose data `data` is, of `regions`: each module's parts, one after the other. Those of a `module` that is
    /// loaded whole are three, and the first one is what it shows.
    pub fn of<'a>(
        modules: &[Module],
        data: &[ModuleData],
        regions: impl Iterator<Item = &'a CompactedRegion>,
    ) -> Loaded {
        let hides = modules.iter().any(|m| m.has_data && !m.how[0]);
        let mut shown = FxHashMap::default();
        let mut lean_s = Vec::new();
        if hides {
            let regions: Vec<&CompactedRegion> = regions.collect();
            // (by where they are: to look into each would read a page of files that nothing else reads)
            let places = regions.iter().enumerate();
            let places: FxHashMap<usize, usize> =
                places.map(|(i, r)| (r.root().as_obj().addr(), i)).collect();
            let of_the_library = slean_base::toolchain::of_the_library();
            let is_its =
                |r: &&CompactedRegion| of_the_library(r.file_path().to_string().as_str().as_ref());
            for (i, (m, d)) in modules.iter().zip(data).enumerate() {
                let is_whole = m.has_data && m.how[0] && d.is_module();
                let last = places.get(&d.as_obj().addr()).copied();
                let first = last.and_then(|at| at.checked_sub(if is_whole { 2 } else { 0 }));
                let parts = first.zip(last).and_then(|(a, b)| regions.get(a..=b));
                let root = m.name.parts().next();
                let is_named_so = LIBRARY.iter().any(|&l| root == Some(Part::Str(l)));
                lean_s.push(is_named_so && parts.is_some_and(|all| all.iter().all(is_its)));
                if is_whole {
                    let first = parts.and_then(|all| all.first());
                    let first = first.map(|r| ModuleData::from_obj(r.root().as_obj().clone()));
                    shown.insert(i, first.map(Shared::new));
                }
            }
        }
        Loaded {
            data: data.iter().cloned().map(Shared::new).collect(),
            shown,
            hides,
            lean_s,
        }
    }

    /// Whether each of these modules is of Lean's library. What such a module names is that library's, and there no name is of two constants
    /// ([`LIBRARY`]).
    fn are_lean_s(&self, modules: [usize; 2]) -> bool {
        let is_lean_s = |m: &usize| self.lean_s.get(*m).copied().unwrap_or(false);
        modules.iter().all(is_lean_s)
    }

    fn data(&self, m: usize) -> Option<&ModuleData> {
        self.data.get(m).map(Shared::get)
    }

    /// What the module `m` shows to its importers.
    fn shown(&self, m: usize) -> Option<&ModuleData> {
        match self.shown.get(&m) {
            Some(shown) => shown.as_ref().map(Shared::get),
            None => self.data(m),
        }
    }
}

/// Says which constants two modules have in the import whose map of constants this is, and that loaded these modules, where the import took
/// the two for one (theorems and axioms, of the same words): each with two modules, by their indices, enough pairs to know every module
/// that has one. `None` where nobody knows.
pub type Twice = fn(&Obj, &[Shared<ModuleData>]) -> Option<Vec<(Name, [usize; 2])>>;

static TWICE: OnceLock<Twice> = OnceLock::new();

/// `twice` answers from now on (set once, by slean-lean).
pub fn ask(twice: Twice) {
    let _ = TWICE.set(twice);
}

/// The modules of an import, a bit for each.
type Modules = Arc<[u64]>;

/// The modules that one gets by its imports, as far as the import loaded them: what they show, or all of them.
#[derive(Clone)]
struct Gets {
    shown: Modules,
    whole: Arc<[usize]>,
}

/// What is known of the meanings of names in the constants of one import.
#[derive(Default)]
pub(crate) struct Meanings {
    /// Whether a name means the file's, by its hash and the module whose constant has it, where that took a longer look.
    known: FxHashMap<(u64, usize), Vec<(Shared<Name>, bool)>>,
    /// The modules that the constants are of, by the addresses of their objects, which live as long as the import.
    homes: FxHashMap<usize, Option<usize>>,
    /// The places of the modules, by their names' hashes.
    places: FxHashMap<u64, Vec<usize>>,
    /// The modules that each module hands on, itself among them.
    hands_on: FxHashMap<usize, Modules>,
    gets: FxHashMap<usize, Gets>,
    /// The constants that several modules have and that the import took for one, each with all of them.
    several: FxHashMap<u64, Vec<Several>>,
}

/// A constant that several modules have.
struct Several {
    name: Shared<Name>,
    modules: Vec<usize>,
    /// Whether they're shown to be one constant ([`Meanings::two`]), once it was asked.
    two: Option<Option<Two>>,
}

/// Two constants of one name and the same words, of two modules of the import, where nothing shows that a name in them means one constant in
/// both.
#[derive(Clone)]
struct Two {
    modules: [usize; 2],
    by: Shared<Name>,
}

/// The meanings of one import's names, for all who check in it.
pub(crate) struct OfImport {
    /// The import, by its identity ([`Imports::imports_identity`]): kept, so that nothing else gets its address.
    imports: Option<Shared<Obj>>,
    all: Mutex<Meanings>,
    /// What the kernel knows of it ([`records::import`]).
    known: Option<Arc<records::Import>>,
    /// The import loaded some of its modules without what they keep to themselves. (Else two constants of one name are an error of
    /// the import, and a name means what the file has. So does one in constants that no import gave: nobody relies on what's checked over
    /// those, spec 014 FR105.)
    pub(crate) hides: bool,
    /// How many regions had been freed when it was made ([`regions::generation`]): what it holds may lie in one freed since.
    freed: u64,
}

/// An environment that is asked about, with what its import read.
#[derive(Clone, Copy)]
struct Of<'a> {
    env: &'a Imports,
    import: &'a records::Import,
    read: &'a ImportRead,
    loaded: &'a Loaded,
}

impl OfImport {
    fn new(env: &Imports) -> OfImport {
        let known = records::import(env);
        let hides = known.as_ref().is_some_and(|i| i.loaded.hides);
        let mut all = Meanings::default();
        if hides && let Some(i) = &known {
            all.several = several(env, &i.loaded);
            for (at, m) in i.read.modules.iter().enumerate() {
                all.places.entry(m.name.lean_hash()).or_default().push(at);
            }
        }
        OfImport {
            imports: Some(Shared::new(env.imports_identity())),
            all: Mutex::new(all),
            known,
            hides,
            freed: regions::generation(),
        }
    }

    fn get(&self) -> MutexGuard<'_, Meanings> {
        self.all.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn of<'a>(&'a self, env: &'a Imports) -> Option<Of<'a>> {
        let import = &**self.known.as_ref()?;
        Some(Of {
            env,
            import,
            read: &import.read,
            loaded: &import.loaded,
        })
    }

    /// [`records::Import::module_of`]
    pub(crate) fn module_of(&self, n: &Name) -> Option<(usize, usize)> {
        self.known.as_ref()?.module_of(n)
    }

    /// The module of the import that has the constant `c`. (Two modules can have a theorem of one name: the one whose object it
    /// is.) For one that no module has, it's the number after the last one's: nothing that such a constant names is shown to be the file's.
    pub(crate) fn home(&self, env: &Imports, c: &ConstantInfo) -> Option<usize> {
        let of = self.of(env)?;
        let home = self.get().home(of, c);
        Some(home.unwrap_or(of.loaded.data.len()))
    }

    /// Whether `n` in a constant of the module `m` ([`OfImport::home`]) is shown to mean what `env`'s imports have under it.
    pub(crate) fn is_the_file_s(&self, env: &Imports, m: usize, n: &Name) -> bool {
        let of = self.of(env);
        of.is_some_and(|of| self.get().is_the_file_s(of, m, n))
    }

    /// Whether each name in the constant `c` of `env`'s imports is shown to mean what these have under it.
    pub(crate) fn names_the_file_s(&self, env: &Imports, c: &ConstantInfo) -> bool {
        let home = self.home(env, c).filter(|_| self.hides);
        let Some(m) = home else { return true };
        let c = slean_leanobj::decl::constant(c);
        let terms = [Some(c.cval().ty), c.value()].into_iter().flatten();
        let related = c.related().map(|&n| n.clone());
        let mut names = related.chain(terms.flat_map(names_in));
        names.all(|n| self.is_the_file_s(env, m, &n))
    }

    /// Whether the axiom `n`, on which something of the module `m` rests, would pass for one of Lean's own library in `env`, which has that one
    /// under this name, though nothing shows that it's the one that `m` means.
    pub(crate) fn passes_for_lean_s(&self, env: &Imports, m: usize, n: &Name) -> bool {
        let is_other = || {
            let (of, mut all) = (self.of(env)?, self.get());
            // (another module can have the same axiom, word for word)
            let its = match all.several(n) {
                Some(s) => s.modules.clone(),
                None => vec![all.home(of, env.imported(n)?)?],
            };
            let is_lean_s = |at: &usize| {
                let m = of.read.modules.get(*at);
                m.is_some_and(|m| m.name.parts().next() == Some(Part::Str("Init")))
            };
            Some(its.iter().any(is_lean_s) && !all.is_the_file_s(of, m, n))
        };
        self.hides && is_other().unwrap_or(false)
    }

    /// Whether `n` is two constants of the import, by all that's shown ([`Meanings::two`]).
    pub(crate) fn is_two(&self, env: &Imports, n: &Name) -> bool {
        let of = self.of(env);
        of.is_some_and(|of| self.get().two(of, n).is_some())
    }

    /// Why a declaration comes to nothing that names `n`, where that's two constants of the import ([`Meanings::two`]).
    pub(crate) fn why_two(&self, env: &Imports, n: &Name) -> Option<String> {
        let Two { modules, by } = self.get().two(self.of(env)?, n)?;
        let text = crate::name::name_to_string;
        let [a, b] = modules.map(|m| self.module_name(m));
        let (n, by) = (text(n), text(by.get()));
        let why = match n == by {
            true => String::new(),
            false => format!(", and nothing shows that '{by}' is one constant in both"),
        };
        Some(format!(
            "'{n}' can be two constants: the modules {a} and {b} each have one{why}"
        ))
    }

    /// The name of the module of this index.
    pub(crate) fn module_name(&self, m: usize) -> String {
        let known = self.known.as_ref();
        let m = known.and_then(|i| i.read.modules.get(m));
        m.map(|m| m.name.to_string()).unwrap_or_default()
    }

    /// The module of the import whose constant `n` is in `env`.
    pub(crate) fn module_that_has(&self, env: &Imports, n: &Name) -> Option<String> {
        let home = self.home(env, env.imported(n)?)?;
        Some(self.module_name(home))
    }

    fn is_stale(&self) -> bool {
        self.freed != regions::generation()
    }
}

impl Drop for OfImport {
    /// (What it holds may lie in a region that was freed since: then it's forgotten.)
    fn drop(&mut self) {
        if self.is_stale() {
            std::mem::forget(self.imports.take());
            std::mem::forget(std::mem::take(&mut *self.get()));
            std::mem::forget(self.known.take());
        }
    }
}

/// The meanings of the names of the imports that this session's checks had last.
pub(crate) static OF_IMPORTS: SessionLocal<Mutex<Vec<Arc<OfImport>>>> = SessionLocal::new();

/// How many of them.
const KEPT: usize = 4;

/// The meanings of the names in the constants of `env`'s imports.
pub(crate) fn of_import(env: &Imports) -> Arc<OfImport> {
    let imports = env.imports_identity();
    let pool = OF_IMPORTS.get();
    // (released without the lock)
    let mut gone = None;
    let mut all = pool.lock().unwrap_or_else(|e| e.into_inner());
    let is_it = |of: &&Arc<OfImport>| {
        let i = of.imports.as_ref().filter(|_| !of.is_stale());
        i.is_some_and(|i| i.get().ptr_eq(&imports))
    };
    if let Some(of) = all.iter().find(is_it) {
        return of.clone();
    }
    let of = Arc::new(OfImport::new(env));
    if all.len() >= KEPT {
        gone = Some(all.remove(0));
    }
    all.push(of.clone());
    drop(all);
    drop(gone);
    of
}

fn has(modules: &[u64], m: usize) -> bool {
    let word = modules.get(m / 64);
    word.is_some_and(|w| w >> (m % 64) & 1 == 1)
}

fn add(modules: &mut [u64], more: &[u64]) {
    let both = modules.iter_mut().zip(more);
    both.for_each(|(a, b)| *a |= b);
}

fn constant_of<'d>(d: &'d ModuleData, n: &Name) -> Option<&'d ConstantInfo> {
    let hash = n.hash();
    let mut names = d.const_names().iter();
    let at = names.position(|m| m.hash() == hash && m == n)?;
    d.constants().get(at)
}

/// The constants that several modules of `env`'s import have.
fn several(env: &Imports, loaded: &Loaded) -> FxHashMap<u64, Vec<Several>> {
    let pairs = TWICE.get();
    let pairs = pairs.and_then(|twice| twice(&env.imports_identity(), &loaded.data));
    let mut all: FxHashMap<u64, Vec<Several>> = FxHashMap::default();
    for (n, modules) in pairs.unwrap_or_else(|| named_twice(loaded)) {
        let of = all.entry(n.hash()).or_default();
        let at = of.iter().position(|s| s.name.get() == &n);
        let at = at.unwrap_or_else(|| {
            of.push(Several {
                name: Shared::new(n),
                modules: Vec::new(),
                two: None,
            });
            of.len() - 1
        });
        let its = &mut of[at].modules;
        its.extend(modules);
        its.sort_unstable();
        its.dedup();
    }
    all
}

/// [`Twice`] where nobody answers: every name of each module is looked at.
fn named_twice(loaded: &Loaded) -> Vec<(Name, [usize; 2])> {
    slean_base::logln!(
        "env-loader",
        "nobody says which constants two modules have: each name is looked at"
    );
    let mut first: FxHashMap<&Name, usize> = FxHashMap::default();
    let mut twice = Vec::new();
    for (m, d) in loaded.data.iter().enumerate() {
        for n in d.get().const_names().iter() {
            let by = *first.entry(n).or_insert(m);
            if by != m {
                twice.push((n.clone(), [by, m]));
            }
        }
    }
    twice
}

/// One of a module's imports that is loaded.
struct Import {
    at: usize,
    /// The module hands it on to its importers.
    shown: bool,
    /// The module gets what the import keeps to itself, too (`import all`).
    whole: bool,
}

impl Meanings {
    fn home(&mut self, of: Of<'_>, c: &ConstantInfo) -> Option<usize> {
        let at = c.obj().addr();
        if let Some(&known) = self.homes.get(&at) {
            return known;
        }
        let is_its = |i: &usize| {
            // (the constants that a file shows are what its imports show, of one that is loaded whole, too)
            let its = [of.loaded.data(*i), of.loaded.shown(*i)];
            let mut constants = its.into_iter().flatten().flat_map(|d| d.constants().iter());
            constants.any(|o| o.obj().ptr_eq(c.obj()))
        };
        // (of a theorem that several modules have, the import keeps the last one's, and the index says the first; and a name can be an
        // earlier module's compiled function)
        let n = name_of(c);
        let first = of.import.module_of(n).map(|(at, _)| at);
        let its = first.filter(is_its);
        let its = its.or_else(|| self.several(n)?.modules.iter().copied().find(is_its));
        let home = its.or_else(|| (0..of.loaded.data.len()).find(is_its));
        self.homes.insert(at, home);
        home
    }

    fn is_the_file_s(&mut self, of: Of<'_>, m: usize, n: &Name) -> bool {
        let Some(c) = of.env.imported(n) else {
            return false;
        };
        let Some(e) = self.home(of, c) else {
            return false;
        };
        if of.loaded.are_lean_s([m, e]) {
            return true;
        }
        // (what a module keeps to itself, those that import it don't get)
        let shows_all = || !of.loaded.shown.contains_key(&e);
        let gets_it = m == e || has(&self.gets(of, m).shown, e) && shows_all();
        if gets_it && self.several(n).is_none() {
            return true;
        }
        let known = self.known.get(&(n.hash(), m)).into_iter().flatten();
        if let Some((_, known)) = { known }.find(|k| k.0.get() == n) {
            return *known;
        }
        let its = self.origins(of, m, n);
        let mut each = its.iter();
        let is_so = !its.is_empty() && each.all(|&o| self.differ(of, o, e, n, 0).is_none());
        let new = (Shared::new(n.clone()), is_so);
        self.known.entry((n.hash(), m)).or_default().push(new);
        is_so
    }

    fn several(&mut self, n: &Name) -> Option<&mut Several> {
        let of = self.several.get_mut(&n.hash())?;
        of.iter_mut().find(|s| s.name.get() == n)
    }

    /// The loaded modules whose constant `n` the module `m` has: itself alone, or those that it gets one from by its imports. (An import takes a
    /// theorem that several modules have for one, and nobody can say of which of them `m` means it.)
    fn origins(&mut self, of: Of<'_>, m: usize, n: &Name) -> Vec<usize> {
        let mut its = match self.several(n) {
            Some(s) => s.modules.clone(),
            None => {
                let c = of.env.imported(n);
                c.and_then(|c| self.home(of, c)).into_iter().collect()
            }
        };
        if its.contains(&m) {
            return vec![m];
        }
        let gets = self.gets(of, m);
        let shows = |o: usize| of.loaded.shown(o).and_then(|d| constant_of(d, n)).is_some();
        its.retain(|&o| gets.whole.contains(&o) || has(&gets.shown, o) && shows(o));
        its
    }

    /// The modules that the module `at` imports, of those that are loaded.
    fn imports(&self, of: Of<'_>, at: usize) -> Vec<Import> {
        let place = |n: &Name| {
            let named =
                |&&i: &&usize| (of.read.modules.get(i)).is_some_and(|m| is_kept(n, &m.name));
            self.places.get(&n.hash())?.iter().find(named).copied()
        };
        let import = |i: &lean_types::lean::setup::Import| {
            Some(Import {
                at: place(i.module())?,
                shown: i.is_exported(),
                whole: i.import_all(),
            })
        };
        let data = of.loaded.data(at).into_iter();
        data.flat_map(|d| d.imports().iter())
            .filter_map(import)
            .collect()
    }

    /// The modules that the module `m` hands on, itself among them, as far as the import loaded them.
    fn hands_on(&mut self, of: Of<'_>, m: usize) -> Modules {
        let mut open = vec![m];
        while let Some(&at) = open.last() {
            if self.hands_on.contains_key(&at) {
                open.pop();
                continue;
            }
            let below = self.imports(of, at).into_iter().filter(|i| i.shown);
            let below: Vec<usize> = below.map(|i| i.at).collect();
            let next = below.iter().find(|&i| !self.hands_on.contains_key(i));
            // (imports go round in no import that Lean makes)
            if let Some(&next) = next.filter(|i| !open.contains(i)) {
                open.push(next);
                continue;
            }
            let mut modules = vec![0u64; of.loaded.data.len().div_ceil(64)];
            if let Some(w) = modules.get_mut(at / 64) {
                *w |= 1 << (at % 64);
            }
            for more in below.iter().filter_map(|i| self.hands_on.get(i)) {
                add(&mut modules, more);
            }
            self.hands_on.insert(at, modules.into());
            open.pop();
        }
        self.hands_on[&m].clone()
    }

    /// The modules that the module `m` gets by its imports.
    fn gets(&mut self, of: Of<'_>, m: usize) -> Gets {
        if let Some(known) = self.gets.get(&m) {
            return known.clone();
        }
        let mut shown = vec![0u64; of.loaded.data.len().div_ceil(64)];
        // (with `import all` it gets what the other imports for itself)
        let (mut open, mut whole) = (vec![m], Vec::new());
        while let Some(at) = open.pop() {
            for i in self.imports(of, at) {
                add(&mut shown, &self.hands_on(of, i.at));
                if i.whole && !whole.contains(&i.at) {
                    whole.push(i.at);
                    open.push(i.at);
                }
            }
        }
        let gets = Gets {
            shown: shown.into(),
            whole: whole.into(),
        };
        self.gets.insert(m, gets.clone());
        gets
    }

    /// The two constants that `n` can mean in a term of the file's own: two modules have one each, and the import took them for one,
    /// since their words are the same. `None` where they are shown to be one.
    fn two(&mut self, of: Of<'_>, n: &Name) -> Option<Two> {
        let s = self.several(n)?;
        if let Some(known) = &s.two {
            return known.clone();
        }
        let modules = s.modules.clone();
        let found = modules.split_first().and_then(|(&a, others)| {
            others.iter().find_map(|&b| {
                let by = Shared::new(self.differ(of, a, b, n, 0)?);
                let modules = [a, b];
                Some(Two { modules, by })
            })
        });
        if let Some(s) = self.several(n) {
            s.two = Some(found.clone());
        }
        found
    }

    /// `None` where the constants `n` of the modules `a` and `b` are shown to be one: they are the same, or the import took them for one, a theorem
    /// or an axiom of the same words in each, and each name in these is one constant in both. (Lean makes such theorems by itself, in each
    /// module that needs one.) So are two of Lean's library. Else a name of which that isn't shown.
    fn differ(&mut self, of: Of<'_>, a: usize, b: usize, n: &Name, depth: usize) -> Option<Name> {
        if a == b || of.loaded.are_lean_s([a, b]) {
            return None;
        }
        let its = self.several(n).map(|s| &s.modules);
        let are_its = its.is_some_and(|its| its.contains(&a) && its.contains(&b));
        let c = are_its
            .then(|| constant_of(of.loaded.data(a)?, n))
            .flatten();
        // (theorems about such theorems about such theorems: nothing that people write)
        let Some(c) = c.filter(|_| depth <= 8) else {
            return Some(n.clone());
        };
        let names = names_in(slean_leanobj::decl::constant(c).cval().ty);
        names.into_iter().filter(|m| m != n).find(|n| {
            let [a, b] = [a, b].map(|m| self.origins(of, m, n));
            let mut pairs = a.iter().flat_map(|&x| b.iter().map(move |&y| (x, y)));
            a.is_empty()
                || b.is_empty()
                || pairs.any(|(x, y)| self.differ(of, x, y, n, depth + 1).is_some())
        })
    }
}

/// The parts of a name.
pub(crate) type Path = &'static [&'static str];

/// A term that names constants without saying so.
#[derive(Clone, Copy)]
pub(crate) enum Literal {
    Number,
    Text,
}

impl Literal {
    /// The constants that it goes by: its type, and what the kernel takes it apart into (a text is `String.ofList [Char.ofNat c, …]`). A
    /// type's constructors come with it.
    pub(crate) fn goes_by(self) -> &'static [Path] {
        match self {
            Literal::Number => &[&["Nat"]],
            Literal::Text => &[
                &["String"],
                &["String", "ofList"],
                &["List"],
                &["Char"],
                &["Char", "ofNat"],
                &["Nat"],
            ],
        }
    }
}

/// The constants and structures that `e` names, each object of a name once, and those that its literals go by.
fn names_in(e: &Expr) -> Vec<Name> {
    let mut seen: FxHashSet<usize> = FxHashSet::default();
    let mut names: Vec<Name> = Vec::new();
    let mut literals = [false; 2];
    let mut open = vec![e];
    while let Some(e) = open.pop() {
        if !seen.insert(e.obj().addr()) {
            continue;
        }
        let mut name = |n: &Name| {
            if seen.insert(n.obj().addr()) {
                names.push(n.clone());
            }
        };
        match e.view() {
            ExprView::Const { decl_name, .. } => name(decl_name),
            ExprView::Proj {
                type_name,
                r#struct: s,
                ..
            } => {
                name(type_name);
                open.push(s);
            }
            ExprView::App { r#fn: f, arg } => open.extend([f, arg]),
            ExprView::Lam {
                binder_type: t,
                body,
                ..
            }
            | ExprView::ForallE {
                binder_type: t,
                body,
                ..
            } => open.extend([t, body]),
            ExprView::LetE {
                r#type: t,
                value,
                body,
                ..
            } => open.extend([t, value, body]),
            ExprView::Mdata { expr, .. } => open.push(expr),
            ExprView::Lit { a0 } => {
                let is_text = matches!(a0.view(), LiteralView::StrVal { .. });
                literals[usize::from(is_text)] = true;
            }
            _ => {}
        }
    }
    let kinds = [Literal::Number, Literal::Text].into_iter().zip(literals);
    let paths = kinds.filter(|k| k.1).flat_map(|k| k.0.goes_by());
    names.extend(paths.map(|path| crate::cases_on::mk_name(path)));
    names
}
