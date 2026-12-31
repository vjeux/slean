//! spec 043 FR34: a module stays as it is, though modules below it are others than at its last run, where that's by names which that run
//! didn't ask for.
//!
//! - **When a module is built,** its pack gets the record of what its run asked for (slean-lean's `write_what_it_asked`), with what the run
//!   was given ([`Given`]), and of what the module says something else than the pack that it takes the place of ([`grown_since`]).
//! - **When Lake would run a module again** that a module below it changed ([`stays`]): the modules that it's given now, as they were when it
//!   ran, have to be the ones that it was given then. Of each it's written down of which names it says something else since, or nobody can say; and none
//!   of these may be in the record. Such a module gets a new trace, with the modules as they are now, and the outputs that it has.
//!
//! That it would be the same: proofs/ChangedNames.lean.

#![forbid(unsafe_code)]

use crate::build::below::Below;
use crate::build::finds;
use crate::build::job_m::{JobM, REPLAY};
use crate::build::native_slean::{self, Named, Of, Read, names_of};
use crate::util::elog::Failed;
use lean_obj::external::{ExternalClass, ExternalValue};
use lean_obj::{LArray, LString, Obj, Value};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::hash::{Digest, digest};
use slean_base::part::Part;
use slean_base::record::{Id, Record};
use slean_base::sync::{Arc, LazyLock, Mutex, OnceLock, RwLock};
use slean_pack::calls::{self, Callers};
use slean_pack::changes::{self, View};
use slean_pack::grown::{Asked, Grown, Kept, Seen, Version};
use slean_pack::lake_traces;
use slean_pack::terms::TermTables;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub(crate) fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

/// Whether modules are kept by their records, and write them. Not on Lean 4.37: what a run notes doesn't know that version's tables by module yet, so a
/// record can lack something that the run asked, and a module that has to run again would stay (spec 043 FR34).
pub(crate) fn is_on() -> bool {
    false
}

/// Now, in nanoseconds since the epoch.
fn now() -> u64 {
    let since = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH);
    // (584 years of them fit)
    since.map_or(0, |since| u64::try_from(since.as_nanos()).unwrap_or(0))
}

/// Which build of slean this is: it goes by what its own builds have told of a module ([`Grown`]), as it does by the records of its own runs alone ([`Given`]).
fn this_build() -> u64 {
    let id = slean_ir::jit::aot::build_id();
    u64::from_str_radix(id, 16).expect("16 digits")
}

// ----- What a build knows of a pack -----

/// What a build knows of a pack that its traces name, besides what they say of it. Each is asked once and goes by the pack alone.
#[derive(Default)]
pub(crate) struct Known {
    /// Which versions there were of a module.
    grown: OnceLock<Grown>,
    /// The names that it says something of, in order ([`changes::names_in`]); none where nobody can say.
    names: OnceLock<Option<Vec<u64>>>,
    /// Which functions name which others in their code ([`calls::calls_in`]); none where nobody can say.
    calls: OnceLock<Option<Vec<(u64, u64)>>>,
    /// Of a module in files of Lean's own: the names, by their hashes, that somebody has looked for there as words ([`changes::Words`]), and those that are some.
    words: Mutex<[BTreeSet<u64>; 2]>,
    /// The names in the code that it has, where it's in such files ([`calls::names_in_code_of`]); none where nobody can say.
    in_code: OnceLock<Option<Vec<u64>>>,
    /// What a package's pack has besides what its indexes say ([`changes::functions_beside`]); none where nobody can say.
    beside: OnceLock<Option<Vec<u64>>>,
}

impl Named {
    /// Which versions there were of it. (A package's pack has none, nor a module in files of Lean's own: it's there, or another one.)
    fn grown(&self) -> Option<&Grown> {
        let Of::Module(seen) = self.of else {
            return None;
        };
        let grown = self.known.grown.get_or_init(|| {
            let trace = Part::Trace.beside(&self.pack);
            // (another build may have put another one there)
            let grown = lake_traces::grown_in(&self.pack, &trace);
            let grown = grown.filter(|grown| grown.is_at(this_build(), seen));
            grown.unwrap_or_else(|| Grown::found(this_build(), seen))
        });
        Some(grown)
    }

    /// What it was at `time` for whoever sees that much of it, and the versions since, if it's known how they differ. None where nobody knows
    /// what it was.
    fn at(&self, view: View, time: u64) -> Option<(Stands, Option<&[Version]>)> {
        let Some(grown) = self.grown() else {
            return Some((self.now(view), Some(&[])));
        };
        let (seen, after) = grown.at(view, time)?;
        Some((Stands::Module(seen), after))
    }

    /// It as it is now.
    fn now(&self, view: View) -> Stands {
        match self.of {
            Of::Module(seen) | Of::Files(_, seen) => Stands::Module(seen[view as usize]),
            Of::Package => Stands::Pack(self.id),
        }
    }

    /// The files of Lean's own that `view` has of it, if it's in some.
    fn files(&self, view: View) -> impl Iterator<Item = &native_slean::File> {
        let all: &[native_slean::File] = match &self.of {
            Of::Files(files, _) => files,
            _ => &[],
        };
        (all.iter()).filter(move |file| view.files().contains(&file.part))
    }

    /// What a run says that has read as much of it as `view` has.
    fn as_read(&self, view: View) -> Vec<Read> {
        match &self.of {
            Of::Files(..) => self.files(view).filter_map(|file| file.as_read()).collect(),
            _ => vec![(slean_pack::made_of::place(&self.pack), self.id)],
        }
    }

    /// Whether it's what is there now.
    fn is_there(&self) -> bool {
        match &self.of {
            Of::Files(files, _) => files.iter().all(|file| file.is_there()),
            _ => self.opened().is_some(),
        }
    }

    fn names(&self) -> Option<&[u64]> {
        let names = self.known.names.get_or_init(|| {
            if let Of::Files(files, _) = &self.of {
                return self.of_files(files, changes::names_in_files);
            }
            let mut names = changes::names_in(&*self.opened()?).ok()?.concat();
            names.sort_unstable();
            names.dedup();
            Some(names)
        });
        names.as_deref()
    }

    /// What `says` finds in `files`, those of Lean's own that it's in, if they're the ones there now.
    fn of_files<E>(
        &self,
        files: &[native_slean::File],
        says: impl FnOnce(&[(Part, &Path)]) -> Result<Vec<u64>, E>,
    ) -> Option<Vec<u64>> {
        let each: Vec<_> = files.iter().map(|f| (f.part, f.path.as_path())).collect();
        let is_there = || files.iter().all(|file| file.is_there());
        let said = is_there().then(|| says(&each).ok()).flatten();
        said.filter(|_| is_there())
    }

    /// Which of `names` are words in `files` of Lean's own, those that it's in: of no other one it says anything. None where nobody can say.
    fn words(&self, files: &[native_slean::File], names: &BTreeSet<u64>) -> Option<BTreeSet<u64>> {
        let mut known = self.known.words.lock().unwrap_or_else(|e| e.into_inner());
        let [asked, there] = &mut *known;
        let new: BTreeSet<u64> = names.difference(asked).copied().collect();
        if !new.is_empty() {
            let words = changes::Words::of(&new);
            there.extend(self.of_files(files, |files| words.in_files(files))?);
            asked.extend(new);
        }
        Some(names.intersection(there).copied().collect())
    }

    /// Whether it's known of each of `names` by now whether it says something of it, or what it takes to tell.
    fn is_asked(&self, names: &BTreeSet<u64>) -> bool {
        match self.of {
            Of::Files(..) => {
                let known = self.known.words.lock().unwrap_or_else(|e| e.into_inner());
                names.is_subset(&known[0])
            }
            _ => self.known.names.get().is_some(),
        }
    }

    /// Which of `functions` the code that it has names, `files` of Lean's own. None where nobody can say.
    fn names_in_code(
        &self,
        files: &[native_slean::File],
        functions: &BTreeSet<u64>,
    ) -> Option<BTreeSet<u64>> {
        if self.words(files, functions)?.is_empty() {
            return Some(BTreeSet::new());
        }
        let its = self
            .known
            .in_code
            .get_or_init(|| self.of_files(files, calls::names_in_code_of));
        let its = its.as_ref()?;
        let is = |f: &&u64| its.binary_search(f).is_ok();
        Some(functions.iter().filter(is).copied().collect())
    }

    /// The pack, if it's the one there now.
    fn opened(&self) -> Option<Arc<slean_pack::raw::Pack>> {
        let pack = slean_pack::install::open(&self.pack).ok()?;
        (pack.key().content_id() == self.id).then_some(pack)
    }

    fn calls(&self) -> Option<&[(u64, u64)]> {
        let calls = || calls::calls_in(&*self.opened()?).ok();
        self.known.calls.get_or_init(calls).as_deref()
    }

    /// Which of `names` a module of it says something of; all of them where nobody can say.
    fn has(&self, names: &BTreeSet<u64>) -> Vec<u64> {
        // (a package's pack has the names of thousands of modules, and hardly ever one of these at all)
        let has_none = |pack: &slean_pack::raw::Pack| {
            let rows = TermTables::of(pack).and_then(|terms| terms.rows_of_names(names));
            rows.is_ok_and(|rows| rows.is_empty())
        };
        let may_have = match self.of {
            Of::Module(_) => true,
            // (nor has one in files of Lean's own, of which there can be thousands)
            Of::Files(ref files, _) => (self.words(files, names)).is_none_or(|its| !its.is_empty()),
            Of::Package => !self.opened().is_some_and(|pack| has_none(&pack)),
        };
        let is = |name: &&u64| {
            self.names()
                .is_none_or(|its| its.binary_search(name).is_ok())
        };
        names
            .iter()
            .filter(|_| may_have)
            .filter(is)
            .copied()
            .collect()
    }
}

/// Has `ask` asked of each of the packs of `rows` of which nobody has yet, as `is_known` says, on the threads that the build has left. (Each of the many
/// modules above one that changed begins at another place: they share the work.)
fn ask_each(
    rows: &[Row<'_>],
    first: usize,
    is_known: impl Fn(&Named) -> bool,
    ask: impl Fn(&Named) + Sync,
) {
    let packs = rows.iter().map(|row| &**row.pack);
    let mut left: Vec<&Named> = packs.filter(|pack| !is_known(pack)).collect();
    if let Some(first) = first.checked_rem(left.len()) {
        left.rotate_left(first);
        slean_base::desks::each(left.len(), |i| ask(left[i]));
    }
}

/// The packs that modules of this build are given, and who of them has a name that somebody asked about; kept in the build's store.
#[derive(Default)]
struct Packs(RwLock<Table>, RwLock<Calls>);

/// Who names a function in the code of the first `of` of [`Table::packs`]; none where nobody can say of one of them.
struct Calls {
    of: usize,
    said: Option<Said>,
}

impl Default for Calls {
    fn default() -> Self {
        let said = Some(Said::default());
        Calls { of: 0, said }
    }
}

#[derive(Default)]
struct Said {
    /// In the code of the build's own modules.
    callers: Callers,
    /// The packages' packs, each once: an install has the same one in the place of several packages.
    packages: Vec<(Arc<Named>, Arc<slean_pack::raw::Pack>)>,
    /// The modules in files of Lean's own.
    files: Vec<Arc<Named>>,
    /// The functions of which it's known whether the code of `packages` and `files` names them, and those that it names.
    asked: BTreeSet<u64>,
    named: BTreeSet<u64>,
}

impl Calls {
    /// Takes in the packs `new`, which come next in [`Table::packs`].
    fn add(&mut self, new: Vec<Arc<Named>>) {
        for pack in new {
            self.of += 1;
            let Some(said) = &mut self.said else {
                continue;
            };
            let is_known = match pack.of {
                Of::Module(_) => pack.calls().map(|its| said.callers.add(its)),
                Of::Files(..) => {
                    said.files.push(pack);
                    said.asked.clear();
                    said.named.clear();
                    Some(())
                }
                Of::Package if said.packages.iter().any(|(it, _)| it.id == pack.id) => Some(()),
                Of::Package => pack.opened().map(|its| {
                    said.packages.push((pack, its));
                    said.asked.clear();
                    said.named.clear();
                }),
            };
            if is_known.is_none() {
                self.said = None;
            }
        }
    }

    /// Whether one of the functions `given` comes to one of `changed`; none where nobody can say. An error where it's still to be asked whether the
    /// packages' code names some functions: those ([`Calls::ask`]).
    ///
    /// A package's pack is thousands of modules. So nobody goes back through its code: whatever comes to one of `changed` through that names a
    /// function that does in the project's own ([`Callers::back_from`]). There hardly ever is one, for it's built without the project; but a package's pack
    /// can lack a module that its own import, which this build makes then. A package's function that's found among them counts, too: so it's the same
    /// whether `given` has those of a package or not ([`without_the_packages`]). Nor does anybody go back through the code of a module in files of Lean's own; a function of
    /// one that's found counts where `given` has it, or where the code of another such module names it.
    fn comes_to(
        &self,
        given: &BTreeSet<Id>,
        changed: &BTreeSet<u64>,
    ) -> Result<Option<bool>, BTreeSet<u64>> {
        let Some(said) = &self.said else {
            return Ok(None);
        };
        let theirs = (said.packages.iter()).map(|(named, pack)| Theirs::of(named, pack));
        let Some(theirs) = theirs.collect::<Option<Vec<_>>>() else {
            return Ok(None);
        };
        // (one of which nobody can say whether it's theirs may have been given)
        let is_theirs = |f: u64| theirs.iter().any(|its| its.has(f) != Some(false));
        let is_it = |f: u64| given.contains(&Id::of(f)) || is_theirs(f);
        let Ok(back) = said.callers.back_from(changed, is_it) else {
            return Ok(Some(true));
        };
        match back.is_subset(&said.asked) {
            true => Ok(Some(!back.is_disjoint(&said.named))),
            false => Err(back),
        }
    }

    /// Asks the code of the packages, and of the modules in files of Lean's own, whether it names one of `functions`.
    fn ask(&mut self, functions: BTreeSet<u64>) {
        let Some(said) = &mut self.said else {
            return;
        };
        let new: BTreeSet<u64> = functions.difference(&said.asked).copied().collect();
        let packages = said.packages.len();
        let in_one = |i: usize| match i.checked_sub(packages).map(|i| &*said.files[i]) {
            None => calls::named_in(&said.packages[i].1, &new).ok(),
            Some(named) => match &named.of {
                Of::Files(files, _) => named.names_in_code(files, &new),
                _ => None,
            },
        };
        let found = slean_base::desks::each(packages + said.files.len(), in_one);
        match found.into_iter().collect::<Option<Vec<_>>>() {
            Some(found) => {
                said.named.extend(found.into_iter().flatten());
                said.asked.extend(new);
            }
            None => self.said = None,
        }
    }
}

#[derive(Default)]
struct Table {
    packs: Vec<Arc<Named>>,
    /// The place of each of `packs` there, which is its number in this build, by its address: nobody else gets that while it's held.
    numbers: FxHashMap<usize, u32>,
    /// By a name: how many of `packs` were asked, and those of them that have it.
    has: FxHashMap<u64, (usize, BTreeSet<u32>)>,
}

impl ExternalValue for Packs {}

impl Packs {
    fn class() -> ExternalClass<Packs> {
        static CLASS: LazyLock<ExternalClass<Packs>> = LazyLock::new(ExternalClass::of);
        *CLASS
    }

    /// The numbers of the packs of `rows`: from here on they're among those that [`Packs::comes_to`] and [`Packs::who_has`] ask.
    fn numbers(&self, rows: &[Row<'_>]) -> Vec<u32> {
        let at = |row: &Row<'_>| Arc::as_ptr(row.pack) as usize;
        let known = {
            let table = self.0.read().unwrap_or_else(|e| e.into_inner());
            let known = rows.iter().map(|row| table.numbers.get(&at(row)).copied());
            known.collect::<Option<_>>()
        };
        known.unwrap_or_else(|| {
            let mut table = self.0.write().unwrap_or_else(|e| e.into_inner());
            let Table { packs, numbers, .. } = &mut *table;
            let number = |row: &Row<'_>| {
                *numbers.entry(at(row)).or_insert_with(|| {
                    packs.push(row.pack.clone());
                    packs.len() as u32 - 1
                })
            };
            rows.iter().map(number).collect()
        })
    }

    /// Whether one of the functions `given` comes to one of `changed`, in the packs that have a number by now; none where nobody can say.
    fn comes_to(&self, given: &BTreeSet<Id>, changed: &BTreeSet<u64>) -> Option<bool> {
        let packs = |from: usize| {
            let table = self.0.read().unwrap_or_else(|e| e.into_inner());
            table.packs.get(from..).unwrap_or_default().to_vec()
        };
        {
            let calls = self.1.read().unwrap_or_else(|e| e.into_inner());
            if packs(calls.of).is_empty()
                && let Ok(comes) = calls.comes_to(given, changed)
            {
                return comes;
            }
        }
        let mut calls = self.1.write().unwrap_or_else(|e| e.into_inner());
        let new = packs(calls.of);
        calls.add(new);
        if let Err(functions) = calls.comes_to(given, changed) {
            calls.ask(functions);
        }
        calls.comes_to(given, changed).unwrap_or(None)
    }

    /// Who of all packs that have a number by now has each of `names`.
    fn who_has(&self, names: &BTreeSet<u64>) -> BTreeMap<u64, BTreeSet<u32>> {
        let (first, new, left): (usize, Vec<Arc<Named>>, BTreeSet<u64>) = {
            let table = self.0.read().unwrap_or_else(|e| e.into_inner());
            let asked = |name: &u64| table.has.get(name).map_or(0, |(asked, _)| *asked);
            let left: BTreeSet<u64> = (names.iter().copied())
                .filter(|name| asked(name) < table.packs.len())
                .collect();
            let first = left.iter().map(asked).min().unwrap_or(table.packs.len());
            (first, table.packs[first..].to_vec(), left)
        };
        // (an install has one pack in the place of several packages, and it's as large as all of them)
        let mut by_id: BTreeMap<[u8; 32], Vec<u64>> = BTreeMap::new();
        let mut found = Vec::new();
        for (number, pack) in (first as u32..).zip(&new) {
            let its = by_id.entry(pack.id).or_insert_with(|| pack.has(&left));
            found.extend(its.iter().map(|name| (*name, number)));
        }
        let mut table = self.0.write().unwrap_or_else(|e| e.into_inner());
        for name in left {
            let (asked, _) = table.has.entry(name).or_default();
            *asked = (*asked).max(first + new.len());
        }
        for (name, number) in found {
            table.has.entry(name).or_default().1.insert(number);
        }
        let of = |name: &u64| (*name, table.has[name].1.clone());
        names.iter().map(of).collect()
    }
}

// ----- What a module is given -----

/// What stands for a module below another one, in the digest of what that one was given.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Stands {
    /// What it sees of the module, by the hashes of the files.
    Module(Seen),
    /// All of the package's pack that has the module.
    Pack([u8; 32]),
}

type Row<'a> = crate::build::below::Row<&'a Arc<Named>>;

/// The variables that Lean itself goes by in a module's run, whatever its programs ask: where its packages are, the manual that messages link to, how large a number the kernel works out, how deep the stack is, and
/// what a panic says and does.
const LEANS_OWN: [slean_base::env::Var; 9] = {
    use slean_base::env::*;
    [
        LEAN_PATH,
        LEAN_MANUAL_ROOT,
        LEAN_NAT_MAX_SIZE,
        LEAN_STACK_SIZE_KB,
        LEAN_MAIN_USE_THREAD,
        LEAN_BACKTRACE,
        LEAN_BACKTRACE_RAW,
        LEAN_ABORT_ON_PANIC,
        LEAN_ABORT_ON_NONLINEAR,
    ]
};

/// What the run of a module is given: the modules below it, and what else it goes by that its trace doesn't name: this slean, where its source and `lean` lie, Lean's variables ([`LEANS_OWN`]) and its arguments.
pub(crate) struct Given {
    /// A time at which all of it is there.
    time: u64,
    rest: Digest,
    library: Arc<Named>,
    below: Below,
}

impl Given {
    /// What a `lean` of the module `m` with the arguments `args` would be given now. None where the traces of this build name two packs, or other files, that were there of
    /// one of the modules.
    fn of(jm: &mut JobM<'_>, (m, presetup): (&Obj, &Obj), args: &[Obj]) -> Option<Given> {
        let core = crate::build::native_slean::toolchain()?
            .lib_dir()
            .join(slean_pack::install::CORE);
        let names = names_of(jm.store());
        let library = names.at(&core).or_else(|| {
            let id = slean_pack::install::open(&core).ok()?.key().content_id();
            names.name(&core, Some(id), Of::Package);
            names.at(&core)
        })?;
        let below = crate::build::module_imports::packs_below(jm, m, presetup)?;
        // (a program can say where its file lies, its packages or `lean`: `getFileName`, `searchPathRef`, `IO.appPath`)
        use lean_types::init::system::file_path::FilePathApi as _;
        let source = crate::config::module::lean_file(m.clone());
        let source = source.to_string();
        let lean = slean_base::toolchain::Toolchain::own()?.program("lean");
        let build = slean_ir::jit::aot::build_id();
        let mut rest = Vec::new();
        let mut with = |text: &[u8]| {
            rest.extend((text.len() as u64).to_le_bytes());
            rest.extend(text);
        };
        with(build.as_bytes());
        with(source.as_str().as_bytes());
        with(lean.as_os_str().as_encoded_bytes());
        for of in LEANS_OWN {
            let value = variable(jm, of.name.as_ref());
            with(&[u8::from(value.is_some())]);
            with(value.unwrap_or_default().as_encoded_bytes());
        }
        for arg in args {
            with(LString::cast_ref(arg).as_str().as_bytes());
        }
        Some(Given {
            time: now(),
            rest: digest(&rest),
            library,
            below,
        })
    }

    /// The modules, Lean's own library first.
    fn rows(&self) -> Vec<Row<'_>> {
        let library = Row {
            module: 0,
            view: View::All,
            pack: &self.library,
        };
        std::iter::once(library).chain(self.below.rows()).collect()
    }

    /// The digest of it, where `stands` says what each of the modules is.
    fn digest(&self, rows: &[Row<'_>], stands: impl Iterator<Item = Stands>) -> Digest {
        let mut all = self.rest.to_vec();
        for (row, stands) in rows.iter().zip(stands) {
            all.extend(row.module.to_le_bytes());
            all.push(row.view as u8);
            match stands {
                Stands::Module(seen) => {
                    all.push(0);
                    all.extend(seen.to_le_bytes());
                }
                Stands::Pack(id) => {
                    all.push(1);
                    all.extend(id);
                }
            }
        }
        digest(&all)
    }
}

/// The names that a package's pack has a constant or a function for.
struct Theirs<'a>(
    slean_pack::index::Index<'a>,
    slean_pack::index::IrIndex<'a>,
    &'a [u64],
);

impl<'a> Theirs<'a> {
    /// `pack` is what's there of `named`. None where nobody can say.
    fn of(named: &'a Named, pack: &'a slean_pack::raw::Pack) -> Option<Theirs<'a>> {
        let constants = slean_pack::index::Index::of(pack).ok()?;
        let functions = slean_pack::index::IrIndex::of(pack).ok()?;
        let beside = &named.known.beside;
        let beside = beside.get_or_init(|| changes::functions_beside(pack).ok());
        Some(Theirs(constants, functions, beside.as_deref()?))
    }

    /// None where nobody can say it, in a pack that's damaged.
    fn has(&self, name: u64) -> Option<bool> {
        let Theirs(constants, functions, beside) = self;
        let is_one = constants.has(name).ok()? || functions.has(name).ok()?;
        Some(is_one || beside.binary_search(&name).is_ok())
    }
}

/// The packages' packs among `rows`, each once: thousands of modules are in one, and an install has the same one in the place of several packages.
fn packages<'a>(rows: &[Row<'a>]) -> Vec<&'a Arc<Named>> {
    let mut seen = FxHashSet::default();
    let packs = rows.iter().map(|row| row.pack);
    let packs = packs.filter(|pack| matches!(pack.of, Of::Package));
    packs.filter(|pack| seen.insert(pack.id)).collect()
}

/// The record `record` of a module that's given `rows`, without the names and functions that a package's pack has, Lean's own library among them. If a module of this build
/// says something else of one of those, two have it, and whoever loads that one runs again whatever its record says (proofs/ChangedNames.lean: `fewer`).
fn without_the_packages(mut record: Record, rows: &[Row<'_>]) -> Record {
    for named in packages(rows) {
        let Some(pack) = named.opened() else {
            continue;
        };
        let Some(theirs) = Theirs::of(named, &pack) else {
            continue;
        };
        for names in [&mut record.names, &mut record.codes] {
            let is_left = |name: &u64| theirs.has(*name) != Some(true);
            *names = std::mem::take(names).into_iter().filter(is_left).collect();
        }
    }
    record
}

/// Whether each of the packs and files that a run says it has read is one of `rows`.
fn has_all(rows: &[Row<'_>], read: &[Read]) -> bool {
    // (which files a module of Lean's own is in is asked once a build, on the threads that it has left)
    let files = rows.iter().flat_map(|row| row.pack.files(row.view));
    let files: Vec<_> = files.filter(|file| !file.is_asked()).collect();
    slean_base::desks::each(files.len(), |i| _ = files[i].as_read());
    let its: FxHashSet<_> = rows
        .iter()
        .flat_map(|row| row.pack.as_read(row.view))
        .collect();
    read.iter().all(|read| its.contains(read))
}

// ----- What's written down of a module that was built -----

/// What the module `m`, which is about to run, will be given, if it's to be written down.
pub(crate) fn given(jm: &mut JobM<'_>, m: &Obj, presetup: &Obj, args: &[Obj]) -> Option<Given> {
    is_on()
        .then(|| Given::of(jm, (m, presetup), args))
        .flatten()
}

/// What's written down of the module whose own pack will be `own`, and whose new one is `made`, by a run that knew of the find `finds` ([`finds::last`]), was `given` this,
/// has read the packs and files `read` and asked what `record` says; its files are `seen` so.
pub(crate) fn of_made(
    (own, made, trace): (&Path, &Path, &Path),
    (finds, given): (u64, Option<&Given>),
    read: &[Read],
    record: Option<Record>,
    seen: [Seen; 2],
) -> Kept {
    if !is_on() {
        return Kept::default();
    }
    let asked = given.zip(record).and_then(|(given, record)| {
        let rows = given.rows();
        let asked = || Asked {
            time: given.time,
            given: given.digest(&rows, rows.iter().map(|row| row.pack.now(row.view))),
            record: without_the_packages(record, &rows).in_short(),
        };
        has_all(&rows, read).then(asked)
    });
    let last = crate::build::native_slean::last_of(own);
    let grown = grown_since(&last, made, trace, seen);
    Kept {
        hashes: None,
        finds,
        stayed: false,
        asked,
        grown,
    }
}

/// What's written down of the module whose own pack `own` is to be a copy of `cached`, the one that Lake's artifact cache has of it, where its trace is at
/// `trace`: which versions there were of it, and whether it had `stayed` as it was when it came into the cache (`Kept::stayed`). (Not what a run of it asked: the cache has one
/// pack for all runs that came to the same module, and what they said can differ.)
pub(crate) fn of_cached(cached: &Path, own: &Path, trace: &Path, stayed: Option<u64>) -> Kept {
    let hashes = slean_pack::held::part_hashes_of(cached).filter(|_| is_on());
    let last = crate::build::native_slean::last_made(own, trace);
    let grown = |(hashes, _)| grown_since(&last, cached, trace, seen_as(hashes));
    Kept {
        hashes: None,
        finds: stayed.unwrap_or(0),
        stayed: stayed.is_some(),
        asked: None,
        grown: hashes.and_then(grown),
    }
}

/// The versions of the module whose new pack is `made`, which is `seen` so, after those of the one that it takes the place of, `last`; `trace` is
/// where the module's trace would be. None where there's no such one, or it was the same.
fn grown_since(last: &Path, made: &Path, trace: &Path, seen: [Seen; 2]) -> Option<Grown> {
    let was = seen_as(slean_pack::held::part_hashes_of(last)?.0);
    let grown = lake_traces::grown_in(last, trace);
    let grown = grown.filter(|grown| grown.is_at(this_build(), was));
    if was == seen {
        return grown;
    }
    let packs = [last, made].map(|pack| slean_pack::install::open(pack).ok());
    let [Some(old), Some(new)] = packs else {
        return None;
    };
    let steps = changes::steps(&old, &new).ok()?;
    let grown = grown.unwrap_or_else(|| Grown::found(this_build(), was));
    Some(grown.then(now(), seen, steps))
}

/// What importers see of a module whose parts have these hashes.
fn seen_as(hashes: Vec<(Part, u64)>) -> [Seen; 2] {
    let hashes: Vec<_> = (hashes.into_iter())
        .map(|(part, hash)| (part, crate::build::module_hash::PartHash::new(hash)))
        .collect();
    crate::build::native_slean::seen(hashes.iter().map(|(part, hash)| (part, hash)))
}

// ----- Whether a module runs again -----

/// A module that would stay.
pub(crate) enum Stays {
    /// It does, with these artifacts.
    With(Obj),
    /// It's built all the same, to see if that would have been right.
    ToSee(Would),
}

/// Whether the module `m`, which Lake would run with the arguments `args`, is what that run would make (`arts` gives its artifacts): then its trace says now
/// that it's of the inputs `dep_trace`, and its log is replayed; or it's built to see ([`is_seen_to`]).
pub(crate) fn stays(
    jm: &mut JobM<'_>,
    of: (&Obj, &Obj),
    (own, trace): (&Path, &Path),
    dep_trace: &Obj,
    args: &[Obj],
    arts: impl FnOnce(&mut JobM<'_>) -> Result<Obj, Failed>,
) -> Option<Stays> {
    if !is_on() || !jm.trust_hash() || jm.old_mode() || jm.no_build() {
        return None;
    }
    let (there, kept) = lake_traces::kept_in(own, trace)?;
    let log = jm.log.snapshot();
    let by = decided(jm, of, &there.trace, kept, dep_trace, args);
    // (what it would make may be there with a piece that was damaged since: `check_artifacts_exist` asks that of a module that's up to date)
    let by = by.and_then(|by| match slean_pack::install::is_whole(own) {
        true => Ok(by),
        false => Err("its file was damaged".to_string()),
    });
    // (before the trace is written: the pack is another file then, and would be read whole)
    let by = by.and_then(|by| match arts(jm) {
        Ok(arts) => Ok((by, arts)),
        Err(_) => Err("its files aren't there".to_string()),
    });
    jm.log = crate::util::elog::Log::of(log);
    let by = by.inspect_err(|why| {
        slean_base::logln!("asked", "{}: runs again: {why}", own.display());
    });
    let (by, arts) = by.ok()?;
    let saved = crate::build::common::saved(&there.trace)?;
    let says = crate::build::common::kept_metadata(dep_trace, &saved);
    let log = LArray::<Obj>::cast_ref(field(&saved, 2));
    if is_seen_to(jm) && log.iter().all(comes_again) && !by.record.races {
        slean_base::logln!("asked", "{}: would stay, and runs to see", own.display());
        let said = messages(field(&saved, 2));
        return Would::of(own, said, by).map(Stays::ToSee);
    }
    if !lake_traces::put_trace(own, trace, &there, says).unwrap_or(false) {
        return None;
    }
    slean_base::logln!("asked", "{}: stays", own.display());
    jm.update_action(REPLAY);
    for e in log.iter() {
        jm.log.push_entry(e.clone());
    }
    Some(Stays::With(arts))
}

/// spec 031 FR151: whether Lake runs the module `m` with the arguments `args` whatever its library needs: it isn't there, or something else that its trace names is another one now, and it doesn't [stay](stays) for all
/// that. (`presetup`: the module's, but for the trace of what's needed.)
pub(crate) fn runs_for_sure(jm: &mut JobM<'_>, (m, presetup): (&Obj, &Obj), args: &[Obj]) -> bool {
    use crate::config::module as md;
    use lean_types::init::system::file_path::FilePathApi as _;
    let path = |file: lean_types::init::system::file_path::FilePath| {
        PathBuf::from(file.to_string().as_str())
    };
    if jm.no_build() || jm.old_mode() || !jm.trust_hash() {
        return false;
    }
    let own = path(native_slean::output_file(&md::olean_file(m.clone())));
    let trace = path(md::trace_file(m.clone()));
    let Some((there, kept)) = lake_traces::kept_in(&own, &trace) else {
        // (a trace that's there all the same is of a module in other files, and nobody has looked what that says)
        return !own.exists() && !trace.exists();
    };
    let dep_trace = field(presetup, 0).clone();
    let needs = crate::build::library::extra_dep_caption(field(m, 0));
    let is_another = crate::build::common::saved(&there.trace)
        .is_some_and(|saved| !crate::build::common::same_but_asked(&saved, &dep_trace, &[&needs]));
    is_another && decided(jm, (m, presetup), &there.trace, kept, &dep_trace, args).is_err()
}

/// Whether another run of the module says the entry `e` of its log just so: not what it wrote to its standard error, where a panic says at which addresses the
/// process has its code.
fn comes_again(e: &Obj) -> bool {
    !LString::cast_ref(field(e, 0))
        .as_str()
        .starts_with("stderr:")
}

/// Whether the module at hand, which would stay, is built all the same, to see if that's right ([`is_drawn`]).
fn is_seen_to(jm: &JobM<'_>) -> bool {
    let before = finds::one_more(jm);
    match (
        slean_base::debug("all-again"),
        slean_base::debug("none-again"),
    ) {
        (true, _) => true,
        (_, true) => false,
        _ => is_drawn(before, now()),
    }
}

/// Of the modules that a build would leave the first is built once in [`ONCE_IN`] builds, the second once in twice as many, the third in three times as many and
/// so on, by chance (`any`): each has its turn some day, wherever it comes, and a build that leaves thousands builds hardly more of them than one that leaves ten.
/// `before`: how many came before this one.
fn is_drawn(before: u64, any: u64) -> bool {
    let seed = slean_base::hash::murmur64a(&any.to_le_bytes(), before);
    let one_in = ONCE_IN.saturating_mul(before.saturating_add(1));
    slean_base::random::Random::new(seed).chance(1, one_in)
}

/// Of the builds that leave 10 modules 3 in 100 build one then, and of those that leave 8,000 (an edit at the bottom of Mathlib, whose modules
/// take 1.8 s each in the mean) 9 in 100.
const ONCE_IN: u64 = 100;

/// By what a module would stay: the packs of all modules that it's given now, and what its last run asked.
struct By {
    given: Vec<Arc<Named>>,
    record: Record<Id>,
}

/// A module as it would stay: what its run said, its files, and its pack, with what's written down of it.
pub(crate) struct Would {
    said: Vec<(u8, String)>,
    files: Files,
    pack: Vec<u8>,
    by: By,
}

impl Would {
    fn of(own: &Path, said: Vec<(u8, String)>, by: By) -> Option<Would> {
        let (files, pack) = (files_in(own)?, std::fs::read(own).ok()?);
        Some(Would {
            said,
            files,
            pack,
            by,
        })
    }

    /// Whether everything is still so by which the module `m` would have stayed: its text, the packs below it, and what its last run asked outside Lean. Where
    /// somebody has saved a file since, or built a module, it's no wonder that this one comes out otherwise.
    fn is_decided_by_what_is_there(&self, jm: &mut JobM<'_>, m: &Obj) -> bool {
        use lean_types::init::system::file_path::FilePathApi as _;
        let log = jm.log.snapshot();
        let source = crate::build::module_imports::source_read(jm, m).ok();
        jm.log = crate::util::elog::Log::of(log);
        let file = crate::config::module::lean_file(m.clone());
        let text = std::fs::read_to_string(file.to_string().as_str()).ok();
        source.is_some()
            && text.map(|text| slean_pack::made_of::text_hash(&text)) == source
            && self.by.given.iter().all(|pack| pack.is_there())
            && moved(jm, &self.by.record).is_none()
    }

    /// The module `m`, which was built to see whether it's that one, came out as `another`: a find ([`finds`]), if it does so each time that it's made of what's there.
    /// (`making` has made it; `rel` is its source, as its messages name it.)
    pub(crate) fn is_found(
        &self,
        jm: &mut JobM<'_>,
        m: &Obj,
        another: &Another,
        making: &crate::build::native_slean::Making,
        rel: &lean_types::init::system::file_path::FilePath,
    ) -> Result<(), Failed> {
        // (somebody may have saved a file while it was made, or made again)
        let is_wrong = self.is_decided_by_what_is_there(jm, m)
            && another.is_each_time(making, rel)
            && self.is_decided_by_what_is_there(jm, m);
        if !is_wrong {
            return Ok(());
        }
        let name = crate::build::module_imports::mod_name_str(m);
        let what = self.what_to_tell(&name, another, &making.own);
        finds::found(jm, what).map_err(|e| {
            let what =
                "this module had stayed as it was, and wrongly, and nobody can write that down";
            (jm.log).error(&format!(
                "{what}: {e}. Please run `lake clean`, and build again."
            ))
        })
    }

    /// How the module that was built now isn't that one, whose pack is `made`, and whose run has logged `log`.
    pub(crate) fn is_another(&self, made: &Path, log: &Obj) -> Option<Another> {
        let (files, said) = (files_in(made)?, messages(log));
        let how = match (files == self.files, said == self.said) {
            (false, _) => "its `.slean` is another",
            (true, false) => "it says something else",
            (true, true) => return None,
        };
        let comes = Some((files, said));
        Some(Another { how, comes })
    }

    /// What to tell the user of the module `name`, whose own pack is `own`, and which would have stayed wrongly: with that one beside it.
    fn what_to_tell(&self, name: &str, Another { how, .. }: &Another, own: &Path) -> String {
        let beside = own.with_added_extension("would-stay");
        let beside = match std::fs::write(&beside, &self.pack) {
            Ok(()) => format!(", {}", beside.display()),
            Err(_) => String::new(),
        };
        format!(
            "slean would have left `{name}` as it was, and wrongly: built again, {how} ({}{beside}).",
            own.display()
        )
    }
}

/// What stands for a module's files: what the module's pack says of those that Lean reads, and Lake's hashes of the `.ilean` and the C, which that says nothing of (what a
/// word of the file refers to can be another declaration, where the module says the same).
type Files = (Vec<(slean_base::part::Part, u64)>, [Option<u64>; 2]);

/// Those in the pack `pack`.
fn files_in(pack: &Path) -> Option<Files> {
    // (not Lake's hashes, which nobody has written down yet for one that was just made)
    let (sums, _) = slean_pack::held::part_sums_of(pack)?;
    let beside = [
        slean_pack::ilean::of_module_pack(pack),
        slean_pack::c_text::of(pack),
    ];
    let hash = |its: Vec<u8>| slean_pack::records::lake_hash(&its);
    Some((sums, beside.map(|its| its.map(hash))))
}

/// What a module's run has logged, but for its command: that says where its packages lie, and each writes the module into another file.
fn messages(log: &Obj) -> Vec<(u8, String)> {
    let entry = |e: &Obj| {
        let level = e.ctor().expect("a log entry").u8(0);
        (level, LString::cast_ref(field(e, 0)).as_str().to_string())
    };
    let is_said = |(level, _): &(u8, String)| *level != crate::util::elog::TRACE;
    (LArray::<Obj>::cast_ref(log).iter())
        .map(entry)
        .filter(is_said)
        .collect()
}

/// How a module that would have stayed came out otherwise.
pub(crate) struct Another {
    how: &'static str,
    comes: Comes,
}

/// What a module comes out as: its files, and what its run said; none where it doesn't build.
type Comes = Option<(Files, Vec<(u8, String)>)>;

impl Another {
    /// Its `lean` has found errors in it.
    pub(crate) fn refused() -> Another {
        Another {
            how: "it doesn't build",
            comes: None,
        }
    }

    /// Whether the module, which `making` has just made, comes out so each time that it's made of the same: twice more, once in a process of its own and once as the build
    /// runs any other. One that comes out in several ways by itself (its tasks race, say) shows nothing: what it was left as is as right as any other of them. `rel` is
    /// its source, as its messages name it.
    fn is_each_time(
        &self,
        making: &crate::build::native_slean::Making,
        rel: &lean_types::init::system::file_path::FilePath,
    ) -> bool {
        let comes = |alone: bool| -> Option<Comes> {
            let again = making.again()?;
            Some(
                match crate::build::actions::run_again(&again, alone, rel)? {
                    Ok(log) => {
                        let files = files_in(&again.made);
                        slean_pack::install::let_go(&again.made);
                        Some((files?, messages(&log)))
                    }
                    Err(()) => None,
                },
            )
        };
        let is_so = |alone| comes(alone).as_ref() == Some(&self.comes);
        let each_time = [true, false].into_iter().all(is_so);
        if !each_time {
            slean_base::logln!("asked", "{}: varies by itself", making.own.display());
        }
        each_time
    }
}

/// By what the module `m`, whose trace says `text` and of which `kept` is written down, stays with the inputs `dep_trace`, or why it runs again.
fn decided(
    jm: &mut JobM<'_>,
    of: (&Obj, &Obj),
    text: &[u8],
    kept: Kept,
    dep_trace: &Obj,
    args: &[Obj],
) -> Result<By, String> {
    let again = |why: &str| Err(why.to_string());
    if kept.finds != finds::last(jm) {
        return again("since its last run a module was found that had stayed wrongly");
    }
    let Some(Asked {
        time,
        given: was,
        record,
    }) = kept.asked
    else {
        return again("nobody wrote down what its last run asked for");
    };
    if let Some(why) = record.whole.first() {
        return again(why);
    }
    let saved = crate::build::common::saved(text);
    let needs = crate::build::library::extra_dep_caption(field(of.0, 0));
    if !saved.is_some_and(|saved| {
        crate::build::common::same_but_asked(&saved, dep_trace, &["imports", &needs])
    }) {
        return again("something else than its imports and what its library needs is another");
    }
    let Some(given) = Given::of(jm, of, args) else {
        return again(
            "nobody knows which files one of its imports is in, or its setup has something to say",
        );
    };
    let rows = given.rows();
    let first = time as usize;
    let is_known = |pack: &Named| pack.known.grown.get().is_some();
    let modules: Vec<Row<'_>> = (rows.iter().copied())
        .filter(|row| matches!(row.pack.of, Of::Module(_)))
        .collect();
    ask_each(&modules, first, is_known, |pack| _ = pack.grown());
    let then: Option<Vec<_>> = (rows.iter())
        .map(|row| row.pack.at(row.view, time))
        .collect();
    let is_so =
        |then: &Vec<(Stands, _)>| given.digest(&rows, then.iter().map(|(is, _)| *is)) == was;
    let Some(then) = then.filter(is_so) else {
        return again(
            "it's given other modules, another place or another setting, or nobody knows what one of the modules was",
        );
    };
    if let Some(at) = then.iter().position(|(_, after)| after.is_none()) {
        return Err(format!("{} is otherwise", rows[at].pack.pack.display()));
    }
    let grown = || {
        let after = then.iter().map(|(_, after)| after.unwrap_or_default());
        after.enumerate().filter(|(_, after)| !after.is_empty())
    };
    let below: Vec<(usize, &Version)> = grown()
        .flat_map(|(at, after)| after.iter().map(move |v| (at, v)))
        .collect();
    let why = asked_again(jm, &rows, &below, &record, first);
    match why.or_else(|| moved(jm, &record)) {
        Some(why) => Err(why),
        None => Ok(By {
            given: rows.iter().map(|row| row.pack.clone()).collect(),
            record,
        }),
    }
}

/// What's another now of that which a run asked outside Lean, whose record is `record`.
pub(crate) fn moved(jm: &JobM<'_>, record: &Record<Id>) -> Option<String> {
    let dir = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    record.moved(&dir, &|name| variable(jm, name), &slean_rt::io::is_served)
}

/// Why a module that's given `rows` runs again, whose last run left the record `record`, where `below` are the versions since then, each with the place of its
/// module in `rows`.
fn asked_again(
    jm: &JobM<'_>,
    rows: &[Row<'_>],
    below: &[(usize, &Version)],
    record: &Record<Id>,
    first: usize,
) -> Option<String> {
    if below.is_empty() {
        return None;
    }
    let packs = crate::build::fetch::kept_in(jm.store(), "packs", || {
        Packs::class().wrap(Packs::default())
    });
    let packs = Packs::class().get(&packs).expect("the packs");
    let numbers = packs.numbers(rows);
    let its: FxHashSet<u32> = numbers.iter().copied().collect();
    // who has the names of which one says something else
    let names = below.iter().flat_map(|(_, v)| v.changed.names.keys());
    let names: BTreeSet<u64> = names.copied().collect();
    if !names.is_empty() {
        let is_known = |pack: &Named| pack.is_asked(&names);
        let modules: Vec<Row<'_>> = (rows.iter().copied())
            .filter(|row| !matches!(row.pack.of, Of::Package))
            .collect();
        ask_each(&modules, first, is_known, |pack| match &pack.of {
            Of::Files(files, _) => _ = pack.words(files, &names),
            _ => _ = pack.names(),
        });
    }
    let has = packs.who_has(&names);
    let elsewhere = |name: u64, at: usize| {
        let mut others = has[&name].iter().filter(|number| **number != numbers[at]);
        // (or had it when this one ran)
        let had =
            |(other, v): &(usize, &Version)| *other != at && v.changed.names.contains_key(&name);
        others.any(|number| its.contains(number)) || below.iter().any(had)
    };
    let comes_to = |functions: &BTreeSet<Id>, changed: &BTreeSet<u64>| {
        let is_known = |pack: &Named| pack.known.calls.get().is_some();
        let modules: Vec<Row<'_>> = (rows.iter().copied())
            .filter(|row| matches!(row.pack.of, Of::Module(_)))
            .collect();
        ask_each(&modules, first, is_known, |pack| _ = pack.calls());
        packs.comes_to(functions, changed)
    };
    changes::why_again(
        record,
        (below.iter()).map(|(at, v)| (rows[*at].module, Ok(&v.changed))),
        |name, i| elsewhere(name, below[i].0),
        comes_to,
    )
}

/// The variable `name` as a module's `lean` would have it.
fn variable(jm: &JobM<'_>, name: &std::ffi::OsStr) -> Option<std::ffi::OsString> {
    use slean_base::env::{
        SLEAN_INTERNAL_C_IN_SLEAN, SLEAN_INTERNAL_IMPORTED, SLEAN_INTERNAL_MADE_AT,
    };
    match name.to_str()? {
        "LEAN_PATH" => {
            let path = crate::config::workspace::lean_path(field(jm.ctx, 1));
            Some(crate::util::native_lib::search_path_string(&path).into())
        }
        name if name == SLEAN_INTERNAL_C_IN_SLEAN.name => Some("1".into()),
        // (others each time)
        name if [SLEAN_INTERNAL_MADE_AT.name, SLEAN_INTERNAL_IMPORTED.name].contains(&name) => None,
        name => crate::config::install_path::get_env(name).map(Into::into),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 043 FR34: each module that a build would leave is drawn now and then, wherever it comes, and of thousands hardly more than of ten.
    #[test]
    fn some_of_those_that_a_build_leaves_are_drawn() {
        const BUILDS: u64 = 1 << 19;
        let drawn = |before: u64| (0..BUILDS).filter(|any| is_drawn(before, *any)).count();
        for before in [0, 1, 7, 15] {
            let (is, sure) = (
                drawn(before) as f64,
                BUILDS as f64 / (100 * (before + 1)) as f64,
            );
            assert!((is / sure - 1.0).abs() < 0.2, "{before}: {is}, not {sure}");
        }
        let of_builds = |n: u64| {
            let of = |any: u64| (0..n).filter(|before| is_drawn(*before, any)).count();
            (0..2000).map(|any| of(any * n)).sum::<usize>()
        };
        let (ten, thousands) = (of_builds(10), of_builds(8000));
        assert!(
            (30..100).contains(&ten) && (120..280).contains(&thousands),
            "{ten}, {thousands}"
        );
    }

    /// spec 043 FR34: each pack that a module is given is among those that its build asks, also one that an earlier build of the process has asked already
    /// and that nobody has made anew since.
    #[test]
    fn a_pack_has_a_number_in_each_build_of_a_process() {
        let of = |n: u8| Named::new(Path::new("P.slean"), [n; 32], Of::Package);
        let all = [1, 2, 3].map(of);
        let row = |named| Row {
            module: 0,
            view: View::All,
            pack: named,
        };
        let is_held = |packs: &Packs, rows: &[Row<'_>]| {
            let numbers = packs.numbers(rows);
            let table = packs.0.read().unwrap();
            let held = numbers.iter().map(|n| table.packs[*n as usize].id);
            held.eq(rows.iter().map(|row| row.pack.id)) && packs.1.read().unwrap().of == 0
        };
        let first = Packs::default();
        assert!(is_held(&first, &[row(&all[0]), row(&all[1])]));
        assert!(is_held(&first, &[row(&all[1]), row(&all[2]), row(&all[0])]));
        assert_eq!(first.0.read().unwrap().packs.len(), 3);
        let second = Packs::default();
        assert!(is_held(&second, &[row(&all[2])]));
        assert!(is_held(&second, &[row(&all[1]), row(&all[2])]));
        assert_eq!(second.0.read().unwrap().packs.len(), 2);
    }

    /// spec 043 FR34: a package's pack is asked once for a module's record, however many modules of it the module is given, and wherever an install has it.
    #[test]
    fn a_packages_pack_is_asked_once() {
        let of = |at: &str, id: u8, of: Of| Named::new(Path::new(at), [id; 32], of);
        let all = [
            of("A.slean", 1, Of::Package),
            of("A.slean", 1, Of::Package),
            of("B.slean", 1, Of::Package),
            of("C.slean", 2, Of::Package),
            of("M.slean", 3, Of::Module([0; 2])),
        ];
        let rows: Vec<_> = (0..5000)
            .map(|i| Row {
                module: i,
                view: View::All,
                pack: &all[i as usize % all.len()],
            })
            .collect();
        let asked: Vec<_> = packages(&rows).iter().map(|named| named.id[0]).collect();
        assert_eq!(asked, [1, 2]);
        assert!(packages(&[]).is_empty());
    }

    /// spec 043 FR34: what another build of slean has told of a module's versions counts as told by nobody, both for who asks what was there and for who goes on from it; what this one has
    /// told counts. (Dec 29: two builds took turns in one workspace, and a module stayed as it was above an edit that the other one had told in its own way.)
    #[test]
    fn what_another_build_has_told_counts_for_nothing() {
        use slean_pack::changes::Changed;
        let d = std::env::temp_dir().join(format!("slean-lake-told-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let lib = d.join("ws/.lake/build/lib/lean");
        std::fs::create_dir_all(&lib).unwrap();
        let (own, trace) = (lib.join("M.slean"), lib.join("M.trace"));
        let module = slean_pack::adapter::empty_module(&slean_base::name!("M").into(), Vec::new());
        std::fs::write(&own, module).unwrap();
        let hashes = slean_pack::held::part_hashes_of(&own).unwrap().0;
        let (is, was) = (seen_as(hashes), [1, 2]);
        let told_by = |by: u64| {
            let more = Changed {
                names: [(5, "a".to_string())].into(),
                ..Changed::default()
            };
            Grown::found(by, was).then(10, is, [Ok(more.clone()), Ok(more)])
        };
        for (by, counts) in [(this_build(), true), (this_build() ^ 1, false)] {
            let told = told_by(by);
            let kept = Kept {
                grown: Some(told.clone()),
                ..Kept::default()
            };
            let records = [(trace.clone(), "{}".to_string())];
            lake_traces::fill_new(&own, &records, &[], &kept).unwrap();
            assert_eq!(lake_traces::grown_in(&own, &trace).as_ref(), Some(&told));
            let id = slean_pack::install::open(&own).unwrap().key().content_id();
            let named = Named::new(&own, id, Of::Module(is));
            // whoever ran on the one before: it's told what's otherwise, or that nobody knows what was there
            let (stands, since) = named.at(View::All, 5).unwrap();
            let expected = if counts { (was[1], 1) } else { (is[1], 0) };
            assert_eq!(stands, Stands::Module(expected.0));
            assert_eq!(since.unwrap().len(), expected.1);
            let goes_on = grown_since(&own, &own, &trace, is);
            assert_eq!(goes_on, counts.then_some(told));
        }
        std::fs::remove_dir_all(&d).unwrap();
    }
}
