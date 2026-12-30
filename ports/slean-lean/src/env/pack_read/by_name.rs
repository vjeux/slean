//! The imported constants of an environment, found in the files that have them (spec 012 FR45). An import of modules that are all in files with an index
//! (`slean_pack::together`) reads none of their constants: whoever asks for a name gets its constant, or its module, from the index of each file.
//!
//! What's found is what the three maps have that Lean's `finalizeImport` makes: `constants.map₁` of the private and of the public scope, and `const2ModIdx`. The
//! maps themselves are made when somebody reads one. A constant is made once for each row of a file, whichever import asks for it, and never freed; so who gets it
//! from a map that was made after all has the same object.
//!
//! What was found is kept for whoever asks next ([`Known`]).
//!
//! A few hundred names are in two modules. What they are is settled at the import, in its order and by Lean's rule ([`ByName::settle`]). Any other name is one
//! module's, so whatever is found under it is all there is.

use super::{Constants, Error, bad, cmp_name, constant_at};
use crate::data::vocab::declaration::its_name;
use crate::env::module_data::subsumes_with;
use crate::sync::OnceLock;
use lean_obj::{LArray, Nat, Obj, Persistent, Value as _};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::ConstantInfo;
use slean_base::found::Found;
use slean_base::hash::table::FxHashMap;
use slean_olean_abi::import::Taken;
use slean_pack::raw::{Key, Pack};
use slean_pack::terms::TermTables;
use slean_pack::together::{At, Damaged, File, Functions, Place, Scope, Together, can_be_asked};
use slean_rt::containers::hash_map::later::Later;
use std::path::Path;
use std::sync::Arc;

/// Where a module of an import is, and what the import has of it.
pub(crate) struct Module {
    /// Its name's number, which the process has for that alone.
    pub(crate) name: u32,
    pub(crate) path: Arc<Path>,
    pub(crate) pack: Arc<Pack>,
    /// Its row in the pack.
    pub(crate) row: u32,
    /// The level of the part whose constants each [`Scope`] has.
    pub(crate) levels: [Option<u8>; 2],
    pub(crate) functions: Functions,
}

/// The constants of an import.
pub(crate) struct ByName {
    files: Together,
    /// Of each file its path, and its constants, once somebody asks for one.
    made: Box<[(Arc<Path>, OnceLock<Constants>)]>,
    /// What two modules have a name of, by the names' hashes.
    settled: FxHashMap<u64, Vec<Settled>>,
    /// What somebody has found by a name.
    known: Known,
    /// Of each module which of the files it's in, by its number.
    files_of: Box<[u32]>,
    /// The modules' numbers, as Lean has them.
    numbers: Box<[Persistent<Nat>]>,
    /// How many constants each scope has.
    pub(crate) sizes: [usize; 2],
    /// The names that are another module's ([`Taken`]).
    pub(crate) taken: Vec<Taken>,
}

/// What somebody has found by a name, for whoever asks next. It changes no answer.
struct Known {
    /// Of each [`Scope`] where the constant is, as [`one_word`] of its file and its row: a guess, by the name's hash.
    constants: [Found<50>; 2],
    /// Which module the name is of, as [`one_word`] of that and of the name's row there: a guess, by its hash.
    modules: Found<50>,
    /// The same of an object that's never freed, by its address: a module's number and one more, or [`NONE`].
    objects: Found<18>,
}

/// So many places have 85 to 95% of what a file of Mathlib asks for.
impl Default for Known {
    fn default() -> Known {
        Known {
            constants: [14; 2].map(Found::new),
            modules: Found::new(14),
            objects: Found::new(15),
        }
    }
}

/// `at`, a file's number or a module's, and `row`. (One from 2^18 - 1 on has more bits than there's room for: it isn't noted.)
fn one_word(at: u32, row: u32) -> u64 {
    (u64::from(at) + 1) << 32 | u64::from(row)
}

/// What [`one_word`] was made of.
fn two_numbers(word: u64) -> (u32, u32) {
    ((word >> 32) as u32 - 1, word as u32)
}

/// As much of a name's hash as there's room for beside [`one_word`]: other bits than those that say its place.
fn part_of(hash: u64) -> u64 {
    hash >> 32 & ((1 << 14) - 1)
}

/// No module has the name.
const NONE: u64 = (1 << 18) - 1;

/// What an import has under a name that two of its modules have.
struct Settled {
    name: slean_base::names::Name,
    its: Its,
}

/// What an import has under a name.
#[derive(Clone, Copy, Default)]
struct Its {
    /// The constant of each [`Scope`].
    constants: [Option<At>; 2],
    /// What `const2ModIdx` goes by: the first module's constant, or its function.
    first: Option<At>,
}

/// Why an import can't go by its files' indexes.
#[derive(Debug)]
pub(crate) enum Not {
    /// A module is in no file with an index.
    There,
    /// Two modules define a constant differently, as Lean's own way finds as well, and says.
    Alike,
    /// A file can't be read.
    Read(Arc<Path>, Error),
}

impl ByName {
    /// The constants of an import of these modules, in its order.
    pub(crate) fn of(modules: &[Option<Module>]) -> Result<ByName, Not> {
        let (mut files, mut made) = (Vec::<File>::new(), Vec::new());
        let (mut sizes, mut files_of) = ([0; 2], Vec::with_capacity(modules.len()));
        let mut known = FxHashMap::<Key, usize>::default();
        for (number, its) in (0..).zip(modules) {
            let its = its
                .as_ref()
                .filter(|its| is_asked_so(&its.pack))
                .ok_or(Not::There)?;
            let at = *known.entry(its.pack.key()).or_insert(files.len());
            if at == files.len() {
                files.push(File::new(&its.pack, its.name).ok_or(Not::There)?);
                made.push((its.path.clone(), OnceLock::new()));
            }
            files_of.push(at as u32);
            let place = Place {
                module: number,
                levels: its.levels,
                functions: its.functions,
            };
            let more = files[at].add(its.row, place).ok_or(Not::There)?;
            sizes = [0, 1].map(|scope| sizes[scope] + more[scope] as usize);
        }
        let number = |n: usize| Persistent::of(&Nat::small(n)).expect("a scalar");
        let files =
            Together::of(files).map_err(|(file, e)| Not::Read(made[file as usize].0.clone(), e))?;
        let mut its = ByName {
            files,
            made: made.into(),
            settled: FxHashMap::default(),
            known: Known::default(),
            files_of: files_of.into(),
            numbers: (0..modules.len()).map(number).collect(),
            sizes,
            taken: Vec::new(),
        };
        its.settle()?;
        Ok(its)
    }

    /// The error of a file.
    fn read(&self, (file, e): Damaged) -> Not {
        Not::Read(self.made[file as usize].0.clone(), e)
    }

    /// Settles what the import has under each name that two of its modules have, as Lean does: in its order the first constant stays, unless a later one says all
    /// that it says and more (`subsumesInfo`).
    fn settle(&mut self) -> Result<(), Not> {
        let all = self.files.of_several().map_err(|e| self.read(e))?;
        let all = all
            .into_iter()
            .map(|several| (several.its, several.hash, several.name));
        let mut all: Vec<_> = all.collect();
        // (whoever has a module's exported part has another one, or that one)
        all.retain(|([its, _], ..)| {
            its.first().map(|at| at.module) != its.last().map(|at| at.module)
        });
        let mut taken = Vec::new();
        for ([its, _], _, name) in &all {
            let by = its[0].module;
            let constant_there = !its[0].is_function;
            let others = its.iter().filter(|at| at.module != by);
            let others = others.filter(|at| at.is_function || !constant_there);
            taken.extend(others.map(|at| (*at, by, name.clone())));
        }
        // order: each is somewhere else
        taken.sort_unstable_by_key(|(at, ..)| *at);
        let of = |(at, by, name): (At, _, _)| Taken {
            module: at.module,
            by,
            name,
        };
        self.taken = taken.into_iter().map(of).collect();
        let mut later = [Vec::new(), Vec::new()];
        for (i, (its, hash, name)) in all.iter().enumerate() {
            let mut first = [None; 2];
            for (scope, its) in its.iter().enumerate() {
                let mut its = its.iter().filter(|at| !at.is_function);
                first[scope] = its.next().copied();
                later[scope].extend(its.map(|at| (*at, i)));
            }
            let its = Its {
                constants: first,
                first: its[0].first().copied(),
            };
            let name = name.clone();
            let same = self.settled.entry(*hash).or_default();
            same.push(Settled { name, its });
        }
        for (scope, mut later) in [Scope::Private, Scope::Public].into_iter().zip(later) {
            self.sizes[scope as usize] -= later.len();
            later.sort_unstable();
            for (new, i) in later {
                self.settle_one(scope, new, all[i].1, &all[i].2)?;
            }
        }
        Ok(())
    }

    /// Settles between the constant `new` and the one that `scope` has under its name so far.
    fn settle_one(
        &mut self,
        scope: Scope,
        new: At,
        hash: u64,
        name: &slean_base::names::Name,
    ) -> Result<(), Not> {
        let its = |all: &FxHashMap<u64, Vec<Settled>>| {
            all[&hash]
                .iter()
                .position(|its| its.name == *name)
                .expect("it's one of them")
        };
        let at = its(&self.settled);
        let old = self.settled[&hash][at].its.constants[scope as usize].expect("the first one");
        let [one, other] = [new, old].map(|at| self.constant_at(at));
        let (one, other) = (one?, other?);
        // (what the map has when Lean comes to the new one)
        let before = |n: &Name| {
            let hash = lean_types::computed::name_hash(n.as_obj());
            let at = self.find(scope, hash, n).ok()?.filter(|at| *at < new)?;
            Some(self.constant_at(at).ok()?.clone())
        };
        if subsumes_with(before, one, other) {
            self.settled.get_mut(&hash).expect("as above")[at]
                .its
                .constants[scope as usize] = Some(new);
        } else if scope == Scope::Private && !subsumes_with(before, other, one) {
            return Err(Not::Alike);
        }
        Ok(())
    }

    /// What two modules have the name `n` of.
    fn settled_as(&self, hash: u64, n: &Name) -> Option<&Its> {
        let its = self.settled.get(&hash)?.iter();
        let kept = lean_types::names::kept(n);
        its.clone().find(|its| its.name == kept).map(|its| &its.its)
    }

    /// Whether what's at `at` has the name `n`.
    #[inline]
    fn is(&self, at: &At, n: &Name) -> Result<bool, Error> {
        if !at.is_function
            && let Some(made) = self.made[at.file as usize]
                .1
                .get()
                .and_then(|its| its.get(at.row))
        {
            return Ok(its_name(made) == n);
        }
        let names = TermTables::of(&self.files.files[at.file as usize].pack)?;
        Ok(cmp_name(&names, self.files.name(at)?, n)?.is_eq())
    }

    /// Where the constant is that `scope` has by the name `n`, whose hash is `hash`.
    #[inline]
    fn find(&self, scope: Scope, hash: u64, n: &Name) -> Result<Option<At>, Not> {
        if let Some(its) = self.settled_as(hash, n) {
            return Ok(its.constants[scope as usize]);
        }
        let found = self.files.any(scope, false, hash, |at| self.is(at, n));
        found.map_err(|e| self.read(e))
    }

    /// The constant that `scope` has by the name `n`.
    #[inline]
    pub(crate) fn constant(&self, scope: Scope, n: &Name) -> Result<Option<&ConstantInfo>, Not> {
        let hash = lean_types::computed::name_hash(n.as_obj());
        let known = &self.known.constants[scope as usize];
        if let Some(word) = known.get(hash, part_of(hash)) {
            let (file, row) = two_numbers(word);
            let its = self.made[file as usize]
                .1
                .get()
                .and_then(|its| its.get(row));
            if let Some(its) = its.filter(|its| its_name(its) == n) {
                return Ok(Some(its));
            }
        }
        let Some(at) = self.find(scope, hash, n)? else {
            return Ok(None);
        };
        let its = self.constant_at(at)?;
        // (whoever finds it here may have it: that was seen to above)
        known.put(hash, part_of(hash), one_word(at.file, at.row));
        Ok(Some(its))
    }

    /// The number of the module that has a constant or a function by the name `n`: of several the first one's.
    pub(crate) fn module(&self, n: &Name) -> Result<Option<&Nat>, Not> {
        let number = |module: u32| self.numbers.get(module as usize).map(Persistent::get);
        let hash = lean_types::computed::name_hash(n.as_obj());
        // (nothing else is ever where that lies: a multiple of 8)
        let address = Persistent::of(n).map(|n| n.get().as_obj().addr() as u64 >> 3);
        let of_object = |address| self.known.objects.get(hash, address);
        if let Some(word) = address.and_then(of_object) {
            return Ok(if word == NONE {
                None
            } else {
                number(word as u32 - 1)
            });
        }
        let module = self.module_by_name(hash, n)?;
        if let Some(address) = address {
            let word = module.map_or(NONE, |module| u64::from(module) + 1);
            // (the last number that there's room for says something else)
            if module.is_none() || word != NONE {
                self.known.objects.put(hash, address, word);
            }
        }
        Ok(module.and_then(number))
    }

    /// The same, `hash` being its hash, whichever object it is.
    fn module_by_name(&self, hash: u64, n: &Name) -> Result<Option<u32>, Not> {
        let known = &self.known.modules;
        if let Some(word) = known.get(hash, part_of(hash)) {
            let (module, row) = two_numbers(word);
            let file = self.files_of[module as usize];
            if self
                .is_named(file, row, n)
                .map_err(|e| self.read((file, e)))?
            {
                return Ok(Some(module));
            }
        }
        let any = |is_function| {
            let found = self
                .files
                .any(Scope::Private, is_function, hash, |at| self.is(at, n));
            found.map_err(|e| self.read(e))
        };
        let first = match self.settled_as(hash, n) {
            Some(its) => its.first,
            // (what's asked for is nearly always a function's, and of a function the index alone has the name)
            None => match any(true)? {
                Some(at) => Some(at),
                None => any(false)?,
            },
        };
        let Some(at) = first else { return Ok(None) };
        let row = self.files.name(&at).map_err(|e| self.read((at.file, e)))?;
        known.put(hash, part_of(hash), one_word(at.module, row));
        Ok(Some(at.module))
    }

    /// Whether the name at `row` of the file `file` is `n`: by its object, if somebody has made one.
    fn is_named(&self, file: u32, row: u32, n: &Name) -> Result<bool, Error> {
        let made = self.made[file as usize].1.get();
        if let Some(its) = made.and_then(|its| its.names.0.get(row as usize)) {
            return Ok(its.get() == n);
        }
        let names = TermTables::of(&self.files.files[file as usize].pack)?;
        Ok(cmp_name(&names, row, n)?.is_eq())
    }

    /// The constant at `at`, made once.
    #[inline]
    fn constant_at(&self, at: At) -> Result<&ConstantInfo, Not> {
        let ((path, its), pack) = (
            &self.made[at.file as usize],
            &self.files.files[at.file as usize].pack,
        );
        let constants = match its.get() {
            Some(constants) => constants,
            None => {
                let constants = Constants::of(pack).map_err(|e| self.read((at.file, e)))?;
                its.get_or_init(|| constants)
            }
        };
        if constants.is_given(at.row)
            && let Some(there) = constants.get(at.row)
        {
            return Ok(there);
        }
        let made = match constants.get(at.row) {
            // (another thread has made it, and may still have it open, or something that it's made of: spec 003 FR33)
            Some(_) => Ok(super::closed_of(super::made_of(&pack.key()))),
            None => constant_at(path, pack, at.row),
        };
        let there = || {
            let there = constants
                .get(at.row)
                .ok_or_else(|| bad("a constant isn't built".into()))?;
            constants.give(at.row);
            Ok(there)
        };
        made.and_then(|()| there())
            .map_err(|e| self.read((at.file, e)))
    }

    /// `x`, which this has of a file. A file that can't be read ends the process, as one that's mapped would.
    fn read_or_end<T>(x: Result<T, Not>) -> T {
        x.unwrap_or_else(|e| match e {
            Not::Read(path, e) => slean_rt::object::damaged(&path, &e.to_string()),
            Not::There | Not::Alike => unreachable!("settled at the import"),
        })
    }
}

/// Whether an import finds the constants of `pack` by their names: they aren't made with its modules then.
pub(crate) fn is_asked_so(pack: &Arc<Pack>) -> bool {
    can_be_asked(pack)
}

/// The three maps of an import, until somebody reads one: then all are made, as [`crate::env::module_data::cold_const_maps`] makes them.
pub(crate) struct Maps {
    its: ByName,
    make: Box<dyn Fn() -> [Obj; 3] + Send + Sync>,
    made: OnceLock<[lean_obj::Shared<Obj>; 3]>,
}

/// One of them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Which {
    /// `const2ModIdx`.
    Modules = 0,
    /// The private scope's constants.
    Private = 1,
    /// The public scope's.
    Public = 2,
}

struct Map {
    of: Arc<Maps>,
    which: Which,
}

impl Maps {
    /// The three maps of `its`, in the order of [`Which`]; `make` makes them. `for_good`: they're never freed, and nobody else writes into them.
    pub(crate) fn later(
        its: ByName,
        for_good: bool,
        make: impl Fn() -> [Obj; 3] + Send + Sync + 'static,
    ) -> [Obj; 3] {
        let [private, public] = its.sizes;
        let of = Arc::new(Maps {
            its,
            make: Box::new(make),
            made: Default::default(),
        });
        let sizes = [None, Some(private), Some(public)];
        let all = [Which::Modules, Which::Private, Which::Public];
        all.map(|which| {
            let map = Arc::new(Map {
                of: of.clone(),
                which,
            });
            slean_rt::containers::hash_map::later::later(sizes[which as usize], map, for_good)
        })
    }
}

impl Later for Map {
    fn make(&self) -> (usize, LArray<Obj>) {
        let made = self.of.made.get_or_init(|| {
            slean_base::logln!(
                "env-loader",
                "the maps of an import's constants are made: {:?} is read",
                self.which
            );
            (self.of.make)().map(lean_obj::Shared::new)
        });
        let map = made[self.which as usize].get();
        let buckets = slean_rt::containers::hash_map::raw::bucket_array(map).clone();
        (slean_rt::containers::hash_map::raw::size(map), buckets)
    }

    fn find(&self, key: &Obj) -> Option<Option<(&Obj, &Obj)>> {
        let n = Name::cast_ref(key);
        let its = &self.of.its;
        let scope = match self.which {
            Which::Modules => {
                let module = ByName::read_or_end(its.module(n));
                return Some(module.map(|module| (module.as_obj(), module.as_obj())));
            }
            Which::Private => Scope::Private,
            Which::Public => Scope::Public,
        };
        let constant = ByName::read_or_end(its.constant(scope, n));
        Some(constant.map(|its| (its_name(its).as_obj(), its.as_obj())))
    }
}
