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
use slean_pack::together::{
    At, Damaged, File, Functions, InTwo, Place, Scope, Shared, Together, can_be_asked,
};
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
    settled: FxHashMap<u64, Vec<Shared>>,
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
    /// Of each [`Scope`] where the constant is: its file and its row.
    constants: [Found<50>; 2],
    /// Which module the name is of: that, and the name's row there.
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

/// No module has the name.
const NONE: u64 = (1 << 18) - 1;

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
        let two = self.files.in_two().map_err(|e| self.read(e))?;
        let InTwo {
            names,
            later,
            taken,
        } = two;
        let of = |(at, by, name): (At, _, _)| Taken {
            module: at.module,
            by,
            name,
        };
        self.taken = taken.into_iter().map(of).collect();
        let mut places = Vec::with_capacity(names.len());
        for its in names {
            let same = self.settled.entry(its.hash).or_default();
            places.push((its.hash, same.len()));
            same.push(its);
        }
        for (scope, later) in [Scope::Private, Scope::Public].into_iter().zip(later) {
            self.sizes[scope as usize] -= later.len();
            for (new, i) in later {
                self.settle_one(scope, new, places[i])?;
            }
        }
        Ok(())
    }

    /// Settles between the constant `new` and the one that `scope` has so far under its name, which has this place in `settled`.
    fn settle_one(&mut self, scope: Scope, new: At, (hash, i): (u64, usize)) -> Result<(), Not> {
        let old = self.settled[&hash][i].constants[scope as usize].expect("the first one");
        let [one, other] = [new, old].map(|at| self.constant_at(at.file, at.row));
        let (one, other) = (one?, other?);
        // (what the map has when Lean comes to the new one)
        let before = |n: &Name| {
            let hash = lean_types::computed::name_hash(n.as_obj());
            let at = self.find(scope, hash, n).ok()?.filter(|at| *at < new)?;
            Some(self.constant_at(at.file, at.row).ok()?.clone())
        };
        if subsumes_with(before, one, other) {
            let its = self.settled.get_mut(&hash).expect("as above");
            its[i].constants[scope as usize] = Some(new);
        } else if scope == Scope::Private && !subsumes_with(before, other, one) {
            return Err(Not::Alike);
        }
        Ok(())
    }

    /// What two modules have the name `n` of.
    fn settled_as(&self, hash: u64, n: &Name) -> Option<&Shared> {
        let mut its = self.settled.get(&hash)?.iter();
        let kept = lean_types::names::kept(n);
        let its = its.find(|its| its.name == kept)?;
        // (a number that `unsafe` code made an object of isn't the one that its digits say, by which slean keeps it: [`slean_base::number::NatForm`])
        (lean_types::names::object(&its.name) == *n).then_some(its)
    }

    /// Whether what's at `at` has the name `n`.
    #[inline]
    fn is(&self, at: &At, n: &Name) -> Result<bool, Error> {
        if !at.is_function {
            return self.is_constant(at.file, at.row, n);
        }
        let names = TermTables::of(&self.files.files[at.file as usize].pack)?;
        Ok(cmp_name(&names, self.files.name(at)?, n)?.is_eq())
    }

    /// Whether the constant `row` of the file `file` has the name `n`: by its object, if somebody has made one. (Nobody has given it yet, perhaps: [`Constants::get`].)
    #[inline]
    fn is_constant(&self, file: u32, row: u32, n: &Name) -> Result<bool, Error> {
        let (file, made) = (file as usize, self.made[file as usize].1.get());
        if let Some(made) = made.and_then(|its| its.consts.0.get(row as usize)) {
            return Ok(its_name(made.get()) == n);
        }
        let pack = &self.files.files[file].pack;
        let its = pack.consts()?.name_row(row)?;
        Ok(cmp_name(&TermTables::of(pack)?, its, n)?.is_eq())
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

    /// Where the constant is that `scope` has by the name `n`: its file and its row, which somebody has found before, or a search finds. None is made for it.
    fn row(&self, scope: Scope, n: &Name) -> Result<Option<(u32, u32)>, Not> {
        let hash = lean_types::computed::name_hash(n.as_obj());
        let is = |file, row| {
            let is = self.is_constant(file, row, n);
            is.map_err(|e| self.read((file, e)))
        };
        let find = || Ok(self.find(scope, hash, n)?.map(|at| (at.file, at.row)));
        self.known.constants[scope as usize].or_find(hash, is, find)
    }

    /// The constant that `scope` has by the name `n`.
    #[inline]
    pub(crate) fn constant(&self, scope: Scope, n: &Name) -> Result<Option<&ConstantInfo>, Not> {
        let hash = lean_types::computed::name_hash(n.as_obj());
        // (one that nobody was given yet may still be open: [`ByName::constant_at`])
        let given = |(file, row): (u32, u32)| {
            let its = self.made[file as usize].1.get();
            let its = its.filter(|its| its.is_given(row))?.get(row);
            its.filter(|its| its_name(its) == n)
        };
        let known = self.known.constants[scope as usize].two(hash);
        if let Some(its) = known.and_then(given) {
            return Ok(Some(its));
        }
        let its = self.row(scope, n)?;
        its.map(|(file, row)| self.constant_at(file, row))
            .transpose()
    }

    /// Which of the constants `names` the type is of the constant that `scope` has by the name `n`, as its file says, and nothing is made for it: `None`, there's no such constant; `Some(None)`, its type is
    /// anything else.
    fn type_among(
        &self,
        scope: Scope,
        n: &Name,
        names: &[&Name],
    ) -> Result<Option<Option<usize>>, Not> {
        let Some((file, row)) = self.row(scope, n)? else {
            return Ok(None);
        };
        let pack = &self.files.files[file as usize].pack;
        let its = || {
            let terms = TermTables::of(pack)?;
            let Some(its) = terms.constant(pack.consts()?.get(row)?.ty)? else {
                return Ok(None);
            };
            for (i, name) in names.iter().enumerate() {
                if cmp_name(&terms, its, name)?.is_eq() {
                    return Ok(Some(i));
                }
            }
            Ok(None)
        };
        its().map(Some).map_err(|e| self.read((file, e)))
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
        let is = |module: u32, row| {
            let file = self.files_of[module as usize];
            let is = self.is_named(file, row, n);
            is.map_err(|e| self.read((file, e)))
        };
        let any = |is_function| {
            let found = self
                .files
                .any(Scope::Private, is_function, hash, |at| self.is(at, n));
            found.map_err(|e| self.read(e))
        };
        let found = self.known.modules.or_find(hash, is, || {
            let first = match self.settled_as(hash, n) {
                Some(its) => Some(its.first),
                // (what's asked for is nearly always a function's, and of a function the index alone has the name)
                None => match any(true)? {
                    Some(at) => Some(at),
                    None => any(false)?,
                },
            };
            let Some(at) = first else { return Ok(None) };
            let row = self.files.name(&at).map_err(|e| self.read((at.file, e)))?;
            Ok(Some((at.module, row)))
        });
        Ok(found?.map(|(module, _)| module))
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

    /// The constant `row` of the file `file`, made once.
    #[inline]
    fn constant_at(&self, file: u32, row: u32) -> Result<&ConstantInfo, Not> {
        let ((path, its), pack) = (
            &self.made[file as usize],
            &self.files.files[file as usize].pack,
        );
        let constants = match its.get() {
            Some(constants) => constants,
            None => {
                let constants = Constants::of(pack).map_err(|e| self.read((file, e)))?;
                its.get_or_init(|| constants)
            }
        };
        if constants.is_given(row)
            && let Some(there) = constants.get(row)
        {
            return Ok(there);
        }
        let made = match constants.get(row) {
            // (another thread has made it, and may still have it open, or something that it's made of: spec 003 FR33)
            Some(_) => Ok(super::closed_of(super::made_of(&pack.key()))),
            None => constant_at(path, pack, row),
        };
        let there = || {
            let there = constants
                .get(row)
                .ok_or_else(|| bad("a constant isn't built".into()))?;
            constants.give(row);
            Ok(there)
        };
        made.and_then(|()| there())
            .map_err(|e| self.read((file, e)))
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

impl Map {
    /// Whose constants it has, if it isn't `const2ModIdx`.
    fn scope(&self) -> Option<Scope> {
        match self.which {
            Which::Modules => None,
            Which::Private => Some(Scope::Private),
            Which::Public => Some(Scope::Public),
        }
    }
}

/// Where `map` is one of an import's maps of constants, and has one by the name `n`: which of the constants `names` the type of that is ([`ByName::type_among`]).
pub(crate) fn type_in_file(map: &Obj, n: &Name, names: &[&Name]) -> Option<Option<usize>> {
    let map: &dyn std::any::Any = &**slean_rt::containers::hash_map::later::of(map)?;
    let map = map.downcast_ref::<Map>()?;
    ByName::read_or_end(map.of.its.type_among(map.scope()?, n, names))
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
        let Some(scope) = self.scope() else {
            let module = ByName::read_or_end(its.module(n));
            return Some(module.map(|module| (module.as_obj(), module.as_obj())));
        };
        let constant = ByName::read_or_end(its.constant(scope, n));
        Some(constant.map(|its| (its_name(its).as_obj(), its.as_obj())))
    }

    fn has(&self, key: &Obj) -> Option<bool> {
        let Some(scope) = self.scope() else {
            return self.find(key).map(|found| found.is_some());
        };
        let its = self.of.its.row(scope, Name::cast_ref(key));
        Some(ByName::read_or_end(its).is_some())
    }
}
