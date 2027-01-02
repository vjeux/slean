//! What an import has of the files that its modules are in, found by a name (spec 012 FR45): the constants of one part of each module, and which module a name is of,
//! a constant's or a function's. Each file has indexes of its own, by the names' hashes ([`crate::form`]); besides these an import reads the modules' rows, and the
//! names that two modules have. Which modules with files of their own may have a name is asked of one table for all of them ([`crate::own_names`]).

use crate::form::read::{Form, Found};
use crate::format::{Profile, SectionKind};
use crate::index::Same;
use crate::own_names::{self, MODULES};
use crate::raw::{Error, Key, Pack};
use crate::terms::TermTables;
use slean_base::hash::table::FxHashSet;
use slean_base::mem::for_the_process;
use slean_base::names::Name;
use slean_base::shares::Shares;
use slean_base::sync::Mutex;
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::sync::Arc;

/// Which of an import's constants somebody sees: all of them, or those that an importing `module` shows to others.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scope {
    Private = 0,
    Public = 1,
}

/// What an import has of a module that's in a file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Place {
    /// Its number among the import's modules.
    pub module: u32,
    /// The level of the part whose constants each [`Scope`] has, if any.
    pub levels: [Option<u8>; 2],
    pub functions: Functions,
}

/// Which functions the `extraConstNames` say that an import has of a module. (These and the module's constants have together just the names that its constants and
/// all its functions have.)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Functions {
    /// All: its `.ir` says so.
    All,
    /// All that aren't constants of it, and those of its constants that are in this list of the file: its `.olean` says so, outside the module system. (Lean lists what was compiled
    /// before it became a constant, as a `match`'s splitter, which `split` makes.)
    Others(u32),
    /// Those whose names are in this list of the file: the import has a module of the module system without its code, and its `.olean` says which ones it shows.
    Listed(u32),
}

/// A file, and what an import has of each module there, by the module's row.
pub struct File {
    pub pack: Arc<Pack>,
    /// Of a module's own file the module that the import has it for, by a number that the process has for that one alone.
    own: Option<u32>,
    places: Box<[Option<Place>]>,
}

/// Where something is that has a name. They're in the order in which an import comes to them: a module's constants before its functions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct At {
    /// The number of its module among the import's.
    pub module: u32,
    pub is_function: bool,
    /// Its number among the file's constants, or its functions.
    pub row: u32,
    /// Which of the files it's in.
    pub file: u32,
    /// A function's name's row; 0 for a constant, whose row says it.
    name: u32,
}

/// An error, and which of the files it's of.
pub type Damaged = (u32, Error);

/// Whether the file `pack` can be asked for names: it has an index of all of its constants.
pub fn can_be_asked(pack: &Pack) -> bool {
    let form = pack.form();
    form.rows(SectionKind::Index) == form.rows(SectionKind::Const)
}

impl File {
    /// The file `pack`, of which the import has nothing yet: if it can be asked for names. `module`: a number that the process has for the module alone that it comes to the file for.
    pub fn new(pack: &Arc<Pack>, module: u32) -> Option<File> {
        can_be_asked(pack).then(|| File {
            pack: pack.clone(),
            own: (pack.profile == Profile::Module as u8).then_some(module),
            places: vec![None; pack.form().modules() as usize].into(),
        })
    }

    /// The import has this of the module `row`: how many constants each scope gets by it. `None` where there's no such module, or the import had it already, or its names
    /// are others than an index has.
    pub fn add(&mut self, row: u32, place: Place) -> Option<[u32; 2]> {
        let its = self
            .places
            .get_mut(row as usize)
            .filter(|its| its.is_none())?;
        if !self.pack.form().goes_by_functions(row) {
            return None;
        }
        *its = Some(place);
        let counts = self.form().counts(row);
        Some(
            place
                .levels
                .map(|level| level.map_or(0, |level| counts[usize::from(level)])),
        )
    }

    fn form(&self) -> &Form {
        self.pack.form()
    }

    fn place(&self, module: u32) -> Option<Place> {
        self.places.get(module as usize).copied().flatten()
    }

    /// The number of the module of the constant `row`, if `scope` has it.
    #[inline]
    fn module_of_constant(&self, scope: Scope, row: u32) -> Option<u32> {
        let (module, level) = self.form().module_of(row);
        let its = self.place(module)?;
        (its.levels[scope as usize] == Some(level)).then_some(its.module)
    }

    /// The number of the module of the function `its`, if the import knows it.
    fn module_of_function(&self, its: Found) -> Result<Option<u32>, Error> {
        let form = self.form();
        let Some(place) = self.place(form.module_of_function(its.row)?) else {
            return Ok(None);
        };
        let is_known = match place.functions {
            Functions::All | Functions::Others(_) => true,
            Functions::Listed(list) => self.lists(list, its.name)?,
        };
        Ok(is_known.then_some(place.module))
    }

    /// Whether the name at the row `name` is in the list `list`.
    fn lists(&self, list: u32, name: u32) -> Result<bool, Error> {
        let mut all = self.form().list(list)?.chunks_exact(4);
        Ok(all.any(|n| n == name.to_le_bytes()))
    }

    /// The row of the name of what's at `at`, which is in this file.
    #[inline]
    fn name(&self, at: &At) -> Result<u32, Error> {
        match at.is_function {
            true => Ok(at.name),
            false => self.form().name_of_constant(at.row),
        }
    }

    /// What the import has here under the names with the hash `hash`, or one that begins alike, each to `each` until that says that it's enough: the constants of
    /// `scope`, or the functions. `file`: which of the files it is.
    #[inline]
    fn each(
        &self,
        (file, scope, is_function): (u32, Scope, bool),
        hash: u64,
        mut each: impl FnMut(At) -> Result<bool, Error>,
    ) -> Result<(), Error> {
        let index = match is_function {
            true => SectionKind::IrIndex,
            false => SectionKind::Index,
        };
        for its in self.form().found(index, hash)? {
            let module = match is_function {
                true => self.module_of_function(its)?,
                false => self.module_of_constant(scope, its.row),
            };
            let Some(module) = module else { continue };
            let at = At {
                module,
                is_function,
                row: its.row,
                file,
                name: its.name,
            };
            if each(at)? {
                break;
            }
        }
        Ok(())
    }
}

impl File {
    /// How many constants and functions its indexes have.
    fn names(&self) -> usize {
        [SectionKind::Index, SectionKind::IrIndex]
            .map(|kind| self.form().rows(kind) as usize)
            .iter()
            .sum()
    }

    /// Whether a name here has a hash with the upper half `half`.
    fn has(&self, half: u32) -> Result<bool, Error> {
        let has = |kind| {
            Ok(self
                .form()
                .found(kind, u64::from(half) << 32)?
                .next()
                .is_some())
        };
        Ok(has(SectionKind::Index)? || has(SectionKind::IrIndex)?)
    }

    /// The hashes of the names here whose hashes have the upper half `half`.
    fn hashes_with(&self, half: u32, to: &mut Vec<u64>) -> Result<(), Error> {
        let names = TermTables::of(&self.pack)?;
        for kind in [SectionKind::Index, SectionKind::IrIndex] {
            for its in self.form().found(kind, u64::from(half) << 32)? {
                let name = match kind {
                    SectionKind::Index => self.form().name_of_constant(its.row)?,
                    _ => its.name,
                };
                to.push(names.name_hash(name)?);
            }
        }
        Ok(())
    }
}

/// The files of an import, each once.
pub struct Together {
    pub files: Box<[File]>,
    /// Those of these that have many modules: each is asked for each name.
    packages: Box<[u32]>,
    /// The modules' own files among these, each with the number that the process has given to it ([`own_names::entered`]).
    own: Box<[(u32, u32)]>,
    /// By the numbers of these files' modules which of these a module's is, and one more: 0 for a module that isn't the import's.
    of_module: Box<[u32]>,
}

impl Together {
    /// These files, no two of which are one, nor two modules' own for one module.
    pub fn of(files: Vec<File>) -> Result<Together, Damaged> {
        let own = (0..)
            .zip(&files)
            .filter_map(|(i, file)| Some((i, file.own?)));
        let own: Vec<(u32, u32)> = own.collect();
        let packages = (0..)
            .zip(&files)
            .filter(|(_, file)| file.own.is_none())
            .map(|(i, _)| i);
        let mut packages: Vec<u32> = packages.collect();
        // order: the one with the most names first. (Whoever finds a name asks no other file.)
        packages.sort_by_key(|i| std::cmp::Reverse(files[*i as usize].names()));
        let mut of_module = vec![
            0;
            own.iter()
                .map(|(_, module)| *module as usize + 1)
                .max()
                .unwrap_or(0)
        ];
        for (i, module) in &own {
            of_module[*module as usize] = i + 1;
        }
        // (their indexes are read here where the process hasn't met them)
        let number = |k: usize| {
            let (i, module) = own[k];
            let number = own_names::entered(&files[i as usize].pack, module);
            Ok((i, number.map_err(|e| (i, e))?))
        };
        let numbers = slean_base::desks::each(own.len(), number).into_iter();
        Ok(Together {
            packages: packages.into(),
            own: numbers.collect::<Result<_, Damaged>>()?,
            of_module: of_module.into(),
            files: files.into(),
        })
    }

    /// Which of the modules' own files may have a name whose hash has the upper half `half`.
    #[inline]
    fn own_with(&self, half: u32) -> impl Iterator<Item = u32> {
        let modules = (!self.own.is_empty()).then(|| MODULES.with(half));
        modules
            .into_iter()
            .flatten()
            .filter_map(|module| self.of_module.get(module as usize)?.checked_sub(1))
    }

    /// The files that may have a name whose hash is `hash`.
    #[inline]
    fn may_have(&self, hash: u64) -> impl Iterator<Item = u32> {
        self.own_with((hash >> 32) as u32)
            .chain(self.packages.iter().copied())
    }

    /// The row of the name of what's at `at`, in its file.
    #[inline]
    pub fn name(&self, at: &At) -> Result<u32, Error> {
        self.files[at.file as usize].name(at)
    }

    /// A constant that `scope` has, or a function, whose name has the hash `hash`, or one that begins alike, and for which `is` holds: the first one that's found.
    #[inline]
    pub fn any(
        &self,
        scope: Scope,
        is_function: bool,
        hash: u64,
        is: impl Fn(&At) -> Result<bool, Error>,
    ) -> Result<Option<At>, Damaged> {
        for i in self.may_have(hash) {
            let (file, mut found) = (&self.files[i as usize], None);
            let its = file.each((i, scope, is_function), hash, |at| {
                let is = is(&at)?;
                if is {
                    found = Some(at);
                }
                Ok(is)
            });
            its.map_err(|e| (i, e))?;
            if found.is_some() {
                return Ok(found);
            }
        }
        Ok(None)
    }

    /// All that the import has under each name that two of its modules have: more modules than one, or none of them after all, where the import doesn't have all that
    /// its files do.
    pub fn of_several(&self) -> Result<Vec<Several>, Damaged> {
        let mut hashes = self.of_two()?;
        hashes.sort_unstable();
        hashes.dedup();
        // (an index has half of each hash: each half is gone through once)
        let halves: Vec<&[u64]> = hashes.chunk_by(|a, b| a >> 32 == b >> 32).collect();
        let of = |i: usize| {
            let all = |scope| self.with(scope, halves[i]);
            Ok([all(Scope::Private)?, all(Scope::Public)?])
        };
        let all = slean_base::desks::each(halves.len(), of).into_iter();
        let all = all.collect::<Result<Vec<_>, Damaged>>()?;
        // (by the names' numbers, so that no two names are compared with each other, however many have one hash)
        let names = (0..)
            .zip(&self.files)
            .map(|(i, file)| TermTables::of(&file.pack).map_err(|e| (i, e)));
        let (names, mut same) = (names.collect::<Result<Vec<_>, _>>()?, Same::default());
        let mut several = Vec::new();
        for its in all {
            let mut by_name = BTreeMap::<(u64, u32), [Vec<At>; 2]>::new();
            for (scope, its) in its.into_iter().enumerate() {
                for (hash, at) in its {
                    let of = (at.file, &names[at.file as usize]);
                    let number = self.name(&at).and_then(|name| same.number(of, name));
                    let number = number.map_err(|e| (at.file, e))?;
                    by_name.entry((hash, number)).or_default()[scope].push(at);
                }
            }
            for ((hash, _), [private, public]) in by_name {
                let its = [self.once(private)?, self.once(public)?];
                let Some(at) = its.iter().flatten().next() else {
                    continue;
                };
                let name = self
                    .name(at)
                    .and_then(|name| names[at.file as usize].kept_name(name));
                let name = name.map_err(|e| (at.file, e))?;
                several.push(Several { hash, name, its });
            }
        }
        Ok(several)
    }

    /// The names that two of the import's modules have, as it comes to them.
    pub fn in_two(&self) -> Result<InTwo, Damaged> {
        let mut all = self.of_several()?;
        // (whoever has a module's exported part has another one, or that one)
        all.retain(|several| {
            let its = &several.its[0];
            its.first().map(|at| at.module) != its.last().map(|at| at.module)
        });
        let mut two = InTwo::default();
        for (i, Several { hash, name, its }) in all.into_iter().enumerate() {
            let first = its[0][0];
            let others = its[0].iter().filter(|at| at.module != first.module);
            let others = others.filter(|at| at.is_function || first.is_function);
            let others = others.map(|at| (*at, first.module, name.clone()));
            two.taken.extend(others);
            let mut constants = [None; 2];
            for (scope, its) in its.iter().enumerate() {
                let mut its = its.iter().filter(|at| !at.is_function);
                constants[scope] = its.next().copied();
                two.later[scope].extend(its.map(|at| (*at, i)));
            }
            two.names.push(Shared {
                hash,
                name,
                constants,
                first,
            });
        }
        // order: each is somewhere else
        two.taken.sort_unstable_by_key(|(at, ..)| *at);
        two.later.iter_mut().for_each(|its| its.sort_unstable());
        Ok(two)
    }

    /// All that the import has under the names whose hash is one of `hashes`, which have one upper half and are in order: constants of `scope` and functions, each with
    /// its hash, in the import's order.
    fn with(&self, scope: Scope, hashes: &[u64]) -> Result<Vec<(u64, At)>, Damaged> {
        let mut all = Vec::new();
        for i in self.may_have(hashes[0]) {
            let file = &self.files[i as usize];
            let its = TermTables::of(&file.pack).and_then(|names| {
                for is_function in [false, true] {
                    file.each((i, scope, is_function), hashes[0], |at| {
                        let hash = names.name_hash(file.name(&at)?)?;
                        if hashes.binary_search(&hash).is_ok() {
                            all.push((hash, at));
                        }
                        Ok(false)
                    })?;
                }
                Ok(())
            });
            its.map_err(|e| (i, e))?;
        }
        all.sort_unstable_by_key(|(_, at)| *at);
        Ok(all)
    }

    /// Of `all` that the import has under one name, without the functions that its `extraConstNames` leave out since they're a constant of the same module.
    fn once(&self, all: Vec<At>) -> Result<Vec<At>, Damaged> {
        // (each constant of a module is before its functions)
        let mut last = None;
        let mut stays = |at: &At| {
            let is_constant_too = at.is_function && last == Some(at.module);
            if !at.is_function {
                last = Some(at.module);
            }
            Ok(!is_constant_too || self.lists_all_the_same(at).map_err(|e| (at.file, e))?)
        };
        let each = all.into_iter().map(|at| Ok(stays(&at)?.then_some(at)));
        each.filter_map(Result::transpose).collect()
    }

    /// Whether the `extraConstNames` that the import has of the module of `at`, a function that's a constant of it, too, name it.
    fn lists_all_the_same(&self, at: &At) -> Result<bool, Error> {
        let file = &self.files[at.file as usize];
        let module = file.form().module_of_function(at.row)?;
        match file.place(module).map(|its| its.functions) {
            Some(Functions::Others(list)) => file.lists(list, at.name),
            _ => Ok(true),
        }
    }

    /// The hashes of the names that two modules have, by what the files say alone: each file of its own modules, any two packages' files by their indexes, and of modules with files of their own
    /// what the table of all says ([`crate::own_names`]). So one of them can be of names that this import has once each, or not at all ([`Together::of_several`]); and one can be there more than once.
    pub fn of_two(&self) -> Result<Vec<u64>, Damaged> {
        let mut two = Vec::new();
        for (k, &i) in self.packages.iter().enumerate() {
            let file = &self.files[i as usize];
            two.extend(file.form().names_of_two().map(|name| (i, name)));
            // (Where the packages of a library have a copy each of its one file, all names are in both. The import has each module once, of one of them: so a name that two of its modules have is one
            // of those that the file itself says.)
            let others = self.packages[..k]
                .iter()
                .map(|other| &self.files[*other as usize]);
            for other in others.filter(|other| other.pack.content_id != file.pack.content_id) {
                let its = in_both(file, other).map_err(|e| (i, e))?;
                two.extend(its.into_iter().map(|name| (i, name)));
            }
        }
        let hash = |i: usize| {
            let (file, name) = two[i];
            let its = TermTables::of(&self.files[file as usize].pack);
            its.and_then(|names| names.name_hash(name))
                .map_err(|e| (file, e))
        };
        let hashes = slean_base::desks::each(two.len(), hash).into_iter();
        let mut hashes = hashes.collect::<Result<Vec<_>, _>>()?;
        // (of two own files as far as half of each hash goes)
        let halves = match self.own.is_empty() {
            true => Vec::new(),
            false => MODULES.several(),
        };
        let halves: Vec<&[u32]> = halves.chunks(64).collect();
        let of_own = |i: usize| {
            let mut hashes = Vec::new();
            for &half in halves[i] {
                let its: Vec<u32> = self.own_with(half).collect();
                for i in its.iter().filter(|_| its.len() > 1) {
                    let its = self.files[*i as usize].hashes_with(half, &mut hashes);
                    its.map_err(|e| (*i, e))?;
                }
            }
            Ok(hashes)
        };
        for its in slean_base::desks::each(halves.len(), of_own) {
            hashes.extend(its?);
        }
        for &package in &self.packages {
            hashes.extend(self.beside(package)?);
        }
        Ok(hashes)
    }

    /// The hashes of names that the modules' own files have together with the file `package`, as far as half of each goes. Each is compared with it once for a process.
    fn beside(&self, package: u32) -> Result<Vec<u64>, Damaged> {
        /// What was compared with a package's file: by the own files' numbers the hashes of the names that such a one has with it.
        type Beside = Arc<Mutex<Vec<Option<Box<[u64]>>>>>;
        static ALL: Shares<Key, Beside> = Shares::new();
        let Some(last) = self.own.iter().map(|(_, number)| *number as usize).max() else {
            return Ok(Vec::new());
        };
        let file = &self.files[package as usize];
        // (what's found stays as long as the process)
        let its = ALL.change(file.pack.key(), |its| {
            for_the_process(|| its.or_default().clone())
        });
        let mut its = its.lock().unwrap_or_else(|e| e.into_inner());
        if its.len() <= last {
            for_the_process(|| its.resize(last + 1, None));
        }
        let new = self
            .own
            .iter()
            .filter(|(_, number)| its[*number as usize].is_none());
        let new: Vec<(u32, u32)> = new.copied().collect();
        // (none of the pieces of this takes a lock that's held here)
        for ((i, number), hashes) in new.iter().zip(
            self.shared_with(file, &new)
                .map_err(|(i, e)| (i.unwrap_or(package), e))?,
        ) {
            let mut all = Vec::new();
            for half in hashes {
                self.files[*i as usize]
                    .hashes_with(half, &mut all)
                    .map_err(|e| (*i, e))?;
            }
            its[*number as usize] = Some(for_the_process(|| all.as_slice().into()));
        }
        let both = self
            .own
            .iter()
            .filter_map(|(_, number)| its[*number as usize].as_deref());
        Ok(both.flatten().copied().collect())
    }

    /// Of each of the own files `own` the halves of its names' hashes that names in `file`, a package's, have too. (An error's file: `None` is `file`.)
    fn shared_with(
        &self,
        file: &File,
        own: &[(u32, u32)],
    ) -> Result<Vec<Vec<u32>>, (Option<u32>, Error)> {
        let its = |k: usize| &self.files[own[k].0 as usize];
        let of_own: usize = (0..own.len()).map(|k| its(k).names()).sum();
        // (whichever are fewer are looked up among the others)
        if of_own < file.names() {
            let of = |k: usize| {
                let halves = its(k).form().halves().map_err(|e| (Some(own[k].0), e))?;
                let has = |half: u32| file.has(half).map_err(|e| (None, e));
                let its = halves
                    .into_iter()
                    .map(|half| Ok(has(half)?.then_some(half)));
                its.filter_map(Result::transpose).collect()
            };
            return slean_base::desks::each(own.len(), of).into_iter().collect();
        }
        let mut place = vec![None; self.files.len()];
        (0..own.len()).for_each(|k| place[own[k].0 as usize] = Some(k));
        let part = |i: usize| {
            let kind = [SectionKind::Index, SectionKind::IrIndex][i % 2];
            let mut all = Vec::new();
            for name in file.form().hashed(kind, hashes_of_part(i / 2)) {
                let half = name.map_err(|e| (None, e))?.hash;
                all.extend(
                    self.own_with(half)
                        .filter_map(|i| Some((place[i as usize]?, half))),
                );
            }
            Ok(all)
        };
        let parts = slean_base::desks::each(2 * PARTS, part).into_iter();
        let mut all = vec![Vec::new(); own.len()];
        for part in parts {
            for (k, half) in part? {
                all[k].push(half);
            }
        }
        for its in &mut all {
            its.sort_unstable();
            its.dedup();
        }
        Ok(all)
    }
}

/// What an import has under a name that two of its modules have.
pub struct Several {
    /// The name's hash.
    pub hash: u64,
    pub name: Name,
    /// What each [`Scope`] has, in the import's order.
    pub its: [Vec<At>; 2],
}

/// What an import finds under a name that two of its modules have: what it comes to first, until that's settled between the constants there.
pub struct Shared {
    /// The name's hash.
    pub hash: u64,
    pub name: Name,
    /// The constant of each [`Scope`].
    pub constants: [Option<At>; 2],
    /// What `const2ModIdx` goes by: the first module's constant, or its function.
    pub first: At,
}

/// The names that two modules of an import have ([`Together::in_two`]).
#[derive(Default)]
pub struct InTwo {
    pub names: Vec<Shared>,
    /// Of each [`Scope`] the constants behind the first one of a name, in the import's order, each with its name's number among `names`: to be settled with the one that's found by then.
    pub later: [Vec<(At, usize)>; 2],
    /// The names by which a module's constant or function isn't found, since an earlier module has them: where it is, which module that is, and the name, in the import's order. But for a constant whose
    /// name is one of a constant of that module's: these two are settled.
    pub taken: Vec<(At, u32, Name)>,
}

/// How many parts the hashes are cut into: enough for the threads of any machine.
const PARTS: usize = 64;

/// The upper halves of the hashes that are in the part `i`.
fn hashes_of_part(i: usize) -> std::ops::RangeInclusive<u32> {
    let from = |i: usize| (i << 32) / PARTS;
    from(i) as u32..=(from(i + 1) - 1) as u32
}

/// The names of `a` that `b` has as well, constants or functions.
fn in_both(a: &File, b: &File) -> Result<Vec<u32>, Error> {
    let kinds = [SectionKind::Index, SectionKind::IrIndex];
    let names = [TermTables::of(&a.pack)?, TermTables::of(&b.pack)?];
    // The names of each with one hash that both have, as far as `Name.hash` goes. (The index has half of it.)
    let part = |i: usize| -> Result<Vec<[Vec<u32>; 2]>, Error> {
        let mut both = Vec::new();
        for (x, y) in kinds.iter().flat_map(|x| kinds.map(|y| (*x, y))) {
            let hashes = hashes_of_part(i);
            let mut one = a.form().hashed(x, hashes.clone()).peekable();
            let mut other = b.form().hashed(y, hashes).peekable();
            while let (Some(p), Some(q)) = (one.peek(), other.peek()) {
                let (Ok(p), Ok(q)) = (p, q) else {
                    // (one of them can't be read)
                    one.next().transpose()?;
                    other.next().transpose()?;
                    continue;
                };
                let hash = p.hash;
                match hash.cmp(&q.hash) {
                    Ordering::Less => drop(one.next()),
                    Ordering::Greater => drop(other.next()),
                    Ordering::Equal => {
                        let its = [
                            named(a, &names[0], x, hash, &mut one)?,
                            named(b, &names[1], y, hash, &mut other)?,
                        ];
                        with_one_hash(its, &mut both);
                    }
                }
            }
        }
        Ok(both)
    };
    let parts = slean_base::desks::each(PARTS, part);
    let parts: Vec<_> = parts.into_iter().collect::<Result<_, _>>()?;
    let (mut same, mut both) = (Same::default(), Vec::new());
    for [of_a, of_b] in parts.concat() {
        let mut there = FxHashSet::default();
        for name in of_b {
            there.insert(same.number((1, &names[1]), name)?);
        }
        for name in of_a {
            if there.contains(&same.number((0, &names[0]), name)?) {
                both.push(name);
            }
        }
    }
    Ok(both)
}

/// Those of `its` with the hash `hash`, which come next: each one's name's whole hash, and that name, in order.
fn named(
    file: &File,
    names: &TermTables<'_>,
    kind: SectionKind,
    hash: u32,
    its: &mut std::iter::Peekable<impl Iterator<Item = Result<Found, Error>>>,
) -> Result<Vec<(u64, u32)>, Error> {
    let mut all = Vec::new();
    while let Some(found) = its.next_if(|its| !matches!(its, Ok(its) if its.hash != hash)) {
        let found = found?;
        let name = match kind {
            SectionKind::Index => file.form().name_of_constant(found.row)?,
            _ => found.name,
        };
        all.push((names.name_hash(name)?, name));
    }
    all.sort_unstable();
    Ok(all)
}

/// Those of two lists of hashes and names, each in order, whose hash both have: put together by it.
fn with_one_hash([a, b]: [Vec<(u64, u32)>; 2], to: &mut Vec<[Vec<u32>; 2]>) {
    for a in a.chunk_by(|x, y| x.0 == y.0) {
        let hash = a[0].0;
        let from = b.partition_point(|its| its.0 < hash);
        let of_b: Vec<u32> = b[from..]
            .iter()
            .take_while(|its| its.0 == hash)
            .map(|its| its.1)
            .collect();
        if !of_b.is_empty() {
            to.push([a.iter().map(|its| its.1).collect(), of_b]);
        }
    }
}
