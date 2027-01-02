//! The imported constants of an environment, found in the files that have them (spec 012 FR45). Lean has one tree of them from v4.37 on, which it merges from the modules' own while somebody
//! searches it: each new import begins with that again, and one of 4,000 modules has up to 4,000 nodes below each of its first ones. An import of modules that are all in files with an index
//! (`slean_pack::together`) has nobody search there: whoever asks for a name gets its constant, or its module, from the index of each file.
//!
//! What's found is what the three trees have that Lean's `finalizeImport` makes: that of the private scope's constants, that of the public one's, and that of the names that the modules' code has
//! besides. The trees are there for whoever goes through them: the first step in one merges it, as Lean does.
//!
//! What was found is kept for whoever asks next ([`Known`]).
//!
//! A few hundred names are in two modules. What they are is settled at the import, in its order and by Lean's rule ([`ByName::settle`]). Any other name is one module's, so whatever is found under it
//! is all there is. proofs/NamesInFiles.lean

use super::{Constants, Error, bad, cmp_name};
use crate::data::vocab::declaration::its_name;
use crate::env::const_trie::Taken;
use crate::env::module_data::subsumes_info;
use lean_obj::{Obj, Persistent, Value as _};
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::lean::declaration::ConstantInfo;
use slean_base::found::Found;
use slean_base::hash::table::FxHashMap;
use slean_pack::raw::{Key, Pack};
use slean_pack::terms::TermTables;
use slean_pack::together::{At, Damaged, File, Functions, Place, Scope, Several, Together};
use slean_rt::containers::const_trie::InFiles;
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
    /// Those that the `extraConstNames` name that Lean's import takes of it.
    pub(crate) functions: Functions,
}

/// The constants of an import.
pub(crate) struct ByName {
    files: Together,
    /// Of each file its path, and its constants: each was made when the import took its module.
    made: Box<[(Arc<Path>, Constants)]>,
    /// What two modules have a name of, by the names' hashes.
    settled: FxHashMap<u64, Vec<Settled>>,
    /// What somebody has found by a name.
    known: Known,
    /// Of each module which of the files it's in, by its number.
    files_of: Box<[u32]>,
}

/// What an import has under a name that two of its modules have.
struct Settled {
    name: slean_base::names::Name,
    /// What the tree of each [`Scope`] has.
    constants: [Option<Entry>; 2],
    /// The first module's function.
    function: Option<At>,
}

/// What one of an import's trees has under a name.
#[derive(Clone, Copy, Debug)]
struct Entry {
    its: At,
    /// The first one of that name: its module is what the tree says beside it, whichever it has (`resolveImportedEntry`).
    first: At,
}

impl Entry {
    /// The only one of its name, or the first one.
    fn of(at: At) -> Entry {
        Entry { its: at, first: at }
    }
}

/// One of an import's trees.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Which {
    Constants(Scope),
    /// `importedExtraConsts`
    Functions,
}

impl Which {
    fn place(self) -> usize {
        match self {
            Which::Constants(scope) => scope as usize,
            Which::Functions => 2,
        }
    }
}

/// What somebody has found by a name, for whoever asks next, in each tree. It changes no answer.
struct Known {
    /// Where the constant is that the tree of each [`Scope`] has: its file and its row.
    constants: [Found<50>; 2],
    /// Which module the name is of: that, and the name's row there.
    modules: [Found<50>; 3],
    /// The same of an object that's never freed, by its address: a module's number and one more, or [`NONE`].
    objects: [Found<18>; 3],
}

/// So many places have 85 to 95% of what a file of Mathlib asks for.
impl Default for Known {
    fn default() -> Known {
        Known {
            constants: [14; 2].map(Found::new),
            modules: [14, 10, 14].map(Found::new),
            objects: [15, 10, 15].map(Found::new),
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
    /// The constants of an import of these modules, in its order, and the names that one module has and another one is found by ([`Taken`]).
    pub(crate) fn of(modules: &[Option<Module>]) -> Result<(ByName, Vec<Taken>), Not> {
        let (mut files, mut made) = (Vec::<File>::new(), Vec::new());
        let mut files_of = Vec::with_capacity(modules.len());
        let mut known = FxHashMap::<Key, usize>::default();
        for (number, its) in (0..).zip(modules) {
            let its = its.as_ref().ok_or(Not::There)?;
            let at = *known.entry(its.pack.key()).or_insert(files.len());
            if at == files.len() {
                files.push(File::new(&its.pack, its.name).ok_or(Not::There)?);
                let constants = Constants::of(&its.pack);
                let constants = constants.map_err(|e| Not::Read(its.path.clone(), e))?;
                made.push((its.path.clone(), constants));
            }
            files_of.push(at as u32);
            let place = Place {
                module: number,
                levels: its.levels,
                functions: its.functions,
            };
            files[at].add(its.row, place).ok_or(Not::There)?;
        }
        let files =
            Together::of(files).map_err(|(file, e)| Not::Read(made[file as usize].0.clone(), e))?;
        let mut its = ByName {
            files,
            made: made.into(),
            settled: FxHashMap::default(),
            known: Known::default(),
            files_of: files_of.into(),
        };
        // (Lean's trees have at their roots what has no name, which an index can't say)
        for which in [Which::Constants(Scope::Private), Which::Functions] {
            if its.entry(which, &Name::anonymous())?.is_some() {
                return Err(Not::There);
            }
        }
        let taken = its.settle()?;
        Ok((its, taken))
    }

    /// The error of a file.
    fn read(&self, (file, e): Damaged) -> Not {
        Not::Read(self.made[file as usize].0.clone(), e)
    }

    /// Settles what the import has under each name that two of its modules have, as Lean does.
    fn settle(&mut self) -> Result<Vec<Taken>, Not> {
        let mut all = self.files.of_several().map_err(|e| self.read(e))?;
        let several =
            |its: &Vec<At>| its.first().map(|at| at.module) != its.last().map(|at| at.module);
        all.retain(|name| name.its.iter().any(several));
        let mut taken = Vec::new();
        // First each name's first declaration, by which Lean compares the types of all.
        for Several { hash, name, its } in &all {
            let constant = |its: &Vec<At>| its.iter().find(|at| !at.is_function).copied();
            let first = its.each_ref().map(|its| constant(its).map(Entry::of));
            self.settled.entry(*hash).or_default().push(Settled {
                name: name.clone(),
                constants: first,
                function: its[0].iter().find(|at| at.is_function).copied(),
            });
            taken.extend(taken_of(name, &its[0]));
        }
        let mut settled = Vec::new();
        for its in &all {
            let mut constants = [None; 2];
            for scope in [Scope::Private, Scope::Public] {
                constants[scope as usize] = self.resolved(scope, &its.its[scope as usize])?;
            }
            settled.push(constants);
        }
        for (Several { hash, name, .. }, constants) in all.iter().zip(settled) {
            let of_hash = self.settled.get_mut(hash).expect("as above");
            let its = of_hash.iter_mut().find(|its| its.name == *name);
            its.expect("as above").constants = constants;
        }
        // order: a module's own stay in the order in which they were found
        taken.sort_by_key(|t| t.module);
        Ok(taken)
    }

    /// `resolveImportedEntry` of the constants among `its`, which `scope` has under one name: the first one, or a later one in its place that says all that it says and more (`subsumesInfo`), and the
    /// first one's module. An error where `checkImportConflicts` finds two that don't go together.
    fn resolved(&self, scope: Scope, its: &[At]) -> Result<Option<Entry>, Not> {
        let mut all = its.iter().filter(|at| !at.is_function);
        let Some(&first) = all.next() else {
            return Ok(None);
        };
        // (a file that can't be read has no such constant, and says so below)
        let find = |n: &Name| {
            let its = self.entry(Which::Constants(scope), n).ok()??.its;
            let its = self.constant_at(its.file, its.row).ok()?;
            Some(its.to_owned())
        };
        let mut winner = first;
        for &at in all {
            let (one, other) = (
                self.constant_at(at.file, at.row)?,
                self.constant_at(winner.file, winner.row)?,
            );
            let (one, other) = (one.get(), other.get());
            if subsumes_info(&find, one, other) {
                winner = at;
            } else if scope == Scope::Private && !subsumes_info(&find, other, one) {
                return Err(Not::Alike);
            }
        }
        Ok(Some(Entry { its: winner, first }))
    }

    /// What two modules have the name `n` of.
    fn settled_as(&self, hash: u64, n: &Name) -> Option<&Settled> {
        let mut its = self.settled.get(&hash)?.iter();
        its.find(|its| lean_types::names::is_kept(n, &its.name))
    }

    /// Whether what's at `at` has the name `n`.
    #[inline]
    fn is(&self, at: &At, n: &Name) -> Result<bool, Error> {
        if !at.is_function {
            return self.is_constant(at.file, at.row, n);
        }
        self.is_named(at.file, self.files.name(at)?, n)
    }

    /// Whether the constant `row` of the file `file` has the name `n`.
    #[inline]
    fn is_constant(&self, file: u32, row: u32, n: &Name) -> Result<bool, Error> {
        let made = &self.made[file as usize].1;
        if let Some(made) = made.consts.0.get(row as usize) {
            return Ok(its_name(made.get()) == n);
        }
        let pack = &self.files.files[file as usize].pack;
        let its = pack.consts()?.name_row(row)?;
        Ok(cmp_name(&TermTables::of(pack)?, its, n)?.is_eq())
    }

    /// Whether the name at `row` of the file `file` is `n`: by its object, if somebody has made one.
    fn is_named(&self, file: u32, row: u32, n: &Name) -> Result<bool, Error> {
        if let Some(its) = self.made[file as usize].1.names.0.get(row as usize) {
            return Ok(its.get() == n);
        }
        let names = TermTables::of(&self.files.files[file as usize].pack)?;
        Ok(cmp_name(&names, row, n)?.is_eq())
    }

    /// What the tree `which` has under the name `n`.
    fn entry(&self, which: Which, n: &Name) -> Result<Option<Entry>, Not> {
        let hash = lean_types::computed::name_hash(n.as_obj());
        if let Some(its) = self.settled_as(hash, n) {
            return Ok(match which {
                Which::Constants(scope) => its.constants[scope as usize],
                Which::Functions => its.function.map(Entry::of),
            });
        }
        let (scope, is_function) = match which {
            Which::Constants(scope) => (scope, false),
            Which::Functions => (Scope::Private, true),
        };
        let found = self
            .files
            .any(scope, is_function, hash, |at| self.is(at, n));
        Ok(found.map_err(|e| self.read(e))?.map(Entry::of))
    }

    /// The constant that `scope` has by the name `n`.
    #[inline]
    fn constant(&self, scope: Scope, n: &Name) -> Result<Option<Persistent<ConstantInfo>>, Not> {
        let hash = lean_types::computed::name_hash(n.as_obj());
        let is = |file, row| {
            let is = self.is_constant(file, row, n);
            is.map_err(|e| self.read((file, e)))
        };
        let find = || {
            let its = self.entry(Which::Constants(scope), n)?;
            Ok(its.map(|Entry { its, .. }| (its.file, its.row)))
        };
        let its = self.known.constants[scope as usize].or_find(hash, is, find)?;
        its.map(|(file, row)| self.constant_at(file, row))
            .transpose()
    }

    /// The number of the module that the tree `which` has beside the name `n`.
    fn module_in(&self, which: Which, n: &Name) -> Result<Option<u32>, Not> {
        let hash = lean_types::computed::name_hash(n.as_obj());
        let objects = &self.known.objects[which.place()];
        // (nothing else is ever where that lies: a multiple of 8)
        let address = Persistent::of(n).map(|n| n.get().as_obj().addr() as u64 >> 3);
        if let Some(word) = address.and_then(|address| objects.get(hash, address)) {
            return Ok((word != NONE).then(|| word as u32 - 1));
        }
        let is = |module: u32, row| {
            let file = self.files_of[module as usize];
            let is = self.is_named(file, row, n);
            is.map_err(|e| self.read((file, e)))
        };
        let find = || {
            let Some(Entry { first, .. }) = self.entry(which, n)? else {
                return Ok(None);
            };
            let row = self.files.name(&first);
            Ok(Some((
                first.module,
                row.map_err(|e| self.read((first.file, e)))?,
            )))
        };
        let found = self.known.modules[which.place()].or_find(hash, is, find)?;
        let module = found.map(|(module, _)| module);
        if let Some(address) = address {
            let word = module.map_or(NONE, |module| u64::from(module) + 1);
            // (the last number that there's room for says something else)
            if module.is_none() || word != NONE {
                objects.put(hash, address, word);
            }
        }
        Ok(module)
    }

    /// The constant `row` of the file `file`, which the import has made.
    #[inline]
    fn constant_at(&self, file: u32, row: u32) -> Result<Persistent<ConstantInfo>, Not> {
        let its = self.made[file as usize].1.consts.0.get(row as usize);
        its.ok_or_else(|| self.read((file, bad("a constant isn't built".into()))))
    }
}

/// The names that [`Taken`] lists of one that several modules have: `its` is what the import has under it, in its order. A name leads to the first constant of it, else to the first function; one that looks
/// like the compiler's the other way round (`getModuleIdxFor?`). Two constants are one, or are settled.
fn taken_of(name: &slean_base::names::Name, its: &[At]) -> Vec<Taken> {
    let first = |is_function: bool| its.iter().find(|at| at.is_function == is_function);
    let made =
        slean_rt::containers::const_map::looks_like_codegen_name(&lean_types::names::object(name));
    let Some(by) = first(made).or(first(!made)) else {
        return Vec::new();
    };
    let others = its.iter().filter(|at| at.module != by.module);
    let others = others.filter(|at| at.is_function || by.is_function);
    let others = others.map(|at| Taken {
        module: at.module,
        by: by.module,
        name: name.clone(),
    });
    others.collect()
}

/// One of an import's trees, for whoever looks for a name in it.
pub(crate) struct Tree {
    pub(crate) of: Arc<ByName>,
    pub(crate) which: Which,
}

impl Tree {
    /// `x`, which this has of a file. A file that can't be read ends the process, as one that's mapped would.
    fn read_or_end<T>(x: Result<T, Not>) -> T {
        x.unwrap_or_else(|e| match e {
            Not::Read(path, e) => slean_rt::object::damaged(&path, &e.to_string()),
            Not::There | Not::Alike => unreachable!("settled at the import"),
        })
    }
}

impl InFiles for Tree {
    fn value(&self, n: &Name) -> Option<Obj> {
        match self.which {
            Which::Constants(scope) => {
                let its = Tree::read_or_end(self.of.constant(scope, n));
                its.map(|its| its.to_owned().into_obj())
            }
            // (`()`)
            Which::Functions => self.module(n).map(|_| Obj::boxed(0)),
        }
    }

    fn module(&self, n: &Name) -> Option<usize> {
        let its = Tree::read_or_end(self.of.module_in(self.which, n));
        its.map(|module| module as usize)
    }
}
