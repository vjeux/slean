//! spec 012 FR17: the names that several of an import's modules have.
//!
//! Two modules hardly ever have a name in common. An import has to know all the same: one of the two constants stays then, or the import fails. But
//! whether they do depends on the two alone, not on who imports them. So the names of each module are entered once, by the first import that has it
//! ([`Names::enter`]), and one that another module has as well is found then. Every import only looks for those that its own modules share
//! ([`Names::in_common`]).
//!
//! An array of names is known by where it lies, which is never freed, and never by what its module is called: a module that's built again has other
//! arrays. What's known of them stays as long as they do.
//!
//! An import gets what a look at all of its names would give it, whatever was entered before and in whichever order: `proofs/NamesInCommon.lean`.

#![deny(unsafe_code)]

use hashbrown::HashTable;
use hashbrown::hash_table::Entry;
use lean_obj::{LArray, Obj as Object, Shared, Value as _};
use slean_base::buckets::Buckets;
use slean_base::hash::table::{FxBuildHasher, FxHashMap};
use slean_base::names::ANONYMOUS_HASH;
use slean_base::slots::Slots;
use slean_base::sync::{OnceLock, RwLock, RwLockReadGuard};
use std::hash::BuildHasher as _;

/// `Name.hash`, which a name has with it. What's no name gets that of `anonymous`: no name is the same as it
/// ([`lean_name_eq`]), so nobody finds it, whatever its hash.
pub(crate) fn name_hash(n: &Object) -> u64 {
    match n.ctor() {
        Some(c) if c.scalar_size() >= 8 => c.u64(0),
        _ => ANONYMOUS_HASH,
    }
}

lean_obj::import! {
    /// `Name.beq`: no name is the same as what's none.
    pub(crate) fn lean_name_eq(a: &Object, b: &Object) -> bool = "lean_name_eq";
}

/// Whether an import takes these two for one name. (One object is, whatever it is.)
pub(crate) fn is_same(a: &Object, b: &Object) -> bool {
    a.ptr_eq(b) || (name_hash(a) == name_hash(b) && lean_name_eq(a, b))
}

/// An array of names, by its number.
pub type Which = u32;

/// A name: which array it's in, and its place there.
type At = (Which, u32);

/// Of an import: which of its arrays, in its order, and a place there.
pub type Pos = (usize, usize);

/// Whose names an array has. A module's constants are in several, one for each level at which it's read, and an import reads it at one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Whose {
    /// A module's constants, by where its first part lies.
    Constants(usize),
    /// What its IR declares.
    Declarations(usize),
}

/// The same, and how many times the import had them up to this one: two of its modules can be one file, and are two all the same.
type Of = (Whose, u32);

/// An array of names that was entered.
struct Array {
    names: Shared<LArray<Object>>,
    of: Of,
    /// What says of each name in which bucket of a map it is ([`Buckets::short`]).
    hashes: Box<[u32]>,
}

type Arrays = Slots<OnceLock<Array>>;

fn array(arrays: &Arrays, which: Which) -> &Array {
    let its = arrays.get(which).and_then(OnceLock::get);
    its.unwrap_or_else(|| unreachable!("a number that was given"))
}

/// The names of modules that somebody imported.
#[derive(Default)]
pub struct Names {
    arrays: Arrays,
    known: RwLock<Known>,
}

#[derive(Default)]
struct Known {
    /// The arrays' numbers, by where each lies and whose names it has.
    numbers: FxHashMap<(usize, Of), Which>,
    /// Each name once, with [`Buckets::short`] of its hash.
    table: HashTable<(u32, Is)>,
    /// The names that are at several places.
    common: Vec<Common>,
    /// Which of those that several modules have are in an array.
    by_array: FxHashMap<Which, Vec<u32>>,
}

/// Where a name is.
#[derive(Clone, Copy)]
enum Is {
    There(At),
    /// At several places, by the number of what says them.
    Common(u32),
}

struct Common {
    /// In the order in which they were entered.
    places: Vec<At>,
    /// Whether an import can have two of them: they are in arrays of several modules, or in one array.
    in_one_import: bool,
}

/// Where the table has a name whose hash has this [`Buckets::short`].
fn place(hash: u32) -> u64 {
    FxBuildHasher.hash_one(hash)
}

/// The number of an array, a name in it or one that's at several places.
fn number(n: usize) -> u32 {
    u32::try_from(n).expect("fewer than 2^32 of a kind in one process")
}

/// Whether the name that is there is `n`.
fn is_it(arrays: &Arrays, common: &[Common], is: Is, n: &Object) -> bool {
    let (which, at) = match is {
        Is::There(at) => at,
        Is::Common(one) => common[one as usize].places[0],
    };
    is_same(&array(arrays, which).names.get().as_slice()[at as usize], n)
}

impl Known {
    /// Enters the names of an array, whose number is `which`.
    fn add(&mut self, arrays: &Arrays, which: Which) {
        let Known {
            table,
            common,
            by_array,
            ..
        } = self;
        let its = array(arrays, which);
        for (at, (n, hash)) in its.names.get().iter().zip(&its.hashes).enumerate() {
            let here = (which, number(at));
            let same = |(h, is): &(u32, Is)| h == hash && is_it(arrays, common, *is, n);
            let mut name = match table.entry(place(*hash), same, |(hash, _)| place(*hash)) {
                Entry::Vacant(free) => {
                    free.insert((*hash, Is::There(here)));
                    continue;
                }
                Entry::Occupied(name) => name,
            };
            let one = match name.get().1 {
                Is::Common(one) => one,
                Is::There(first) => {
                    let one = number(common.len());
                    common.push(Common {
                        places: vec![first],
                        in_one_import: false,
                    });
                    name.get_mut().1 = Is::Common(one);
                    one
                }
            };
            let its_places = &mut common[one as usize];
            let was = its_places.in_one_import;
            // (as long as no import can have two, all are in arrays of one module, one in each)
            let last = its_places.places.last().map(|(w, _)| *w);
            let one_module = array(arrays, its_places.places[0].0).of == its.of;
            its_places.places.push(here);
            if was {
                by_array.entry(which).or_default().push(one);
            } else if !one_module || last == Some(which) {
                its_places.in_one_import = true;
                for (w, _) in &its_places.places {
                    by_array.entry(*w).or_default().push(one);
                }
            }
        }
    }
}

impl Names {
    fn known(&self) -> RwLockReadGuard<'_, Known> {
        self.known.read().unwrap_or_else(|e| e.into_inner())
    }

    /// The numbers of an import's arrays of names, each of which is entered then, once for a process.
    pub fn enter(&self, arrays: &[(Whose, &LArray<Object>)]) -> Vec<Which> {
        let mut times: FxHashMap<Whose, u32> = FxHashMap::default();
        let of = |(whose, names): &(Whose, &LArray<Object>)| {
            let n = times.entry(*whose).or_default();
            *n += 1;
            (names.as_obj().addr(), (*whose, *n))
        };
        let of: Vec<(usize, Of)> = arrays.iter().map(of).collect();
        let numbers = |known: &Known| -> Option<Vec<Which>> {
            of.iter().map(|k| known.numbers.get(k).copied()).collect()
        };
        if let Some(all) = numbers(&self.known()) {
            return all;
        }
        let mut known = self.known.write().unwrap_or_else(|e| e.into_inner());
        // (what another import entered meanwhile is there)
        let new = of
            .iter()
            .zip(arrays)
            .filter(|(k, _)| !known.numbers.contains_key(k));
        let new: Vec<_> = new
            .map(|(k, (_, names))| (*k, Shared::new((*names).clone())))
            .collect();
        // (each name is read for its hash, which takes longer than all else)
        let hashes = slean_base::concurrency::par_map(new.len(), |i| {
            let names = new[i].1.get().iter();
            names
                .map(|n| Buckets::short(name_hash(n)))
                .collect::<Box<[u32]>>()
        });
        let more = hashes.iter().map(|h| h.len()).sum();
        known.table.reserve(more, |(hash, _)| place(*hash));
        for ((key, names), hashes) in new.into_iter().zip(hashes) {
            let which = number(known.numbers.len());
            let of = key.1;
            let new = self.arrays.slot(which).set(Array { names, of, hashes });
            assert!(new.is_ok(), "a number is given once");
            known.add(&self.arrays, which);
            known.numbers.insert(key, which);
        }
        numbers(&known).expect("each was entered")
    }

    /// What says of each name of this array in which bucket of a map it is.
    pub fn hashes(&self, which: Which) -> &[u32] {
        &array(&self.arrays, which).hashes
    }

    /// The names that are more than once among an import's: each place where one is, in the order of the import. Of each of its arrays only as many
    /// names count as `order` says.
    pub fn in_common(&self, order: &[(Which, usize)]) -> Vec<Vec<Pos>> {
        let known = self.known();
        let its = order.iter().filter_map(|(w, _)| known.by_array.get(w));
        let mut all: Vec<u32> = its.flatten().copied().collect();
        if all.is_empty() {
            return Vec::new();
        }
        // order: only so that each is there once
        all.sort_unstable();
        all.dedup();
        let places = Places::of(order);
        let of = |one: &u32| places.those(&known.common[*one as usize].places);
        all.iter().map(of).filter(|its| its.len() > 1).collect()
    }

    /// The first place where an import has the name `n`.
    pub fn first(&self, places: &Places, n: &Object) -> Option<Pos> {
        let known = self.known();
        let hash = Buckets::short(name_hash(n));
        let same = |(h, is): &(u32, Is)| *h == hash && is_it(&self.arrays, &known.common, *is, n);
        let its = match known.table.find(place(hash), same)?.1 {
            Is::There(at) => places.those(&[at]),
            Is::Common(one) => places.those(&known.common[one as usize].places),
        };
        its.first().copied()
    }
}

/// Where each array stands in an import, and how many of its names count.
pub struct Places(FxHashMap<Which, Pos>);

impl Places {
    pub fn of(order: &[(Which, usize)]) -> Places {
        let each = order.iter().enumerate();
        Places(
            each.map(|(place, (w, many))| (*w, (place, *many)))
                .collect(),
        )
    }

    /// Those that the import has, in its order.
    fn those(&self, all: &[At]) -> Vec<Pos> {
        let here = |(w, at): &At| {
            let (place, many) = *self.0.get(w)?;
            ((*at as usize) < many).then_some((place, *at as usize))
        };
        let mut its: Vec<Pos> = all.iter().filter_map(here).collect();
        // order: a place has one name
        its.sort_unstable();
        its
    }
}
