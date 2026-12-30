//! A sorted array of entries that go by a name, searched as Lean's code searches it, also where the array itself isn't there (spec 017 FR59).

use super::name::{hash_of, quick_cmp};
use lean_obj::{Obj, Persistent, PersistentCell, Value as _};
use lean_types::init::prelude::Name;
use std::cmp::Ordering;

/// The steps of `Array.binSearchAux` over `n` sorted elements, `order` saying how the element at a place compares with
/// the one looked for: the place of the one that it finds. Every search of a module's sorted entries takes these steps:
/// where a module has two entries of one name, as after a function was compiled again with other code, Lean finds the
/// one that they come to first, which is neither always the first of the two nor always the last.
pub fn bin_search_at<E>(
    n: usize,
    mut order: impl FnMut(usize) -> Result<std::cmp::Ordering, E>,
) -> Result<Option<usize>, E> {
    use std::cmp::Ordering::{Equal, Greater, Less};
    let Some(mut hi) = n.checked_sub(1) else {
        return Ok(None);
    };
    let mut lo = 0;
    loop {
        let m = (lo + hi) / 2;
        match order(m)? {
            Less if m < hi => lo = m + 1,
            Greater if m > lo => hi = m - 1,
            Equal => return Ok(Some(m)),
            _ => return Ok(None),
        }
    }
}

/// What's known of an entry at its place in an array that isn't there: the hash of its name, and, since somebody asked for it, the name and the entry itself. Each of these two is put there once, by
/// whichever thread comes first, and stays. So all are given the same object, whichever object they have the name in, and nobody writes a word there that others read once it's found: a build of Mathlib
/// asks 224 million times for one of 150,000 names, on all threads, and four in ten of these questions have the name in another object than the last one had it.
pub struct Place {
    pub hash: u64,
    name: PersistentCell<Name>,
    entry: PersistentCell<Obj>,
}

impl Place {
    /// One of an entry whose name has the hash `hash`.
    pub fn new(hash: u64) -> Place {
        Place {
            hash,
            name: Default::default(),
            entry: Default::default(),
        }
    }

    pub fn has_name(&self) -> bool {
        self.name.get().is_some()
    }

    /// Its name, unless that's there: an object that's never freed.
    pub fn name_is(&self, its: &Name) {
        if let Some(its) = Persistent::of(its) {
            self.name.set(its);
        }
    }

    pub fn entry(&self) -> Option<Obj> {
        self.entry.get().map(|its| its.to_owned())
    }

    /// The entry, unless that's there: an object that's never freed, and that nobody can write into any more (spec 003 FR33). The one that's there now.
    pub fn entry_is(&self, its: Obj) -> Obj {
        match Persistent::of(&its) {
            Some(its) => self.entry.set(its).to_owned(),
            None => its,
        }
    }
}

/// Where the one named `name` is among `places`, as Lean's binary search finds it: by the hashes of their names, and where one is that of `name`, by the names: by the object, if that's there, or else as
/// `parts` says how the name at that place compares with `name`.
pub fn place_of<E>(
    places: &[Place],
    name: &Name,
    parts: impl Fn(usize) -> Result<Ordering, E>,
) -> Result<Option<usize>, E> {
    let hash = hash_of(name.as_obj());
    bin_search_at(places.len(), |at| match places[at].hash.cmp(&hash) {
        Ordering::Equal => match places[at].name.get() {
            Some(its) => Ok(quick_cmp(its.get(), name)),
            None => parts(at),
        },
        o => Ok(o),
    })
}
