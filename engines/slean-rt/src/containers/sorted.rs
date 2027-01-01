//! A sorted array of entries that go by a name, searched as Lean's code searches it, also where the array itself isn't there (spec 017 FR59).

use super::name::{hash_of, quick_cmp};
use lean_obj::{Obj, Persistent, PersistentCell, Value as _};
use lean_types::init::prelude::Name;
use std::cmp::Ordering;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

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

/// What's known of an entry at its place in an array that isn't there: the hash of its name, since a search came by, and, since somebody asked for it, the name and the entry itself. Each of these is
/// put there once, by whichever thread comes first, and stays. So all are given the same object, whichever object they have the name in, and nobody writes a word there that others read once it's found:
/// a build of Mathlib asks 224 million times for one of 150,000 names, on all threads, and four in ten of these questions have the name in another object than the last one had it. (Of the
/// others no search needs the hash: with those of a whole array read at the first question, `import Mathlib` over a library's file takes 2.20 s for 1.98, Dec 30, 2026.)
#[derive(Default)]
pub struct Place {
    /// 0: nobody has read it, or it's 0.
    hash: AtomicU64,
    name: PersistentCell<Name>,
    entry: PersistentCell<Obj>,
}

impl Place {
    /// The hash of its name, which `read` gives where nobody has read it.
    #[inline]
    pub fn hash<E>(&self, read: impl FnOnce() -> Result<u64, E>) -> Result<u64, E> {
        match self.hash.load(Relaxed) {
            0 => {
                let hash = read()?;
                self.hash.store(hash, Relaxed);
                Ok(hash)
            }
            hash => Ok(hash),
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
            Some(its) => self.entry_at(its),
            None => its,
        }
    }

    /// [`Place::entry_is`] of one that may not be there until somebody reads it (spec 017 FR83): it isn't read here.
    pub fn entry_at(&self, its: Persistent<Obj>) -> Obj {
        self.entry.set(its).to_owned()
    }
}

/// Where the one named `name` is among `places`, as Lean's binary search finds it: by the hashes of their names, and where one is that of `name`, by the names: by the object, if that's there, or else as
/// `parts` says how the name at that place compares with `name`, and `read` its hash, where nobody has read that.
pub fn place_of<E>(
    places: &[Place],
    name: &Name,
    read: impl Fn(usize) -> Result<u64, E>,
    parts: impl Fn(usize) -> Result<Ordering, E>,
) -> Result<Option<usize>, E> {
    let hash = hash_of(name.as_obj());
    bin_search_at(places.len(), |at| {
        match places[at].hash(|| read(at))?.cmp(&hash) {
            Ordering::Equal => match places[at].name.get() {
                Some(its) => Ok(quick_cmp(its.get(), name)),
                None => parts(at),
            },
            o => Ok(o),
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_types::computed::{name_anonymous, name_str};
    use std::cell::Cell;

    /// spec 017 FR59: the hash of an entry's name is read where a search comes to it, once, and no other one. (One that is 0 is read each time, since 0 says that nobody has read it.) Whoever is
    /// asked for by the name that somebody has put there isn't asked of the file again.
    #[test]
    fn a_hash_is_read_where_a_search_comes_to_it() {
        let name = |i: usize| name_str(name_anonymous(), lean_obj::LString::new(&format!("n{i}")));
        let mut names: Vec<Name> = (0..100).map(name).collect();
        // order: by the hash, as Lean sorts a module's entries
        names.sort_by_key(|n| hash_of(n.as_obj()));
        let places: Vec<Place> = std::iter::repeat_with(Place::default)
            .take(names.len())
            .collect();
        let (reads, parts) = (Cell::new(0), Cell::new(0));
        let find = |name: &Name| {
            let read = |at: usize| {
                reads.set(reads.get() + 1);
                Ok::<_, ()>(hash_of(names[at].as_obj()))
            };
            let compared = |at: usize| {
                parts.set(parts.get() + 1);
                Ok(quick_cmp(&names[at], name))
            };
            place_of(&places, name, read, compared).unwrap()
        };
        assert_eq!(find(&names[70]), Some(70));
        // (a hundred are halved seven times at most)
        let first = reads.get();
        assert!((1..=7).contains(&first), "{first}");
        assert_eq!(
            (find(&names[70]), reads.get(), parts.get()),
            (Some(70), first, 2)
        );
        for (at, name) in names.iter().enumerate() {
            assert_eq!(find(name), Some(at));
        }
        assert_eq!(find(&name(100)), None);
        assert!(reads.get() <= names.len(), "{}", reads.get());
        names[70].as_obj().mark_persistent();
        places[70].name_is(&names[70]);
        let before = parts.get();
        assert_eq!(
            (find(&name_of(&names[70])), parts.get()),
            (Some(70), before)
        );
        let (zero, asked) = (Place::default(), Cell::new(0));
        for n in 1..=2 {
            let read = || {
                asked.set(asked.get() + 1);
                Ok::<_, ()>(0)
            };
            assert_eq!((zero.hash(read), asked.get()), (Ok(0), n));
        }
        assert_eq!(zero.hash(|| Err(7)), Err(7));
        assert_eq!(zero.hash(|| Ok::<_, ()>(5)), Ok(5));
        assert_eq!(zero.hash(|| Err(7)), Ok(5));
    }

    /// The same name as another object.
    fn name_of(n: &Name) -> Name {
        lean_types::names::object(&lean_types::names::kept(n))
    }
}
