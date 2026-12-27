//! Tables whose copies share every part that neither side has changed since (spec 027 FR26).
//!
//! `grind` keeps the goal that each of its steps began with, copies it for each case, and changes a few of its thousands of
//! nodes in between. Lean's goal is made of persistent maps, which share the rest by themselves. Here a table is a list of
//! parts behind an [`Arc`]: a copy takes the list, and the first change to a part that somebody else has copies that part.

use slean_base::hash::table::{FxBuildHasher, FxHashMap};
use slean_base::sync::Arc;
use smallvec::SmallVec;
use std::hash::{BuildHasher as _, Hash};
use std::ops::{Index, IndexMut};

/// `x` for all copies of a goal at once. (What a goal holds goes to another thread as a whole, its objects made ready for that first:
/// `ManagedValue::visit_objs`. So `x` may be one that Rust's types keep on a thread.)
pub fn shared<T>(x: T) -> Arc<T> {
    Arc::new(x)
}

/// How many entries of a list are in one part.
const PAGE: usize = 32;

type Page<T> = SmallVec<[T; PAGE]>;

/// A list that grows at its end.
#[derive(Clone, Debug)]
pub struct Pages<T> {
    pages: Vec<Arc<Page<T>>>,
    len: usize,
}

impl<T> Default for Pages<T> {
    fn default() -> Self {
        let pages = Vec::new();
        Pages { pages, len: 0 }
    }
}

impl<T> Pages<T> {
    /// How many entries it has.
    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether it has none.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The entries, in order.
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &T> {
        self.pages.iter().flat_map(|p| p.iter())
    }

    /// The entries from the `first` on.
    pub fn iter_from(&self, first: usize) -> impl Iterator<Item = &T> {
        let pages = self.pages.iter().skip(first / PAGE);
        pages.flat_map(|p| p.iter()).skip(first % PAGE)
    }
}

impl<T: Clone> Pages<T> {
    /// Adds `x` at the end.
    pub fn push(&mut self, x: T) {
        match self.pages.last_mut() {
            Some(last) if !self.len.is_multiple_of(PAGE) => Arc::make_mut(last).push(x),
            _ => {
                let mut page = Page::new();
                page.push(x);
                self.pages.push(Arc::new(page));
            }
        }
        self.len += 1;
    }

    /// `f` on each entry of which `is_meant` holds.
    pub fn change(&mut self, is_meant: impl Fn(&T) -> bool, mut f: impl FnMut(&mut T)) {
        for page in &mut self.pages {
            if page.iter().any(&is_meant) {
                let page = Arc::make_mut(page).iter_mut();
                page.filter(|x| is_meant(x)).for_each(&mut f);
            }
        }
    }
}

impl<T> Index<usize> for Pages<T> {
    type Output = T;
    #[inline]
    fn index(&self, i: usize) -> &T {
        &self.pages[i / PAGE][i % PAGE]
    }
}

impl<T: Clone> IndexMut<usize> for Pages<T> {
    #[inline]
    fn index_mut(&mut self, i: usize) -> &mut T {
        &mut Arc::make_mut(&mut self.pages[i / PAGE])[i % PAGE]
    }
}

/// How many entries of [`Runs`] are in one part, but for a list that has more.
const RUNS: usize = 256;

/// Lists that never change, one after another.
#[derive(Clone, Debug)]
pub struct Runs<T> {
    pages: Vec<Arc<Vec<T>>>,
}

impl<T> Default for Runs<T> {
    fn default() -> Self {
        Runs { pages: Vec::new() }
    }
}

impl<T: Clone> Runs<T> {
    /// Adds `xs`: where it begins.
    pub fn push(&mut self, xs: &[T]) -> u32 {
        let has_room = |p: &Arc<Vec<T>>| p.len() + xs.len() <= RUNS;
        if !self.pages.last().is_some_and(has_room) {
            let page = Vec::with_capacity(xs.len());
            self.pages.push(Arc::new(page));
        }
        let page = self.pages.len() - 1;
        let last = Arc::make_mut(&mut self.pages[page]);
        // (An empty list may begin where the part ends, which isn't the next part's begin: one place less is a place in it.)
        let at = page * RUNS + last.len().min(RUNS - 1);
        last.extend_from_slice(xs);
        u32::try_from(at).expect("fewer than 2^32 entries")
    }

    /// The `n` entries that begin at `at`.
    #[inline]
    pub fn get(&self, at: u32, n: usize) -> &[T] {
        if n == 0 {
            return &[];
        }
        let (page, at) = (at as usize / RUNS, at as usize % RUNS);
        &self.pages[page][at..at + n]
    }
}

/// How many entries of a [`Table`] are in one part, on average, before there are twice as many parts.
const FULL: usize = 32;

/// A map.
#[derive(Clone, Debug)]
pub struct Table<K, V> {
    /// A power of two of them, or none; a key is in the one that its hash says.
    parts: Vec<Arc<FxHashMap<K, V>>>,
    len: usize,
}

impl<K, V> Default for Table<K, V> {
    fn default() -> Self {
        let parts = Vec::new();
        Table { parts, len: 0 }
    }
}

impl<K: Eq + Hash, V> Table<K, V> {
    /// Which part has `k`, if there are any. (By other bits of the hash than the part itself goes by.)
    #[inline]
    fn part_of(&self, k: &K) -> usize {
        let h = FxBuildHasher.hash_one(k);
        (h >> 32) as usize & self.parts.len().wrapping_sub(1)
    }

    /// The value of `k`.
    #[inline]
    pub fn get(&self, k: &K) -> Option<&V> {
        self.parts.get(self.part_of(k))?.get(k)
    }

    /// Whether it has `k`.
    #[inline]
    pub fn contains_key(&self, k: &K) -> bool {
        self.get(k).is_some()
    }

    /// How many entries it has.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether it has none.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The entries, in no order.
    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.parts.iter().flat_map(|p| p.iter())
    }

    /// The keys, in no order.
    pub fn keys(&self) -> impl Iterator<Item = &K> {
        self.iter().map(|(k, _)| k)
    }

    /// The values, in no order.
    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.iter().map(|(_, v)| v)
    }
}

impl<K: Eq + Hash + Clone, V: Clone> Table<K, V> {
    /// The part that has `k` or will have it, for one more entry.
    fn part_for(&mut self, k: &K) -> &mut FxHashMap<K, V> {
        if self.len == self.parts.len() * FULL {
            let n = (2 * self.parts.len()).max(1);
            let all = std::mem::take(&mut self.parts);
            self.parts.resize_with(n, Arc::default);
            for (k, v) in all.into_iter().flat_map(Arc::unwrap_or_clone) {
                let i = self.part_of(&k);
                let part = Arc::get_mut(&mut self.parts[i]).expect("a new part");
                part.insert(k, v);
            }
        }
        let i = self.part_of(k);
        Arc::make_mut(&mut self.parts[i])
    }

    /// The value of `k`, to change.
    pub fn get_mut(&mut self, k: &K) -> Option<&mut V> {
        if !self.contains_key(k) {
            return None;
        }
        let i = self.part_of(k);
        Arc::make_mut(&mut self.parts[i]).get_mut(k)
    }

    /// The value of `k`, to change: what `new` makes if it has none.
    pub fn or_insert_with(&mut self, k: K, new: impl FnOnce() -> V) -> &mut V {
        if !self.contains_key(&k) {
            self.part_for(&k);
            self.len += 1;
        }
        let i = self.part_of(&k);
        Arc::make_mut(&mut self.parts[i])
            .entry(k)
            .or_insert_with(new)
    }

    /// Gives `k` the value `v`: the one it had.
    pub fn insert(&mut self, k: K, v: V) -> Option<V> {
        let old = self.part_for(&k).insert(k, v);
        self.len += usize::from(old.is_none());
        old
    }

    /// Takes `k` out, with its value.
    pub fn remove(&mut self, k: &K) -> Option<V> {
        if !self.contains_key(k) {
            return None;
        }
        self.len -= 1;
        let i = self.part_of(k);
        Arc::make_mut(&mut self.parts[i]).remove(k)
    }

    /// `f` on each value of which `is_meant` holds.
    pub fn change(&mut self, is_meant: impl Fn(&V) -> bool, mut f: impl FnMut(&mut V)) {
        for part in &mut self.parts {
            if part.values().any(&is_meant) {
                let part = Arc::make_mut(part).values_mut();
                part.filter(|v| is_meant(v)).for_each(&mut f);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The next of numbers that look like chance.
    fn next(n: &mut u64) -> usize {
        *n = n
            .wrapping_mul(0x5851_f42d_4c95_7f2d)
            .wrapping_add(0x1405_7b7e_f767_814f);
        (*n >> 33) as usize
    }

    /// spec 027 FR26: a list and its copies, each changed on its own, are what as many `Vec`s are.
    #[test]
    fn copies_of_a_list_go_their_own_ways() {
        let mut n = 1;
        let mut all: Vec<(Pages<u32>, Vec<u32>)> = vec![Default::default()];
        for step in 0..4000 {
            let i = next(&mut n) % all.len();
            let x = next(&mut n) as u32 % 50;
            let what = next(&mut n) % 8;
            if what == 0 {
                let copy = all[i].clone();
                match all.len() {
                    12 => all[i % 11 + 1] = copy,
                    _ => all.push(copy),
                }
                continue;
            }
            let (a, b) = &mut all[i];
            match what {
                1 => {
                    a.change(|y| *y == x, |y| *y += 50);
                    b.iter_mut().filter(|y| **y == x).for_each(|y| *y += 50);
                }
                2 | 3 if !b.is_empty() => {
                    let at = next(&mut n) % b.len();
                    a[at] = x;
                    b[at] = x;
                }
                _ => {
                    a.push(x);
                    b.push(x);
                }
            }
            if step % 50 == 0 {
                for (a, b) in &all {
                    assert!(a.iter().eq(b.iter()) && a.len() == b.len());
                    let from = next(&mut n) % (b.len() + 1);
                    assert!(a.iter_from(from).eq(&b[from..]));
                    assert!((0..b.len()).all(|i| a[i] == b[i]));
                }
            }
        }
    }

    /// spec 027 FR26: a map and its copies, each changed on its own, are what as many `HashMap`s are.
    #[test]
    fn copies_of_a_map_go_their_own_ways() {
        let mut n = 7;
        let mut all: Vec<(Table<u64, u32>, FxHashMap<u64, u32>)> = vec![Default::default()];
        for step in 0..20_000 {
            let i = next(&mut n) % all.len();
            let k = next(&mut n) as u64 % 3000;
            let x = next(&mut n) as u32 % 50;
            let what = next(&mut n) % 200;
            if what == 0 {
                let copy = all[i].clone();
                match all.len() {
                    8 => all[i % 7 + 1] = copy,
                    _ => all.push(copy),
                }
                continue;
            }
            let (a, b) = &mut all[i];
            match what % 10 {
                0 => {
                    a.change(|y| *y == x, |y| *y += 50);
                    b.values_mut().filter(|y| **y == x).for_each(|y| *y += 50);
                }
                1 | 2 => assert_eq!(a.remove(&k), b.remove(&k)),
                3 => {
                    *a.or_insert_with(k, || x) += 1;
                    *b.entry(k).or_insert(x) += 1;
                }
                4 => assert_eq!(a.get_mut(&k), b.get_mut(&k)),
                _ => assert_eq!(a.insert(k, x), b.insert(k, x)),
            }
            if step % 200 == 0 {
                for (a, b) in &all {
                    let mut seen: Vec<_> = a.iter().map(|(k, v)| (*k, *v)).collect();
                    let mut meant: Vec<_> = b.iter().map(|(k, v)| (*k, *v)).collect();
                    (seen.sort_unstable(), meant.sort_unstable());
                    assert_eq!(seen, meant);
                    assert_eq!((a.len(), a.is_empty()), (b.len(), b.is_empty()));
                    assert!((0..3000).all(|k| a.get(&k) == b.get(&k)));
                }
            }
        }
    }

    /// spec 027 FR26: lists of each length, one longer than a part and empty ones between them, are read as they were written,
    /// by a copy too.
    #[test]
    fn lists_of_any_length_stand_beside_one_another() {
        let mut runs = Runs::default();
        let mut meant = Vec::new();
        let lengths = [
            0,
            1,
            5,
            RUNS - 6,
            0,
            3,
            RUNS,
            0,
            2 * RUNS + 1,
            0,
            0,
            1,
            RUNS - 1,
            7,
        ];
        for (i, n) in lengths.into_iter().cycle().take(100).enumerate() {
            let xs: Vec<usize> = (0..n).map(|k| i * 1000 + k).collect();
            meant.push((runs.push(&xs), xs));
        }
        let copy = runs.clone();
        runs.push(&[1, 2, 3]);
        for (at, xs) in &meant {
            assert_eq!(runs.get(*at, xs.len()), xs);
            assert_eq!(copy.get(*at, xs.len()), xs);
        }
    }

    /// spec 027 FR26: a copy costs its list of parts, and a change to it one part.
    #[test]
    fn a_change_to_a_copy_copies_one_part() {
        let mut list = Pages::default();
        let mut map = Table::default();
        for i in 0..10_000u64 {
            list.push(i);
            map.insert(i, i);
        }
        let (mut list2, mut map2) = (list.clone(), map.clone());
        list2[5000] = 1;
        list2.push(1);
        map2.insert(5000, 1);
        map2.remove(&7);
        let shared = list.pages.iter().zip(&list2.pages);
        let own = shared.filter(|(a, b)| !Arc::ptr_eq(a, b)).count();
        assert!(own <= 2, "{own} pages");
        let shared = map.parts.iter().zip(&map2.parts);
        let own = shared.filter(|(a, b)| !Arc::ptr_eq(a, b)).count();
        assert!(
            (1..=2).contains(&own) && map.parts.len() > 100,
            "{own} parts"
        );
        assert_eq!((list[5000], map.get(&7)), (5000, Some(&7)));
    }
}
