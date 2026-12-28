//! `Std.HashMap` with its entries in Lean's order (Lean v4.36.0's `src/Std/Data/DHashMap/Internal/{Index,Defs}.lean`), for a map whose order
//! somebody can see: which variable `omega` eliminates first, or which `let` of a proof by `grind` is `s_1`.

use slean_base::buckets::Buckets;
use slean_base::hash::mix_hash;
use slean_base::number::{Integer, Natural};

/// A key, with the hash that Lean's `Hashable` instance of its type gives.
pub trait Key: PartialEq {
    /// `hash k`
    fn hash(&self) -> u64;
}

impl Key for Natural {
    /// `instHashableNat`: its lowest 64 bits.
    fn hash(&self) -> u64 {
        self.low_u64()
    }
}

impl<A: Key, B: Key> Key for (A, B) {
    /// `instHashableProd`
    fn hash(&self) -> u64 {
        mix_hash(self.0.hash(), self.1.hash())
    }
}

/// The hash of a constructor's application: `mixHash` from the constructor's number on, over the hashes of its fields.
pub fn hash_of(ctor: u64, fields: impl IntoIterator<Item = u64>) -> u64 {
    fields.into_iter().fold(ctor, mix_hash)
}

/// `hash (n : Int)`: twice a natural number, and `2 * n + 1` for `-n - 1`.
pub fn hash_int(x: &Integer) -> u64 {
    let twice = x.magnitude().low_u64().wrapping_mul(2);
    match x.is_below_zero() {
        true => twice.wrapping_sub(1),
        false => twice,
    }
}

/// The end of a bucket's entries.
const END: u32 = u32::MAX;

/// The map. Nothing leaves it.
#[derive(Clone, Debug)]
pub struct Map<K, V> {
    /// The first entry of each bucket.
    heads: Vec<u32>,
    /// The next in its bucket, the hash, the key and the value.
    entries: Vec<(u32, u64, K, V)>,
}

impl<K, V> Default for Map<K, V> {
    fn default() -> Self {
        Map {
            heads: vec![END; Buckets::DEFAULT.count()],
            entries: Vec::new(),
        }
    }
}

impl<K: Key, V> Map<K, V> {
    fn buckets(&self) -> Buckets {
        Buckets::of(self.heads.len())
    }

    fn find(&self, h: u64, k: &K) -> Option<usize> {
        let mut i = self.heads[self.buckets().index(h)];
        while i != END {
            let e = &self.entries[i as usize];
            if e.1 == h && e.2 == *k {
                return Some(i as usize);
            }
            i = e.0;
        }
        None
    }

    /// `isEmpty`
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// The value of `k`.
    pub fn get(&self, k: &K) -> Option<&V> {
        self.find(k.hash(), k).map(|i| &self.entries[i].3)
    }

    /// The value of `k`, which is `new()` where it has none yet.
    pub fn get_or_insert_with(&mut self, k: K, new: impl FnOnce() -> V) -> &V {
        let h = k.hash();
        let i = match self.find(h, &k) {
            Some(i) => i,
            None => {
                self.add(h, k, new());
                self.entries.len() - 1
            }
        };
        &self.entries[i].3
    }

    /// An entry that's there gets the new value in its place; another comes first in its bucket.
    pub fn insert(&mut self, k: K, v: V) {
        let h = k.hash();
        match self.find(h, &k) {
            Some(i) => (self.entries[i].2, self.entries[i].3) = (k, v),
            None => self.add(h, k, v),
        }
    }

    /// A key that isn't there yet.
    fn add(&mut self, h: u64, k: K, v: V) {
        let i = u32::try_from(self.entries.len()).expect("fewer than 2^32 entries");
        let b = self.buckets().index(h);
        let next = std::mem::replace(&mut self.heads[b], i);
        self.entries.push((next, h, k, v));
        if !self.buckets().hold(self.entries.len()) {
            self.expand();
        }
    }

    /// `expand`: the old buckets in order, each from its first entry, which comes first in its new one until the next does.
    fn expand(&mut self) {
        let buckets = self.buckets().doubled();
        let old = std::mem::replace(&mut self.heads, vec![END; buckets.count()]);
        for mut i in old {
            while i != END {
                let e = &mut self.entries[i as usize];
                let head = &mut self.heads[buckets.index(e.1)];
                let next = std::mem::replace(&mut e.0, *head);
                *head = i;
                i = next;
            }
        }
    }

    /// The entries that came in after the first `n`, in that order.
    pub fn since(&self, n: usize) -> impl Iterator<Item = (&K, &V)> {
        self.entries.iter().skip(n).map(|e| (&e.2, &e.3))
    }

    /// The entries as `fold`, `toList` and `for` give them: by buckets, each from its first.
    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        let next = |i: &u32| Some(self.entries[*i as usize].0).filter(|i| *i != END);
        self.heads
            .iter()
            .filter(|i| **i != END)
            .flat_map(move |i| std::iter::successors(Some(*i), next))
            .map(|i| {
                let e = &self.entries[i as usize];
                (&e.2, &e.3)
            })
    }
}
