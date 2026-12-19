//! [`SubstMemo`]: the substitutions a store keeps the results of.

use crate::hash::{fmix64, fold};
use crate::ids::ExprId;
use hashbrown::HashTable;

/// Substitutions done on a store's terms, kept for the lifetime of the store's terms: a term's
/// universe parameters replaced by levels (`instantiate_lparams`, under one of the rules levels
/// are rebuilt by) and its loose bound variables by terms (`instantiate_rev`). A constant's type
/// or value is instantiated at the same levels again and again (three calls in four in Mathlib's
/// `Module.FinitePresentation`), and the same body at the same arguments (three calls in four
/// too), each time rebuilding and interning every node that mentions what is replaced.
#[derive(Default)]
pub struct SubstMemo {
    table: HashTable<Entry>,
    /// Every entry's key, one after the other: the term, the substitution's tag, the length of
    /// `a`, `a` and `b` (raw ids).
    keys: Vec<u32>,
}

/// The substitution a [`SubstMemo`] entry is for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Subst {
    /// Universe parameters by levels, under the kernel's rules (`false`) or Meta's level rules at
    /// the kernel's (`true`).
    LParams(bool),
    /// Universe parameters by levels under Meta's `Expr.instantiateLevelParams`.
    MetaLParams,
    /// Loose bound variables by terms (`instantiate_rev`).
    Rev,
}

impl Subst {
    fn tag(self) -> u32 {
        match self {
            Subst::LParams(false) => 0,
            Subst::LParams(true) => 1,
            Subst::MetaLParams => 2,
            Subst::Rev => 3,
        }
    }
}

struct Entry {
    /// [`key_hash`].
    hash: u32,
    /// Where the key is in [`SubstMemo::keys`].
    start: u32,
    len: u32,
    result: ExprId,
}

/// A key's 32 hash bits: each of its ids folded in, its parts' lengths between them, and the
/// whole spread once at the end.
fn key_hash(e: ExprId, tag: u32, a: &[u32], b: &[u32]) -> u32 {
    let mut h = fold(
        fold(0x6c70_6d65_6d6f_0001, u64::from(e.raw())),
        u64::from(tag),
    );
    for &x in a {
        h = fold(h, u64::from(x));
    }
    h = fold(h, a.len() as u64);
    for &x in b {
        h = fold(h, u64::from(x));
    }
    let h = fmix64(h);
    (h ^ (h >> 32)) as u32
}

/// The table hash of 32 hash bits, spread over 64 bits (a table takes its buckets from the low
/// bits and its tags from the high ones).
#[inline(always)]
fn spread(h: u32) -> u64 {
    u64::from(h).wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

fn key_eq(k: &[u32], e: ExprId, tag: u32, a: &[u32], b: &[u32]) -> bool {
    let n = a.len();
    k.len() == 3 + n + b.len()
        && k[0] == e.raw()
        && k[1] == tag
        && k[2] as usize == n
        && k[3..3 + n] == *a
        && k[3 + n..] == *b
}

impl SubstMemo {
    /// The result of substitution `s` in `e` (its parts `a` and `b`: parameters and levels, or
    /// the terms and nothing), if kept.
    pub fn get(&self, e: ExprId, s: Subst, a: &[u32], b: &[u32]) -> Option<ExprId> {
        let tag = s.tag();
        let h = key_hash(e, tag, a, b);
        let keys = &self.keys;
        self.table
            .find(spread(h), |x| {
                x.hash == h
                    && key_eq(
                        &keys[x.start as usize..(x.start + x.len) as usize],
                        e,
                        tag,
                        a,
                        b,
                    )
            })
            .map(|x| x.result)
    }

    /// Keeps `result` as substitution `s` in `e` (its parts `a` and `b`).
    pub fn insert(&mut self, e: ExprId, s: Subst, a: &[u32], b: &[u32], result: ExprId) {
        let tag = s.tag();
        let hash = key_hash(e, tag, a, b);
        let start = self.keys.len() as u32;
        self.keys.extend([e.raw(), tag, a.len() as u32]);
        self.keys.extend_from_slice(a);
        self.keys.extend_from_slice(b);
        let len = self.keys.len() as u32 - start;
        self.table.insert_unique(
            spread(hash),
            Entry {
                hash,
                start,
                len,
                result,
            },
            |x| spread(x.hash),
        );
    }

    /// Forgets every result (the store's terms are dropped).
    pub fn clear(&mut self) {
        self.table.clear();
        self.keys.clear();
    }

    /// The number of results kept.
    pub fn len(&self) -> usize {
        self.table.len()
    }

    /// Whether no result is kept.
    pub fn is_empty(&self) -> bool {
        self.table.is_empty()
    }
}
