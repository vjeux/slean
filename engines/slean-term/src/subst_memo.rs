//! [`SubstMemo`]: the substitutions a store keeps the results of.

use crate::hash::hash2;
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
    hash: u64,
    /// The term, the substitution's tag, the length of `a`, `a` and `b` (raw ids).
    key: Box<[u32]>,
    result: ExprId,
}

fn key_hash(e: ExprId, tag: u32, a: &[u32], b: &[u32]) -> u64 {
    let mut h = hash2(0x6c70_6d65_6d6f_0001, u64::from(e.raw()), u64::from(tag));
    for &x in a {
        h = hash2(h, u64::from(x), 1);
    }
    for &x in b {
        h = hash2(h, u64::from(x), 2);
    }
    h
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
        self.table
            .find(h, |x| x.hash == h && key_eq(&x.key, e, tag, a, b))
            .map(|x| x.result)
    }

    /// Keeps `result` as substitution `s` in `e` (its parts `a` and `b`).
    pub fn insert(&mut self, e: ExprId, s: Subst, a: &[u32], b: &[u32], result: ExprId) {
        let tag = s.tag();
        let hash = key_hash(e, tag, a, b);
        let mut key = Vec::with_capacity(3 + a.len() + b.len());
        key.extend([e.raw(), tag, a.len() as u32]);
        key.extend_from_slice(a);
        key.extend_from_slice(b);
        self.table.insert_unique(
            hash,
            Entry {
                hash,
                key: key.into_boxed_slice(),
                result,
            },
            |x| x.hash,
        );
    }

    /// Forgets every result (the store's terms are dropped).
    pub fn clear(&mut self) {
        self.table.clear();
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
