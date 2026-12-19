//! [`LParamsMemo`]: the universe-parameter substitutions a store keeps the results of.

use crate::hash::hash2;
use crate::ids::{ExprId, LevelId, NameId};
use hashbrown::HashTable;

/// Universe-parameter substitutions done on a store's terms (`instantiate_lparams` of a term at
/// its parameters' levels, under one of the rules levels are rebuilt by), kept for the lifetime
/// of the store's terms: a constant's type or value is instantiated at the same levels again and
/// again (three calls in four in Mathlib's `Module.FinitePresentation`), each time rebuilding and
/// interning every node that mentions a parameter.
#[derive(Default)]
pub struct LParamsMemo {
    table: HashTable<Entry>,
}

struct Entry {
    hash: u64,
    /// The term, the rules, the number of parameters, the parameters and the levels.
    key: Box<[u32]>,
    result: ExprId,
}

fn key_hash(e: ExprId, ps: &[NameId], ls: &[LevelId], rules: u32) -> u64 {
    let mut h = hash2(0x6c70_6d65_6d6f_0001, u64::from(e.raw()), u64::from(rules));
    for p in ps {
        h = hash2(h, u64::from(p.raw()), 1);
    }
    for l in ls {
        h = hash2(h, u64::from(l.raw()), 2);
    }
    h
}

fn key_eq(k: &[u32], e: ExprId, ps: &[NameId], ls: &[LevelId], rules: u32) -> bool {
    let n = ps.len();
    k.len() == 3 + n + ls.len()
        && k[0] == e.raw()
        && k[1] == rules
        && k[2] as usize == n
        && k[3..3 + n].iter().zip(ps).all(|(&a, p)| a == p.raw())
        && k[3 + n..].iter().zip(ls).all(|(&a, l)| a == l.raw())
}

impl LParamsMemo {
    /// The result of substituting `ls` for `ps` in `e` under `rules`, if kept.
    pub fn get(&self, e: ExprId, ps: &[NameId], ls: &[LevelId], rules: u32) -> Option<ExprId> {
        let h = key_hash(e, ps, ls, rules);
        self.table
            .find(h, |x| x.hash == h && key_eq(&x.key, e, ps, ls, rules))
            .map(|x| x.result)
    }

    /// Keeps `result` as the substitution of `ls` for `ps` in `e` under `rules`.
    pub fn insert(&mut self, e: ExprId, ps: &[NameId], ls: &[LevelId], rules: u32, result: ExprId) {
        let hash = key_hash(e, ps, ls, rules);
        let mut key = Vec::with_capacity(3 + ps.len() + ls.len());
        key.extend([e.raw(), rules, ps.len() as u32]);
        key.extend(ps.iter().map(|p| p.raw()));
        key.extend(ls.iter().map(|l| l.raw()));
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
