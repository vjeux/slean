//! [`EqvMemo`]: the `Expr.eqv` classes of a store's terms.

use crate::ids::ExprId;
use hashbrown::HashTable;
use hashbrown::hash_table::Entry;

/// The `Expr.eqv` class found for each term (the term with every binder anonymous and default:
/// slean-meta-arena's `eqv_key`, the keys of the `isDefEq` caches and of type class resolution's
/// tables), by term. A pure function of the store's terms, kept for their lifetime (a
/// [`crate::Local`] overlay's, cleared with them): the same terms are keyed question after
/// question.
const PAIR_SLOTS: usize = 4096;

#[inline]
fn pair_slot(x: u32, y: u32) -> usize {
    let h = u64::from(x)
        .wrapping_mul(0x9e37_79b9_7f4a_7c15)
        .wrapping_add(u64::from(y).wrapping_mul(0xbf58_476d_1ce4_e5b9));
    ((h ^ (h >> 32)) as usize) & (PAIR_SLOTS - 1)
}

/// The `Expr.eqv` classes recorded on one store or overlay ([`Local::eqv_memo`]).
#[derive(Default)]
pub struct EqvMemo {
    /// (term, class), raw ids.
    table: HashTable<(u32, u32)>,
    /// Direct-mapped symmetric cache of structural `Expr.eqv(a, b)` results for multi-node DAGs:
    /// `(min_id, max_id, tag)` where `tag == 0` is empty, `1` is `false`, `2` is `true`. Lazily
    /// allocated on first `insert_pair` and cleared alongside `table` when local terms reset.
    pairs: Vec<(u32, u32, u8)>,
}

#[inline]
fn hash(e: u32) -> u64 {
    u64::from(e).wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

impl EqvMemo {
    /// The class found for `e`, if any.
    #[inline]
    pub fn get(&self, e: ExprId) -> Option<ExprId> {
        self.table
            .find(hash(e.0), |&(k, _)| k == e.0)
            .map(|&(_, r)| ExprId(r))
    }

    /// Records `r` as `e`'s class.
    #[inline]
    pub fn insert(&mut self, e: ExprId, r: ExprId) {
        match self
            .table
            .entry(hash(e.0), |&(k, _)| k == e.0, |&(k, _)| hash(k))
        {
            Entry::Occupied(mut o) => o.get_mut().1 = r.0,
            Entry::Vacant(v) => {
                v.insert((e.0, r.0));
            }
        }
    }

    /// The number of terms whose class is recorded.
    pub fn len(&self) -> usize {
        self.table.len()
    }

    /// Whether no class is recorded.
    pub fn is_empty(&self) -> bool {
        self.table.is_empty()
    }

    /// Looks up a cached symmetric `Expr.eqv(a, b)` result.
    #[inline]
    pub fn get_pair(&self, a: ExprId, b: ExprId) -> Option<bool> {
        if self.pairs.is_empty() {
            return None;
        }
        let (x, y) = if a.0 < b.0 { (a.0, b.0) } else { (b.0, a.0) };
        let (kx, ky, tag) = self.pairs[pair_slot(x, y)];
        (tag != 0 && kx == x && ky == y).then_some(tag == 2)
    }

    /// Records the exact `Expr.eqv(a, b)` verdict in the direct-mapped symmetric cache.
    #[inline]
    pub fn insert_pair(&mut self, a: ExprId, b: ExprId, eq: bool) {
        if self.pairs.is_empty() {
            self.pairs = vec![(0, 0, 0); PAIR_SLOTS];
        }
        let (x, y) = if a.0 < b.0 { (a.0, b.0) } else { (b.0, a.0) };
        self.pairs[pair_slot(x, y)] = (x, y, if eq { 2 } else { 1 });
    }

    /// Forgets every class (the store's terms went).
    pub fn clear(&mut self) {
        self.table.clear();
        if !self.pairs.is_empty() {
            self.pairs.fill((0, 0, 0));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 027 FR20: `EqvMemo` pair cache is symmetric, exact for both `true` and `false`, and
    /// clears completely when local terms are reset.
    #[test]
    fn eqv_pair_cache_is_symmetric_and_clears() {
        let mut m = EqvMemo::default();
        let (a, b, c) = (ExprId(10), ExprId(42), ExprId(99));
        assert_eq!(m.get_pair(a, b), None);
        m.insert_pair(a, b, true);
        assert_eq!(m.get_pair(a, b), Some(true));
        assert_eq!(m.get_pair(b, a), Some(true));
        m.insert_pair(c, a, false);
        assert_eq!(m.get_pair(a, c), Some(false));
        assert_eq!(m.get_pair(c, a), Some(false));
        m.clear();
        assert_eq!(m.get_pair(a, b), None);
        assert_eq!(m.get_pair(a, c), None);
    }
}
