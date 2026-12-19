//! [`EqvMemo`]: the `Expr.eqv` classes of a store's terms.

use crate::ids::ExprId;
use hashbrown::HashTable;
use hashbrown::hash_table::Entry;

/// The `Expr.eqv` class found for each term (the term with every binder anonymous and default:
/// slean-meta-arena's `eqv_key`, the keys of the `isDefEq` caches and of type class resolution's
/// tables), by term. A pure function of the store's terms, kept for their lifetime (a
/// [`crate::Local`] overlay's, cleared with them): the same terms are keyed question after
/// question.
#[derive(Default)]
pub struct EqvMemo {
    /// (term, class), raw ids.
    table: HashTable<(u32, u32)>,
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

    /// Forgets every class (the store's terms went).
    pub fn clear(&mut self) {
        self.table.clear();
    }
}
