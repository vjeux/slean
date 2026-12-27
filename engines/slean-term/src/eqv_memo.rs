//! [`EqvMemo`]: the `Expr.eqv` classes of a store's terms.

use crate::ids::{ExprId, MDataId};
use hashbrown::HashTable;
use hashbrown::hash_table::Entry;

/// The `Expr.eqv` class found for each term (the term with every binder anonymous and default, and one
/// metadata map for each content: slean-meta-arena's `eqv_key`, the keys of the `isDefEq` caches and of
/// type class resolution's tables), by term. A pure function of the store's terms, kept for their
/// lifetime (a [`crate::Local`] overlay's, cleared with them): the same terms are keyed question after
/// question.
#[derive(Default)]
pub struct EqvMemo {
    /// (term, class), raw ids.
    table: HashTable<(u32, u32)>,
    /// The same of the terms with metadata where the binders' names count (`Expr.equal`).
    named: HashTable<(u32, u32)>,
    /// (metadata map, the one of its content met first), raw ids: a store can number maps of one content
    /// apart.
    mdatas: HashTable<(u32, u32)>,
    /// The metadata maps met first, after the hash of their content.
    firsts: HashTable<(u64, u32)>,
}

#[inline]
fn hash(e: u32) -> u64 {
    u64::from(e).wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

impl EqvMemo {
    /// The heap bytes of its entries.
    pub(crate) fn bytes(&self) -> usize {
        let pairs = self.table.capacity() + self.named.capacity() + self.mdatas.capacity();
        pairs * 9 + self.firsts.capacity() * 17
    }

    /// The class found for `e`, a term with metadata, where the binders' names count.
    pub fn get_named(&self, e: ExprId) -> Option<ExprId> {
        let found = self.named.find(hash(e.0), |&(k, _)| k == e.0);
        found.map(|&(_, r)| ExprId(r))
    }

    /// Records `r` as that class, which wasn't there.
    pub fn insert_named(&mut self, e: ExprId, r: ExprId) {
        self.named
            .insert_unique(hash(e.0), (e.0, r.0), |&(k, _)| hash(k));
    }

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

    /// The metadata map met first of all those of `m`'s content, if `m` was met.
    pub fn mdata(&self, m: MDataId) -> Option<MDataId> {
        self.mdatas
            .find(hash(m.0), |&(k, _)| k == m.0)
            .map(|&(_, first)| MDataId(first))
    }

    /// Records metadata map `m`, not met before, whose content has the hash `content`: the one met first
    /// of those `same` finds equal to it, or itself.
    pub fn insert_mdata(
        &mut self,
        m: MDataId,
        content: u64,
        same: impl Fn(MDataId) -> bool,
    ) -> MDataId {
        let met = self
            .firsts
            .find(content, |&(h, f)| h == content && same(MDataId(f)));
        let first = met.map_or(m.0, |&(_, f)| f);
        if first == m.0 {
            self.firsts
                .insert_unique(content, (content, m.0), |&(h, _)| h);
        }
        self.mdatas
            .insert_unique(hash(m.0), (m.0, first), |&(k, _)| hash(k));
        MDataId(first)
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
        self.named.clear();
        self.mdatas.clear();
        self.firsts.clear();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR46: metadata maps of one content have the first one met for all of them, whatever
    /// their hash, until the terms go.
    #[test]
    fn metadata_of_one_content_is_the_first_met() {
        let mut memo = EqvMemo::default();
        // Maps 0 to 99: of the content 0 to 9 by their last digit, all with one hash or with two.
        for hashes in [1, 2] {
            for m in 0..100 {
                assert_eq!(memo.mdata(MDataId(m)), None);
                let first = memo.insert_mdata(MDataId(m), u64::from(m % 10 % hashes), |f| {
                    f.0 % 10 == m % 10
                });
                assert_eq!(first, MDataId(m % 10));
                assert_eq!(memo.mdata(MDataId(m)), Some(first));
            }
            memo.clear();
        }
    }
}
