//! spec 043 FR12: which identifiers `combineIdents` (Lean/Server/References.lean) makes one.
//!
//! Lean has a map from each identifier to another one that means the same, follows its chains to their ends, and gathers what ends at the same
//! place in a hash set, whose order says which constant all of them become. In a long proof a chain has hundreds of steps, each a hash and a
//! comparison of two texts, and Lean goes along them again for each identifier.
//!
//! Here each identifier gets a number once, and each class of them its members: two that are said to mean the same join their classes, the smaller
//! one into the larger. Lean's own hash set is made only of a class with several constants, where its order decides.
//! `proofs/CombinedIdents.lean` proves that what comes out is Lean's, for every list of pairs (`ours_is_lean`).

use super::combine::By;
use lean_obj::{Obj, Value};
use lean_types::lean::data::lsp::internal::{RefIdent, RefIdentView};
use slean_base::hash::table::FxHashMap;
use slean_rt::containers::hash_map::raw as hm;

/// What Lean's derived `BEq` tells an identifier by: whether it's a constant, the bytes of its module's name and of its own.
type Key = (bool, Box<[u8]>, Box<[u8]>);

fn key(ident: &RefIdent) -> Key {
    let (is_const, module, name) = match ident.view() {
        RefIdentView::Const {
            module_name,
            ident_name,
        } => (true, module_name, ident_name),
        RefIdentView::Fvar { module_name, id } => (false, module_name, id),
        _ => unreachable!("a `RefIdent` is one of the two"),
    };
    (is_const, module.as_bytes().into(), name.as_bytes().into())
}

/// The classes of the identifiers that were named so far, each by its number: at first each identifier is by itself.
#[derive(Default)]
pub struct Classes {
    numbers: FxHashMap<Key, usize>,
    idents: Vec<RefIdent>,
    /// Which class each is in.
    of: Vec<usize>,
    /// Of each class.
    members: Vec<Vec<usize>>,
    /// Of each class: the end of its chains in Lean.
    representative: Vec<usize>,
    /// What Lean puts into its map, in this order.
    entries: Vec<(usize, usize)>,
    /// What [`Self::first_in_leans_order`] said of a representative, until classes join.
    first: FxHashMap<usize, usize>,
}

impl Classes {
    /// The number of `ident`.
    pub fn number(&mut self, ident: &RefIdent) -> usize {
        let new = self.idents.len();
        let number = *self.numbers.entry(key(ident)).or_insert(new);
        if number == new {
            self.idents.push(ident.clone());
            self.of.push(new);
            self.members.push(vec![new]);
            self.representative.push(new);
        }
        number
    }

    /// `combineIdents.insertIdMap`: `a` means what `b` does.
    pub fn join(&mut self, a: usize, b: usize) {
        let (a, b) = (self.of[a], self.of[b]);
        if a == b {
            return;
        }
        let (from, to) = (self.representative[a], self.representative[b]);
        let (small, large) = match self.members[a].len() < self.members[b].len() {
            true => (a, b),
            false => (b, a),
        };
        for x in std::mem::take(&mut self.members[small]) {
            self.of[x] = large;
            self.members[large].push(x);
        }
        self.representative[large] = to;
        self.entries.push((from, to));
        self.first.clear();
    }

    /// `combineIdents.useConstRepresentatives`: what `x` becomes, if that's another one. That's the end of its chain in Lean, or a constant of its
    /// class where that's none.
    pub fn best(&mut self, x: usize) -> Option<&RefIdent> {
        let c = self.representative[self.of[x]];
        let best = match self.is_const(c) {
            true => c,
            false => {
                let members = self.members[self.of[x]].iter().copied();
                let mut constants = members.filter(|x| self.is_const(*x));
                match (constants.next(), constants.next()) {
                    (None, _) => c,
                    (Some(k), None) => k,
                    (Some(_), Some(_)) => match self.first.get(&c) {
                        Some(k) => *k,
                        None => {
                            let k = self.first_in_leans_order(c);
                            self.first.insert(c, k);
                            k
                        }
                    },
                }
            }
        };
        (best != x).then(|| &self.idents[best])
    }

    /// The first constant of the class with the representative `c`, in the order of Lean's hash set of it: that one's order goes by the order in
    /// which Lean's map gives its entries, and this one's by that in which they were put in.
    fn first_in_leans_order(&self, c: usize) -> usize {
        let ops = &By::<RefIdent>::KEY;
        let object = |x: usize| self.idents[x].clone().into_obj();
        let put =
            |m, (id, base): &(usize, usize)| hm::insert(ops, m, object(*id), object(*base), true);
        let map = self.entries.iter().fold(hm::empty(8), put);
        let its = hm::fold(&map, hm::empty(8), |class, id, base| {
            [id, base]
                .into_iter()
                .fold(class, |class, x| match self.is_in(x, c) {
                    // (`HashSet.insert` keeps the one that's there)
                    true => hm::insert(ops, class, x.clone(), Obj::boxed(0), false),
                    false => class,
                })
        });
        let first = hm::fold(&its, None, |first, x, _| {
            first.or_else(|| Some(self.known(x)).filter(|x| self.is_const(*x)))
        });
        first.unwrap_or(c)
    }

    fn is_const(&self, x: usize) -> bool {
        matches!(self.idents[x].view(), RefIdentView::Const { .. })
    }

    fn is_in(&self, ident: &Obj, c: usize) -> bool {
        self.representative[self.of[self.known(ident)]] == c
    }

    /// The number of `ident`, which has one.
    fn known(&self, ident: &Obj) -> usize {
        self.numbers[&key(RefIdent::cast_ref(ident))]
    }
}
