//! `Std.TreeSet` (Std/Data/TreeSet/Basic.lean): a `Std.TreeMap α Unit cmp` (`TreeSet` has one
//! field), each key with the value `()` (the scalar 0). `NameSet` is `TreeSet Name Name.quickCmp`.

use crate::containers::tree_map::{
    empty_obj, erase_obj, foldl_aux, foldl_obj, get_entry_obj, insert_obj, is_leaf, min_key_obj,
    raw, size,
};
use crate::containers::walked::Walk;
use lean_obj::{Nat, Obj, Value};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use std::cmp::Ordering;

/// `Std.TreeSet K cmp` operations; `cmp` is the set's order.
pub trait TreeSetExt<K: Value>: Sized {
    /// `∅`.
    fn empty() -> Self;
    /// `s.size`, which is any number in a `Raw` made by hand.
    fn size(&self) -> Nat;
    /// `s.isEmpty`.
    fn is_empty(&self) -> bool;
    /// `s.contains k`.
    fn contains(&self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> bool;
    /// `s.get? k`: the stored key equal to `k`.
    fn get(&self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> Option<&K>;
    /// `s.insert k`: an existing equal key stays (`TreeSet.insert` is `insertIfNew`).
    fn insert(self, cmp: impl Fn(&K, &K) -> Ordering, k: K) -> Self;
    /// `s.erase k`.
    fn erase(self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> Self;
    /// `s.foldl f init`, in key order.
    fn foldl<A>(&self, init: A, f: impl FnMut(A, &K) -> A) -> A;
    /// The same, where what comes of it is the same in any order: a `// order: …` comment says why (spec 043 FR38).
    fn foldl_in_any_order<A>(&self, init: A, f: impl FnMut(A, &K) -> A) -> A;
    /// `t.min?`: the least key.
    fn min(&self) -> Option<&K>;
    /// `f` of each key that `old`, a set of the same order, hasn't, in key order. What's one object in both is passed over: of a set that some keys were put into, all but the ways to these.
    fn added_since(&self, cmp: impl Fn(&K, &K) -> Ordering, old: &Self, f: impl FnMut(&K));
}

/// What's to come of a tree that's gone through in key order: a part of it, or a key.
enum ToCome<'a> {
    Part(&'a Obj),
    Key(&'a Obj),
}

/// The next part of the tree in its place: the keys on its left, its own, and those on its right.
fn opened<'a>(todo: &mut Vec<ToCome<'a>>) {
    if let Some(ToCome::Part(t)) = todo.pop_if(|next| matches!(next, ToCome::Part(_)))
        && let Some((k, _, l, r)) = raw::node_ref(t)
    {
        todo.extend([ToCome::Part(r), ToCome::Key(k), ToCome::Part(l)]);
    }
}

impl<K: Value> TreeSetExt<K> for TreeSet<K> {
    fn added_since(&self, cmp: impl Fn(&K, &K) -> Ordering, old: &Self, mut f: impl FnMut(&K)) {
        let (mut old, mut new) = (
            vec![ToCome::Part(old.obj())],
            vec![ToCome::Part(self.obj())],
        );
        while let Some(next) = new.last() {
            match (old.last(), next) {
                (Some(ToCome::Part(a)), ToCome::Part(b)) if a.ptr_eq(b) => {
                    old.pop();
                    new.pop();
                }
                // (the larger one: a part of it can be the other)
                (Some(ToCome::Part(a)), ToCome::Part(b)) => {
                    match size(a) > size(b) {
                        true => opened(&mut old),
                        false => opened(&mut new),
                    };
                }
                (_, ToCome::Part(_)) => opened(&mut new),
                (Some(ToCome::Part(_)), _) => opened(&mut old),
                (Some(ToCome::Key(a)), ToCome::Key(b)) => {
                    let order = cmp(K::cast_ref(a), K::cast_ref(b));
                    if order == Ordering::Greater {
                        f(K::cast_ref(b));
                    }
                    if order != Ordering::Less {
                        new.pop();
                    }
                    if order != Ordering::Greater {
                        old.pop();
                    }
                }
                (None, ToCome::Key(b)) => {
                    f(K::cast_ref(b));
                    new.pop();
                }
            }
        }
    }

    fn empty() -> Self {
        Self::from_obj(empty_obj())
    }
    fn size(&self) -> Nat {
        size(self.obj())
    }
    fn is_empty(&self) -> bool {
        is_leaf(self.obj())
    }
    #[inline]
    fn contains(&self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> bool {
        get_entry_obj(&cmp, self.obj(), k).is_some()
    }
    #[inline]
    fn get(&self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> Option<&K> {
        get_entry_obj(&cmp, self.obj(), k).map(|(k, _)| K::cast_ref(k))
    }
    #[inline]
    fn insert(self, cmp: impl Fn(&K, &K) -> Ordering, k: K) -> Self {
        if get_entry_obj(&cmp, self.obj(), &k).is_some() {
            return self;
        }
        Self::from_obj(insert_obj(&cmp, self.into_obj(), k, Obj::boxed(0)))
    }
    #[inline]
    fn erase(self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> Self {
        Self::from_obj(erase_obj(&cmp, self.into_obj(), k))
    }
    #[inline]
    fn foldl<A>(&self, init: A, mut f: impl FnMut(A, &K) -> A) -> A {
        foldl_obj::<K, Obj, A>(self.obj(), init, &mut |acc, k, _| f(acc, k))
    }
    #[inline]
    fn foldl_in_any_order<A>(&self, init: A, mut f: impl FnMut(A, &K) -> A) -> A {
        let mut f = Walk::begins_in_any_order().of(|acc, k: &K, _: &Obj| f(acc, k));
        foldl_aux(self.obj(), init, &mut f)
    }
    fn min(&self) -> Option<&K> {
        min_key_obj(self.obj()).map(K::cast_ref)
    }
}
