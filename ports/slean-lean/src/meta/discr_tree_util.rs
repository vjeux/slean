//! Port of Lean v4.35.0's `src/Lean/Meta/DiscrTree/Util.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: the pure traversals of a discrimination tree (`fold`,
//! `foldValues`, `values`, `toArray`, `size`, `containsValueP`) and the trie node helpers. The
//! monadic folds and `mapArraysM`, generic in their monad, stay compiled. Values are boxed
//! objects; folding functions are Lean closures.

#![forbid(unsafe_code)]

#[allow(unused_imports)]
use crate::core::rt::views::*;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::Prod;
use lean_types::lean::meta::discr_tree::types::{
    DiscrTree, DiscrTreeApi as _, Key, Trie, TrieApi as _,
};
use slean_rt::containers::PersistentHashMapExt as _;

type T = Trie<Obj>;
type Children = LArray<Prod<Key, T>>;

/// `Trie.size t`.
pub fn trie_size(t: &T) -> Nat {
    fn go(t: &T) -> u64 {
        t.children()
            .iter()
            .fold(t.vs().len() as u64, |n, c| n + go(c.snd()))
    }
    Nat::from_u64(go(t))
}

/// `Trie.mkNode vs cs`: `.node vs cs`.
pub fn mk_node(vs: LArray<Obj>, cs: Children) -> T {
    T::mk(vs, cs)
}

/// `Trie.isEmptyNode t`.
pub fn is_empty_node(t: &T) -> bool {
    t.vs().is_empty() && t.children().is_empty()
}

/// `Trie.fold initialKeys f init t` with a pure `f : σ → Array Key → α → σ`.
pub fn trie_fold(
    keys: &LArray<Key>,
    f: &dyn Fn(Obj, &LArray<Key>, &Obj) -> Obj,
    init: Obj,
    t: &T,
) -> Obj {
    let s = t.vs().iter().fold(init, |s, v| f(s, keys, v));
    t.children().iter().fold(s, |s, c| {
        trie_fold(&keys.clone().push(c.fst().clone()), f, s, c.snd())
    })
}

/// `Trie.foldValues f init t` with a pure `f : σ → α → σ`.
pub fn trie_fold_values(f: &dyn Fn(Obj, &Obj) -> Obj, init: Obj, t: &T) -> Obj {
    let s = t.vs().iter().fold(init, f);
    t.children()
        .iter()
        .fold(s, |s, c| trie_fold_values(f, s, c.snd()))
}

/// `DiscrTree.fold f init t`.
pub fn fold(f: &dyn Fn(Obj, &LArray<Key>, &Obj) -> Obj, init: Obj, d: &DiscrTree<Obj>) -> Obj {
    d.root().foldl(init, |s, k: &Key, t: &T| {
        trie_fold(&LArray::from_vec(vec![k.clone()]), f, s, t)
    })
}

/// `DiscrTree.foldValues f init t`.
pub fn fold_values(f: &dyn Fn(Obj, &Obj) -> Obj, init: Obj, d: &DiscrTree<Obj>) -> Obj {
    d.root()
        .foldl(init, |s, _k: &Key, t: &T| trie_fold_values(f, s, t))
}

/// `DiscrTree.values t`.
pub fn values(d: &DiscrTree<Obj>) -> LArray<Obj> {
    let r = fold_values(
        &|acc, a| LArray::<Obj>::from_obj(acc).push(a.clone()).into_obj(),
        LArray::<Obj>::new().into_obj(),
        d,
    );
    LArray::from_obj(r)
}

/// `DiscrTree.toArray t`.
pub fn to_array(d: &DiscrTree<Obj>) -> LArray<Prod<LArray<Key>, Obj>> {
    let r = fold(
        &|acc, keys, a| {
            LArray::<Prod<LArray<Key>, Obj>>::from_obj(acc)
                .push(Prod::new(keys.clone(), a.clone()))
                .into_obj()
        },
        LArray::<Prod<LArray<Key>, Obj>>::new().into_obj(),
        d,
    );
    LArray::from_obj(r)
}

/// `DiscrTree.size t`.
pub fn size(d: &DiscrTree<Obj>) -> Nat {
    d.root()
        .foldl(Nat::small(0), |n, _k: &Key, t: &T| n.add(&trie_size(t)))
}

fn call3(f: &Obj, a: Obj, b: Obj, c: Obj) -> Obj {
    Closure::cast_ref(f).apply3(a, b, c)
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.DiscrTree.Trie.size", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
    pub fn trie_size(t: &T) -> Nat {
        super::trie_size(t)
    }
    pub fn mk_node(vs: LArray<Obj>, cs: Children) -> T {
        super::mk_node(vs, cs)
    }
    pub fn is_empty_node(t: &T) -> bool {
        super::is_empty_node(t)
    }
    pub fn trie_fold(keys: LArray<Key>, f: Obj, init: Obj, t: T) -> Obj {
        super::trie_fold(
            &keys,
            &|s, k, a| call3(&f, s, k.clone().into_obj(), a.clone()),
            init,
            &t,
        )
    }
    pub fn fold(f: Obj, init: Obj, d: DiscrTree<Obj>) -> Obj {
        super::fold(
            &|s, k, a| call3(&f, s, k.clone().into_obj(), a.clone()),
            init,
            &d,
        )
    }
    pub fn values(d: DiscrTree<Obj>) -> LArray<Obj> {
        super::values(&d)
    }
    pub fn to_array(d: DiscrTree<Obj>) -> LArray<Prod<LArray<Key>, Obj>> {
        super::to_array(&d)
    }
    pub fn size(d: DiscrTree<Obj>) -> Nat {
        super::size(&d)
    }
}
