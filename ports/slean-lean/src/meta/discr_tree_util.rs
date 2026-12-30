//! Port of Lean v4.35.0's `src/Lean/Meta/DiscrTree/Util.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: the values of a discrimination tree (`foldValues`, `values`),
//! which are boxed objects. All else of that file stays compiled.

#![forbid(unsafe_code)]

#[allow(unused_imports)]
use crate::core::rt::views::*;
use lean_obj::{LArray, Obj, Value};
use lean_types::lean::meta::discr_tree::types::TrieApi;
use lean_types::lean::meta::discr_tree::types::{DiscrTree, Key, Trie};
use slean_rt::containers::PersistentHashMapExt as _;

type T = Trie<Obj>;

/// `Trie.foldValues f init t` with a pure `f : σ → α → σ`.
pub fn trie_fold_values(f: &dyn Fn(Obj, &Obj) -> Obj, init: Obj, t: &T) -> Obj {
    let s = t.vs().iter().fold(init, f);
    t.children()
        .iter()
        .fold(s, |s, c| trie_fold_values(f, s, c.snd()))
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
