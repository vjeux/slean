//! Port of Lean v4.36.0's `src/Lean/Meta/DiscrTree/Util.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: the values of a discrimination tree (`foldValues`, `values`),
//! which are boxed objects. All else of that file stays compiled.

#![forbid(unsafe_code)]

#[allow(unused_imports)]
use crate::core::rt::views::*;
use crate::meta::discr_tree::types::{TrieCase as TrieView, discr_trie_force, discr_trie_view};
use lean_obj::{LArray, Obj, Value};
use lean_types::lean::meta::discr_tree::types::{DiscrTree, Key, Trie};
use slean_rt::containers::PersistentHashMapExt as _;

type T = Trie<Obj>;

/// `Trie.foldValues f init t` with a pure `f : σ → α → σ`.
pub fn trie_fold_values(f: &dyn Fn(Obj, &Obj) -> Obj, init: Obj, t: &T) -> Obj {
    if let TrieView::Suffix { v, .. } = discr_trie_view(t) {
        return f(init, v);
    }
    match discr_trie_view(&discr_trie_force(t)) {
        TrieView::Chain { child, .. } => trie_fold_values(f, init, child),
        TrieView::Node { vs, children } => {
            let s = vs.iter().fold(init, f);
            children
                .iter()
                .fold(s, |s, c| trie_fold_values(f, s, c.snd()))
        }
        #[allow(unreachable_patterns)]
        _ => unreachable!("a forced trie is a chain or a node"),
    }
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
