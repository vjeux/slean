//! Port of Lean v4.36.0's `src/Lean/Meta/DiscrTree/Util.lean` (Copyright Microsoft Corporation,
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
use lean_types::compat::{
    CompatTrieView as TrieView, discr_trie_chain, discr_trie_force, discr_trie_node,
    discr_trie_view,
};
use lean_types::lean::meta::discr_tree::types::{DiscrTree, DiscrTreeApi as _, Key, Trie};
use slean_rt::containers::PersistentHashMapExt as _;

type T = Trie<Obj>;
type Children = LArray<Prod<Key, T>>;

/// `Trie.size t`.
pub fn trie_size(t: &T) -> Nat {
    fn go(t: &T) -> u64 {
        match discr_trie_view(&discr_trie_force(t)) {
            TrieView::Chain { child, .. } => go(child),
            TrieView::Node { vs, children } => children
                .iter()
                .fold(vs.len() as u64, |n, c| n + go(c.snd())),
            #[allow(unreachable_patterns)]
            _ => unreachable!("a forced trie is a chain or a node"),
        }
    }
    Nat::from_u64(go(t))
}

/// `Trie.mkNode vs cs`.
pub fn mk_node(vs: LArray<Obj>, cs: Children) -> T {
    if vs.is_empty() && cs.len() == 1 {
        let c = cs.get(0).expect("one child").clone();
        discr_trie_chain(c.fst().clone(), c.snd().clone())
    } else {
        discr_trie_node(vs, cs)
    }
}

/// `Trie.asNode t`.
pub fn as_node(t: &T) -> Prod<LArray<Obj>, Children> {
    match discr_trie_view(&discr_trie_force(t)) {
        TrieView::Chain { key, child } => Prod::new(
            LArray::new(),
            LArray::from_vec(vec![Prod::new(key.clone(), child.clone())]),
        ),
        TrieView::Node { vs, children } => Prod::new(vs.clone(), children.clone()),
        #[allow(unreachable_patterns)]
        _ => unreachable!("a forced trie is a chain or a node"),
    }
}

/// `Trie.nodeValues t`.
pub fn node_values(t: &T) -> LArray<Obj> {
    match discr_trie_view(&discr_trie_force(t)) {
        TrieView::Chain { .. } => LArray::new(),
        TrieView::Node { vs, .. } => vs.clone(),
        #[allow(unreachable_patterns)]
        _ => unreachable!("a forced trie is a chain or a node"),
    }
}

/// `Trie.nodeChildren t`.
pub fn node_children(t: &T) -> Children {
    match discr_trie_view(&discr_trie_force(t)) {
        TrieView::Chain { key, child } => {
            LArray::from_vec(vec![Prod::new(key.clone(), child.clone())])
        }
        TrieView::Node { children, .. } => children.clone(),
        #[allow(unreachable_patterns)]
        _ => unreachable!("a forced trie is a chain or a node"),
    }
}

/// `Trie.isEmptyNode t`.
pub fn is_empty_node(t: &T) -> bool {
    match discr_trie_view(&discr_trie_force(t)) {
        TrieView::Chain { .. } => false,
        TrieView::Node { vs, children } => vs.is_empty() && children.is_empty(),
        #[allow(unreachable_patterns)]
        _ => unreachable!("a forced trie is a chain or a node"),
    }
}

/// `Trie.fold initialKeys f init t` with a pure `f : σ → Array Key → α → σ`.
pub fn trie_fold(
    keys: &LArray<Key>,
    f: &dyn Fn(Obj, &LArray<Key>, &Obj) -> Obj,
    init: Obj,
    t: &T,
) -> Obj {
    match discr_trie_view(&discr_trie_force(t)) {
        TrieView::Chain { key, child } => {
            trie_fold(&keys.clone().push(key.clone()), f, init, child)
        }
        TrieView::Node { vs, children } => {
            let s = vs.iter().fold(init, |s, v| f(s, keys, v));
            children.iter().fold(s, |s, c| {
                trie_fold(&keys.clone().push(c.fst().clone()), f, s, c.snd())
            })
        }
        #[allow(unreachable_patterns)]
        _ => unreachable!("a forced trie is a chain or a node"),
    }
}

/// `Trie.foldValues f init t` with a pure `f : σ → α → σ`.
pub fn trie_fold_values(f: &dyn Fn(Obj, &Obj) -> Obj, init: Obj, t: &T) -> Obj {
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

fn call2(f: &Obj, a: Obj, b: Obj) -> Obj {
    Closure::cast_ref(f).apply2(a, b)
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.DiscrTree.Trie.size", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
    pub fn trie_size(t: &T) -> Nat {
        super::trie_size(t)
    }
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.Trie.mkNode", erased = [0], red_arg(x1, x2))]
    pub fn mk_node(vs: LArray<Obj>, cs: Children) -> T {
        super::mk_node(vs, cs)
    }
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.Trie.asNode", erased = [0], red_arg(x1))]
    pub fn as_node(t: T) -> Prod<LArray<Obj>, Children> {
        super::as_node(&t)
    }
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.Trie.nodeValues", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
    pub fn node_values(t: &T) -> LArray<Obj> {
        super::node_values(t)
    }
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.Trie.nodeChildren", erased = [0], red_arg(x1))]
    pub fn node_children(t: T) -> Children {
        super::node_children(&t)
    }
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.Trie.isEmptyNode", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
    pub fn is_empty_node(t: &T) -> bool {
        super::is_empty_node(t)
    }
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.Trie.fold", erased = [0, 1], red_arg(x2, x3, x4, x5))]
    pub fn trie_fold(keys: LArray<Key>, f: Obj, init: Obj, t: T) -> Obj {
        super::trie_fold(
            &keys,
            &|s, k, a| call3(&f, s, k.clone().into_obj(), a.clone()),
            init,
            &t,
        )
    }
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.Trie.foldValues", erased = [0, 1], red_arg(x2, x3, x4))]
    pub fn trie_fold_values(f: Obj, init: Obj, t: T) -> Obj {
        super::trie_fold_values(&|s, a| call2(&f, s, a.clone()), init, &t)
    }
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.fold", erased = [0, 1], red_arg(x2, x3, x4))]
    pub fn fold(f: Obj, init: Obj, d: DiscrTree<Obj>) -> Obj {
        super::fold(
            &|s, k, a| call3(&f, s, k.clone().into_obj(), a.clone()),
            init,
            &d,
        )
    }
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.foldValues", erased = [0, 1], red_arg(x2, x3, x4))]
    pub fn fold_values(f: Obj, init: Obj, d: DiscrTree<Obj>) -> Obj {
        super::fold_values(&|s, a| call2(&f, s, a.clone()), init, &d)
    }
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.containsValueP", erased = [0], boxed, red_arg(x1, x2))]
    pub fn contains_value_p(d: DiscrTree<Obj>, f: Obj) -> bool {
        let r = super::fold_values(
            &|r, a| {
                let r = r.unbox() == Some(1);
                let b = r || Closure::cast_ref(&f).apply1(a.clone()).unbox() == Some(1);
                Obj::boxed(b as usize)
            },
            Obj::boxed(0),
            &d,
        );
        r.unbox() == Some(1)
    }
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.values", erased = [0], red_arg(x1))]
    pub fn values(d: DiscrTree<Obj>) -> LArray<Obj> {
        super::values(&d)
    }
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.toArray", erased = [0], red_arg(x1))]
    pub fn to_array(d: DiscrTree<Obj>) -> LArray<Prod<LArray<Key>, Obj>> {
        super::to_array(&d)
    }
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.size", erased = [0], red_arg(x1))]
    pub fn size(d: DiscrTree<Obj>) -> Nat {
        super::size(&d)
    }
}
