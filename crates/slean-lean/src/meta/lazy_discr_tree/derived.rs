//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Meta.LazyDiscrTree.instInhabitedPreDiscrTree`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.instInhabitedPreDiscrTree", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_meta_lazy_discr_tree_inst_inhabited_pre_discr_tree() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDPREDISCRTREE_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Meta.LazyDiscrTree.instInhabitedPreDiscrTree.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.instInhabitedPreDiscrTree.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_meta_lazy_discr_tree_inst_inhabited_pre_discr_tree_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDPREDISCRTREE_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Meta.LazyDiscrTree.instInhabitedTrie`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.instInhabitedTrie", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_meta_lazy_discr_tree_inst_inhabited_trie() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDTRIE_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Meta.LazyDiscrTree.instInhabitedTrie.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.instInhabitedTrie.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_meta_lazy_discr_tree_inst_inhabited_trie_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDTRIE_DEFAULT___CLOSED__0.get().clone();
    x_2
}
}
lean_types::lean_items! {
/// `Lean.Meta.LazyDiscrTree.instInhabitedPreDiscrTree.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDPREDISCRTREE_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDPREDISCRTREE_DEFAULT___REDARG___CLOSED__1.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Meta.LazyDiscrTree.instInhabitedPreDiscrTree.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDPREDISCRTREE_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lean.Meta.LazyDiscrTree.instInhabitedPreDiscrTree.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDPREDISCRTREE_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDPREDISCRTREE_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDTRIE_DEFAULT___REDARG___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Meta.LazyDiscrTree.instInhabitedTrie.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDTRIE_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDTRIE_DEFAULT___REDARG___CLOSED__4.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Meta.LazyDiscrTree.instInhabitedTrie.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDTRIE_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lean.Meta.LazyDiscrTree.instInhabitedTrie.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDTRIE_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(16);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::replicate(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(&x_2.clone()).to_u64().expect("a small size") as usize,
        x_1.clone()));
    x_3
});
/// `Lean.Meta.LazyDiscrTree.instInhabitedTrie.default._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDTRIE_DEFAULT___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDTRIE_DEFAULT___REDARG___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Meta.LazyDiscrTree.instInhabitedTrie.default._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDTRIE_DEFAULT___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lean.Meta.LazyDiscrTree.instInhabitedTrie.default._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDTRIE_DEFAULT___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDTRIE_DEFAULT___REDARG___CLOSED__3.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDTRIE_DEFAULT___REDARG___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_4: lean_obj::Obj = K_L_LEAN_META_LAZYDISCRTREE_INSTINHABITEDTRIE_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()],
        0).finish();
    x_5
});
}
