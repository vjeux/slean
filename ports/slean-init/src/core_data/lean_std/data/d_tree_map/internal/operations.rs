//! Std/Data/DTreeMap/Internal/Operations.lean (Lean 4, Apache 2.0): `Impl`'s generic `insert`,
//! `minView!` and `maxView!` (spec 002 FR29), over lean-containers' weight-balanced trees. The
//! order is the `Ord` instance a declaration receives: a one-field structure, so the `compare`
//! closure itself.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::data::ord::basic::Ord;
use lean_types::lean_std::data::d_tree_map::internal::def::Impl;
use lean_types::lean_std::data::d_tree_map::internal::operations::{RawView, SizedBalancedTree};
use slean_rt::containers::tree_map::raw;

/// `Impl.insert k v t` (its balance proof erased; the result is a subtype, so the tree): an equal
/// key gets the new key and value.
#[lean_obj::lean_export("Std.DTreeMap.Internal.Impl.insert", erased = [0, 1, 6], red_arg(x2, x3, x4, x5))]
pub fn impl_insert(
    ord: Ord<Obj>,
    k: Obj,
    v: Obj,
    t: Impl<Obj, Obj>,
) -> SizedBalancedTree<Obj, Obj> {
    let t = raw::insert(&super::queries::compare(ord.obj()), t.into_obj(), k, v);
    SizedBalancedTree::from_obj(t)
}

/// `RawView.mk k v tree`: constructor 0, three object fields.
fn raw_view((k, v, tree): (Obj, Obj, Obj)) -> RawView<Obj, Obj> {
    RawView::from_obj(Obj::new_ctor(0, [k, v, tree], 0).finish())
}

/// `Impl.minView! k v l r`: the smallest binding of `l ++ ⟨k, v⟩ ++ r` and the tree without it.
#[lean_obj::lean_export("Std.DTreeMap.Internal.Impl.minView!", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn impl_min_view_bang(
    k: Obj,
    v: Obj,
    l: Impl<Obj, Obj>,
    r: Impl<Obj, Obj>,
) -> RawView<Obj, Obj> {
    raw_view(raw::min_view(k, v, l.into_obj(), r.into_obj()))
}

/// `Impl.maxView! k v l r`: the largest binding of `l ++ ⟨k, v⟩ ++ r` and the tree without it.
#[lean_obj::lean_export("Std.DTreeMap.Internal.Impl.maxView!", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn impl_max_view_bang(
    k: Obj,
    v: Obj,
    l: Impl<Obj, Obj>,
    r: Impl<Obj, Obj>,
) -> RawView<Obj, Obj> {
    raw_view(raw::max_view(k, v, l.into_obj(), r.into_obj()))
}

/// `Std.DTreeMap.Internal.Impl.filter f t` (`_redArg`): the bindings for which `f k v` holds, in a
/// tree linked as Lean's (`link`/`link2` of the filtered subtrees, `f` asked of each node before
/// its subtrees).
#[lean_obj::lean_export("Std.DTreeMap.Internal.Impl.filter._redArg")]
pub fn impl_filter_red_arg(f: Obj, t: Obj) -> Obj {
    let f = Closure::from_obj(f);
    raw::filter(t, |k, v| f.apply2(k.clone(), v.clone()).unbox() == Some(1))
}
