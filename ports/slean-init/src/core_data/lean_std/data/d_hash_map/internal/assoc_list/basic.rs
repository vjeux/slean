//! Std/Data/DHashMap/Internal/AssocList/Basic.lean (Lean 4, Apache 2.0): a bucket's `foldlM`,
//! `get?`, `getD` and `contains` (spec 002 FR29), over the bucket helpers of `Std.HashMap`'s port.

use crate::core_data::init::prelude::{monad_bind, monad_pure};
use crate::core_data::lean_std::data::hash_map::basic::{al_contains, al_find};
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{BEq, Monad};
use lean_types::lean_std::data::d_hash_map::internal::assoc_list::basic::{
    AssocList, AssocListView,
};
use lean_types::prelude::*;

type Al = AssocList<Obj, Obj>;

/// `foldlM f d l` from the bucket `l` on: `f d a b` for each entry in order, through the monad.
fn foldl_m_from(inst: Obj, f: Obj, d: Obj, l: Al) -> Obj {
    let m = Monad::<Obj>::from_obj(inst.clone());
    let AssocListView::Cons { key, value, tail } = l.view() else {
        return monad_pure(&m, d);
    };
    // The cell is let go of before `f` runs, as in compiled code: `f` holds the entry alone when
    // nothing else holds the list.
    let (key, value, tail) = (key.clone(), value.clone(), tail.clone());
    drop(l);
    let x = Closure::cast_ref(&f).apply3(d, key, value);
    let k = Closure::from_fn_with(vec![inst, f, tail.into_obj()], 1, |caps, mut args| {
        let d = args.remove(0);
        foldl_m_from(
            caps[0].take(),
            caps[1].take(),
            d,
            Al::from_obj(caps[2].take()),
        )
    });
    monad_bind(&m, x, k)
}

/// `Std.DHashMap.Internal.AssocList.foldlM f init l`.
#[lean_obj::lean_export("Std.DHashMap.Internal.AssocList.foldlM", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn assoc_list_foldl_m(inst: Monad<Obj>, f: Obj, init: Obj, l: Al) -> Obj {
    foldl_m_from(inst.into_obj(), f, init, l)
}

/// `Std.DHashMap.Internal.AssocList.get? a l`: the value of the first entry whose key equals `a`.
#[lean_obj::lean_export("Std.DHashMap.Internal.AssocList.get?", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn assoc_list_get_q(beq: BEq<Obj>, a: Obj, l: Al) -> lean_types::Option<Obj> {
    match al_find(&beq, &a, &l) {
        Some((_, v)) => lean_types::Option::some(v),
        None => lean_types::Option::none(),
    }
}

/// `Std.DHashMap.Internal.AssocList.getD a fallback l`: the value of the first entry whose key
/// equals `a`, else `fallback`.
#[lean_obj::lean_export("Std.DHashMap.Internal.AssocList.getD", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5), red_arg_boxed)]
pub fn assoc_list_get_d(beq: BEq<Obj>, a: Obj, fallback: &Obj, l: Al) -> Obj {
    match al_find(&beq, &a, &l) {
        Some((_, v)) => v,
        None => fallback.clone(),
    }
}

/// `Std.DHashMap.Internal.AssocList.contains a l`.
#[lean_obj::lean_export("Std.DHashMap.Internal.AssocList.contains", erased = [0, 1], boxed, red_arg(x2, x3, x4), red_arg_boxed)]
pub fn assoc_list_contains(beq: BEq<Obj>, a: Obj, l: Al) -> bool {
    al_contains(&beq, &a, &l)
}

/// `AssocList.length l`.
#[lean_obj::lean_export("Std.DHashMap.Internal.AssocList.length", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn assoc_list_length(l: &AssocList<Obj, Obj>) -> lean_obj::Nat {
    crate::core_data::lean_std::data::hash_map::basic::assoc_list_length(l)
}

/// `AssocList.filter.go f acc l` (private): `l`'s entries `f` keeps, consed onto `acc`.
#[lean_obj::lean_export("_private.Std.Data.DHashMap.Internal.AssocList.Basic.0.Std.DHashMap.Internal.AssocList.filter.go", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn assoc_list_filter_go(
    f: Obj,
    acc: AssocList<Obj, Obj>,
    l: AssocList<Obj, Obj>,
) -> AssocList<Obj, Obj> {
    crate::core_data::lean_std::data::hash_map::basic::assoc_list_filter_go(f, acc, l)
}
