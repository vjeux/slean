//! Std/Data/DHashMap/Internal/Defs.lean (Lean 4, Apache 2.0): `Raw₀.insert` (spec 002 FR29), the
//! bucket insertion of `Std.HashMap`'s port.

use crate::core_data::lean_std::data::hash_map::basic::{
    Inst, contains, filter, find, insert, insert_if_new,
};
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{BEq, Hashable};
use lean_types::lean_std::data::d_hash_map::raw_def::Raw;
use lean_types::prelude::*;

/// `Std.DHashMap.Internal.Raw₀.insert m a b`: `(a, b)` in its bucket, replacing an equal key's
/// entry in place, else consed and the buckets doubled past three quarters full. (A `Raw₀` is its
/// `Raw`, the bucket count's proof erased.)
#[lean_obj::lean_export("Std.DHashMap.Internal.Raw₀.insert", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn raw0_insert(beq: BEq<Obj>, hash: Hashable<Obj>, m: Obj, a: Obj, b: Obj) -> Obj {
    let m = Raw::<Obj, Obj>::from_obj(m);
    insert(
        &Inst {
            beq: &beq,
            hash: &hash,
        },
        m,
        a,
        b,
    )
    .into_obj()
}

/// `Std.DHashMap.Internal.Raw₀.contains m a`.
#[lean_obj::lean_export("Std.DHashMap.Internal.Raw₀.contains", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5), red_arg_boxed)]
pub fn raw0_contains(beq: BEq<Obj>, hash: Hashable<Obj>, m: &Obj, a: Obj) -> bool {
    let m = Raw::<Obj, Obj>::cast_ref(m);
    contains(
        &Inst {
            beq: &beq,
            hash: &hash,
        },
        m,
        &a,
    )
}

/// `Std.DHashMap.Internal.Raw₀.insertIfNew m a b`: `(a, b)` unless `a` is already a key.
#[lean_obj::lean_export("Std.DHashMap.Internal.Raw₀.insertIfNew", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn raw0_insert_if_new(beq: BEq<Obj>, hash: Hashable<Obj>, m: Obj, a: Obj, b: Obj) -> Obj {
    let m = Raw::<Obj, Obj>::from_obj(m);
    insert_if_new(
        &Inst {
            beq: &beq,
            hash: &hash,
        },
        m,
        a,
        b,
    )
    .into_obj()
}

/// `Std.DHashMap.Internal.Raw₀.Const.get? m a`.
#[lean_obj::lean_export("Std.DHashMap.Internal.Raw₀.Const.get?", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5), red_arg_boxed)]
pub fn raw0_const_get_q(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    m: &Obj,
    a: Obj,
) -> lean_types::Option<Obj> {
    let m = Raw::<Obj, Obj>::cast_ref(m);
    match find(
        &Inst {
            beq: &beq,
            hash: &hash,
        },
        m,
        &a,
    ) {
        Some((_, v)) => lean_types::Option::some(v),
        None => lean_types::Option::none(),
    }
}

/// `Std.DHashMap.Internal.Raw₀.filter f m`: each bucket filtered (`AssocList.filter`), the size
/// recomputed.
#[lean_obj::lean_export("Std.DHashMap.Internal.Raw₀.filter", erased = [0, 1], red_arg(x2, x3))]
pub fn raw0_filter(f: Obj, m: Obj) -> Obj {
    let f = lean_obj::closure::Closure::cast_ref(&f);
    let m = Raw::<Obj, Obj>::from_obj(m);
    filter(&m, |k, v| f.apply2(k.clone(), v.clone()).unbox() == Some(1)).into_obj()
}

/// `numBucketsForCapacity capacity` (private): `capacity * 4 / 3`.
#[lean_obj::lean_export(
    "_private.Std.Data.DHashMap.Internal.Defs.0.Std.DHashMap.Internal.numBucketsForCapacity",
    boxed
)]
pub fn num_buckets_for_capacity(capacity: &lean_obj::Nat) -> lean_obj::Nat {
    capacity
        .mul(&lean_obj::Nat::small(4))
        .div(&lean_obj::Nat::small(3))
}

/// `Raw₀.expand.go hash i source target` (private): `source[i:]`'s entries reinserted into
/// `target`, each bucket's head first (`reinsertAux`).
#[lean_obj::lean_export("_private.Std.Data.DHashMap.Internal.Defs.0.Std.DHashMap.Internal.Raw₀.expand.go", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn raw0_expand_go(
    hash: Hashable<Obj>,
    i: lean_obj::Nat,
    source: Buckets,
    target: Subtype<Buckets, Obj>,
) -> Subtype<Buckets, Obj> {
    // A subtype is represented by its value.
    let target = Buckets::from_obj(target.into_obj());
    let out =
        crate::core_data::lean_std::data::hash_map::basic::raw0_expand_go(hash, i, source, target);
    Subtype::from_obj(out.into_obj())
}

/// A map's buckets.
type Buckets = lean_obj::LArray<
    lean_types::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<Obj, Obj>,
>;
use lean_types::init::prelude::Subtype;

/// `Raw₀.filter`'s bucket step (`_redArg._lam_0 f bucket`, untyped): `AssocList.filter f`.
#[lean_obj::lean_export("Std.DHashMap.Internal.Raw₀.filter._redArg._lam_0")]
pub fn raw0_filter_lam_0(f: Obj, bucket: Obj) -> Obj {
    crate::core_data::lean_std::data::hash_map::basic::raw0_filter_lam_0(f, bucket)
}

/// `computeSize`'s step (`_redArg._lam_0 d b`, untyped): `d + b.length`.
#[lean_obj::lean_export("Std.DHashMap.Internal.computeSize._redArg._lam_0", boxed)]
pub fn compute_size_lam_0(d: &Obj, b: &Obj) -> Obj {
    crate::core_data::lean_std::data::hash_map::basic::compute_size_lam_0(d, b)
}
