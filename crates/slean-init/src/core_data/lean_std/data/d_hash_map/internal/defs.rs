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
pub fn raw0_filter(f: Obj, m: Obj) -> Obj {
    let f = lean_obj::closure::Closure::cast_ref(&f);
    let m = Raw::<Obj, Obj>::from_obj(m);
    filter(&m, |k, v| f.apply2(k.clone(), v.clone()).unbox() == Some(1)).into_obj()
}

/// `numBucketsForCapacity capacity` (private): `capacity * 4 / 3`.
pub fn num_buckets_for_capacity(capacity: &lean_obj::Nat) -> lean_obj::Nat {
    capacity
        .mul(&lean_obj::Nat::small(4))
        .div(&lean_obj::Nat::small(3))
}
