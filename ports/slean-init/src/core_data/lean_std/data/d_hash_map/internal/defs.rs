//! Std/Data/DHashMap/Internal/Defs.lean (Lean 4, Apache 2.0): `Raw₀`'s operations as compiled code
//! calls them (spec 002 FR29), which are slean-rt's (FR40). (A `Raw₀` is its `Raw`, the bucket
//! count's proof erased.)

use crate::core_data::lean_std::data::hash_map::basic::ops;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{BEq, Hashable, Subtype};
use lean_types::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList;
use lean_types::prelude::*;
use slean_rt::containers::hash_map::raw;
use slean_rt::containers::key::hash_by;

/// `Std.DHashMap.Internal.Raw₀.insert m a b`: `(a, b)` in its bucket, replacing an equal key's
/// entry in place, else consed and the buckets doubled past three quarters full.
#[lean_obj::lean_export("Std.DHashMap.Internal.Raw₀.insert", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn raw0_insert(beq: BEq<Obj>, hash: Hashable<Obj>, m: Obj, a: Obj, b: Obj) -> Obj {
    raw::insert(&ops(&beq, &hash), m, a, b, true)
}

/// `Std.DHashMap.Internal.Raw₀.contains m a`.
#[lean_obj::lean_export("Std.DHashMap.Internal.Raw₀.contains", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5), red_arg_boxed)]
pub fn raw0_contains(beq: BEq<Obj>, hash: Hashable<Obj>, m: &Obj, a: Obj) -> bool {
    raw::find_entry(&ops(&beq, &hash), m, &a).is_some()
}

/// `Std.DHashMap.Internal.Raw₀.insertIfNew m a b`: `(a, b)` unless `a` is already a key.
#[lean_obj::lean_export("Std.DHashMap.Internal.Raw₀.insertIfNew", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn raw0_insert_if_new(beq: BEq<Obj>, hash: Hashable<Obj>, m: Obj, a: Obj, b: Obj) -> Obj {
    raw::insert(&ops(&beq, &hash), m, a, b, false)
}

/// `Std.DHashMap.Internal.Raw₀.Const.get? m a`.
#[lean_obj::lean_export("Std.DHashMap.Internal.Raw₀.Const.get?", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5), red_arg_boxed)]
pub fn raw0_const_get_q(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    m: &Obj,
    a: Obj,
) -> lean_types::Option<Obj> {
    let found = raw::find_entry(&ops(&beq, &hash), m, &a);
    lean_types::Option::from_option(found.map(|(_, v)| v.clone()))
}

/// Whether `f k v` keeps an entry.
fn kept(f: Obj) -> impl FnMut(&Obj, &Obj) -> bool {
    let f = Closure::from_obj(f);
    move |k, v| f.apply2(k.clone(), v.clone()).unbox() == Some(1)
}

/// `Std.DHashMap.Internal.Raw₀.filter f m`: each bucket filtered (`AssocList.filter`), the size
/// recomputed.
#[lean_obj::lean_export("Std.DHashMap.Internal.Raw₀.filter", erased = [0, 1], red_arg(x2, x3))]
pub fn raw0_filter(f: Obj, m: Obj) -> Obj {
    raw::filter(m, kept(f))
}

/// `numBucketsForCapacity capacity` (private): `capacity * 4 / 3`, of any number.
#[lean_obj::lean_export(
    "_private.Std.Data.DHashMap.Internal.Defs.0.Std.DHashMap.Internal.numBucketsForCapacity",
    boxed
)]
pub fn num_buckets_for_capacity(capacity: &Nat) -> Nat {
    capacity.mul(&Nat::small(4)).div(&Nat::small(3))
}

/// A map's buckets.
type BucketArray = LArray<AssocList<Obj, Obj>>;

/// `Raw₀.expand.go hash i source target` (private): `source[i:]`'s entries reinserted into
/// `target`, each bucket's head first (`reinsertAux`).
#[lean_obj::lean_export("_private.Std.Data.DHashMap.Internal.Defs.0.Std.DHashMap.Internal.Raw₀.expand.go", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn raw0_expand_go(
    hash: Hashable<Obj>,
    i: Nat,
    source: BucketArray,
    target: Subtype<BucketArray, Obj>,
) -> Subtype<BucketArray, Obj> {
    // (A subtype is represented by its value.)
    let out = raw::expand_go(
        |k| hash_by(hash.as_obj(), k),
        i.to_small().unwrap_or(usize::MAX),
        LArray::from_obj(source.into_obj()),
        LArray::from_obj(target.into_obj()),
    );
    Subtype::from_obj(out.into_obj())
}

/// `Raw₀.filter`'s bucket step (`_redArg._lam_0 f bucket`, untyped): `AssocList.filter f`.
#[lean_obj::lean_export("Std.DHashMap.Internal.Raw₀.filter._redArg._lam_0")]
pub fn raw0_filter_lam_0(f: Obj, bucket: Obj) -> Obj {
    raw::list::filter_go(Obj::boxed(0), bucket, kept(f))
}

/// `computeSize`'s step (`_redArg._lam_0 d b`, untyped): `d + b.length`.
#[lean_obj::lean_export("Std.DHashMap.Internal.computeSize._redArg._lam_0", boxed)]
pub fn compute_size_lam_0(d: &Obj, b: &Obj) -> Obj {
    let n = Nat::small(raw::list::length(b));
    Nat::cast_ref(d).add(&n).into_obj()
}
