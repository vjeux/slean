//! Std/Data/HashSet/Basic.lean (Lean 4, Apache 2.0): `Std.HashSet`, a `HashMap α Unit` (one
//! object with it: a trivial structure), as compiled code calls it (spec 002 FR29), over slean-rt's
//! operations on maps (FR40).

use crate::core_data::lean_std::data::hash_map::basic::{empty_with_capacity, entries, ops};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{BEq, Hashable};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::prelude::*;
use lean_types::{List, ListApi};
use slean_rt::containers::hash_map::{DEFAULT_CAPACITY, raw};

type LOption<T> = lean_types::Option<T>;

fn unit() -> Obj {
    Obj::boxed(0)
}

/// `Std.HashSet.emptyWithCapacity capacity`.
#[lean_obj::lean_export("Std.HashSet.emptyWithCapacity", erased = [0], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn hash_set_empty_with_capacity(
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    capacity: &Nat,
) -> HashSet<Obj> {
    HashSet::from_obj(empty_with_capacity(capacity))
}

/// `Std.HashSet.insert m a`: `insertIfNew a ()` (an equal element already there stays).
#[lean_obj::lean_export("Std.HashSet.insert", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn hash_set_insert(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    m: HashSet<Obj>,
    a: Obj,
) -> HashSet<Obj> {
    HashSet::from_obj(raw::insert(
        &ops(&beq, &hash),
        m.into_obj(),
        a,
        unit(),
        false,
    ))
}

/// `Std.HashSet.contains m a`.
#[lean_obj::lean_export("Std.HashSet.contains", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4), red_arg_boxed)]
pub fn hash_set_contains(beq: BEq<Obj>, hash: Hashable<Obj>, m: &HashSet<Obj>, a: Obj) -> bool {
    raw::find_entry(&ops(&beq, &hash), m.as_obj(), &a).is_some()
}

/// `Std.HashSet.get? m a`: the element equal to `a` the set holds (`getKey?`).
#[lean_obj::lean_export("Std.HashSet.get?", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4), red_arg_boxed)]
pub fn hash_set_get_q(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    m: &HashSet<Obj>,
    a: Obj,
) -> LOption<Obj> {
    let found = raw::find_entry(&ops(&beq, &hash), m.as_obj(), &a);
    LOption::from_option(found.map(|(k, _)| k.clone()))
}

/// `Std.HashSet.toList m`: the elements in `fold`'s order (`keys`).
#[lean_obj::lean_export("Std.HashSet.toList", erased = [0], boxed, red_arg(x3))]
pub fn hash_set_to_list(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, m: HashSet<Obj>) -> List<Obj> {
    List::from_vec(entries(m.as_obj(), |k, _| k.clone()))
}

/// `Std.HashSet.toArray m` (`keysArray`).
#[lean_obj::lean_export("Std.HashSet.toArray", erased = [0], boxed, red_arg(x3))]
pub fn hash_set_to_array(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, m: HashSet<Obj>) -> LArray<Obj> {
    LArray::from_vec(entries(m.as_obj(), |k, _| k.clone()))
}

/// `Std.HashSet.fold f init m`.
#[lean_obj::lean_export("Std.HashSet.fold", erased = [0, 3], boxed, red_arg(x4, x5, x6))]
pub fn hash_set_fold(
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    f: Obj,
    init: Obj,
    m: HashSet<Obj>,
) -> Obj {
    let f = Closure::from_obj(f);
    raw::fold(m.as_obj(), init, |acc, k, _| f.apply2(acc, k.clone()))
}

/// `Std.HashSet.filter f m`.
#[lean_obj::lean_export("Std.HashSet.filter", erased = [0], boxed, red_arg(x3, x4))]
pub fn hash_set_filter(
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    f: Obj,
    m: HashSet<Obj>,
) -> HashSet<Obj> {
    let f = Closure::from_obj(f);
    HashSet::from_obj(raw::filter(m.into_obj(), |k, _| {
        f.apply1(k.clone()).unbox() == Some(1)
    }))
}

/// `Std.HashSet.ofArray l`: the elements inserted in order with `insertIfNew` (`unitOfArray`).
#[lean_obj::lean_export("Std.HashSet.ofArray", erased = [0], red_arg(x1, x2, x3))]
pub fn hash_set_of_array(beq: BEq<Obj>, hash: Hashable<Obj>, l: LArray<Obj>) -> HashSet<Obj> {
    let ops = ops(&beq, &hash);
    HashSet::from_obj(l.iter().fold(raw::empty(DEFAULT_CAPACITY), |m, a| {
        raw::insert(&ops, m, a.clone(), unit(), false)
    }))
}

/// `Std.HashSet.toArray`'s step (`_redArg._lam_0 acc k _`, untyped): `acc.push k`.
#[lean_obj::lean_export("Std.HashSet.toArray._redArg._lam_0")]
pub fn hash_set_to_array_lam_0(acc: Obj, k: Obj, _unit: Obj) -> Obj {
    LArray::<Obj>::from_obj(acc).push(k).into_obj()
}

/// `Std.HashSet.toArray`'s bucket fold (`_redArg._lam_1`, untyped): `AssocList.foldlM`.
#[lean_obj::lean_export("Std.HashSet.toArray._redArg._lam_1")]
pub fn hash_set_to_array_lam_1(inst: Obj, f: Obj, init: Obj, bucket: Obj) -> Obj {
    crate::core_data::lean_std::data::hash_map::basic::hash_map_to_array_lam_1(
        inst, f, init, bucket,
    )
}
