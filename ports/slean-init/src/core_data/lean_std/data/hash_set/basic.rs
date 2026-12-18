//! Std/Data/HashSet/Basic.lean (Lean 4, Apache 2.0): `Std.HashSet`, a `HashMap α Unit` (one
//! object with it: a trivial structure), on hash_map's bucket operations (spec 002 FR29).

use crate::core_data::lean_std::data::hash_map::basic::{
    Inst, contains, empty_with_capacity, filter, find, fold_entries, insert_if_new,
};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{BEq, Hashable};
use lean_types::lean_std::data::d_hash_map::raw_def::Raw;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::prelude::*;
use lean_types::{List, ListApi};

type LOption<T> = lean_types::Option<T>;
type R = Raw<Obj, Obj>;

fn raw(m: HashSet<Obj>) -> R {
    R::from_obj(m.into_obj())
}

fn raw_ref(m: &HashSet<Obj>) -> &R {
    R::cast_ref(m.as_obj())
}

fn set(r: R) -> HashSet<Obj> {
    HashSet::from_obj(r.into_obj())
}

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
    set(empty_with_capacity(capacity))
}

/// `Std.HashSet.insert m a`: `insertIfNew a ()` (an equal element already there stays).
#[lean_obj::lean_export("Std.HashSet.insert", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn hash_set_insert(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    m: HashSet<Obj>,
    a: Obj,
) -> HashSet<Obj> {
    let inst = Inst {
        beq: &beq,
        hash: &hash,
    };
    set(insert_if_new(&inst, raw(m), a, unit()))
}

/// `Std.HashSet.contains m a`.
#[lean_obj::lean_export("Std.HashSet.contains", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4), red_arg_boxed)]
pub fn hash_set_contains(beq: BEq<Obj>, hash: Hashable<Obj>, m: &HashSet<Obj>, a: Obj) -> bool {
    let inst = Inst {
        beq: &beq,
        hash: &hash,
    };
    contains(&inst, raw_ref(m), &a)
}

/// `Std.HashSet.get? m a`: the element equal to `a` the set holds (`getKey?`).
#[lean_obj::lean_export("Std.HashSet.get?", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4), red_arg_boxed)]
pub fn hash_set_get_q(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    m: &HashSet<Obj>,
    a: Obj,
) -> LOption<Obj> {
    let inst = Inst {
        beq: &beq,
        hash: &hash,
    };
    LOption::from_option(find(&inst, raw_ref(m), &a).map(|(k, _)| k))
}

/// `Std.HashSet.toList m`: the elements in `fold`'s order (`keys`).
#[lean_obj::lean_export("Std.HashSet.toList", erased = [0], boxed, red_arg(x3))]
pub fn hash_set_to_list(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, m: HashSet<Obj>) -> List<Obj> {
    List::from_vec(
        fold_entries(raw_ref(&m))
            .into_iter()
            .map(|(k, _)| k)
            .collect(),
    )
}

/// `Std.HashSet.toArray m` (`keysArray`).
#[lean_obj::lean_export("Std.HashSet.toArray", erased = [0], boxed, red_arg(x3))]
pub fn hash_set_to_array(_beq: &BEq<Obj>, _hash: &Hashable<Obj>, m: HashSet<Obj>) -> LArray<Obj> {
    LArray::from_vec(
        fold_entries(raw_ref(&m))
            .into_iter()
            .map(|(k, _)| k)
            .collect(),
    )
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
    let f = Closure::cast_ref(&f);
    fold_entries(raw_ref(&m))
        .into_iter()
        .fold(init, |acc, (k, _)| f.apply2(acc, k))
}

/// `Std.HashSet.filter f m`.
#[lean_obj::lean_export("Std.HashSet.filter", erased = [0], boxed, red_arg(x3, x4))]
pub fn hash_set_filter(
    _beq: &BEq<Obj>,
    _hash: &Hashable<Obj>,
    f: Obj,
    m: HashSet<Obj>,
) -> HashSet<Obj> {
    let f = Closure::cast_ref(&f);
    set(filter(raw_ref(&m), |k, _| {
        f.apply1(k.clone()).unbox() == Some(1)
    }))
}

/// `Std.HashSet.ofArray l`: the elements inserted in order with `insertIfNew` (`unitOfArray`).
#[lean_obj::lean_export("Std.HashSet.ofArray", erased = [0], red_arg(x1, x2, x3))]
pub fn hash_set_of_array(beq: BEq<Obj>, hash: Hashable<Obj>, l: LArray<Obj>) -> HashSet<Obj> {
    let inst = Inst {
        beq: &beq,
        hash: &hash,
    };
    let mut m = empty_with_capacity(&Nat::small(8));
    for a in l.iter() {
        m = insert_if_new(&inst, m, a.clone(), unit());
    }
    set(m)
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
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.HashSet.term_~m_", module = "Std.Data.HashSet.Basic")] pub c_l_std_hashset_term_x7em "Std.HashSet.term_~m_" = {
        let x_1 = c_l_std_hashset_term_x7em_00_closed_12();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashset_term_x7em_00_closed_0 "Std.HashSet.term_~m_._closed_0" = {
        let x_1 = s("Std");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashset_term_x7em_00_closed_1 "Std.HashSet.term_~m_._closed_1" = {
        let x_1 = s("HashSet");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashset_term_x7em_00_closed_10 "Std.HashSet.term_~m_._closed_10" = {
        let x_1 = boxed(51);
        let x_2 = c_l_std_hashset_term_x7em_00_closed_9();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashset_term_x7em_00_closed_11 "Std.HashSet.term_~m_._closed_11" = {
        let x_1 = c_l_std_hashset_term_x7em_00_closed_10();
        let x_2 = c_l_std_hashset_term_x7em_00_closed_7();
        let x_3 = c_l_std_hashset_term_x7em_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashset_term_x7em_00_closed_12 "Std.HashSet.term_~m_._closed_12" = {
        let x_1 = c_l_std_hashset_term_x7em_00_closed_11();
        let x_2 = boxed(50);
        let x_3 = c_l_std_hashset_term_x7em_00_closed_3();
        let x_4 = ctor(4, [x_3.clone(), x_2.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashset_term_x7em_00_closed_2 "Std.HashSet.term_~m_._closed_2" = {
        let x_1 = s("term_~m_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashset_term_x7em_00_closed_3 "Std.HashSet.term_~m_._closed_3" = {
        let x_1 = c_l_std_hashset_term_x7em_00_closed_2();
        let x_2 = c_l_std_hashset_term_x7em_00_closed_1();
        let x_3 = c_l_std_hashset_term_x7em_00_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashset_term_x7em_00_closed_4 "Std.HashSet.term_~m_._closed_4" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashset_term_x7em_00_closed_5 "Std.HashSet.term_~m_._closed_5" = {
        let x_1 = c_l_std_hashset_term_x7em_00_closed_4();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashset_term_x7em_00_closed_6 "Std.HashSet.term_~m_._closed_6" = {
        let x_1 = s(" ~m ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashset_term_x7em_00_closed_7 "Std.HashSet.term_~m_._closed_7" = {
        let x_1 = c_l_std_hashset_term_x7em_00_closed_6();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashset_term_x7em_00_closed_8 "Std.HashSet.term_~m_._closed_8" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_hashset_term_x7em_00_closed_9 "Std.HashSet.term_~m_._closed_9" = {
        let x_1 = c_l_std_hashset_term_x7em_00_closed_8();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
}
