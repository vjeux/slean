//! Universe levels over Lean objects (`kernel/level.cpp` of Lean v4.36.0).
//!
//! `Level.zero` may be a boxed scalar; `succ` (tag 1), `max` (2), `imax` (3), `param` (4),
//! `mvar` (5) are constructor objects with cached data.

use crate::name::*;
use crate::obj::ObjExt as _;
use crate::obj::{Obj, list_head, list_is_nil, list_iter, list_of, list_tail};
use lean_obj::Value as _;
use lean_types::init::prelude::Name;
use lean_types::lean::level::{Level, LevelApi as _};

/// `level_kind`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum LevelKind {
    Zero,
    Succ,
    Max,
    IMax,
    Param,
    MVar,
}

/// `kind`.
#[inline]
pub fn level_kind(l: &Obj) -> LevelKind {
    if l.is_scalar() {
        return LevelKind::Zero;
    }
    match l.obj_tag() {
        0 => LevelKind::Zero,
        1 => LevelKind::Succ,
        2 => LevelKind::Max,
        3 => LevelKind::IMax,
        4 => LevelKind::Param,
        _ => LevelKind::MVar,
    }
}

pub fn is_zero(l: &Obj) -> bool {
    level_kind(l) == LevelKind::Zero
}
pub fn is_succ(l: &Obj) -> bool {
    level_kind(l) == LevelKind::Succ
}
pub fn is_max(l: &Obj) -> bool {
    level_kind(l) == LevelKind::Max
}
pub fn is_param(l: &Obj) -> bool {
    level_kind(l) == LevelKind::Param
}
pub fn succ_of(l: &Obj) -> &Obj {
    l.field(0)
}
pub fn level_lhs(l: &Obj) -> &Obj {
    l.field(0)
}
pub fn level_rhs(l: &Obj) -> &Obj {
    l.field(1)
}
pub fn param_id(l: &Obj) -> &Obj {
    l.field(0)
}
pub fn level_id(l: &Obj) -> &Obj {
    l.field(0)
}

/// The cached `Level.data`, read in place (`leanprover/lean4#17084`: Lean's accessors take and
/// release a reference per read); `Level.zero`, a scalar, stores none and has Lean's constant data.
#[inline]
fn data_of(l: &Obj) -> u64 {
    Level::cast_ref(l).data()
}

/// `hash`.
#[inline]
pub fn level_hash(l: &Obj) -> u32 {
    data_of(l) as u32
}
/// `get_depth`.
#[inline]
pub fn get_depth(l: &Obj) -> u32 {
    (data_of(l) >> 40) as u32
}
/// `has_param`.
#[inline]
pub fn level_has_param(l: &Obj) -> bool {
    (data_of(l) >> 33) & 1 == 1
}
pub fn mk_succ(l: &Obj) -> Obj {
    Level::succ(Level::cast_ref(l).clone()).into_obj()
}
pub fn mk_max_core(a: &Obj, b: &Obj) -> Obj {
    Level::max(Level::cast_ref(a).clone(), Level::cast_ref(b).clone()).into_obj()
}
pub fn mk_imax_core(a: &Obj, b: &Obj) -> Obj {
    Level::imax(Level::cast_ref(a).clone(), Level::cast_ref(b).clone()).into_obj()
}
pub fn mk_univ_param(n: &Obj) -> Obj {
    Level::param(Name::cast_ref(n).clone()).into_obj()
}

// `initialize_level`'s persistent levels (C++ builds them at initialization, outside any
// heartbeat budget; `LeanLazy` builds them on first use under a heartbeat save/restore).
static LEVEL_ZERO: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| Level::zero().into_obj());
static LEVEL_ONE: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| mk_succ(LEVEL_ZERO.get()));

/// `initialize_level`.
pub fn initialize_level() {
    LEVEL_ZERO.get();
    LEVEL_ONE.get();
}

/// `mk_level_zero`.
pub fn mk_level_zero() -> &'static Obj {
    LEVEL_ZERO.get()
}

/// `mk_level_one`.
pub fn mk_level_one() -> &'static Obj {
    LEVEL_ONE.get()
}

/// `is_explicit`.
pub fn is_explicit(l: &Obj) -> bool {
    match level_kind(l) {
        LevelKind::Zero => true,
        LevelKind::Param | LevelKind::MVar | LevelKind::Max | LevelKind::IMax => false,
        LevelKind::Succ => is_explicit(succ_of(l)),
    }
}

/// `to_offset`: `(l, k)` with `succ^k l` the input.
pub fn to_offset(l: &Obj) -> (Obj, u32) {
    let mut l = l.clone();
    let mut k = 0;
    while is_succ(&l) {
        l = succ_of(&l).clone();
        k += 1;
    }
    (l, k)
}

/// `operator==`.
pub fn level_eq(l1: &Obj, l2: &Obj) -> bool {
    if level_kind(l1) != level_kind(l2) {
        return false;
    }
    if level_hash(l1) != level_hash(l2) {
        return false;
    }
    if l1.ptr_eq(l2) {
        return true;
    }
    match level_kind(l1) {
        LevelKind::Zero => return true,
        LevelKind::Param | LevelKind::MVar => return name_eq(level_id(l1), level_id(l2)),
        LevelKind::Max | LevelKind::IMax | LevelKind::Succ => {
            if get_depth(l1) != get_depth(l2) {
                return false;
            }
        }
    }
    match level_kind(l1) {
        LevelKind::Max | LevelKind::IMax => {
            level_eq(level_lhs(l1), level_lhs(l2)) && level_eq(level_rhs(l1), level_rhs(l2))
        }
        LevelKind::Succ => level_eq(succ_of(l1), succ_of(l2)),
        _ => unreachable!(),
    }
}

/// `mk_max`.
pub fn mk_max(l1: &Obj, l2: &Obj) -> Obj {
    if is_explicit(l1) && is_explicit(l2) {
        if get_depth(l1) >= get_depth(l2) {
            l1.clone()
        } else {
            l2.clone()
        }
    } else if level_eq(l1, l2) || is_zero(l2) {
        l1.clone()
    } else if is_zero(l1) {
        l2.clone()
    } else if is_max(l2) && (level_eq(level_lhs(l2), l1) || level_eq(level_rhs(l2), l1)) {
        l2.clone()
    } else if is_max(l1) && (level_eq(level_lhs(l1), l2) || level_eq(level_rhs(l1), l2)) {
        l1.clone()
    } else {
        let p1 = to_offset(l1);
        let p2 = to_offset(l2);
        if level_eq(&p1.0, &p2.0) {
            if p1.1 > p2.1 { l1.clone() } else { l2.clone() }
        } else {
            drop((p1, p2));
            mk_max_core(l1, l2)
        }
    }
}

/// `is_one`.
pub fn is_one(l: &Obj) -> bool {
    level_eq(l, mk_level_one())
}

/// `is_not_zero`.
pub fn is_not_zero(l: &Obj) -> bool {
    match level_kind(l) {
        LevelKind::Zero | LevelKind::Param | LevelKind::MVar => false,
        LevelKind::Succ => true,
        LevelKind::Max => is_not_zero(level_lhs(l)) || is_not_zero(level_rhs(l)),
        LevelKind::IMax => is_not_zero(level_rhs(l)),
    }
}

/// `mk_imax`.
pub fn mk_imax(l1: &Obj, l2: &Obj) -> Obj {
    if is_not_zero(l2) {
        mk_max(l1, l2)
    } else if is_zero(l2) || is_zero(l1) || is_one(l1) {
        l2.clone()
    } else if level_eq(l1, l2) {
        l1.clone()
    } else {
        mk_imax_core(l1, l2)
    }
}

/// `normalizes_to_zero`.
pub fn normalizes_to_zero(l: &Obj) -> bool {
    match level_kind(l) {
        LevelKind::Zero => true,
        LevelKind::Param | LevelKind::MVar | LevelKind::Succ => false,
        LevelKind::Max => normalizes_to_zero(level_lhs(l)) && normalizes_to_zero(level_rhs(l)),
        LevelKind::IMax => normalizes_to_zero(level_rhs(l)),
    }
}

/// `update_succ`.
pub fn update_succ(l: &Obj, new_arg: &Obj) -> Obj {
    if succ_of(l).ptr_eq(new_arg) {
        l.clone()
    } else {
        mk_succ(new_arg)
    }
}

/// `update_max`.
pub fn update_max(l: &Obj, new_lhs: &Obj, new_rhs: &Obj) -> Obj {
    if level_lhs(l).ptr_eq(new_lhs) && level_rhs(l).ptr_eq(new_rhs) {
        l.clone()
    } else if is_max(l) {
        mk_max(new_lhs, new_rhs)
    } else {
        mk_imax(new_lhs, new_rhs)
    }
}

/// `replace_level_fn`.
pub fn replace_level(l: &Obj, f: &mut impl FnMut(&Obj) -> Option<Obj>) -> Obj {
    if let Some(r) = f(l) {
        return r;
    }
    match level_kind(l) {
        LevelKind::Succ => {
            let a = replace_level(succ_of(l), f);
            update_succ(l, &a)
        }
        LevelKind::Max | LevelKind::IMax => {
            let l1 = replace_level(level_lhs(l), f);
            let l2 = replace_level(level_rhs(l), f);
            update_max(l, &l1, &l2)
        }
        LevelKind::Zero | LevelKind::Param | LevelKind::MVar => l.clone(),
    }
}

/// `instantiate(level, ps, ls)`.
pub fn instantiate_level(l: &Obj, ps: &Obj, ls: &Obj) -> Obj {
    replace_level(l, &mut |l| {
        if !level_has_param(l) {
            Some(l.clone())
        } else if is_param(l) {
            let id = param_id(l);
            let (mut it1, mut it2) = (ps, ls);
            while !list_is_nil(it1) && !list_is_nil(it2) {
                if name_eq(list_head(it1), id) {
                    return Some(list_head(it2).clone());
                }
                it1 = list_tail(it1);
                it2 = list_tail(it2);
            }
            Some(l.clone())
        } else {
            None
        }
    })
}

/// `lparams_to_levels`.
pub fn lparams_to_levels(ps: &Obj) -> Obj {
    let ls: Vec<Obj> = list_iter(ps).map(mk_univ_param).collect();
    list_of(&ls)
}
