//! Universe levels over Lean objects (`kernel/level.cpp` of Lean v4.36.0).
//!
//! `Level.zero` may be a boxed scalar; `succ` (tag 1), `max` (2), `imax` (3), `param` (4),
//! `mvar` (5) are constructor objects with cached data.

use crate::obj::ObjExt as _;
use crate::obj::{Obj, list_iter, list_of};
use lean_obj::Value as _;
use lean_types::init::prelude::Name;
use lean_types::lean::level::{Level, LevelApi as _};

/// `level_kind`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum LevelKind {
    Zero,
    Succ,
    Max,
    IMax,
    Param,
    MVar,
}

/// `kind`.
#[inline]
pub(crate) fn level_kind(l: &Obj) -> LevelKind {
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

pub(crate) fn succ_of(l: &Obj) -> &Obj {
    l.field(0)
}
pub(crate) fn level_lhs(l: &Obj) -> &Obj {
    l.field(0)
}
pub(crate) fn level_rhs(l: &Obj) -> &Obj {
    l.field(1)
}
pub(crate) fn param_id(l: &Obj) -> &Obj {
    l.field(0)
}
pub(crate) fn level_id(l: &Obj) -> &Obj {
    l.field(0)
}

pub(crate) fn mk_succ(l: &Obj) -> Obj {
    Level::succ(Level::cast_ref(l).clone()).into_obj()
}
pub(crate) fn mk_max_core(a: &Obj, b: &Obj) -> Obj {
    Level::max(Level::cast_ref(a).clone(), Level::cast_ref(b).clone()).into_obj()
}
pub(crate) fn mk_imax_core(a: &Obj, b: &Obj) -> Obj {
    Level::imax(Level::cast_ref(a).clone(), Level::cast_ref(b).clone()).into_obj()
}
pub(crate) fn mk_univ_param(n: &Obj) -> Obj {
    Level::param(Name::cast_ref(n).clone()).into_obj()
}

// `initialize_level`'s persistent levels (C++ builds them at initialization, outside any
// heartbeat budget; `LeanLazy` builds them on first use under a heartbeat save/restore).
static LEVEL_ZERO: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| Level::zero().into_obj());
static LEVEL_ONE: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| mk_succ(LEVEL_ZERO.get()));

/// `initialize_level`.
pub(crate) fn initialize_level() {
    LEVEL_ZERO.get();
    LEVEL_ONE.get();
}

/// `mk_level_zero`.
pub(crate) fn mk_level_zero() -> &'static Obj {
    LEVEL_ZERO.get()
}

/// `lparams_to_levels`.
pub(crate) fn lparams_to_levels(ps: &Obj) -> Obj {
    let ls: Vec<Obj> = list_iter(ps).map(mk_univ_param).collect();
    list_of(&ls)
}
