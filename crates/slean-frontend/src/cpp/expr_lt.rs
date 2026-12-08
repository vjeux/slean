//! Port of Lean v4.36.0's `src/library/expr_lt.cpp` (Copyright Microsoft Corporation,
//! Apache 2.0) and the orders it uses from `src/util/name.cpp`, `src/kernel/level.cpp` and
//! `src/util/kvmap.cpp`: `Expr.quickLt` (hashes first) and `Expr.lt` (structural).

use super::crosscheck;
use super::expr_eq::is_equal;
use super::level::level_eq;
use super::obj::*;
use slean_rt::lean::*;
use std::cmp::Ordering;

unsafe extern "C-unwind" {
    /// `DataValue.getBoolEx` (`src/Lean/Data/KVMap.lean`): owned argument.
    fn lean_data_value_bool(d: *mut lean_object) -> u8;
}

/// The components of a name from the root (C++ `copy_limbs`).
fn limbs(n: &ObjRef) -> Vec<&ObjRef> {
    let mut v = Vec::new();
    let mut p = n;
    while !p.is_scalar() {
        v.push(p);
        p = p.field(0);
    }
    v.reverse();
    v
}

/// C++ `name::cmp_core`: component by component; numbers before strings; strings by
/// `String.lt`, numbers by `Nat.lt`.
pub fn name_cmp(a: &ObjRef, b: &ObjRef) -> Ordering {
    let (la, lb) = (limbs(a), limbs(b));
    for (x, y) in la.iter().zip(lb.iter()) {
        let (kx, ky) = (x.tag(), y.tag());
        if kx != ky {
            // Tag 1 is `Name.str`, 2 is `Name.num`.
            return if kx == 1 {
                Ordering::Greater
            } else {
                Ordering::Less
            };
        }
        let (vx, vy) = (x.field(1).raw(), y.field(1).raw());
        let (lt, gt) = unsafe {
            if kx == 1 {
                (lean_string_lt(vx, vy), lean_string_lt(vy, vx))
            } else {
                (lean_nat_lt(vx, vy), lean_nat_lt(vy, vx))
            }
        };
        if lt {
            return Ordering::Less;
        }
        if gt {
            return Ordering::Greater;
        }
    }
    la.len().cmp(&lb.len())
}

fn name_lt(a: &ObjRef, b: &ObjRef) -> bool {
    name_cmp(a, b) == Ordering::Less
}

fn nat_lt(a: &ObjRef, b: &ObjRef) -> bool {
    unsafe { lean_nat_lt(a.raw(), b.raw()) }
}

/// C++ `literal < literal`: `natVal` (tag 0) before `strVal` (tag 1), then by value.
fn lit_lt(a: &ObjRef, b: &ObjRef) -> bool {
    if a.tag() != b.tag() {
        return a.tag() < b.tag();
    }
    if a.tag() == 1 {
        unsafe { lean_string_lt(a.field(0).raw(), b.field(0).raw()) }
    } else {
        nat_lt(a.field(0), b.field(0))
    }
}

/// C++ `data_value < data_value`: by constructor (`ofString`, `ofBool`, `ofName`, `ofNat`, ...),
/// then by value for the first four.
fn data_value_lt(a: &ObjRef, b: &ObjRef) -> bool {
    if a.tag() != b.tag() {
        return a.tag() < b.tag();
    }
    let get_bool = |d: &ObjRef| unsafe { lean_data_value_bool(d.to_obj_arg()) != 0 };
    match a.tag() {
        0 => unsafe { lean_string_lt(a.field(0).raw(), b.field(0).raw()) },
        1 => !get_bool(a) && get_bool(b),
        2 => name_lt(a.field(0), b.field(0)),
        3 => nat_lt(a.field(0), b.field(0)),
        _ => false,
    }
}

/// C++ `pair_ref<name, data_value> <`: by name, then by value.
fn kv_lt(a: &ObjRef, b: &ObjRef) -> bool {
    if !name_eq(a.field(0), b.field(0)) {
        name_lt(a.field(0), b.field(0))
    } else {
        data_value_lt(a.field(1), b.field(1))
    }
}

/// C++ `list_ref<kvmap_entry> <` (`src/runtime/list_ref.h`).
fn kvmap_lt(l1: &ObjRef, l2: &ObjRef) -> bool {
    let (mut it1, mut it2) = (l1, l2);
    while !it1.is_scalar() && !it2.is_scalar() {
        if it1.ptr_eq(it2) {
            return false;
        }
        let (h1, h2) = (it1.field(0), it2.field(0));
        if kv_lt(h1, h2) {
            return true;
        }
        if kv_lt(h2, h1) {
            return false;
        }
        it1 = it1.field(1);
        it2 = it2.field(1);
    }
    it1.is_scalar() && !it2.is_scalar()
}

/// C++ `is_lt(level, level, use_hash)` (`src/kernel/level.cpp`).
pub fn level_lt(a: &Level, b: &Level, use_hash: bool) -> bool {
    if a.ptr_eq(b) {
        return false;
    }
    let (da, db) = (a.depth(), b.depth());
    if da < db {
        return true;
    }
    if da > db {
        return false;
    }
    if a.kind() != b.kind() {
        return (a.kind() as u8) < (b.kind() as u8);
    }
    if use_hash {
        if a.hash() < b.hash() {
            return true;
        }
        if a.hash() > b.hash() {
            return false;
        }
    }
    if level_eq(a, b) {
        return false;
    }
    match a.kind() {
        LevelKind::Zero => unreachable!(),
        LevelKind::Param | LevelKind::MVar => name_lt(a.id(), b.id()),
        LevelKind::Max | LevelKind::IMax => {
            if !level_eq(a.lhs(), b.lhs()) {
                level_lt(a.lhs(), b.lhs(), use_hash)
            } else {
                level_lt(a.rhs(), b.rhs(), use_hash)
            }
        }
        LevelKind::Succ => level_lt(a.succ_of(), b.succ_of(), use_hash),
    }
}

/// C++ `is_lt(levels, levels, use_hash)`.
fn levels_lt(as_: &ObjRef, bs: &ObjRef, use_hash: bool) -> bool {
    if as_.is_scalar() {
        return !bs.is_scalar();
    }
    if bs.is_scalar() {
        return false;
    }
    let (ha, hb) = (Level::of(as_.field(0)), Level::of(bs.field(0)));
    if level_eq(ha, hb) {
        levels_lt(as_.field(1), bs.field(1), use_hash)
    } else {
        level_lt(ha, hb, use_hash)
    }
}

/// C++ `is_lt(expr, expr, use_hash, lctx = nullptr)`.
pub fn is_lt(a: &Expr, b: &Expr, use_hash: bool) -> bool {
    if a.ptr_eq(b) {
        return false;
    }
    if a.kind() != b.kind() {
        return (a.kind() as u8) < (b.kind() as u8);
    }
    if use_hash {
        if a.hash() < b.hash() {
            return true;
        }
        if a.hash() > b.hash() {
            return false;
        }
    }
    if is_equal(a, b) {
        return false;
    }
    match a.kind() {
        ExprKind::Lit => lit_lt(a.lit_value(), b.lit_value()),
        ExprKind::BVar => nat_lt(a.bvar_idx(), b.bvar_idx()),
        ExprKind::MData => {
            if !is_equal(a.mdata_expr(), b.mdata_expr()) {
                is_lt(a.mdata_expr(), b.mdata_expr(), use_hash)
            } else {
                kvmap_lt(a.mdata_data(), b.mdata_data())
            }
        }
        ExprKind::Proj => {
            if !is_equal(a.proj_expr(), b.proj_expr()) {
                is_lt(a.proj_expr(), b.proj_expr(), use_hash)
            } else if !name_eq(a.proj_sname(), b.proj_sname()) {
                name_lt(a.proj_sname(), b.proj_sname())
            } else {
                nat_lt(a.proj_idx(), b.proj_idx())
            }
        }
        ExprKind::Const => {
            if !name_eq(a.const_name(), b.const_name()) {
                name_lt(a.const_name(), b.const_name())
            } else {
                levels_lt(a.const_levels(), b.const_levels(), use_hash)
            }
        }
        ExprKind::App => {
            if !is_equal(a.app_fn(), b.app_fn()) {
                is_lt(a.app_fn(), b.app_fn(), use_hash)
            } else {
                is_lt(a.app_arg(), b.app_arg(), use_hash)
            }
        }
        ExprKind::Lambda | ExprKind::Pi => {
            if !is_equal(a.binding_domain(), b.binding_domain()) {
                is_lt(a.binding_domain(), b.binding_domain(), use_hash)
            } else {
                is_lt(a.binding_body(), b.binding_body(), use_hash)
            }
        }
        ExprKind::Let => {
            if a.let_nondep() != b.let_nondep() {
                !a.let_nondep() & b.let_nondep()
            } else if !is_equal(a.let_type(), b.let_type()) {
                is_lt(a.let_type(), b.let_type(), use_hash)
            } else if !is_equal(a.let_value(), b.let_value()) {
                is_lt(a.let_value(), b.let_value(), use_hash)
            } else {
                is_lt(a.let_body(), b.let_body(), use_hash)
            }
        }
        ExprKind::Sort => level_lt(
            Level::of(a.sort_level()),
            Level::of(b.sort_level()),
            use_hash,
        ),
        ExprKind::FVar => name_lt(a.fvar_name(), b.fvar_name()),
        ExprKind::MVar => name_lt(a.mvar_name(), b.mvar_name()),
    }
}

/// The C++ entry points hold a reference to each argument for the duration of the call
/// (`expr(a, true)`).
fn lt_entry(a: *mut lean_object, b: *mut lean_object, use_hash: bool) -> u8 {
    // SAFETY: borrowed `Expr`s; the extra references mirror the C++ temporaries.
    unsafe {
        let ea = Expr::from_owned({
            lean_inc(a);
            a
        });
        let eb = Expr::from_owned({
            lean_inc(b);
            b
        });
        is_lt(&ea, &eb, use_hash) as u8
    }
}

type F = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> u8;

/// `Expr.quickLt` (`lean_expr_quick_lt`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_quick_lt(a: *mut lean_object, b: *mut lean_object) -> u8 {
    crosscheck::scalar_call(
        "lean_expr_quick_lt",
        || lt_entry(a, b, true),
        // SAFETY: `F` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F>("lean_expr_quick_lt").map(|f| f(a, b)) },
    )
}

/// `Expr.lt` (`lean_expr_lt`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_lt(a: *mut lean_object, b: *mut lean_object) -> u8 {
    crosscheck::scalar_call(
        "lean_expr_lt",
        || lt_entry(a, b, false),
        // SAFETY: `F` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F>("lean_expr_lt").map(|f| f(a, b)) },
    )
}
