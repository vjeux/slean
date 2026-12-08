//! Port of Lean v4.36.0's `src/kernel/expr_eq_fn.cpp` (Copyright Microsoft Corporation,
//! Apache 2.0): structural equality of expressions, `Expr.eqv` (binder names and infos
//! ignored) and `Expr.equal` (compared), with a cache of pairs of shared subterms.

use super::crosscheck;
use super::level::level_eq;
use super::obj::*;
use crate::abi::add_heartbeats;
use slean_rt::lean::*;
use std::collections::HashSet;

unsafe extern "C-unwind" {
    /// `DataValue.beqExp` (`src/Lean/Data/KVMap.lean`): owned arguments.
    fn lean_data_value_beq(a: *mut lean_object, b: *mut lean_object) -> u8;
}

/// C++ `literal == literal`: `natVal` (tag 0) or `strVal` (tag 1), by value.
fn lit_eq(a: &ObjRef, b: &ObjRef) -> bool {
    if a.tag() != b.tag() {
        return false;
    }
    if a.tag() == 1 {
        unsafe { lean_string_eq(a.field(0).raw(), b.field(0).raw()) }
    } else {
        nat_eq(a.field(0), b.field(0))
    }
}

/// C++ `data_value == data_value` (`src/util/kvmap.cpp`).
fn data_value_eq(a: &ObjRef, b: &ObjRef) -> bool {
    if a.ptr_eq(b) {
        return true;
    }
    unsafe { lean_data_value_beq(a.to_obj_arg(), b.to_obj_arg()) != 0 }
}

/// C++ `kvmap == kvmap`: `list_ref` equality of `(Name × DataValue)` pairs.
fn kvmap_eq(l1: &ObjRef, l2: &ObjRef) -> bool {
    let (mut it1, mut it2) = (l1, l2);
    while !it1.is_scalar() && !it2.is_scalar() {
        if it1.ptr_eq(it2) {
            return true;
        }
        let (h1, h2) = (it1.field(0), it2.field(0));
        if !(name_eq(h1.field(0), h2.field(0)) && data_value_eq(h1.field(1), h2.field(1))) {
            return false;
        }
        it1 = it1.field(1);
        it2 = it2.field(1);
    }
    it1.is_scalar() && it2.is_scalar()
}

/// C++ `compare(levels, levels, ==)`.
fn levels_eq(l1: &ObjRef, l2: &ObjRef) -> bool {
    let (mut it1, mut it2) = (list_iter(l1), list_iter(l2));
    loop {
        match (it1.next(), it2.next()) {
            (Some(a), Some(b)) => {
                if !level_eq(Level::of(a), Level::of(b)) {
                    return false;
                }
            }
            (None, None) => return true,
            _ => return false,
        }
    }
}

/// C++ `expr_eq_fn<CompareBinderInfo>`.
struct ExprEq<const COMPARE_BINDER_INFO: bool> {
    cache: Option<HashSet<(usize, usize)>>,
    counter: u64,
}

impl<const COMPARE_BINDER_INFO: bool> ExprEq<COMPARE_BINDER_INFO> {
    fn new() -> Self {
        ExprEq {
            cache: None,
            counter: 0,
        }
    }

    fn check_cache(&mut self, a: &Expr, b: &Expr) -> bool {
        if !a.is_shared() || !b.is_shared() {
            return false;
        }
        let cache = self.cache.get_or_insert_with(HashSet::new);
        !cache.insert((a.raw() as usize, b.raw() as usize))
    }

    fn apply(&mut self, a: &Expr, b: &Expr, root: bool) -> bool {
        if a.ptr_eq(b) {
            return true;
        }
        if a.hash() != b.hash() {
            return false;
        }
        if a.kind() != b.kind() {
            return false;
        }
        match a.kind() {
            ExprKind::BVar => return nat_eq(a.bvar_idx(), b.bvar_idx()),
            ExprKind::Lit => return lit_eq(a.lit_value(), b.lit_value()),
            ExprKind::MVar => return name_eq(a.mvar_name(), b.mvar_name()),
            ExprKind::FVar => return name_eq(a.fvar_name(), b.fvar_name()),
            ExprKind::Sort => {
                return level_eq(Level::of(a.sort_level()), Level::of(b.sort_level()));
            }
            _ => {}
        }
        if !root && self.check_cache(a, b) {
            return true;
        }
        // Comparisons that allocate nothing still count, like in the C++: they are added to the
        // heartbeats when the comparison ends.
        self.counter += 1;
        match a.kind() {
            ExprKind::BVar | ExprKind::Lit | ExprKind::MVar | ExprKind::FVar | ExprKind::Sort => {
                unreachable!()
            }
            ExprKind::MData => {
                self.apply(a.mdata_expr(), b.mdata_expr(), false)
                    && kvmap_eq(a.mdata_data(), b.mdata_data())
            }
            ExprKind::Proj => {
                self.apply(a.proj_expr(), b.proj_expr(), false)
                    && name_eq(a.proj_sname(), b.proj_sname())
                    && nat_eq(a.proj_idx(), b.proj_idx())
            }
            ExprKind::Const => {
                name_eq(a.const_name(), b.const_name())
                    && levels_eq(a.const_levels(), b.const_levels())
            }
            ExprKind::App => {
                if !self.apply(a.app_arg(), b.app_arg(), false) {
                    return false;
                }
                let (mut curr_a, mut curr_b) = (a.app_fn(), b.app_fn());
                loop {
                    if curr_a.kind() != ExprKind::App {
                        break;
                    }
                    if curr_b.kind() != ExprKind::App {
                        return false;
                    }
                    if !self.apply(curr_a.app_arg(), curr_b.app_arg(), false) {
                        return false;
                    }
                    curr_a = curr_a.app_fn();
                    curr_b = curr_b.app_fn();
                }
                self.apply(curr_a, curr_b, false)
            }
            ExprKind::Lambda | ExprKind::Pi => {
                self.apply(a.binding_domain(), b.binding_domain(), false)
                    && self.apply(a.binding_body(), b.binding_body(), false)
                    && (!COMPARE_BINDER_INFO || name_eq(a.binding_name(), b.binding_name()))
                    && (!COMPARE_BINDER_INFO || a.binding_info() == b.binding_info())
            }
            ExprKind::Let => {
                self.apply(a.let_type(), b.let_type(), false)
                    && self.apply(a.let_value(), b.let_value(), false)
                    && self.apply(a.let_body(), b.let_body(), false)
                    && a.let_nondep() == b.let_nondep()
                    && (!COMPARE_BINDER_INFO || name_eq(a.let_name(), b.let_name()))
            }
        }
    }
}

impl<const COMPARE_BINDER_INFO: bool> Drop for ExprEq<COMPARE_BINDER_INFO> {
    fn drop(&mut self) {
        if self.counter > 0 {
            add_heartbeats(self.counter);
        }
    }
}

/// C++ `is_equal` (`expr == expr`): binder names and infos ignored.
pub fn is_equal(a: &Expr, b: &Expr) -> bool {
    ExprEq::<false>::new().apply(a, b, true)
}

type F = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> u8;

/// `Expr.eqv` (`lean_expr_eqv`): alpha equivalence; arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_eqv(a: *mut lean_object, b: *mut lean_object) -> u8 {
    crosscheck::scalar_call(
        "lean_expr_eqv",
        // SAFETY: borrowed `Expr`s.
        || unsafe { ExprEq::<false>::new().apply(Expr::borrow(&a), Expr::borrow(&b), true) as u8 },
        // SAFETY: `F` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F>("lean_expr_eqv").map(|f| f(a, b)) },
    )
}

/// `Expr.equal` (`lean_expr_equal`): also compares binder names and infos; arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_equal(a: *mut lean_object, b: *mut lean_object) -> u8 {
    crosscheck::scalar_call(
        "lean_expr_equal",
        // SAFETY: borrowed `Expr`s.
        || unsafe { ExprEq::<true>::new().apply(Expr::borrow(&a), Expr::borrow(&b), true) as u8 },
        // SAFETY: `F` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F>("lean_expr_equal").map(|f| f(a, b)) },
    )
}
