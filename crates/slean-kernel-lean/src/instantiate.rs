//! Substitution and traversal over Lean expressions: the kernel's uses of
//! `kernel/replace_fn.cpp`, `kernel/instantiate.cpp`, `kernel/abstract.cpp`,
//! `kernel/for_each_fn.cpp`, `kernel/find_fn.h`, `kernel/expr_eq_fn.cpp` and the
//! loose-bound-variable functions of `kernel/expr.cpp` (Lean v4.36.0).
//!
//! The utilities the frontend also uses are slean-leanobj's ports, called through views of the
//! same objects ([`as_expr`]); the kernel-only ones (`abstract`, `instantiate_lparams`,
//! `cheap_beta_reduce`, `infer_implicit`) are here.

use crate::expr::*;
use crate::name::name_eq;
use crate::nat::Nat;
use crate::obj::Obj;
use lean_obj::Value as _;
use slean_leanobj::obj::Expr;

/// `o` viewed as slean-leanobj's [`Expr`] (lean-types' typed view of the same object).
#[inline]
fn as_expr(o: &Obj) -> &Expr {
    Expr::cast_ref(o)
}

/// An [`Expr`] viewed as an [`Obj`].
#[inline]
fn as_obj(e: &Expr) -> &Obj {
    e.obj()
}

/// An owned [`Expr`] as an owned [`Obj`].
#[inline]
fn into_obj(e: Expr) -> Obj {
    e.into_obj()
}

/// An owned [`Obj`] as an owned [`Expr`].
#[inline]
fn into_expr(o: Obj) -> Expr {
    Expr::from_obj(o)
}

/// `replace(e, f)` with an offset-aware `f` (`replace_rec_fn`, cache on).
pub(crate) fn replace_offset(e: &Obj, f: &mut impl FnMut(&Obj, u32) -> Option<Obj>) -> Obj {
    into_obj(slean_leanobj::replace::replace(as_expr(e), |m, offset| {
        f(as_obj(m), offset).map(into_expr)
    }))
}

/// `instantiate(e, n, s)`.
pub(crate) fn instantiate(e: &Obj, subst: &[Obj]) -> Obj {
    // `instantiate(e, 0, n, s)` returns early on `0 >= get_loose_bvar_range(e) || n == 0`, as
    // `lean_expr_instantiate_core` does.
    into_obj(slean_leanobj::instantiate::instantiate_core(
        as_expr(e),
        subst,
        false,
    ))
}

/// `instantiate(e, s)`.
pub(crate) fn instantiate1(e: &Obj, s: &Obj) -> Obj {
    instantiate(e, std::slice::from_ref(s))
}

/// `abstract(e, n, subst)`: replaces the free variables `subst[..n]` by bound variables.
pub(crate) fn abstract_range(e: &Obj, n: usize, subst: &[Obj]) -> Obj {
    if !has_fvar(e) {
        return e.clone();
    }
    replace_offset(e, &mut |m, offset| {
        if !has_fvar(m) {
            return Some(m.clone());
        }
        if is_fvar(m) {
            let mut i = n;
            while i > 0 {
                i -= 1;
                if name_eq(fvar_name(&subst[i]), fvar_name(m)) {
                    let idx = Nat::from_u64(u64::from(offset) + (n - i - 1) as u64);
                    return Some(mk_bvar(&idx));
                }
            }
            return None;
        }
        None
    })
}

/// `lower_loose_bvars(e, s, d)`.
pub(crate) fn lower_loose_bvars(e: &Obj, s: u32, d: u32) -> Obj {
    into_obj(slean_leanobj::loose_bvars::lower_loose_bvars(
        as_expr(e),
        s,
        d,
    ))
}

/// `has_loose_bvar(e, i)`.
pub(crate) fn has_loose_bvar(e: &Obj, i: u32) -> bool {
    slean_leanobj::loose_bvars::has_loose_bvar(as_expr(e), i)
}
