//! Substitution and traversal over Lean expressions: the kernel's uses of
//! `kernel/replace_fn.cpp`, `kernel/instantiate.cpp`, `kernel/abstract.cpp`,
//! `kernel/for_each_fn.cpp`, `kernel/find_fn.h`, `kernel/expr_eq_fn.cpp` and the
//! loose-bound-variable functions of `kernel/expr.cpp` (Lean v4.36.0).
//!
//! The utilities the frontend also uses are slean-leanobj's ports, called through views of the
//! same objects ([`as_expr`]); the kernel-only ones (`abstract`, `instantiate_lparams`,
//! `cheap_beta_reduce`, `infer_implicit`) are here.

use crate::declaration::ConstantInfo;
use crate::expr::*;
use crate::level::instantiate_level;
use crate::name::name_eq;
use crate::nat::Nat;
use crate::obj::{Obj, list_head, list_is_nil, list_tail};
use slean_leanobj::obj::Expr;

/// `o` viewed as slean-leanobj's [`Expr`]: both are a single `lean_object` pointer.
#[inline]
fn as_expr(o: &Obj) -> &Expr {
    // SAFETY: `Obj` and `Expr` are `#[repr(transparent)]` over a `lean_object` pointer.
    unsafe { &*(o as *const Obj).cast::<Expr>() }
}

/// An [`Expr`] viewed as an [`Obj`].
#[inline]
fn as_obj(e: &Expr) -> &Obj {
    // SAFETY: as in `as_expr`.
    unsafe { &*(e as *const Expr).cast::<Obj>() }
}

/// An owned [`Expr`] as an owned [`Obj`].
#[inline]
fn into_obj(e: Expr) -> Obj {
    // SAFETY: the reference `e` owned moves to the new handle.
    unsafe { Obj::from_owned(lean_obj::ffi::into_raw(e)) }
}

/// An owned [`Obj`] as an owned [`Expr`].
#[inline]
fn into_expr(o: Obj) -> Expr {
    // SAFETY: the reference `o` owned moves to the new handle, an expression.
    unsafe { lean_obj::ffi::from_raw::<Expr>(o.into_raw()) }
}

/// The objects of `s` as slean-leanobj's [`Expr`]s.
#[inline]
fn as_exprs(s: &[Obj]) -> &[Expr] {
    // SAFETY: `Obj` and `Expr` are `#[repr(transparent)]` over a `lean_object` pointer.
    unsafe { std::slice::from_raw_parts(s.as_ptr().cast::<Expr>(), s.len()) }
}

/// `replace(e, f)` with an offset-aware `f` (`replace_rec_fn`, cache on).
pub fn replace_offset(e: &Obj, f: &mut impl FnMut(&Obj, u32) -> Option<Obj>) -> Obj {
    into_obj(slean_leanobj::replace::replace(as_expr(e), |m, offset| {
        f(as_obj(m), offset).map(into_expr)
    }))
}

/// `instantiate(e, n, s)`.
pub fn instantiate(e: &Obj, subst: &[Obj]) -> Obj {
    // `instantiate(e, 0, n, s)` returns early on `0 >= get_loose_bvar_range(e) || n == 0`, as
    // `lean_expr_instantiate_core` does.
    into_obj(slean_leanobj::instantiate::instantiate_core(
        as_expr(e),
        as_exprs(subst),
        false,
    ))
}

/// `instantiate(e, s)`.
pub fn instantiate1(e: &Obj, s: &Obj) -> Obj {
    instantiate(e, std::slice::from_ref(s))
}

/// `instantiate_rev(a, n, subst)`.
pub fn instantiate_rev(a: &Obj, subst: &[Obj]) -> Obj {
    into_obj(slean_leanobj::instantiate::instantiate_core(
        as_expr(a),
        as_exprs(subst),
        true,
    ))
}

/// `abstract(e, n, subst)`: replaces the free variables `subst[..n]` by bound variables.
pub fn abstract_range(e: &Obj, n: usize, subst: &[Obj]) -> Obj {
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
pub fn lower_loose_bvars(e: &Obj, s: u32, d: u32) -> Obj {
    into_obj(slean_leanobj::loose_bvars::lower_loose_bvars(
        as_expr(e),
        s,
        d,
    ))
}

/// `lift_loose_bvars(e, s, d)`.
pub fn lift_loose_bvars(e: &Obj, s: u32, d: u32) -> Obj {
    into_obj(slean_leanobj::loose_bvars::lift_loose_bvars(
        as_expr(e),
        s,
        d,
    ))
}

/// `for_each(e, f(e, offset))`.
pub fn for_each_offset(e: &Obj, f: &mut impl FnMut(&Obj, u32) -> bool) {
    slean_leanobj::for_each::for_each_offset(as_expr(e), |m, offset| f(as_obj(m), offset));
}

/// `find(e, p)`: a copy of the first subterm satisfying `p`.
pub fn find_offset(e: &Obj, p: &mut impl FnMut(&Obj, u32) -> bool) -> Option<Obj> {
    let mut result: Option<Obj> = None;
    for_each_offset(e, &mut |e, offset| {
        if result.is_some() {
            false
        } else if p(e, offset) {
            result = Some(e.clone());
            false
        } else {
            true
        }
    });
    result
}

/// `has_loose_bvar(e, i)`.
pub fn has_loose_bvar(e: &Obj, i: u32) -> bool {
    slean_leanobj::loose_bvars::has_loose_bvar(as_expr(e), i)
}

/// `operator==` on expressions (`is_equal`): structural, up to binder names and infos; charges
/// a heartbeat per compound node compared, as `expr_eq_fn` does.
pub fn is_equal(a: &Obj, b: &Obj) -> bool {
    slean_leanobj::expr_eq::is_equal(as_expr(a), as_expr(b))
}

/// `cheap_beta_reduce`.
pub fn cheap_beta_reduce(e: &Obj) -> Obj {
    if !is_app(e) {
        return e.clone();
    }
    let mut f = get_app_fn(e).clone();
    if !is_lambda(&f) {
        return e.clone();
    }
    let mut args: Args = Args::new();
    get_app_args(e, &mut args);
    let mut i = 0;
    while is_lambda(&f) && i < args.len() {
        i += 1;
        f = binding_body(&f).clone();
    }
    if !has_loose_bvars(&f) {
        mk_app_n(&f, &args[i..])
    } else if is_bvar(&f) {
        let k = Nat::view(bvar_idx(&f)).get_small_value();
        mk_app_n(&args[i - k - 1], &args[i..])
    } else {
        e.clone()
    }
}

/// `map_reuse` on a `levels` list.
fn map_reuse_levels(l: &Obj, f: &mut impl FnMut(&Obj) -> Obj) -> Obj {
    if list_is_nil(l) {
        return l.clone();
    }
    let mut cells: Vec<&Obj> = Vec::new();
    let mut c = l;
    while !list_is_nil(c) {
        cells.push(c);
        c = list_tail(c);
    }
    let mut it = cells.len();
    while it > 0 {
        it -= 1;
        let curr = cells[it];
        let h = list_head(curr);
        let new_h = f(h);
        if !new_h.ptr_eq(h) {
            let t = list_tail(curr);
            let mut r = crate::obj::list_cons(&new_h, t);
            drop(new_h);
            while it > 0 {
                it -= 1;
                let curr = cells[it];
                let nh = f(list_head(curr));
                r = crate::obj::list_cons(&nh, &r);
            }
            return r;
        }
    }
    l.clone()
}

/// `instantiate_lparams(e, lps, ls)`.
pub fn instantiate_lparams(e: &Obj, lps: &Obj, ls: &Obj) -> Obj {
    if !has_univ_param(e) {
        return e.clone();
    }
    replace_offset(e, &mut |e, _| {
        if !has_univ_param(e) {
            return Some(e.clone());
        }
        if is_const(e) {
            let nl = map_reuse_levels(const_levels(e), &mut |l| instantiate_level(l, lps, ls));
            Some(update_const(e, &nl))
        } else if is_sort(e) {
            let l = instantiate_level(sort_level(e), lps, ls);
            Some(update_sort(e, &l))
        } else {
            None
        }
    })
}

/// `instantiate_type_lparams`.
pub fn instantiate_type_lparams(info: &ConstantInfo, ls: &Obj) -> Obj {
    if info.get_num_lparams() != crate::obj::list_length(ls) {
        panic!("#universes mismatch at instantiateTypeLevelParams");
    }
    if list_is_nil(ls) || !has_univ_param(info.get_type()) {
        return info.get_type().clone();
    }
    instantiate_lparams(info.get_type(), info.get_lparams(), ls)
}

/// `instantiate_value_lparams`.
pub fn instantiate_value_lparams(info: &ConstantInfo, ls: &Obj) -> Obj {
    if info.get_num_lparams() != crate::obj::list_length(ls) {
        panic!("#universes mismatch at instantiateValueLevelParams");
    }
    if list_is_nil(ls) || !has_univ_param(&info.get_value()) {
        return info.get_value();
    }
    instantiate_lparams(&info.get_value(), info.get_lparams(), ls)
}

fn has_loose_bvars_in_domain(b: &Obj, vidx: u32, strict: bool) -> bool {
    if is_pi(b) {
        if has_loose_bvar(binding_domain(b), vidx) {
            if binding_info(b).is_explicit()
                || has_loose_bvars_in_domain(binding_body(b), 0, strict)
            {
                return true;
            }
        }
        has_loose_bvars_in_domain(binding_body(b), vidx + 1, strict)
    } else if !strict {
        has_loose_bvar(b, vidx)
    } else {
        false
    }
}

fn infer_implicit_n(t: &Obj, num_params: u32, strict: bool) -> Obj {
    if num_params == 0 {
        t.clone()
    } else if is_pi(t) {
        let new_body = infer_implicit_n(binding_body(t), num_params - 1, strict);
        if !binding_info(t).is_explicit() {
            update_binding(t, binding_domain(t), &new_body)
        } else if has_loose_bvars_in_domain(&new_body, 0, strict) {
            update_binding_bi(t, binding_domain(t), &new_body, BinderInfo::Implicit)
        } else {
            update_binding(t, binding_domain(t), &new_body)
        }
    } else {
        t.clone()
    }
}

/// `infer_implicit(t, strict)`.
pub fn infer_implicit(t: &Obj, strict: bool) -> Obj {
    infer_implicit_n(t, u32::MAX, strict)
}
