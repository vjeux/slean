//! Port of Lean v4.34.1's `src/Lean/Meta/Tactic/Grind/MarkNestedSubsingletons.lean` (Copyright
//! Microsoft Corporation, Apache 2.0): nested proofs and `Decidable` instances wrapped in
//! `Lean.Grind.nestedProof`/`nestedDecidable`, which the congruence closure treats specially.
//!
//! The GrindM entry points (`markNestedSubsingletons`, `markProof`) and the recognizers are
//! ported; the traversal keeps Lean's cache (`Std.HashMap ExprPtr Expr`, fresh per call) in a
//! local map. The `M`-typed auxiliary definitions stay Lean's for their other callers.
//!
//! Safe code over lean-types handles and slean-meta's `MetaOps`;
//! entries from export!.

use crate::grind::handles::Res;
use crate::grind::meta_calls::infer_type;
use crate::grind::meta_calls::is_prop;
use crate::meta::basic::MetaOps;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::{GrindM, MetaM};
use lean_types::prelude::*;
use slean_rt::containers::HashMapExt;

name! {
    NESTED_PROOF = "Lean.Grind.nestedProof",
    NESTED_DECIDABLE = "Lean.Grind.nestedDecidable",
    DECIDABLE = "Decidable",
}

type Cache = HashMap<ExprPtr, Expr>;

fn meta_of<'b, 'a>(g: &'b mut GrindM<'a>) -> &'b mut MetaM<'a> {
    g.inner_mut().inner_mut().inner_mut()
}

/// `isMarkedSubsingletonConst e`: `Grind.nestedProof` or `Grind.nestedDecidable`.
#[lean_obj::lean_export("Lean.Meta.Grind.isMarkedSubsingletonConst", boxed)]
pub fn is_marked_subsingleton_const(e: &Expr) -> bool {
    match e.view() {
        ExprView::Const { decl_name, .. } => {
            decl_name == NESTED_PROOF.get() || decl_name == NESTED_DECIDABLE.get()
        }
        _ => false,
    }
}

/// `e.getAppFn` and `e.getAppNumArgs`.
fn app_fn_num_args(e: &Expr) -> (&Expr, usize) {
    let mut n = 0;
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        n += 1;
        f = r#fn;
    }
    (f, n)
}

/// `e.getAppFn` and `e.getAppArgs`.
fn app_spine(e: &Expr) -> (Expr, Vec<Expr>) {
    let mut args = Vec::new();
    let mut f = e;
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        f = r#fn;
    }
    args.reverse();
    (f.clone(), args)
}

/// `isMarkedSubsingletonApp e`: a marker applied to exactly its two arguments (over-applied
/// markers are marked again).
#[lean_obj::lean_export("Lean.Meta.Grind.isMarkedSubsingletonApp", boxed)]
pub fn is_marked_subsingleton_app(e: &Expr) -> bool {
    let (f, n) = app_fn_num_args(e);
    is_marked_subsingleton_const(f) && n == 2
}

/// `isDecidable e` (private): `some p` when `whnfCore e` is `Decidable p`.
fn is_decidable(m: &mut MetaM<'_>, e: Expr) -> Res<Option<Expr>> {
    let e = crate::meta::whnf::exports::whnf_core(m, e)?;
    let (head, args) = spine(&e);
    Ok(app_of(&head, &args, DECIDABLE.get(), 1).map(|a| a[0].clone()))
}

fn cache_insert(cache: &mut Cache, e: &Expr, v: &Expr) {
    let c = std::mem::replace(cache, Cache::empty());
    *cache = c.insert(ExprPtr::mk(e.clone()), v.clone());
}

fn mark(c: &Name, a: Expr, e: Expr) -> Expr {
    Expr::app(Expr::app(Expr::r#const(c.clone(), List::nil()), a), e)
}

/// `markNestedSubsingletons.visit e`.
fn visit(m: &mut MetaM<'_>, cache: &mut Cache, e: &Expr) -> Res<Expr> {
    if is_marked_subsingleton_app(e) {
        return Ok(e.clone()); // `e` is already marked
    }
    // check whether result is cached
    if let Some(r) = cache.get(&ExprPtr::mk(e.clone())) {
        return Ok(r.clone());
    }
    // check whether `e` is a proposition or `Decidable`
    let ty = infer_type(m, e.clone())?;
    if is_prop(m, ty.clone())? {
        let p = preprocess(m, cache, ty)?;
        let e2 = mark(NESTED_PROOF.get(), p, e.clone());
        cache_insert(cache, e, &e2);
        return Ok(e2);
    }
    if let Some(p) = is_decidable(m, ty)? {
        let p = preprocess(m, cache, p)?;
        let e2 = mark(NESTED_DECIDABLE.get(), p, e.clone());
        cache_insert(cache, e, &e2);
        return Ok(e2);
    }
    // Remark: we have to process `Expr.proj` since we only fold projections later during term
    // internalization
    let e2 = match e.view() {
        ExprView::App { .. } => {
            let (f, mut args) = app_spine(e);
            let mut modified = false;
            for i in 0..args.len() {
                let arg = args[i].clone();
                let arg2 = visit(m, cache, &arg)?;
                if !arg.ptr_eq(&arg2) {
                    args[i] = arg2;
                    modified = true;
                }
            }
            if modified {
                args.into_iter().fold(f, Expr::app)
            } else {
                e.clone()
            }
        }
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            let b = visit(m, cache, r#struct)?;
            if b.ptr_eq(r#struct) {
                e.clone()
            } else {
                Expr::proj(type_name.clone(), idx.clone(), b)
            }
        }
        ExprView::Mdata { data_0, expr } => {
            let b = visit(m, cache, expr)?;
            if b.ptr_eq(expr) {
                e.clone()
            } else {
                Expr::mdata(data_0.clone(), b)
            }
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            // Recall that we have `ForallProp.lean`.
            let d2 = visit(m, cache, binder_type)?;
            let b2 = if crate::data::vocab::expr::has_loose_bvars(body) {
                body.clone()
            } else {
                visit(m, cache, body)?
            };
            crate::data::vocab::expr3::update_forall_e_bang(e.clone(), d2, b2)
        }
        _ => return Ok(e.clone()),
    };
    cache_insert(cache, e, &e2);
    Ok(e2)
}

/// `markNestedSubsingletons.preprocess e`: a proposition (or decided proposition) normalized as
/// grind's preprocessor does, its own nested proofs marked.
fn preprocess(m: &mut MetaM<'_>, cache: &mut Cache, e: Expr) -> Res<Expr> {
    let e = m.instantiate_mvars(e);
    let e = crate::meta::transform::exports::beta_reduce(m.inner_mut(), e)?;
    let e = crate::sym::sym_m::entry_unfold_reducible(m, e)?;
    let e = visit(m, cache, &e)?;
    let e = crate::grind::util::entry_erase_irrelevant_mdata(m.inner_mut(), e)?;
    let e = crate::grind::util::fold_projs(m, e)?;
    crate::sym::util::entry_normalize_levels(m.inner_mut(), e)
}

/// `markNestedSubsingletons e`: the nested proofs and `Decidable` instances of `e` marked, under
/// the profiler's "grind mark subsingleton" (Lean's `profileitM`; spec 023 FR51).
#[lean_obj::lean_export("Lean.Meta.Grind.markNestedSubsingletons", boxed)]
pub fn mark_nested_subsingletons(g: &mut GrindM<'_>, e: Expr) -> Res<Expr> {
    crate::grind::handles::profileit_grind(g, "grind mark subsingleton", move |g| {
        let mut cache = Cache::empty();
        visit(meta_of(g), &mut cache, &e)
    })
}

/// `markProof e`: the proof `e` marked with `Lean.Grind.nestedProof`.
#[lean_obj::lean_export("Lean.Meta.Grind.markProof", boxed)]
pub fn mark_proof(g: &mut GrindM<'_>, e: Expr) -> Res<Expr> {
    let (f, _) = app_fn_num_args(&e);
    if matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == NESTED_PROOF.get()) {
        return Ok(e);
    }
    let m = meta_of(g);
    let mut cache = Cache::empty();
    let prop = infer_type(m, e.clone())?;
    let prop = preprocess(m, &mut cache, prop)?;
    Ok(mark(NESTED_PROOF.get(), prop, e))
}
