//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/MarkNestedSubsingletons.lean` (Copyright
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
use lean_obj::LArray;
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::monad::{GrindM, MetaM};
use lean_types::prelude::*;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

name! {
    NESTED_PROOF = "Lean.Grind.nestedProof",
    NESTED_DECIDABLE = "Lean.Grind.nestedDecidable",
    DECIDABLE = "Decidable",
}

/// Stack-local per-call memo storing `(kept_key, result)` by key address so key addresses stay
/// valid across nested `preprocess` calls without Lean `Std.HashMap` / `ExprPtr` boxing.
type Cache = FxHashMap<usize, (Expr, Expr)>;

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

/// `QuickResult` (private).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Quick {
    No,
    Proof,
    Decidable,
    Undef,
}

/// `classifyResultType rt` (private).
fn classify_result_type(m: &mut MetaM<'_>, rt: &Expr) -> Res<Quick> {
    let (f, _) = app_fn_num_args(rt);
    if matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == DECIDABLE.get()) {
        return Ok(Quick::Decidable);
    }
    use lean_types::lean::data::l_bool::LBool;
    match crate::meta::infer_type::exports::is_prop_quick_l(m, rt.clone())? {
        LBool::True => Ok(Quick::Proof),
        LBool::Undef => Ok(Quick::Undef),
        _ => match rt.view() {
            ExprView::Sort { .. } | ExprView::ForallE { .. } => Ok(Quick::No),
            _ => {
                let ExprView::Const { decl_name, .. } = f.view() else {
                    return Ok(Quick::Undef);
                };
                let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
                Ok(
                    if matches!(info.view(), ConstantInfoView::InductInfo { .. }) {
                        Quick::No
                    } else {
                        Quick::Undef
                    },
                )
            }
        },
    }
}

/// Borrowed `e.getAppFn` and `e.getAppArgs` into a stack `SmallVec` (zero `Expr` clones).
fn app_spine_ref(e: &Expr) -> (&Expr, SmallVec<[&Expr; 8]>) {
    let mut args: SmallVec<[&Expr; 8]> = SmallVec::new();
    let mut f = e;
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg);
        f = r#fn;
    }
    args.reverse();
    (f, args)
}

/// `classifyArrow headType args` (private).
fn classify_arrow(m: &mut MetaM<'_>, head_type: &Expr, args: &[&Expr]) -> Res<Quick> {
    let mut ty = head_type.clone();
    let mut i = 0usize;
    loop {
        if i == args.len() {
            if let ExprView::Bvar { de_bruijn_index } = ty.view() {
                let idx = de_bruijn_index.to_small();
                return match idx {
                    Some(idx) if idx < i && i - 1 - idx < args.len() => {
                        classify_result_type(m, args[i - 1 - idx])
                    }
                    _ => Ok(Quick::Undef),
                };
            }
            return classify_result_type(m, &ty);
        }
        let next = match ty.view() {
            ExprView::ForallE { body, .. } => {
                i += 1;
                body.clone()
            }
            ExprView::Mdata { expr, .. } => expr.clone(),
            _ => return Ok(Quick::Undef),
        };
        ty = next;
    }
}

/// The type of the constant `declName` at the universe levels `us`. From v4.37
/// `instantiateTypeLevelParams (← getConstVal declName) us` (CoreM's, cached): the signature only,
/// which an asynchronous theorem has before its proof, so `grind +locals` does not wait for a prior
/// theorem's body (lean4#13705). Before, the `ConstantInfo`'s.
fn const_type_at(
    m: &mut MetaM<'_>,
    decl_name: &lean_types::init::prelude::Name,
    us: &lean_types::List<lean_types::lean::level::Level>,
) -> Res<Expr> {
    {
        let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
        Ok(crate::env::environment::instantiate_type_level_params(
            &info,
            us.clone(),
        ))
    }
}

/// `isProofOrDecidableQuick e` (private).
fn is_proof_or_decidable_quick(m: &mut MetaM<'_>, e: &Expr) -> Res<Quick> {
    match e.view() {
        ExprView::Lit { .. } | ExprView::Sort { .. } | ExprView::ForallE { .. } => Ok(Quick::No),
        ExprView::Bvar { .. } | ExprView::Mvar { .. } | ExprView::Proj { .. } => Ok(Quick::Undef),
        ExprView::Mdata { expr, .. } => is_proof_or_decidable_quick(m, expr),
        ExprView::LetE { body, .. } => is_proof_or_decidable_quick(m, body),
        ExprView::Lam { body, .. } => Ok(match is_proof_or_decidable_quick(m, body)? {
            Quick::Proof => Quick::Proof,
            Quick::Undef => Quick::Undef,
            _ => Quick::No,
        }),
        ExprView::Fvar { fvar_id } => {
            let t = crate::meta::meta_basic::exports::fvar_id_get_type(m, fvar_id.clone())?;
            classify_result_type(m, &t)
        }
        ExprView::Const { decl_name, us } => {
            let t = const_type_at(m, decl_name, us)?;
            classify_result_type(m, &t)
        }
        ExprView::App { .. } => {
            let (f, args) = app_spine_ref(e);
            match f.view() {
                ExprView::Const { decl_name, us } => {
                    let t = const_type_at(m, decl_name, us)?;
                    classify_arrow(m, &t, &args)
                }
                ExprView::Fvar { fvar_id } => {
                    let t = crate::meta::meta_basic::exports::fvar_id_get_type(m, fvar_id.clone())?;
                    classify_arrow(m, &t, &args)
                }
                _ => Ok(Quick::Undef),
            }
        }
    }
}

/// `ProofOrDecidableResult` (private).
enum ProofOrDecidable {
    No,
    Proof(Expr),
    Decidable(Expr),
}

/// `isProofOrDecidable e` (private).
fn is_proof_or_decidable(m: &mut MetaM<'_>, e: &Expr) -> Res<ProofOrDecidable> {
    match is_proof_or_decidable_quick(m, e)? {
        Quick::No => Ok(ProofOrDecidable::No),
        Quick::Proof => Ok(ProofOrDecidable::Proof(infer_type(m, e.clone())?)),
        Quick::Decidable | Quick::Undef => {
            let ty = infer_type(m, e.clone())?;
            if is_prop(m, ty.clone())? {
                Ok(ProofOrDecidable::Proof(ty))
            } else if let Some(p) = is_decidable(m, ty)? {
                Ok(ProofOrDecidable::Decidable(p))
            } else {
                Ok(ProofOrDecidable::No)
            }
        }
    }
}

#[inline(always)]
fn cache_insert(cache: &mut Cache, e: &Expr, v: &Expr) {
    cache.insert(e.obj().addr(), (e.clone(), v.clone()));
}

fn mark(c: &Name, a: Expr, e: Expr) -> Expr {
    Expr::app(Expr::app(Expr::r#const(c.clone(), List::nil()), a), e)
}

/// `markNestedSubsingletons.visit e`.
fn visit(m: &mut MetaM<'_>, cache: &mut Cache, e: &Expr) -> Res<Expr> {
    if is_marked_subsingleton_app(e) {
        return Ok(e.clone());
    }
    if let Some((_, r)) = cache.get(&e.obj().addr()) {
        return Ok(r.clone());
    }
    match is_proof_or_decidable(m, e)? {
        ProofOrDecidable::Proof(ty) => {
            let p = preprocess(m, cache, ty)?;
            let e2 = mark(NESTED_PROOF.get(), p, e.clone());
            cache_insert(cache, e, &e2);
            return Ok(e2);
        }
        ProofOrDecidable::Decidable(p) => {
            let p = preprocess(m, cache, p)?;
            let e2 = mark(NESTED_DECIDABLE.get(), p, e.clone());
            cache_insert(cache, e, &e2);
            return Ok(e2);
        }
        ProofOrDecidable::No => {}
    }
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
        ExprView::ForallE { .. } => visit_binders(m, cache, e, false)?,
        ExprView::Lam { .. } => visit_binders(m, cache, e, true)?,
        _ => return Ok(e.clone()),
    };
    cache_insert(cache, e, &e2);
    Ok(e2)
}

/// `markNestedSubsingletons.visitLambda root` / `visitForall root`.
fn visit_binders(m: &mut MetaM<'_>, cache: &mut Cache, root: &Expr, lam: bool) -> Res<Expr> {
    fn go(
        m: &mut MetaM<'_>,
        cache: &mut Cache,
        root: &Expr,
        lam: bool,
        e: Expr,
        mut fvars: Vec<Expr>,
        modified: bool,
    ) -> Res<Expr> {
        let binder = match (e.view(), lam) {
            (
                ExprView::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                },
                true,
            )
            | (
                ExprView::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                },
                false,
            ) => Some((
                binder_name.clone(),
                binder_type.clone(),
                body.clone(),
                binder_info,
            )),
            _ => None,
        };
        match binder {
            Some((n, d, b, bi)) => {
                let d = slean_leanobj::instantiate::instantiate_rev(
                    &d,
                    &LArray::from_vec(fvars.clone()),
                );
                let d2 = visit(m, cache, &d)?;
                let modified = modified || !d.ptr_eq(&d2);
                m.with_local_decl(n, bi, d2, |m, x| {
                    fvars.push(x);
                    go(m, cache, root, lam, b, fvars, modified)
                })
            }
            None => {
                let xs = LArray::from_vec(fvars);
                let e = slean_leanobj::instantiate::instantiate_rev(&e, &xs);
                let e2 = visit(m, cache, &e)?;
                if modified || !e.ptr_eq(&e2) {
                    if lam {
                        crate::meta::binding::exports::mk_lambda_fvars(
                            m,
                            &xs,
                            e2,
                            false,
                            true,
                            false,
                            true,
                            BinderInfo::Implicit,
                        )
                    } else {
                        crate::meta::binding::exports::mk_forall_fvars(
                            m,
                            &xs,
                            e2,
                            false,
                            true,
                            true,
                            BinderInfo::Implicit,
                        )
                    }
                } else {
                    Ok(root.clone())
                }
            }
        }
    }
    go(m, cache, root, lam, root.clone(), Vec::new(), false)
}

/// `markNestedSubsingletons.preprocess e`: a proposition (or decided proposition) normalized as
/// grind's preprocessor does, its own nested proofs marked.
fn preprocess(m: &mut MetaM<'_>, cache: &mut Cache, e: Expr) -> Res<Expr> {
    let e = m.instantiate_mvars(e);
    let e = crate::meta::transform::exports::beta_reduce(m.inner_mut(), e)?;
    let e = crate::sym::sym_m::entry_unfold_reducible(m, e)?;
    let e = visit(m, cache, &e)?;
    let flags = crate::grind::arena_bridge::scan_obj_preprocess_flags(&e);
    use slean_meta_arena::grind::preprocess::{
        FLAG_MDATA_OUTSIDE_BINDER, FLAG_PROJ, FLAG_UNNORM_LEVEL,
    };
    let e = if flags & FLAG_MDATA_OUTSIDE_BINDER != 0 {
        crate::grind::util::entry_erase_irrelevant_mdata(m.inner_mut(), e)?
    } else {
        e
    };
    let e = if flags & FLAG_PROJ != 0 {
        crate::grind::util::fold_projs(m, e)?
    } else {
        e
    };
    if flags & (FLAG_UNNORM_LEVEL | FLAG_PROJ) != 0 {
        crate::sym::util::entry_normalize_levels(m.inner_mut(), e)
    } else {
        Ok(e)
    }
}

/// `markNestedSubsingletons e`: the nested proofs and `Decidable` instances of `e` marked, under
/// the profiler's "grind mark subsingleton" (Lean's `profileitM`; spec 023 FR51).
#[lean_obj::lean_export("Lean.Meta.Grind.markNestedSubsingletons", boxed)]
pub fn mark_nested_subsingletons(g: &mut GrindM<'_>, e: Expr) -> Res<Expr> {
    crate::grind::handles::profileit_grind(g, "grind mark subsingleton", move |g| {
        let mut cache = Cache::default();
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
    let mut cache = Cache::default();
    let prop = infer_type(m, e.clone())?;
    let prop = preprocess(m, &mut cache, prop)?;
    Ok(mark(NESTED_PROOF.get(), prop, e))
}
