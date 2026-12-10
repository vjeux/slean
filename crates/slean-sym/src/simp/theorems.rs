//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Simp/Theorems.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): rewrite theorems for `Sym.simp`, built from declarations
//! and terms (`mkTheoremFromDecl`, `mkTheoremFromExpr`: the equation, its pattern, whether it
//! is a permutation, the right-hand side's variables), and their discrimination-tree lookups.
//!
//! `Theorems.insert` (it takes the `BEq Theorem` instance object), `getSimpTheoremNames`,
//! `mkTheoremsFromDecl` and the environment extension stay Lean's. Safe code over lean-types
//! handles, calling compiled Lean through lean-calls; its C entries are generated
//! (`ports.txt`, `gen/exports.rs`).

use crate::expr_match::safe::{app_of, spine};
use crate::name;
use crate::pattern::{mk_pattern_from_decl_with_key, mk_pattern_from_expr_with_key};
use lean_calls::lean::expr::has_loose_b_var;
use lean_containers::PersistentHashMapExt;
use lean_obj::{LArray, Nat, Obj};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::discr_tree::types::DiscrTree;
use lean_types::lean::meta::sym::pattern::Pattern;
use lean_types::lean::meta::sym::simp::theorems::{Theorem, Theorems};
use lean_types::lean::metavar_context::MetavarContext;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_core::rt::core_m::CoreOps;
use slean_meta::basic::MetaOps;

type Res<T> = Result<T, Exception>;

name! {
    EQ = "Eq",
    NOT = "Not",
    IFF = "Iff",
    FALSE = "False",
    TRUE = "True",
    EQ_FALSE = "eq_false",
    PROPEXT = "propext",
    EQ_TRUE = "eq_true",
}

/// A `DiscrTree Theorem` as the `DiscrTree` of objects the matcher reads.
fn erase(t: &DiscrTree<Theorem>) -> DiscrTree<Obj> {
    DiscrTree::from_obj(t.clone().into_obj())
}

/// The theorems of matcher results.
fn theorems_of(v: LArray<Obj>) -> LArray<Theorem> {
    LArray::from_vec(v.iter().map(|o| Theorem::from_obj(o.clone())).collect())
}

/// The `(theorem, extra)` pairs of matcher results.
fn theorem_pairs_of(
    v: LArray<lean_types::Prod<Obj, Nat>>,
) -> LArray<lean_types::Prod<Theorem, Nat>> {
    LArray::from_vec(
        v.iter()
            .map(|p| lean_types::Prod::new(Theorem::from_obj(p.fst().clone()), p.snd().clone()))
            .collect(),
    )
}

/// `thms.isEmpty`.
pub fn theorems_is_empty(thms: &Theorems) -> bool {
    thms.thms().root().is_empty() && thms.fallback().root().is_empty()
}

/// `thms.getMatch mctx e`.
pub fn theorems_get_match(thms: &Theorems, mctx: &MetavarContext, e: &Expr) -> LArray<Theorem> {
    theorems_of(crate::simp::discr_tree::get_match(
        mctx,
        &erase(thms.thms()),
        e,
    ))
}

/// `thms.getMatchWithExtra mctx e`.
pub fn theorems_get_match_with_extra(
    thms: &Theorems,
    mctx: &MetavarContext,
    e: &Expr,
) -> LArray<lean_types::Prod<Theorem, Nat>> {
    theorem_pairs_of(crate::simp::discr_tree::get_match_with_extra(
        mctx,
        &erase(thms.thms()),
        e,
    ))
}

/// `thms.getFallbackMatchWithExtra mctx e`.
pub fn theorems_get_fallback_match_with_extra(
    thms: &Theorems,
    mctx: &MetavarContext,
    e: &Expr,
) -> LArray<lean_types::Prod<Theorem, Nat>> {
    theorem_pairs_of(crate::simp::discr_tree::get_match_with_extra(
        mctx,
        &erase(thms.fallback()),
        e,
    ))
}

/// `isPermAux a b` (private): `b` is `a` up to an injective renaming of the pattern variables
/// (loose bound variables at or above `offset`); `Err(())` when it is not.
fn is_perm_aux(a: &Expr, b: &Expr, offset: u64, fwd: &mut Vec<Option<u64>>) -> Result<(), ()> {
    match (a.view(), b.view()) {
        (ExprView::Bvar { de_bruijn_index: i }, ExprView::Bvar { de_bruijn_index: j }) => {
            let (i, j) = (
                i.to_u64().unwrap_or(u64::MAX),
                j.to_u64().unwrap_or(u64::MAX),
            );
            if i < offset && j < offset {
                if i != j {
                    return Err(());
                }
                Ok(())
            } else if i >= offset && j >= offset {
                let (pi, pj) = (i - offset, j - offset);
                let pi = usize::try_from(pi).unwrap_or(usize::MAX);
                if pi >= fwd.len() {
                    return Err(());
                }
                match fwd[pi] {
                    None => {
                        if fwd.contains(&Some(pj)) {
                            return Err(());
                        }
                        fwd[pi] = Some(pj);
                        Ok(())
                    }
                    Some(pj2) => {
                        if pj != pj2 {
                            return Err(());
                        }
                        Ok(())
                    }
                }
            } else {
                Err(())
            }
        }
        (ExprView::App { r#fn: f1, arg: a1 }, ExprView::App { r#fn: f2, arg: a2 }) => {
            is_perm_aux(f1, f2, offset, fwd)?;
            is_perm_aux(a1, a2, offset, fwd)
        }
        (ExprView::Mdata { expr: s, .. }, _) => is_perm_aux(s, b, offset, fwd),
        (_, ExprView::Mdata { expr: t, .. }) => is_perm_aux(a, t, offset, fwd),
        (
            ExprView::ForallE {
                binder_type: d1,
                body: b1,
                ..
            },
            ExprView::ForallE {
                binder_type: d2,
                body: b2,
                ..
            },
        )
        | (
            ExprView::Lam {
                binder_type: d1,
                body: b1,
                ..
            },
            ExprView::Lam {
                binder_type: d2,
                body: b2,
                ..
            },
        ) => {
            is_perm_aux(d1, d2, offset, fwd)?;
            is_perm_aux(b1, b2, offset + 1, fwd)
        }
        _ => {
            if lean_calls::lean::expr::eqv(a, b) {
                Ok(())
            } else {
                Err(())
            }
        }
    }
}

/// `isPerm numVars lhs rhs`: the rule `lhs = rhs` only permutes its variables.
pub fn is_perm(num_vars: usize, lhs: &Expr, rhs: &Expr) -> bool {
    let mut fwd = vec![None; num_vars];
    is_perm_aux(lhs, rhs, 0, &mut fwd).is_ok()
}

/// `EqAdaptation` (private): how a theorem's proof becomes a proof of an equation.
#[derive(Clone, Copy, PartialEq, Eq)]
enum EqAdaptation {
    Eq,
    EqFalse,
    Iff,
    EqTrue,
}

/// `selectEqKey type` (private): the sides of the equation a theorem of type `type` proves.
fn select_eq_key(ty: &Expr) -> (Expr, (Expr, EqAdaptation)) {
    let (f, args) = spine(ty);
    if let Some([_, lhs, rhs]) = app_of(&f, &args, EQ.get(), 3) {
        return (lhs.clone(), (rhs.clone(), EqAdaptation::Eq));
    }
    if let Some([p]) = app_of(&f, &args, NOT.get(), 1) {
        return (
            p.clone(),
            (
                Expr::r#const(FALSE.get().clone(), lean_types::List::nil()),
                EqAdaptation::EqFalse,
            ),
        );
    }
    if let Some([lhs, rhs]) = app_of(&f, &args, IFF.get(), 2) {
        return (lhs.clone(), (rhs.clone(), EqAdaptation::Iff));
    }
    (
        ty.clone(),
        (
            Expr::r#const(TRUE.get().clone(), lean_types::List::nil()),
            EqAdaptation::EqTrue,
        ),
    )
}

/// `wrapProof pattern expr adaptation` (private): the proof of the equation.
fn wrap_proof(
    m: &mut MetaM<'_>,
    pattern: &Pattern,
    expr: Expr,
    adaptation: EqAdaptation,
) -> Res<Expr> {
    let wrap = match adaptation {
        EqAdaptation::Eq => return Ok(expr),
        EqAdaptation::EqFalse => EQ_FALSE.get(),
        EqAdaptation::Iff => PROPEXT.get(),
        EqAdaptation::EqTrue => EQ_TRUE.get(),
    };
    wrap_inner(m, pattern, expr, wrap)
}

/// `wrapProof.wrapInner pattern expr wrap`: `wrap` applied under the pattern variables.
fn wrap_inner(m: &mut MetaM<'_>, pattern: &Pattern, expr: Expr, wrap: &Name) -> Res<Expr> {
    let expr = match expr.view() {
        ExprView::Const { decl_name, us } if us.iter().next().is_none() => {
            let ls: Vec<Level> = pattern
                .level_params()
                .iter()
                .map(|p| Level::param(p.clone()))
                .collect();
            let mut l = lean_types::List::nil();
            for u in ls.into_iter().rev() {
                l = lean_types::List::cons(u, l);
            }
            Expr::r#const(decl_name.clone(), l)
        }
        _ => expr.clone(),
    };
    let ty = slean_meta::imports::infer_type(m, expr.clone())?;
    let n = pattern.var_types().len();
    let wrap = wrap.clone();
    m.forall_telescope_aux_aux(false, Some(n), ty, false, false, |m, xs, _| {
        let xs_l = LArray::from_vec(xs.to_vec());
        let h = slean_meta::imports::mk_app_n(expr, &xs_l);
        let w = lean_calls::lean::meta::app_builder::mk_app_m(m, wrap, LArray::from_vec(vec![h]))?;
        slean_meta::imports::mk_lambda_fvars(
            m,
            &xs_l,
            w,
            false,
            true,
            false,
            true,
            lean_types::lean::expr::BinderInfo::Implicit,
        )
    })
}

/// `mkRhsVarMask numVars rhs` (private): bit `i` set iff pattern variable `i` occurs in `rhs`.
fn mk_rhs_var_mask(num_vars: usize, rhs: &Expr) -> Nat {
    let mut mask = Nat::small(0);
    for i in (0..num_vars).rev() {
        mask = mask.mul(&Nat::small(2));
        if has_loose_b_var(rhs, &Nat::from_u64((num_vars - 1 - i) as u64)) {
            mask = mask.add(&Nat::small(1));
        }
    }
    mask
}

/// `ensurePropType type declName?` (private): an error unless `type` is a proposition.
fn ensure_prop_type(m: &mut MetaM<'_>, ty: &Expr, decl_name: Option<&Name>) -> Res<()> {
    if !lean_calls::lean::meta::infer_type::is_prop(m, ty.clone())? {
        let decl = match decl_name {
            Some(n) => slean_core::m!(
                " `",
                slean_core::rt::message::MessageData::from_obj(
                    lean_calls::lean::message::of_const_name(n.clone(), false).into_obj()
                ),
                "`"
            ),
            None => slean_core::m!(""),
        };
        let msg = slean_core::m!(
            "cannot use",
            decl,
            " as a simp theorem, its type is not a proposition",
            slean_core::rt::message::indent_expr(ty)
        );
        return slean_meta::imports::throw_error_meta(m, msg);
    }
    Ok(())
}

/// `mkTheoremFromDecl declName`: the rewrite theorem of the declaration.
pub fn mk_theorem_from_decl(m: &mut MetaM<'_>, decl_name: &Name) -> Res<Theorem> {
    let env = m.inner().env();
    let info = match slean_meta::imports::environment_find_q(&env, decl_name) {
        Some(info) => info,
        None => return slean_meta::imports::throw_unknown_constant(m, decl_name.clone()),
    };
    let ty = lean_calls::lean::declaration::to_constant_val(&info)
        .r#type()
        .clone();
    ensure_prop_type(m, &ty, Some(decl_name))?;
    let (pattern, (rhs, adaptation)) =
        mk_pattern_from_decl_with_key(m, decl_name, |_m, t| Ok(select_eq_key(t)), true)?;
    let expr = wrap_proof(
        m,
        &pattern,
        Expr::r#const(decl_name.clone(), lean_types::List::nil()),
        adaptation,
    )?;
    let n = pattern.var_types().len();
    let perm = is_perm(n, pattern.pattern(), &rhs);
    let mask = mk_rhs_var_mask(n, &rhs);
    Ok(Theorem::mk(expr, pattern, rhs, perm, mask, false))
}

/// `mkTheoremFromExpr e`: the rewrite theorem of the proof `e`.
pub fn mk_theorem_from_expr(m: &mut MetaM<'_>, e: &Expr) -> Res<Theorem> {
    let ty = slean_meta::imports::infer_type(m, e.clone())?;
    ensure_prop_type(m, &ty, None)?;
    let (pattern, (rhs, adaptation)) = mk_pattern_from_expr_with_key(
        m,
        e,
        &lean_types::List::nil(),
        |_m, t| Ok(select_eq_key(t)),
        true,
    )?;
    let expr = wrap_proof(m, &pattern, e.clone(), adaptation)?;
    let n = pattern.var_types().len();
    let perm = is_perm(n, pattern.pattern(), &rhs);
    let mask = mk_rhs_var_mask(n, &rhs);
    Ok(Theorem::mk(expr, pattern, rhs, perm, mask, false))
}

// ----- C entries (the compiled signatures' argument forms)

/// `isPerm numVars lhs rhs`.
pub fn entry_is_perm(num_vars: Nat, lhs: &Expr, rhs: &Expr) -> bool {
    is_perm(
        num_vars.to_u64().map_or(usize::MAX, |v| v as usize),
        lhs,
        rhs,
    )
}

/// `mkTheoremFromDecl declName`.
pub fn entry_mk_theorem_from_decl(m: &mut MetaM<'_>, decl_name: Name) -> Res<Theorem> {
    mk_theorem_from_decl(m, &decl_name)
}

/// `mkTheoremFromExpr e`.
pub fn entry_mk_theorem_from_expr(m: &mut MetaM<'_>, e: Expr) -> Res<Theorem> {
    mk_theorem_from_expr(m, &e)
}

// ----- `instBEqTheorem`: `⟨fun thm₁ thm₂ => thm₁.expr == thm₂.expr⟩`, a closure of its exported
// lambda.

/// `instBEqTheorem._lam_0 thm₁ thm₂`.
pub fn entry_inst_beq_theorem_lam_0(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
    use lean_obj::Value;
    lean_calls::lean::expr::eqv(Theorem::cast_ref(a).expr(), Theorem::cast_ref(b).expr())
}

lean_obj::import! {
    pap fn beq_theorem_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_instBEqTheorem___lam__0___boxed" / 2;
}

/// `instBEqTheorem`.
pub fn inst_beq_theorem() -> lean_obj::Obj {
    lean_obj::Value::into_obj(beq_theorem_pap())
}
