//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Simp/Theorems.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): rewrite theorems for `Sym.simp`, built from declarations
//! and terms (`mkTheoremFromDecl`, `mkTheoremFromExpr`: the equation, its pattern, whether it
//! is a permutation, the right-hand side's variables), and their discrimination-tree lookups.
//!
//! Safe code over lean-types
//! handles, calling compiled Lean through lean-calls; its C entries are generated
//! (`ports.txt`, `gen/exports.rs`).

use crate::expr_match::safe::{app_of, spine};
use crate::name;
use crate::pattern::{mk_pattern_from_decl_with_key, mk_pattern_from_expr_with_key};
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
    let main_empty = thms.thms().root().is_empty();
    slean_version::if_else_ge_4_36!({ main_empty && thms.fallback().root().is_empty() } else { main_empty })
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
    slean_version::if_else_ge_4_36!({
        theorem_pairs_of(crate::simp::discr_tree::get_match_with_extra(
            mctx,
            &erase(thms.fallback()),
            e,
        ))
    } else {
        {
            let _ = (thms, mctx, e);
            LArray::new()
        }
    })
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
            if slean_leanobj::expr_eq::expr_eqv(a, b) {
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

/// `selectEqKey type` with v4.34's check (spec 036 FR4): there its proposition case refuses a
/// conclusion that is not a proposition (v4.35 checks the theorem's type first, `ensurePropType`).
fn select_eq_key_m(m: &mut MetaM<'_>, ty: &Expr) -> Res<(Expr, (Expr, EqAdaptation))> {
    let r = select_eq_key(ty);
    if slean_version::if_else_ge_4_35!({ false } else { true })
        && matches!(r.1.1, EqAdaptation::EqTrue)
        && !slean_meta::infer_type::exports::is_prop(m, ty.clone())?
    {
        let msg = slean_core::m!(
            "cannot use as a simp theorem, conclusion is not a proposition",
            slean_core::rt::message::indent_expr(ty)
        );
        return slean_meta::imports::throw_error_meta(m, msg);
    }
    Ok(r)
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
        let w = slean_meta::app_builder::exports::mk_app_m(m, wrap, LArray::from_vec(vec![h]))?;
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
        if slean_leanobj::loose_bvars::has_loose_bvar_at(
            rhs,
            &Nat::from_u64((num_vars - 1 - i) as u64),
        ) {
            mask = mask.add(&Nat::small(1));
        }
    }
    mask
}

/// `ensurePropType type declName?` (private): an error unless `type` is a proposition.
fn ensure_prop_type(m: &mut MetaM<'_>, ty: &Expr, decl_name: Option<&Name>) -> Res<()> {
    if !slean_meta::infer_type::exports::is_prop(m, ty.clone())? {
        let decl = match decl_name {
            Some(n) => slean_core::m!(
                " `",
                slean_core::rt::message::MessageData::from_obj(
                    slean_data::vocab::message_format::of_const_name_port(n.clone(), false)
                        .into_obj()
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
    let ty = slean_data::vocab::declaration::to_constant_val(&info)
        .r#type()
        .clone();
    // v4.34 has no `ensurePropType` (spec 036 FR4).
    if slean_version::if_else_ge_4_35!({ true } else { false }) {
        ensure_prop_type(m, &ty, Some(decl_name))?;
    }
    let (pattern, (rhs, adaptation)) =
        mk_pattern_from_decl_with_key(m, decl_name, select_eq_key_m, true)?;
    let expr = wrap_proof(
        m,
        &pattern,
        Expr::r#const(decl_name.clone(), lean_types::List::nil()),
        adaptation,
    )?;
    let n = pattern.var_types().len();
    let perm = is_perm(n, pattern.pattern(), &rhs);
    let mask = mk_rhs_var_mask(n, &rhs);
    Ok(slean_version::if_else_ge_4_36!({
        Theorem::mk(expr, pattern, rhs, perm, mask, false)
    } else {
        slean_version::if_else_ge_4_34!({
            Theorem::mk(expr, pattern, rhs, perm, mask)
        } else {{
            // v4.33's `Theorem` has no `rhsVarMask` (Sym.Simp is held there, spec 036).
            let _ = mask;
            Theorem::mk(expr, pattern, rhs, perm)
        }})
    }))
}

/// `mkTheoremFromExpr e`: the rewrite theorem of the proof `e`.
pub fn mk_theorem_from_expr(m: &mut MetaM<'_>, e: &Expr) -> Res<Theorem> {
    let ty = slean_meta::imports::infer_type(m, e.clone())?;
    if slean_version::if_else_ge_4_35!({ true } else { false }) {
        ensure_prop_type(m, &ty, None)?;
    }
    let (pattern, (rhs, adaptation)) =
        mk_pattern_from_expr_with_key(m, e, &lean_types::List::nil(), select_eq_key_m, true)?;
    let expr = wrap_proof(m, &pattern, e.clone(), adaptation)?;
    let n = pattern.var_types().len();
    let perm = is_perm(n, pattern.pattern(), &rhs);
    let mask = mk_rhs_var_mask(n, &rhs);
    Ok(slean_version::if_else_ge_4_36!({
        Theorem::mk(expr, pattern, rhs, perm, mask, false)
    } else {
        slean_version::if_else_ge_4_34!({
            Theorem::mk(expr, pattern, rhs, perm, mask)
        } else {{
            // v4.33's `Theorem` has no `rhsVarMask` (Sym.Simp is held there, spec 036).
            let _ = mask;
            Theorem::mk(expr, pattern, rhs, perm)
        }})
    }))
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
pub fn entry_inst_beq_theorem_lam_0(a: &lean_obj::Obj, b: &lean_obj::Obj) -> u8 {
    use lean_obj::Value;
    u8::from(slean_leanobj::expr_eq::expr_eqv(
        Theorem::cast_ref(a).expr(),
        Theorem::cast_ref(b).expr(),
    ))
}

lean_obj::import! {
    pap fn beq_theorem_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_instBEqTheorem___lam__0___boxed" / 2;
}

/// `instBEqTheorem`.
pub fn inst_beq_theorem() -> lean_obj::Obj {
    lean_obj::Value::into_obj(beq_theorem_pap())
}

// ----- `Theorems.insert`, `getSimpTheoremNames`, `mkTheoremsFromDecl` and the extension's reads.

/// `thms.insert thm`: `thm` in the fallback tree when it is a fallback theorem, in the main one
/// otherwise (`insertPattern` with the `BEq Theorem` instance).
pub fn theorems_insert(thms: Theorems, thm: Theorem) -> Theorems {
    use lean_types::lean::meta::sym::simp::theorems::{TheoremApi, TheoremsApi};
    let inst = lean_types::init::prelude::BEq::from_obj(inst_beq_theorem());
    let p = thm.pattern().clone();
    slean_version::if_else_ge_4_36!({
        {
            let fallback = thm.fallback();
            let tree = if fallback {
                thms.fallback()
            } else {
                thms.thms()
            };
            let d = crate::simp::discr_tree::insert_pattern(inst, erase(tree), p, thm.into_obj());
            let d = DiscrTree::from_obj(d.into_obj());
            if fallback {
                thms.with_fallback(d)
            } else {
                thms.with_thms(d)
            }
        }
    } else {
        {
            let d = crate::simp::discr_tree::insert_pattern(
                inst,
                erase(thms.thms()),
                p,
                thm.into_obj(),
            );
            Theorems::mk(DiscrTree::from_obj(d.into_obj()))
        }
    })
}

/// `isUnfoldEqn declName eqn` (private): whether the equational theorem `eqn` has the form
/// `∀ xs, f xs = body` (`f` the constant `declName`).
fn is_unfold_eqn(m: &mut MetaM<'_>, decl_name: &Name, eqn: &Name) -> Res<bool> {
    let info = slean_core::rt::monad_env::get_const_info(m, eqn.clone())?;
    let ty = slean_data::vocab::declaration::to_constant_val(&info)
        .r#type()
        .clone();
    m.forall_telescope(ty, false, |_m, xs, ty| {
        // `type.eq?`
        let (eq, args) = spine(&ty);
        let Some([_, lhs, _]) = app_of(&eq, &args, EQ.get(), 3) else {
            return Ok(false);
        };
        let (f, lhs_args) = spine(lhs);
        // `lhs.getAppArgs == xs`
        let same_args = lhs_args.len() == xs.len()
            && lhs_args
                .iter()
                .zip(xs)
                .all(|(a, x)| slean_leanobj::expr_eq::expr_eqv(a, x));
        Ok(slean_data::vocab::expr::is_const_of(&f, decl_name) && same_args)
    })
}

/// "cannot use `declName` as a simp theorem, {why}".
fn cannot_use(decl_name: &Name, why: &str) -> slean_core::rt::message::MessageData {
    slean_core::m!(
        "cannot use `",
        slean_core::rt::message::MessageData::from_obj(
            slean_data::vocab::message_format::of_const_name_port(decl_name.clone(), false)
                .into_obj()
        ),
        "` as a simp theorem, ",
        why
    )
}

/// `getSimpTheoremNames declName`: the theorems `declName` contributes as a `Sym.simp` theorem.
/// A proposition contributes itself; a definition its equational theorems and, unless it is
/// recursive or its one equation already unfolds it, its unfolding theorem.
/// Version-neutral core of `getSimpTheoremNames`: `(thms, unfold?)`.
pub fn get_simp_theorem_names_parts(
    m: &mut MetaM<'_>,
    decl_name: &Name,
) -> Res<(Vec<Name>, Option<Name>)> {
    use lean_types::lean::environment::{AsyncConstantInfoApi, ConstantKind};
    let info = slean_core::rt::monad_env::get_async_const_info(m, decl_name.clone(), false)?;
    let ty = info.sig().get().r#type().clone();
    if slean_meta::infer_type::exports::is_prop(m, ty)? {
        return Ok((vec![decl_name.clone()], None));
    }
    if info.kind() != ConstantKind::Defn {
        let msg = cannot_use(
            decl_name,
            "it is not a proposition nor a definition with equational theorems",
        );
        return slean_meta::imports::throw_error_meta(m, msg);
    }
    // v4.35 has no reducible-definition case: `Simp.ignoreEquations` refuses it below (spec 036 FR4).
    if slean_version::if_else_ge_4_36!({ true } else { false })
        && crate::alpha_share_common_safe::is_unfold_reducible_candidate(
            m.inner().env(),
            decl_name.clone(),
        )
    {
        let msg = slean_core::m!(
            "`",
            slean_core::rt::message::MessageData::from_obj(
                slean_data::vocab::message_format::of_const_name_port(decl_name.clone(), false)
                    .into_obj()
            ),
            "` is a reducible definition, `Sym.simp` unfolds it during preprocessing"
        );
        slean_core::rt::log::log_warning(
            m,
            lean_types::lean::message::MessageData::from_obj(msg.into_obj()),
        )?;
        return Ok((Vec::new(), None));
    }
    if slean_simp::simp_theorems::exports::ignore_equations(m.inner_mut(), decl_name.clone())? {
        let msg = cannot_use(
            decl_name,
            slean_version::if_else_ge_4_36!({
                "it is a projection, and `Sym.simp` does not support unfolding projections"
            } else {
                "it is a reducible definition or a projection, and `Sym.simp` does not support unfolding them"
            }),
        );
        return slean_meta::imports::throw_error_meta(m, msg);
    }
    let Some(eqns) = slean_meta::eqns::get_eqns_for_q(m, decl_name)? else {
        let msg = cannot_use(decl_name, "it does not have equational theorems");
        return slean_meta::imports::throw_error_meta(m, msg);
    };
    // v4.35 returns the equational theorems alone, with no unfolding theorem (spec 036 FR4).
    if slean_version::if_else_ge_4_36!({ false } else { true }) {
        return Ok((eqns, None));
    }
    if slean_meta::completion_name::is_recursive_definition(m.inner(), decl_name) {
        return Ok((eqns, None));
    }
    if eqns.len() == 1 && is_unfold_eqn(m, decl_name, &eqns[0])? {
        return Ok((eqns, None));
    }
    let unfold = slean_meta::eqns::get_unfold_eqn_for_q(m, decl_name, true)?;
    Ok((eqns, unfold))
}

slean_version::if_ge_4_36! {
    /// `getSimpTheoremNames declName`.
    pub fn get_simp_theorem_names(
        m: &mut MetaM<'_>,
        decl_name: &Name,
    ) -> Res<lean_types::lean::meta::sym::simp::theorems::DeclTheoremNames> {
        use lean_types::lean::meta::sym::simp::theorems::{DeclTheoremNames, DeclTheoremNamesApi};
        let (thms, unfold) = get_simp_theorem_names_parts(m, decl_name)?;
        Ok(DeclTheoremNames::mk(
            LArray::from_vec(thms),
            lean_types::Option::from_option(unfold),
        ))
    }
}

/// `mkTheoremsFromDecl declName`: the `Theorem`s of `getSimpTheoremNames declName`, the
/// unfolding theorem a fallback.
pub fn mk_theorems_from_decl(m: &mut MetaM<'_>, decl_name: &Name) -> Res<LArray<Theorem>> {
    let (names, unfold_q) = get_simp_theorem_names_parts(m, decl_name)?;
    let mut thms = Vec::with_capacity(names.len() + 1);
    for n in &names {
        thms.push(mk_theorem_from_decl(m, n)?);
    }
    if let Some(unfold) = unfold_q {
        let thm = mk_theorem_from_decl(m, &unfold)?;
        let thm = slean_version::if_else_ge_4_36!({
            {
                use lean_types::lean::meta::sym::simp::theorems::TheoremApi;
                thm.with_fallback(true)
            }
        } else {
            thm
        });
        thms.push(thm);
    }
    Ok(LArray::from_vec(thms))
}

/// `ext.getTheorems`: the extension's theorems in the current environment.
pub fn sym_simp_extension_get_theorems(
    m: &mut slean_core::rt::core_m::CoreM<'_>,
    ext: &Obj,
) -> Res<Theorems> {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi as _};
    let ext: ScopedEnvExtension<Theorem, Theorem, Theorems> =
        ScopedEnvExtension::from_obj(ext.clone());
    let inh = crate::lean_globals::lean::meta::sym::simp::theorems::INST_INHABITED_THEOREMS
        .get()
        .clone();
    let mode = ext.ext().to_env_extension().async_mode().clone();
    let env = m.env();
    Ok(slean_core::rt::compat::scoped_ext_get_state(
        &inh, &ext, env, &mode, false,
    ))
}

/// `getSymSimpExtension? attrName`: the extension registered for the attribute, its
/// extension's declaration recorded as a meta module use.
pub fn get_sym_simp_extension_q(
    m: &mut slean_core::rt::core_m::CoreM<'_>,
    attr_name: &Name,
) -> Res<Option<Obj>> {
    use lean_containers::HashMapExt as _;
    use lean_obj::Value as _;
    use lean_types::lean::environment::PersistentEnvExtensionApi as _;
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi as _;
    let map: lean_types::lean_std::data::hash_map::basic::HashMap<Name, Obj> =
        lean_obj::Value::from_obj(lean_calls::init::system::st::r_ref_get_::<Obj, Obj>(
            lean_types::init::system::st::Ref::cast_ref(
                crate::lean_globals::lean::meta::sym::simp::theorems::SYM_SIMP_EXTENSION_MAP_REF
                    .get(),
            ),
        ));
    let Some(ext) = map.get(attr_name).cloned() else {
        return Ok(None);
    };
    let scoped =
        lean_types::lean::scoped_env_extension::ScopedEnvExtension::<Obj, Obj, Obj>::cast_ref(&ext);
    let name = scoped.ext().name().clone();
    slean_env::extra_mod_uses::record_extra_mod_use_from_decl(m, &name, true)?;
    Ok(Some(ext))
}

slean_version::if_ge_4_36! {
    /// `getSimpTheoremNames declName`.
    pub fn entry_get_simp_theorem_names(
        m: &mut MetaM<'_>,
        decl_name: Name,
    ) -> Res<lean_types::lean::meta::sym::simp::theorems::DeclTheoremNames> {
        get_simp_theorem_names(m, &decl_name)
    }
}

/// `isUnfoldEqn declName eqn`.
pub fn entry_is_unfold_eqn(m: &mut MetaM<'_>, decl_name: Name, eqn: Name) -> Res<bool> {
    is_unfold_eqn(m, &decl_name, &eqn)
}

/// `mkTheoremsFromDecl declName`.
pub fn entry_mk_theorems_from_decl(m: &mut MetaM<'_>, decl_name: Name) -> Res<LArray<Theorem>> {
    mk_theorems_from_decl(m, &decl_name)
}

/// `getSymSimpExtension? attrName`.
pub fn entry_get_sym_simp_extension_q(
    m: &mut slean_core::rt::core_m::CoreM<'_>,
    attr_name: &Name,
) -> Res<lean_types::Option<Obj>> {
    get_sym_simp_extension_q(m, attr_name).map(lean_types::Option::from_option)
}

// ----- `mkSymSimpExt`: a scoped extension of `Sym.simp` theorems (its descriptor built from
// closures of exported functions).

// spec 036 FR4: held on v4.37 with `mkSymSimpExt` (ports-compat.txt); v4.37 changed these lambdas' C signatures, so the paps are left out there.
slean_version::if_lt_4_37! {
lean_obj::import! {
    /// `Theorems.insert` as the extension's `addEntry`.
    pap fn insert_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_Theorems_insert" / 2;
    /// `mkSymSimpExt._lam_0`, the extension's `exportEntry?`.
    pap fn export_entry_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_mkSymSimpExt___lam__0___boxed" / 2;
    /// `mkSymSimpExt._lam_1`, the extension's `finalizeImport` (`id`).
    pap fn finalize_import_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_mkSymSimpExt___lam__1___boxed" / 1;
}
}

// spec 036 FR4: held on v4.37 with `mkSymSimpExt` (ports-compat.txt); v4.37 changed these lambdas' C signatures, so the paps are left out there.
slean_version::if_lt_4_37! {
/// `mkSymSimpExt._lam_0 env thm`: a theorem about a private constant is exported only to the
/// private part of the environment (`⟨none, none, some thm⟩`), any other one everywhere
/// (`.uniform (some thm)`).
pub fn entry_mk_sym_simp_ext_lam_0(_env: &Obj, thm: Obj) -> Obj {
    use lean_obj::Value;
    let e = Theorem::cast_ref(&thm).expr();
    let private = matches!(e.view(), ExprView::Const { decl_name, .. } if slean_core::private_name::is_private_name(decl_name));
    let some = || Obj::new_ctor(1, [thm.clone()], 0).finish();
    if private {
        Obj::new_ctor(0, [Obj::boxed(0), Obj::boxed(0), some()], 0).finish()
    } else {
        let s = some();
        Obj::new_ctor(0, [s.clone(), s.clone(), s], 0).finish()
    }
}
}

// spec 036 FR4: held on v4.37 with `mkSymSimpExt` (ports-compat.txt); v4.37 changed these lambdas' C signatures, so the paps are left out there.
slean_version::if_lt_4_37! {
/// `mkSymSimpExt._lam_1 s`: `s` (`finalizeImport`'s `id`).
pub fn entry_mk_sym_simp_ext_lam_1(s: &Obj) -> Obj {
    s.clone()
}
}

/// `mkSymSimpExt name`: the simple scoped extension of `Sym.simp` theorems named `name`
/// (`Theorems.insert` adding, `{}` initially, private theorems exported privately).
pub fn mk_sym_simp_ext(name: Name) -> Result<Obj, lean_types::init::system::io_error::Error> {
    // spec 036 FR4: `mkSymSimpExt` and its lambdas are held on v4.37, whose lambdas changed their C
    // signatures: Rust callers reach v4.37's compiled original.
    slean_version::if_else_ge_4_37!({
        mk_sym_simp_ext_v437(name)
    } else {{
        use lean_obj::Value;
        let initial =
            crate::lean_globals::lean::meta::sym::simp::theorems::INST_INHABITED_THEOREMS_DEFAULT
                .get()
                .clone();
        let descr = lean_types::compat::simple_scoped_env_ext_descr_mk::<Obj, Obj>(
            name,
            insert_pap().into_obj(),
            initial.into_obj(),
            finalize_import_pap().into_obj(),
            export_entry_pap().into_obj(),
            false,
            false,
            lean_types::Option::none(),
        );
        slean_env::scoped_env_extension::register_simple_scoped_env_extension(descr)
    }})
}

slean_version::if_ge_4_37! {
    lean_obj::import! {
        /// `Lean.Meta.Sym.Simp.mkSymSimpExt name`: v4.37's compiled original (its port is held there).
        fn mk_sym_simp_ext_v437(name0: Name) -> Result<Obj, lean_types::init::system::io_error::Error> = "l_Lean_Meta_Sym_Simp_mkSymSimpExt";
    }
}

/// `mkSymSimpExt name`.
pub fn entry_mk_sym_simp_ext(name: Name) -> Result<Obj, lean_types::init::system::io_error::Error> {
    mk_sym_simp_ext(name)
}
