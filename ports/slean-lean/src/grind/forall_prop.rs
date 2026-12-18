//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/ForallProp.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): the propagators for `∀`/`→` and `∃`, the local E-matching theorems
//! of a true `∀`, the `simpForall`/`simpExists` simprocs and `addForallSimproc`.
//!
//! Safe code over lean-types handles and slean-meta's `MetaOps`;
//! entries from export!.

use crate::core::rt::message::indent_expr;
use crate::grind::anchor::{anchor_ref_matches, get_anchor};
use crate::grind::handles::{Res, grind, meta, report_issue, trace_goal};
use crate::grind::meta_calls::infer_type;
use crate::grind::meta_calls::mk_eq_refl;
use crate::grind::meta_calls::{get_level, is_prop};
use crate::m;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::meta::tactic::grind::extension::{
    EMatchTheorem, EMatchTheoremKind, SymbolPriorities,
};
use lean_types::lean::meta::tactic::grind::theorems::Origin;
use lean_types::lean::meta::tactic::grind::types::{EMatchDiagSource, SplitSource};
use lean_types::monad::{GoalM, GrindM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_rt::containers::PersistentArrayExt;

name! {
    CLS_FORALL = "grind.debug.forallPropagator",
    CLS_EQ_RESOLUTION = "grind.eqResolution",
    FORALL_PROPAGATOR = "Lean.Grind.forall_propagator",
    IMP_EQ_OF_EQ_FALSE_LEFT = "Lean.Grind.imp_eq_of_eq_false_left",
    IMP_EQ_OF_EQ_TRUE_LEFT = "Lean.Grind.imp_eq_of_eq_true_left",
    IMP_EQ_OF_EQ_TRUE_RIGHT = "Lean.Grind.imp_eq_of_eq_true_right",
    EQ_FALSE_OF_IMP_EQ_TRUE = "Lean.Grind.eq_false_of_imp_eq_true",
    EQ_TRUE_OF_IMP_EQ_FALSE = "Lean.Grind.eq_true_of_imp_eq_false",
    EQ_FALSE_OF_IMP_EQ_FALSE = "Lean.Grind.eq_false_of_imp_eq_false",
    OF_FORALL_EQ_FALSE = "Lean.Grind.of_forall_eq_false",
    FORALL_NOT_OF_NOT_EXISTS = "forall_not_of_not_exists",
    EXISTS = "Exists",
    NOT = "Not",
    EQ_TRUE = "eq_true",
    EQ_MP = "Eq.mp",
    LOCAL = "local",
    X = "x",
}

fn c(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

fn mk_not(p: Expr) -> Expr {
    Expr::app(c(NOT.get()), p)
}

fn has_loose_bvars(e: &Expr) -> bool {
    e.loose_bvar_range() > 0
}

/// `propagateForallPropUp e`: `∀ (h : p), q[h]` with `p` a proposition.
#[lean_obj::lean_export("Lean.Meta.Grind.propagateForallPropUp", boxed)]
pub fn propagate_forall_prop_up(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = e.view()
    else {
        return Ok(());
    };
    let (n, p, q, bi) = (
        binder_name.clone(),
        binder_type.clone(),
        body.clone(),
        binder_info,
    );
    let e2 = e.clone();
    trace_goal(g, CLS_FORALL.get(), |_| Ok(m!(e2.clone())))?;
    if !has_loose_bvars(&q) {
        return propagate_implies_up(g, &e, p, q);
    }
    if !crate::grind::goal_types::entry_is_eq_true(g, p.clone())? {
        return Ok(());
    }
    let e2 = e.clone();
    trace_goal(g, CLS_FORALL.get(), |_| Ok(m!("isEqTrue, ", e2.clone())))?;
    let h1 = crate::grind::goal_types::mk_eq_true_proof(g, p.clone())?;
    let qh1 = slean_leanobj::instantiate::instantiate1(
        &q,
        &crate::meta::app_builder::exports::mk_of_eq_true_core_e(p.clone(), h1.clone()),
    );
    let r = crate::grind::simp::preprocess_impl(g, qh1)?;
    let qlam = Expr::lam(n, p.clone(), q, bi);
    let q2 = r.expr().clone();
    let generation = crate::grind::goal_types::get_generation(g, &e)?;
    crate::grind::internalize::internalize_impl(g, q2.clone(), generation, LOption::none())?;
    let (q3, e2) = (q2.clone(), e.clone());
    trace_goal(g, CLS_FORALL.get(), |_| {
        Ok(m!("q': ", q3.clone(), " for", indent_expr(&e2)))
    })?;
    let h2 = match r.proof_q().get().cloned() {
        Some(h) => h,
        None => mk_eq_refl(meta(g), r.expr().clone())?,
    };
    let h = apps(c(FORALL_PROPAGATOR.get()), [p, qlam, q2.clone(), h1, h2]);
    crate::grind::goal_types::push_eq(g, e, q2, h)?;
    Ok(())
}

/// `propagateForallPropUp.propagateImpliesUp a b`: the implication `a → b`.
fn propagate_implies_up(g: &mut GoalM<'_>, e: &Expr, a: Expr, b: Expr) -> Res<()> {
    if !crate::grind::goal_types::already_internalized(g, &b)? {
        return Ok(());
    }
    if crate::grind::goal_types::entry_is_eq_false(g, a.clone())? && is_prop(meta(g), b.clone())? {
        let h = crate::grind::goal_types::mk_eq_false_proof(g, a.clone())?;
        crate::grind::goal_types::push_eq_true(
            g,
            e.clone(),
            apps(c(IMP_EQ_OF_EQ_FALSE_LEFT.get()), [a, b, h]),
        )?;
    } else if crate::grind::goal_types::entry_is_eq_true(g, a.clone())?
        && is_prop(meta(g), b.clone())?
    {
        let h = crate::grind::goal_types::mk_eq_true_proof(g, a.clone())?;
        crate::grind::goal_types::push_eq(
            g,
            e.clone(),
            b.clone(),
            apps(c(IMP_EQ_OF_EQ_TRUE_LEFT.get()), [a, b, h]),
        )?;
    } else if crate::grind::goal_types::entry_is_eq_true(g, b.clone())?
        && is_prop(meta(g), a.clone())?
    {
        let h = crate::grind::goal_types::mk_eq_true_proof(g, b.clone())?;
        crate::grind::goal_types::push_eq_true(
            g,
            e.clone(),
            apps(c(IMP_EQ_OF_EQ_TRUE_RIGHT.get()), [a, b, h]),
        )?;
    } else if crate::grind::goal_types::entry_is_eq_false(g, b.clone())?
        && crate::grind::goal_types::entry_is_eq_true(g, e.clone())?
        && is_prop(meta(g), a.clone())?
    {
        let he = crate::grind::goal_types::mk_eq_true_proof(g, e.clone())?;
        let hb = crate::grind::goal_types::mk_eq_false_proof(g, b.clone())?;
        crate::grind::goal_types::push_eq_false(
            g,
            a.clone(),
            apps(c(EQ_FALSE_OF_IMP_EQ_TRUE.get()), [a, b, he, hb]),
        )?;
    }
    Ok(())
}

/// `mkEMatchTheoremWithKind'? origin proof kind prios` (private): `mkEMatchTheoremWithKind?`
/// with its exceptions swallowed (`try … catch`, which rethrows interrupts and runtime
/// exceptions).
fn mk_ematch_theorem_with_kind_prime_q(
    m: &mut MetaM<'_>,
    origin: &Origin,
    proof: &Expr,
    kind: EMatchTheoremKind,
    prios: &SymbolPriorities,
) -> Res<Option<EMatchTheorem>> {
    match crate::grind::emt_collect::mk_ematch_theorem_with_kind_q(
        m,
        origin.clone(),
        LArray::from_vec(Vec::new()),
        proof.clone(),
        kind,
        prios.clone(),
        false,
        false,
        true,
    ) {
        Ok(r) => Ok(r.get().cloned()),
        Err(ex)
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone()) =>
        {
            Err(ex)
        }
        Err(_) => Ok(None),
    }
}

/// `List Expr` equality (`BEq Expr`, structural).
fn patterns_eq(a: &List<Expr>, b: &List<Expr>) -> bool {
    let (va, vb): (Vec<&Expr>, Vec<&Expr>) = (a.iter().collect(), b.iter().collect());
    va.len() == vb.len()
        && va
            .iter()
            .zip(vb.iter())
            .all(|(x, y)| lean_glue::instances::lean_expr_eqv(x.obj(), y.obj()))
}

/// `isNewPat patternsFoundSoFar thm'` (private).
fn is_new_pat(found: &[List<Expr>], thm: &EMatchTheorem) -> bool {
    found.iter().all(|ps| !patterns_eq(thm.patterns(), ps))
}

/// `getOrigin proof` (private): the hypothesis behind `proof`, or a fresh `local` name.
fn get_origin(g: &mut GoalM<'_>, proof: &Expr) -> Res<Origin> {
    let mut proof = proof.clone();
    loop {
        let (head, args) = spine(&proof);
        if let Some([_, p]) = app_of(&head, &args, EQ_TRUE.get(), 2) {
            proof = p.clone();
            continue;
        }
        if let Some([_, _, _, p]) = app_of(&head, &args, EQ_MP.get(), 4) {
            proof = p.clone();
            continue;
        }
        break;
    }
    if let ExprView::Fvar { fvar_id } = proof.view() {
        return Ok(Origin::fvar(fvar_id.clone()));
    }
    let idx = crate::grind::handles::get_goal(g)
        .to_goal_state()
        .ematch()
        .next_thm_idx()
        .clone();
    crate::grind::goal_types::modify_goal_state(g, |gsm| {
        gsm.modify_struct(
            crate::grind::goal_types::gs_field::EMATCH,
            |s: &lean_types::lean::meta::tactic::grind::types::GoalState| s.ematch(),
            |em| {
                let n = em.next_thm_idx().add(&Nat::small(1));
                em.with_next_thm_idx(n)
            },
        )
    });
    Ok(Origin::local(
        slean_init::core_data::init::meta::defs::name_append_index_after(LOCAL.get().clone(), idx),
    ))
}

fn meta_of<'b, 'a>(g: &'b mut GrindM<'a>) -> &'b mut MetaM<'a> {
    g.inner_mut().inner_mut().inner_mut()
}

/// `checkAnchorRefsEMatchTheoremProof proof`: no anchor references, or one that matches the
/// anchor of `proof`'s type.
#[lean_obj::lean_export("Lean.Meta.Grind.checkAnchorRefsEMatchTheoremProof", boxed)]
pub fn check_anchor_refs_ematch_theorem_proof(g: &mut GrindM<'_>, proof: Expr) -> Res<bool> {
    let Some(refs) = crate::grind::grind_m::get_anchor_refs(g)?.get().cloned() else {
        return Ok(true);
    };
    let ty = infer_type(meta_of(g), proof)?;
    let anchor = get_anchor(g, ty)?;
    Ok(refs.iter().any(|r| anchor_ref_matches(r, anchor)))
}

fn new_thms_size(g: &mut GoalM<'_>) -> usize {
    let goal = crate::grind::handles::get_goal(g);
    PersistentArrayExt::size(PersistentArray::<EMatchTheorem>::cast_ref(
        goal.to_goal_state().ematch().new_thms(),
    ))
}

/// `addLocalEMatchTheorems e` (private): E-matching theorems from the true `∀` `e`.
fn add_local_ematch_theorems(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    let proof = crate::grind::goal_types::mk_eq_true_proof(g, e.clone())?;
    let origin = get_origin(g, &proof)?;
    let proof = crate::meta::app_builder::exports::mk_of_eq_true_core_e(e.clone(), proof);
    if !check_anchor_refs_ematch_theorem_proof(grind(g), proof.clone())? {
        return Ok(());
    }
    let size = new_thms_size(g);
    let generation = crate::grind::goal_types::get_generation(g, e)?;
    let mut found: Vec<List<Expr>> = Vec::new();
    let sym_prios = crate::grind::grind_m::get_symbol_priorities(grind(g))?;
    let min_prio = Nat::small(1000);
    let thms = crate::grind::emt_collect::mk_ematch_theorem_using_singleton_patterns(
        meta(g),
        origin.clone(),
        LArray::from_vec(Vec::new()),
        proof.clone(),
        min_prio,
        sym_prios.clone(),
        false,
    )?;
    for thm in thms.iter() {
        if is_new_pat(&found, thm) {
            crate::grind::internalize_thms::activate_theorem(g, thm.clone(), generation.clone())?;
            found.push(thm.patterns().clone());
        }
    }
    for kind in [
        EMatchTheoremKind::left_right(),
        EMatchTheoremKind::right_left(),
    ] {
        if let Some(thm) =
            mk_ematch_theorem_with_kind_prime_q(meta(g), &origin, &proof, kind, &sym_prios)?
            && is_new_pat(&found, &thm)
        {
            crate::grind::internalize_thms::activate_theorem(g, thm.clone(), generation.clone())?;
            found.push(thm.patterns().clone());
        }
    }
    if new_thms_size(g) == size
        && let Some(thm) = mk_ematch_theorem_with_kind_prime_q(
            meta(g),
            &origin,
            &proof,
            EMatchTheoremKind::default(false),
            &sym_prios,
        )?
    {
        crate::grind::internalize_thms::activate_theorem(g, thm, generation.clone())?;
    }
    if new_thms_size(g) == size {
        report_issue(
            g,
            m!("failed to create E-match local theorem for", indent_expr(e)),
        )?;
    }
    Ok(())
}

/// `propagateForallPropDown e`.
#[lean_obj::lean_export("Lean.Meta.Grind.propagateForallPropDown", boxed)]
pub fn propagate_forall_prop_down(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = e.view()
    else {
        return Ok(());
    };
    let (n, a, b, bi) = (
        binder_name.clone(),
        binder_type.clone(),
        body.clone(),
        binder_info,
    );
    if crate::grind::goal_types::entry_is_eq_false(g, e.clone())? {
        // `b.hasLooseBVars || !(← isProp a)`: the lifted `isProp a` runs first.
        let a_is_prop = is_prop(meta(g), a.clone())?;
        if has_loose_bvars(&b) || !a_is_prop {
            let u = get_level(meta(g), a.clone())?;
            let us = List::from_vec(vec![u]);
            let prop = apps(
                Expr::r#const(EXISTS.get().clone(), us.clone()),
                [
                    a.clone(),
                    Expr::lam(n.clone(), a.clone(), mk_not(b.clone()), bi),
                ],
            );
            let h = crate::grind::goal_types::mk_eq_false_proof(g, e.clone())?;
            let proof = apps(
                Expr::r#const(OF_FORALL_EQ_FALSE.get().clone(), us),
                [a.clone(), Expr::lam(n, a, b, bi), h],
            );
            let generation = crate::grind::goal_types::get_generation(g, &e)?;
            crate::grind::goal_limits::add_new_raw_fact(
                g,
                proof,
                prop,
                generation,
                SplitSource::forall_prop(e),
                EMatchDiagSource::other(),
            )?;
        } else {
            let h = crate::grind::goal_types::mk_eq_false_proof(g, e.clone())?;
            crate::grind::goal_types::push_eq_true(
                g,
                a.clone(),
                apps(
                    c(EQ_TRUE_OF_IMP_EQ_FALSE.get()),
                    [a.clone(), b.clone(), h.clone()],
                ),
            )?;
            crate::grind::goal_types::push_eq_false(
                g,
                b.clone(),
                apps(c(EQ_FALSE_OF_IMP_EQ_FALSE.get()), [a, b, h]),
            )?;
        }
    } else if crate::grind::goal_types::entry_is_eq_true(g, e.clone())? {
        if let Some(r) = crate::grind::eq_resolution::eq_resolution(meta(g), e.clone())?
            .get()
            .cloned()
        {
            let (e1, h1) = (r.fst().clone(), r.snd().clone());
            let (e2, e3) = (e.clone(), e1.clone());
            trace_goal(g, CLS_EQ_RESOLUTION.get(), |_| {
                Ok(m!(e2.clone(), ", ", e3.clone()))
            })?;
            let he = crate::grind::goal_types::mk_eq_true_proof(g, e.clone())?;
            let h = crate::meta::app_builder::exports::mk_of_eq_true_core_e(e.clone(), he);
            let h1 = Expr::app(h1, h);
            let generation = crate::grind::goal_types::get_generation(g, &e)?;
            crate::grind::goal_limits::add_new_raw_fact(
                g,
                h1,
                e1,
                generation,
                SplitSource::forall_prop(e.clone()),
                EMatchDiagSource::other(),
            )?;
        }
        if has_loose_bvars(&b) {
            if !is_prop(meta(g), a.clone())? {
                add_local_ematch_theorems(g, &e)?;
            }
        } else {
            if !crate::grind::goal_types::already_internalized(g, &b)? {
                return Ok(());
            }
            if crate::grind::goal_types::entry_is_eq_false(g, b.clone())?
                && is_prop(meta(g), a.clone())?
            {
                let he = crate::grind::goal_types::mk_eq_true_proof(g, e.clone())?;
                let hb = crate::grind::goal_types::mk_eq_false_proof(g, b.clone())?;
                crate::grind::goal_types::push_eq_false(
                    g,
                    a.clone(),
                    apps(c(EQ_FALSE_OF_IMP_EQ_TRUE.get()), [a, b, he, hb]),
                )?;
            }
        }
    }
    Ok(())
}

/// `propagateExistsDown` (`↓Exists`).
#[lean_obj::builtin_grind_propagator(
    "Exists",
    decl = "Lean.Meta.Grind.propagateExistsDown",
    lean_src = "Lean/Meta/Tactic/Grind/ForallProp.lean:162",
    down
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateExistsDown", boxed)]
pub fn propagate_exists_down(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if !crate::grind::goal_types::entry_is_eq_false(g, e.clone())? {
        return Ok(());
    }
    let (head, args) = spine(&e);
    let Some([alpha, p]) = app_of(&head, &args, EXISTS.get(), 2) else {
        return Ok(());
    };
    let (alpha, p) = (alpha.clone(), p.clone());
    let us = match head.view() {
        ExprView::Const { us, .. } => us.clone(),
        _ => List::nil(),
    };
    let not_p = mk_not(crate::data::vocab::expr2::head_beta(Expr::app(
        p.clone(),
        Expr::bvar(Nat::small(0)),
    )));
    let prop = Expr::forall_e(X.get().clone(), alpha.clone(), not_p, BinderInfo::Default);
    let h = crate::grind::goal_types::mk_eq_false_proof(g, e.clone())?;
    let proof = apps(
        Expr::r#const(FORALL_NOT_OF_NOT_EXISTS.get().clone(), us),
        [
            alpha,
            p,
            crate::meta::app_builder::exports::mk_of_eq_false_core_e(e.clone(), h),
        ],
    );
    let generation = crate::grind::goal_types::get_generation(g, &e)?;
    crate::grind::goal_limits::add_new_raw_fact(
        g,
        proof,
        prop,
        generation,
        SplitSource::exists_prop(e),
        EMatchDiagSource::other(),
    )?;
    Ok(())
}

/// `propagateForallPropUp.propagateImpliesUp`'s C entry signature (`e`, the captured term,
/// first).
pub fn entry_propagate_implies_up(g: &mut GoalM<'_>, e: Expr, a: Expr, b: Expr) -> Res<()> {
    propagate_implies_up(g, &e, a, b)
}

/// `addForallSimproc s`: `simpForall` and `simpExists` added as post simprocs.
#[lean_obj::lean_export("Lean.Meta.Grind.addForallSimproc", boxed)]
pub fn add_forall_simproc(
    m: &mut lean_types::monad::CoreM<'_>,
    s: lean_types::lean::meta::tactic::simp::types::Simprocs,
) -> Res<lean_types::lean::meta::tactic::simp::types::Simprocs> {
    let g = |n: &str| {
        ["Lean", "Meta", "Grind", n]
            .iter()
            .fold(lean_types::init::prelude::Name::anonymous(), |p, s| {
                lean_types::init::prelude::Name::str(p, lean_obj::LString::new(s))
            })
    };
    let s = crate::simp::simproc::simprocs_add(m, s, g("simpForall"), true)?;
    crate::simp::simproc::simprocs_add(m, s, g("simpExists"), true)
}

// ---------------------------------------------------------------------------------------------
// The `simpForall` and `simpExists` simprocs.
// ---------------------------------------------------------------------------------------------

name! {
    SP_TRUE = "True",
    SP_FALSE = "False",
    SP_TRUE_INTRO = "True.intro",
    SP_OR = "Or",
    SP_AND = "And",
    SP_NONEMPTY = "Nonempty",
    SP_TRUE_IMP_EQ = "Lean.Grind.true_imp_eq",
    SP_FALSE_IMP_EQ = "Lean.Grind.false_imp_eq",
    SP_IMP_TRUE_EQ = "Lean.Grind.imp_true_eq",
    SP_IMP_FALSE_EQ = "Lean.Grind.imp_false_eq",
    SP_IMP_SELF_EQ = "Lean.Grind.imp_self_eq",
    SP_FORALL_IMP_EQ_OR = "Lean.Grind.forall_imp_eq_or",
    SP_FORALL_AND = "Lean.Grind.forall_and",
    SP_FORALL_TRUE = "Lean.Grind.forall_true",
    SP_FORALL_FALSE = "forall_false",
    SP_FORALL_FORALL_OR = "Lean.Grind.forall_forall_or",
    SP_FORALL_OR_FORALL = "Lean.Grind.forall_or_forall",
    SP_EXISTS_OR = "Lean.Grind.exists_or",
    SP_EXISTS_AND_LEFT = "Lean.Grind.exists_and_left",
    SP_EXISTS_AND_RIGHT = "Lean.Grind.exists_and_right",
    SP_EXISTS_PROP = "Lean.Grind.exists_prop",
    SP_EXISTS_CONST = "Lean.Grind.exists_const",
    SP_A = "a",
}

type SStep = lean_types::lean::meta::tactic::simp::types::Step;

fn sp_continue() -> SStep {
    SStep::r#continue(LOption::none())
}

fn sp_done(expr: Expr, proof: Expr) -> SStep {
    SStep::done(lean_types::lean::meta::tactic::simp::types::Result::mk(
        expr,
        LOption::some(proof),
        true,
    ))
}

fn sp_visit(expr: Expr, proof: Expr) -> SStep {
    SStep::visit(lean_types::lean::meta::tactic::simp::types::Result::mk(
        expr,
        LOption::some(proof),
        true,
    ))
}

fn is_const_named(e: &Expr, n: &Name) -> bool {
    let (h, a) = spine(e);
    app_of(&h, &a, n, 0).is_some()
}

fn sp_or(a: Expr, b: Expr) -> Expr {
    apps(c(SP_OR.get()), [a, b])
}

fn sp_and(a: Expr, b: Expr) -> Expr {
    apps(c(SP_AND.get()), [a, b])
}

/// `isForallOrNot? e` (private): `∀ n : d, b` as `(n, d, b)`, `¬ p` as `(a, p, False)`.
fn is_forall_or_not_q(e: &Expr) -> Option<(Name, Expr, Expr)> {
    if let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        ..
    } = e.view()
    {
        return Some((binder_name.clone(), binder_type.clone(), body.clone()));
    }
    if let ExprView::App { r#fn, arg } = e.view()
        && matches!(r#fn.view(), ExprView::Const { decl_name, .. } if decl_name == NOT.get())
    {
        return Some((SP_A.get().clone(), arg.clone(), c(SP_FALSE.get())));
    }
    None
}

/// `simpForall` (simproc): the `True`/`False` implication rules, `forall_imp_eq_or`,
/// `forall_true`/`forall_false`, then `forall_forall_or`/`forall_or_forall` and `forall_and`.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.simpForall",
    lean_src = "Lean/Meta/Tactic/Grind/ForallProp.lean:192",
    keys = "-> *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.simpForall", boxed)]
pub fn simp_forall(m: &mut lean_types::monad::MetaSimpM<'_>, e: Expr) -> Res<SStep> {
    use crate::meta::basic::MetaOps;
    let ExprView::ForallE {
        binder_name: var_name,
        binder_type: d,
        body: b,
        binder_info: info,
    } = e.view()
    else {
        return Ok(sp_continue());
    };
    let (var_name, d, b, info) = (var_name.clone(), d.clone(), b.clone(), info.clone());
    let mt = m.inner_mut().inner_mut();
    if !has_loose_bvars(&b) {
        if is_const_named(&d, SP_TRUE.get()) {
            if is_prop(mt, b.clone())? {
                return Ok(sp_done(b.clone(), Expr::app(c(SP_TRUE_IMP_EQ.get()), b)));
            }
        } else if is_const_named(&d, SP_FALSE.get()) {
            if is_prop(mt, b.clone())? {
                return Ok(sp_done(
                    c(SP_TRUE.get()),
                    Expr::app(c(SP_FALSE_IMP_EQ.get()), b),
                ));
            }
        } else if let ExprView::ForallE {
            binder_name: a_name,
            binder_type: alpha,
            body: p_raw,
            binder_info: info2,
        } = d.view()
        {
            if has_loose_bvars(p_raw) && is_prop(mt, d.clone())? {
                let (a_name, alpha, p_raw, info2) =
                    (a_name.clone(), alpha.clone(), p_raw.clone(), info2.clone());
                let p = Expr::lam(a_name.clone(), alpha.clone(), p_raw.clone(), info2.clone());
                let q = b.clone();
                let u = get_level(mt, alpha.clone())?;
                let not_p = Expr::lam(a_name, alpha.clone(), mk_not(p_raw), info2);
                let ex = apps(
                    Expr::r#const(EXISTS.get().clone(), List::from_vec(vec![u.clone()])),
                    [alpha.clone(), not_p],
                );
                let expr = sp_or(ex, q.clone());
                let h = apps(
                    Expr::r#const(SP_FORALL_IMP_EQ_OR.get().clone(), List::from_vec(vec![u])),
                    [alpha, p, q],
                );
                return Ok(sp_visit(expr, h));
            }
        } else if is_const_named(&b, SP_TRUE.get()) {
            if is_prop(mt, d.clone())? {
                return Ok(sp_done(
                    c(SP_TRUE.get()),
                    Expr::app(c(SP_IMP_TRUE_EQ.get()), d),
                ));
            }
        } else if is_const_named(&b, SP_FALSE.get()) {
            if is_prop(mt, d.clone())? {
                return Ok(sp_visit(
                    mk_not(d.clone()),
                    Expr::app(c(SP_IMP_FALSE_EQ.get()), d),
                ));
            }
        } else if is_prop(mt, d.clone())?
            && crate::grind::meta_calls::is_def_eq(mt, d.clone(), b.clone())?
        {
            return Ok(sp_done(
                c(SP_TRUE.get()),
                Expr::app(c(SP_IMP_SELF_EQ.get()), d),
            ));
        }
    } else if is_const_named(&d, SP_TRUE.get()) {
        let p_true = slean_leanobj::instantiate::instantiate1(&b, &c(SP_TRUE_INTRO.get()));
        if is_prop(mt, p_true.clone())? {
            let p = Expr::lam(var_name.clone(), d.clone(), b.clone(), info.clone());
            return Ok(sp_done(p_true, Expr::app(c(SP_FORALL_TRUE.get()), p)));
        }
    } else if is_const_named(&d, SP_FALSE.get()) {
        let p = Expr::lam(var_name.clone(), d.clone(), b.clone(), info.clone());
        let pt = infer_type(mt, p.clone())?;
        let target = Expr::forall_e(
            var_name.clone(),
            d.clone(),
            Expr::sort(lean_types::lean::level::Level::zero()),
            info.clone(),
        );
        if crate::grind::meta_calls::is_def_eq(mt, pt, target)? {
            return Ok(sp_done(
                c(SP_TRUE.get()),
                Expr::app(c(SP_FORALL_FALSE.get()), p),
            ));
        }
    }
    // `forall_or_forall` / `forall_forall_or`, whether `b` is dependent or not (`b` an application
    // to exactly two arguments).
    if let ExprView::App {
        r#fn: bf,
        arg: right,
    } = b.view()
        && let ExprView::App {
            r#fn: bff,
            arg: left,
        } = bf.view()
        && !matches!(bff.view(), ExprView::App { .. })
    {
        let ExprView::Const {
            decl_name: b_decl, ..
        } = bff.view()
        else {
            return Ok(sp_continue());
        };
        if b_decl == SP_OR.get() {
            let (left, right) = (left.clone(), right.clone());
            let alpha = d.clone();
            let pick = if let Some(x) = is_forall_or_not_q(&left) {
                Some((x, right.clone(), true))
            } else {
                is_forall_or_not_q(&right).map(|x| (x, left.clone(), false))
            };
            if let Some(((b_name, beta_raw, q_raw), p_raw, forall_on_left)) = pick {
                let p = Expr::lam(var_name.clone(), alpha.clone(), p_raw.clone(), info.clone());
                let q = Expr::lam(
                    var_name.clone(),
                    alpha.clone(),
                    Expr::lam(
                        b_name.clone(),
                        beta_raw.clone(),
                        q_raw.clone(),
                        BinderInfo::Default,
                    ),
                    info.clone(),
                );
                let beta = Expr::lam(
                    var_name.clone(),
                    alpha.clone(),
                    beta_raw.clone(),
                    info.clone(),
                );
                let u = get_level(mt, alpha.clone())?;
                let br = beta_raw.clone();
                let v = mt.with_local_decl(
                    var_name.clone(),
                    BinderInfo::Default,
                    alpha.clone(),
                    move |m, a| get_level(m, slean_leanobj::instantiate::instantiate1(&br, &a)),
                )?;
                let lifted =
                    slean_leanobj::loose_bvars::lift(&p_raw, &Nat::small(0), &Nat::small(1));
                let body = if forall_on_left {
                    sp_or(q_raw, lifted)
                } else {
                    sp_or(lifted, q_raw)
                };
                let expr = Expr::forall_e(
                    var_name.clone(),
                    alpha.clone(),
                    Expr::forall_e(b_name, beta_raw, body, BinderInfo::Default),
                    info.clone(),
                );
                let thm = if forall_on_left {
                    SP_FORALL_FORALL_OR.get()
                } else {
                    SP_FORALL_OR_FORALL.get()
                };
                let h = apps(
                    Expr::r#const(thm.clone(), List::from_vec(vec![u, v])),
                    [alpha, beta, p, q],
                );
                return Ok(sp_visit(expr, h));
            }
        } else if b_decl == SP_AND.get() {
            let (p_raw, q_raw) = (left.clone(), right.clone());
            let p = Expr::lam(var_name.clone(), d.clone(), p_raw.clone(), info.clone());
            let q = Expr::lam(var_name.clone(), d.clone(), q_raw.clone(), info.clone());
            let expr = sp_and(
                Expr::forall_e(var_name.clone(), d.clone(), p_raw, info.clone()),
                Expr::forall_e(var_name.clone(), d.clone(), q_raw, info.clone()),
            );
            let u = get_level(mt, d.clone())?;
            let h = apps(
                Expr::r#const(SP_FORALL_AND.get().clone(), List::from_vec(vec![u])),
                [d, p, q],
            );
            return Ok(sp_visit(expr, h));
        }
    }
    Ok(sp_continue())
}

/// `simpExists` (simproc): `exists_or`, `exists_and_left`/`exists_and_right`, `exists_prop` and
/// `exists_const`.
#[lean_obj::builtin_simproc(
    decl = "Lean.Meta.Grind.simpExists",
    lean_src = "Lean/Meta/Tactic/Grind/ForallProp.lean:257",
    keys = "c:Exists:2 * *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.simpExists", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn simp_exists(m: &mut lean_types::monad::MetaSimpM<'_>, e: Expr) -> Res<SStep> {
    let (h, args) = spine(&e);
    let Some([alpha, f]) = app_of(&h, &args, EXISTS.get(), 2) else {
        return Ok(sp_continue());
    };
    let (alpha, f) = (alpha.clone(), f.clone());
    let us = match h.view() {
        ExprView::Const { us, .. } => us.clone(),
        _ => List::nil(),
    };
    let ex = h.clone();
    let ExprView::Lam {
        binder_name: x,
        body: b,
        ..
    } = f.view()
    else {
        return Ok(sp_continue());
    };
    let (x, b) = (x.clone(), b.clone());
    let mt = m.inner_mut().inner_mut();
    let lam = |body: Expr| Expr::lam(x.clone(), alpha.clone(), body, BinderInfo::Default);
    if let ExprView::App {
        r#fn: bf,
        arg: q_raw,
    } = b.view()
        && let ExprView::App {
            r#fn: bff,
            arg: p_raw,
        } = bf.view()
        && !matches!(bff.view(), ExprView::App { .. })
    {
        let ExprView::Const {
            decl_name: b_decl, ..
        } = bff.view()
        else {
            return Ok(sp_continue());
        };
        let (p_raw, q_raw) = (p_raw.clone(), q_raw.clone());
        if b_decl == SP_OR.get() {
            let p = lam(p_raw);
            let q = lam(q_raw);
            let expr = sp_or(
                apps(ex.clone(), [alpha.clone(), p.clone()]),
                apps(ex.clone(), [alpha.clone(), q.clone()]),
            );
            let h = apps(
                Expr::r#const(SP_EXISTS_OR.get().clone(), us.clone()),
                [alpha, p, q],
            );
            return Ok(sp_visit(expr, h));
        } else if b_decl == SP_AND.get() {
            if !has_loose_bvars(&p_raw) {
                let bb = p_raw;
                let p = lam(q_raw);
                let expr = sp_and(bb.clone(), apps(ex.clone(), [alpha.clone(), p.clone()]));
                let h = apps(
                    Expr::r#const(SP_EXISTS_AND_LEFT.get().clone(), us.clone()),
                    [alpha, p, bb],
                );
                return Ok(sp_visit(expr, h));
            } else if !has_loose_bvars(&q_raw) {
                let p = lam(p_raw);
                let bb = q_raw;
                let expr = sp_and(apps(ex.clone(), [alpha.clone(), p.clone()]), bb.clone());
                let h = apps(
                    Expr::r#const(SP_EXISTS_AND_RIGHT.get().clone(), us.clone()),
                    [alpha, p, bb],
                );
                return Ok(sp_visit(expr, h));
            }
        }
    }
    if !has_loose_bvars(&b) {
        if is_prop(mt, alpha.clone())? {
            let expr = sp_and(alpha.clone(), b.clone());
            return Ok(sp_visit(expr, apps(c(SP_EXISTS_PROP.get()), [alpha, b])));
        }
        let nonempty = Expr::app(
            Expr::r#const(SP_NONEMPTY.get().clone(), us.clone()),
            alpha.clone(),
        );
        if let Some(inst) =
            crate::meta::synth_instance::exports::synth_instance_q(mt, nonempty, LOption::none())?
                .get()
                .cloned()
        {
            let h = apps(
                Expr::r#const(SP_EXISTS_CONST.get().clone(), us),
                [alpha, inst, b.clone()],
            );
            return Ok(sp_visit(b, h));
        }
    }
    Ok(sp_continue())
}
