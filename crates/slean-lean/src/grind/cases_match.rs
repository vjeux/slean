//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/CasesMatch.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): `isMatchCondCandidate` and grind's case analysis on a `match`
//! application through its splitter, the alternatives' overlap conditions marked
//! `Grind.PreMatchCond`.
//!
//! Safe code over lean-types handles and slean-meta's `MetaOps`, calling compiled Lean through
//! lean-calls; entries from export!.

use crate::grind::handles::Res;
use crate::grind::meta_calls::get_level;
use crate::grind::meta_calls::{infer_type, is_def_eq};
use crate::meta::basic::MetaOps;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::meta::r#match::matcher_app::basic::MatcherApp;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{List, Prod};

name! {
    EQ = "Eq",
    HEQ = "HEq",
    EQ_REFL = "Eq.refl",
    HEQ_REFL = "HEq.refl",
    FALSE = "False",
    H = "h",
}

/// `isMatchCondCandidate e`: a `∀`-chain of closed-left-hand-side equations (or binders the
/// rest depends on) ending in `False`.
pub fn is_match_cond_candidate(e: &Expr) -> bool {
    fn go(e: &Expr) -> bool {
        if let ExprView::ForallE {
            binder_type: d,
            body: b,
            ..
        } = e.view()
        {
            let (head, args) = spine(d);
            if let Some([_, lhs, _]) = app_of(&head, &args, EQ.get(), 3) {
                return lhs.loose_bvar_range() == 0 && go(b);
            }
            if let Some([_, lhs, _, _]) = app_of(&head, &args, HEQ.get(), 4) {
                return lhs.loose_bvar_range() == 0 && go(b);
            }
            slean_leanobj::loose_bvars::has_loose_bvar_at(b, &Nat::small(0)) && go(b)
        } else {
            matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == FALSE.get())
        }
    }
    matches!(e.view(), ExprView::ForallE { .. }) && go(e)
}

/// `addMatchCondsToAlt alt` (private).
fn add_match_conds_to_alt(alt: &Expr) -> Expr {
    let ExprView::ForallE {
        binder_type: d,
        body: b,
        ..
    } = alt.view()
    else {
        return alt.clone();
    };
    let d = if is_match_cond_candidate(d) {
        crate::grind::util::mark_as_pre_match_cond(d.clone())
    } else {
        d.clone()
    };
    crate::data::vocab::expr3::update_forall_e_bang(alt.clone(), d, add_match_conds_to_alt(b))
}

/// `addMatchCondsToSplitter splitterType numAlts` (private).
fn add_match_conds_to_splitter(splitter_type: &Expr, num_alts: usize) -> Expr {
    if num_alts == 0 {
        return splitter_type.clone();
    }
    let ExprView::ForallE {
        binder_type: alt,
        body: b,
        ..
    } = splitter_type.view()
    else {
        return splitter_type.clone();
    };
    crate::data::vocab::expr3::update_forall_e_bang(
        splitter_type.clone(),
        add_match_conds_to_alt(alt),
        add_match_conds_to_splitter(b, num_alts - 1),
    )
}

/// `mkEqAndProof lhs rhs` (Lean.Meta.Tactic.Cases, private): `lhs = rhs` and `Eq.refl lhs`, or
/// their `HEq` forms when the types differ.
fn mk_eq_and_proof(m: &mut MetaM<'_>, lhs: &Expr, rhs: &Expr) -> Res<(Expr, Expr)> {
    let lhs_type = infer_type(m, lhs.clone())?;
    let rhs_type = infer_type(m, rhs.clone())?;
    let u = get_level(m, lhs_type.clone())?;
    let us = List::from_vec(vec![u]);
    if is_def_eq(m, lhs_type.clone(), rhs_type.clone())? {
        let eq = [lhs_type.clone(), lhs.clone(), rhs.clone()]
            .into_iter()
            .fold(Expr::r#const(EQ.get().clone(), us.clone()), Expr::app);
        let refl = [lhs_type, lhs.clone()]
            .into_iter()
            .fold(Expr::r#const(EQ_REFL.get().clone(), us), Expr::app);
        return Ok((eq, refl));
    }
    let heq = [lhs_type.clone(), lhs.clone(), rhs_type, rhs.clone()]
        .into_iter()
        .fold(Expr::r#const(HEQ.get().clone(), us.clone()), Expr::app);
    let refl = [lhs_type, lhs.clone()]
        .into_iter()
        .fold(Expr::r#const(HEQ_REFL.get().clone(), us), Expr::app);
    Ok((heq, refl))
}

/// `withNewEqs targets targetsNew k` (Lean.Meta.Tactic.Cases): a local `h : targets[i] =
/// targetsNew[i]` per target, `k` given the locals and their reflexivity proofs.
fn with_new_eqs<R>(
    m: &mut MetaM<'_>,
    targets: &[Expr],
    targets_new: &[Expr],
    k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>, Vec<Expr>) -> Res<R>,
) -> Res<R> {
    fn lp<R>(
        m: &mut MetaM<'_>,
        targets: &[Expr],
        targets_new: &[Expr],
        i: usize,
        eqs: Vec<Expr>,
        refls: Vec<Expr>,
        k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>, Vec<Expr>) -> Res<R>,
    ) -> Res<R> {
        if i < targets.len() {
            let Some(tn) = targets_new.get(i) else {
                return crate::grind::handles::panic_m(
                    "PANIC at Array.get!Internal Init.GetElem:242:14: index out of bounds",
                );
            };
            let (ty, refl) = mk_eq_and_proof(m, &targets[i], tn)?;
            return m.with_local_decl(H.get().clone(), BinderInfo::Default, ty, |m, eq| {
                let (mut eqs, mut refls) = (eqs, refls);
                eqs.push(eq);
                refls.push(refl);
                lp(m, targets, targets_new, i + 1, eqs, refls, k)
            });
        }
        k(m, eqs, refls)
    }
    lp(m, targets, targets_new, 0, Vec::new(), Vec::new(), k)
}

/// `isMatchCondCandidate`'s C entry signature (`e` owned).
#[lean_obj::lean_export("Lean.Meta.Grind.isMatchCondCandidate", boxed)]
pub fn entry_is_match_cond_candidate(e: Expr) -> bool {
    is_match_cond_candidate(&e)
}

/// `addMatchCondsToAlt`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.CasesMatch.0.Lean.Meta.Grind.addMatchCondsToAlt"
)]
pub fn entry_add_match_conds_to_alt(alt: Expr) -> Expr {
    add_match_conds_to_alt(&alt)
}

/// `addMatchCondsToSplitter`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.CasesMatch.0.Lean.Meta.Grind.addMatchCondsToSplitter",
    boxed
)]
pub fn entry_add_match_conds_to_splitter(splitter_type: Expr, num_alts: &Nat) -> Expr {
    add_match_conds_to_splitter(&splitter_type, num_alts.to_small().unwrap_or(usize::MAX))
}

/// `casesMatch.mkMotiveAndRefls mvarId e app`: the splitter's motive (the goal under equations
/// between the discriminants and fresh locals) and the equations' reflexivity proofs.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.CasesMatch.0.Lean.Meta.Grind.casesMatch.mkMotiveAndRefls",
    boxed
)]
pub fn mk_motive_and_refls(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    e: &Expr,
    app: MatcherApp,
) -> Res<Prod<Expr, LArray<Expr>>> {
    let params: Vec<Expr> = app.params().iter().cloned().collect();
    let discrs: Vec<Expr> = app.discrs().iter().cloned().collect();
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    let dummy = Expr::sort(Level::zero());
    let aux = Expr::app(params.into_iter().fold(f.clone(), Expr::app), dummy);
    let aux_type = infer_type(m, aux)?;
    m.forall_telescope_reducing_aux(aux_type, Some(discrs.len()), false, false, |m, xs, _| {
        let xs = xs.to_vec();
        with_new_eqs(m, &discrs, &xs, |m, eqs, eq_refls| {
            let ty = crate::meta::tactic_util::exports::get_type(m, mvar_id.clone())?;
            let ty = crate::meta::binding::exports::mk_forall_fvars(
                m,
                &LArray::from_vec(eqs),
                ty,
                false,
                true,
                true,
                BinderInfo::Implicit,
            )?;
            let motive = crate::meta::binding::exports::mk_lambda_fvars(
                m,
                &LArray::from_vec(xs.clone()),
                ty,
                false,
                true,
                false,
                true,
                BinderInfo::Implicit,
            )?;
            Ok(Prod::new(motive, LArray::from_vec(eq_refls)))
        })
    })
}

/// `casesMatch.updateTags mvarId mvars`: the new goals tagged `tag`, or `tag.i` when there are
/// several.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.CasesMatch.0.Lean.Meta.Grind.casesMatch.updateTags",
    boxed
)]
pub fn update_tags(m: &mut MetaM<'_>, mvar_id: MVarId, mvars: &LArray<Expr>) -> Res<()> {
    let tag: Name = crate::meta::tactic_util::exports::get_tag(m, mvar_id)?;
    let all: Vec<&Expr> = mvars.iter().collect();
    if let [only] = all.as_slice() {
        crate::meta::tactic_util::exports::set_tag(
            m,
            crate::data::vocab::expr::mvar_id_bang(only),
            tag,
        )?;
    } else {
        for (idx, mvar) in all.into_iter().enumerate() {
            crate::meta::tactic_util::exports::set_tag(
                m,
                crate::data::vocab::expr::mvar_id_bang(mvar),
                Name::num(tag.clone(), Nat::small(idx + 1)),
            )?;
        }
    }
    Ok(())
}

crate::name! {
    CM_TACTIC = "grind.casesMatch",
}

/// `casesMatch mvarId e`: case analysis on the `match` application `e` through its splitter, the
/// motive generalizing the discriminants with equalities, the alternatives' overlap conditions
/// marked, the new goals tagged.
pub fn cases_match(m: &mut MetaM<'_>, mvar_id: MVarId, e: Expr) -> Res<Vec<MVarId>> {
    use crate::meta::basic::MetaOps;
    use lean_types::ProdApi;
    use lean_types::lean::meta::r#match::match_eqs_ext::MatchEqnsApi;
    use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi;
    use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi;
    let id = mvar_id.clone();
    m.with_mvar_context(&id, move |m| {
        let Some(app) = crate::meta_match::match_::matcher_app::basic::match_matcher_app_q_opt(
            m,
            e.clone(),
            false,
        )?
        .get()
        .cloned() else {
            let msg = crate::m!(
                "`match`-expression expected",
                crate::core::rt::message::indent_expr(&e)
            );
            return crate::meta::tactic_util::exports::throw_tactic_ex(
                m,
                CM_TACTIC.get().clone(),
                mvar_id.clone(),
                lean_types::Option::some(msg),
            )
            .map(|_| Vec::new());
        };
        let r = mk_motive_and_refls(m, mvar_id.clone(), &e, app.clone())?;
        let (motive, eq_refls) = (r.fst().clone(), r.snd().clone());
        let target = crate::meta::tactic_util::exports::get_type(m, mvar_id.clone())?;
        let mut us: Vec<Level> = app.matcher_levels().iter().cloned().collect();
        if let Some(i) = app.to_matcher_info().u_elim_pos_q().get().cloned() {
            let l = get_level(m, target)?;
            // `us.set! i`: out of range leaves the array unchanged.
            if let Some(slot) = i.to_small().and_then(|i| us.get_mut(i)) {
                *slot = l;
            }
        }
        let eqns = crate::meta_match::match_::match_eqs::exports::get_equations_for_impl(
            m,
            app.matcher_name().clone(),
        )?;
        let mut splitter_app =
            Expr::r#const(eqns.splitter_name().clone(), lean_types::List::from_vec(us));
        for p in app.params().iter() {
            splitter_app = Expr::app(splitter_app, p.clone());
        }
        splitter_app = Expr::app(splitter_app, motive);
        for d in app.discrs().iter() {
            splitter_app = Expr::app(splitter_app, d.clone());
        }
        let num_alts = app.alts().len();
        let splitter_type = infer_type(m, splitter_app.clone())?;
        let splitter_type = add_match_conds_to_splitter(&splitter_type, num_alts);
        // `forallMetaBoundedTelescope splitterType numAlts (kind := .syntheticOpaque)`.
        let t = crate::meta::meta_telescope::exports::forall_meta_bounded_telescope(
            m,
            splitter_type,
            Nat::small(num_alts),
            lean_types::lean::metavar_context::MetavarKind::from_repr(2),
        )?;
        let mvars: LArray<Expr> = t.fst().clone();
        for x in mvars.iter() {
            splitter_app = Expr::app(splitter_app, x.clone());
        }
        let mut val = splitter_app;
        for r in eq_refls.iter() {
            val = Expr::app(val, r.clone());
        }
        crate::meta::imports::mvar_id_assign(m, mvar_id.clone(), val)?;
        update_tags(m, mvar_id.clone(), &mvars)?;
        Ok(mvars
            .iter()
            .map(|x| crate::data::vocab::expr::mvar_id_bang(x))
            .collect())
    })
}

/// `casesMatch`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.casesMatch", boxed)]
pub fn entry_cases_match(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    e: Expr,
) -> Res<lean_types::List<MVarId>> {
    Ok(lean_types::List::from_vec(cases_match(m, mvar_id, e)?))
}
