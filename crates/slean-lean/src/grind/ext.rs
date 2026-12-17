//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Ext.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): an extensionality theorem instantiated for a disequality
//! `lhs = rhs` the goal knows to be `False`.
//!
//! Safe code over lean-types handles and slean-meta's `MetaOps`, calling compiled Lean through
//! lean-calls; entries from export!.

use crate::core::rt::message::indent_expr;
use crate::grind::handles::{
    Res, grind, instantiate_mvars, meta, report_issue, sym, trace, with_new_mctx_depth,
};
use crate::grind::meta_calls::infer_type;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{LArray, Nat};
use lean_types::expr_data::ExprDataApi;
use lean_types::init::meta_types::TransparencyMode;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::tactic::ext::ExtTheorem;
use lean_types::lean::meta::tactic::grind::types::{EMatchDiagSource, SplitSource};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{BoxedApi, List};

name! {
    EQ = "Eq",
    EQ_MP = "Eq.mp",
    CLS_EXT = "grind.ext",
}

fn has_mvar(e: &Expr) -> bool {
    e.has_expr_mvar() || e.has_level_mvar()
}

fn is_assigned(g: &mut GoalM<'_>, mvar: &Expr) -> bool {
    let ExprView::Mvar { mvar_id } = mvar.view() else {
        unreachable!("forallMetaTelescope creates metavariables");
    };
    meta(g).get_expr_mvar_assignment(mvar_id).is_some()
}

/// `matchTerm p e` (`instantiateExtTheorem`'s helper): `p := e` for a metavariable, else `p =?= e`.
fn match_term(g: &mut GoalM<'_>, p: &Expr, e: &Expr) -> Res<bool> {
    if let ExprView::Mvar { mvar_id } = p.view() {
        let (id, v) = (mvar_id.clone(), e.clone());
        meta(g).modify_mctx(|mctx| crate::data::vocab::metavar_context::assign_exp(mctx, id, v));
        return Ok(true);
    }
    crate::grind::meta_calls::is_def_eq(meta(g), p.clone(), e.clone())
}

/// `instantiateExtTheorem thm e`: the instance of `thm` whose conclusion matches `e : lhs = rhs`,
/// added as a fact through `e = False`.
pub fn instantiate_ext_theorem(g: &mut GoalM<'_>, thm: &ExtTheorem, e: Expr) -> Res<()> {
    with_new_mctx_depth(g, false, |g| {
        let generation = crate::grind::goal_types::get_generation(g, &e)?;
        if generation >= crate::grind::grind_m::get_max_generation(grind(g))? {
            return Ok(());
        }
        let (head, args) = spine(&e);
        let Some([alpha, lhs, rhs]) = app_of(&head, &args, EQ.get(), 3) else {
            return Ok(());
        };
        let (alpha, lhs, rhs) = (alpha.clone(), lhs.clone(), rhs.clone());
        let decl_name = thm.decl_name().clone();
        let c = crate::meta::meta_basic::exports::mk_const_with_fresh_mvar_levels(
            meta(g),
            decl_name.clone(),
        )?;
        let c_ty = infer_type(meta(g), c.clone())?;
        let r = meta(g).with_transparency(TransparencyMode::Default, |m| {
            crate::meta::meta_telescope::exports::forall_meta_telescope_reducing(
                m,
                c_ty,
                lean_types::Option::none(),
                lean_types::lean::metavar_context::MetavarKind::from_repr(0),
            )
        })?;
        let (mvars, rest) = (r.fst().clone(), r.snd().clone());
        let (bis, ty) = (rest.fst().clone(), rest.snd().clone());
        let (h2, args2) = spine(&ty);
        let Some([alpha2, lhs2, rhs2]) = app_of(&h2, &args2, EQ.get(), 3) else {
            return Ok(());
        };
        let matched = crate::grind::meta_calls::is_def_eq(meta(g), alpha.clone(), alpha2.clone())?
            && match_term(g, lhs2, &lhs)?
            && match_term(g, rhs2, &rhs)?;
        if !matched {
            let msg = m!(
                "failed to apply extensionality theorem `",
                decl_name.clone(),
                "` for ",
                indent_expr(&e),
                "\nis not definitionally equal to",
                indent_expr(&ty)
            );
            return report_issue(g, msg);
        }
        for (mvar, bi) in mvars.iter().zip(bis.iter()) {
            if bi.get() == BinderInfo::InstImplicit && !is_assigned(g, mvar) {
                let t = infer_type(meta(g), mvar.clone())?;
                if !crate::sym::synth_instance::synth_instance_and_assign(sym(g), mvar.clone(), t)?
                {
                    let msg = m!(
                        "failed to synthesize instance when instantiating extensionality theorem `",
                        decl_name.clone(),
                        "` for ",
                        indent_expr(&e)
                    );
                    return report_issue(g, msg);
                }
            }
        }
        let proof = mvars.iter().cloned().fold(c, Expr::app);
        let proof = instantiate_mvars(meta(g), proof);
        let e_eq_false = crate::grind::goal_types::mk_eq_false_proof(g, e.clone())?;
        let false_expr = crate::sym::sym_m::get_false_expr(sym(g))?;
        let mp = Expr::r#const(EQ_MP.get().clone(), List::from_vec(vec![Level::zero()]));
        let proof = [e.clone(), false_expr, e_eq_false, proof]
            .into_iter()
            .fold(mp, Expr::app);
        let mut unassigned = Vec::new();
        for mvar in mvars.iter() {
            if !is_assigned(g, mvar) {
                unassigned.push(mvar.clone());
            }
        }
        let lam = crate::meta::binding::exports::mk_lambda_fvars(
            meta(g),
            &LArray::from_vec(unassigned),
            proof,
            false,
            true,
            false,
            true,
            BinderInfo::Implicit,
        )?;
        let proof2 = instantiate_mvars(meta(g), lam);
        let prop2 = infer_type(meta(g), proof2.clone())?;
        if has_mvar(&proof2) || has_mvar(&prop2) {
            let msg = m!(
                "failed to apply extensionality theorem `",
                decl_name.clone(),
                "` for ",
                indent_expr(&e),
                "\nresulting terms contain metavariables"
            );
            return report_issue(g, msg);
        }
        trace(g, CLS_EXT.get(), |_| {
            Ok(m!(decl_name.clone(), ": ", prop2.clone()))
        })?;
        let generation = crate::grind::goal_types::get_generation(g, &e)?.add(&Nat::small(1));
        crate::grind::goal_limits::add_new_raw_fact(
            g,
            proof2,
            prop2,
            generation,
            SplitSource::ext(decl_name),
            EMatchDiagSource::other(),
        )?;
        Ok(())
    })
}

/// `instantiateExtTheorem`'s C entry signature (`thm` owned).
#[lean_obj::lean_export("Lean.Meta.Grind.instantiateExtTheorem", boxed)]
pub fn entry_instantiate_ext_theorem(g: &mut GoalM<'_>, thm: ExtTheorem, e: Expr) -> Res<()> {
    instantiate_ext_theorem(g, &thm, e)
}
