//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/Rewrite.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): closing a trivial target after `rw` in `sym =>` mode.
//!
//! Stay Lean's: `rwTarget` (`Term.withSynthesize` over the rewrite) and the `rw`/`rwa`
//! evaluators that match its quotation patterns.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::basic::{get_main_goal, replace_main_goal};
use crate::runtime::{Res, meta, with_mvar_context};
use lean_types::List;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::types::GoalApi;
use lean_types::lean::metavar_context::MetavarDeclApi;
use lean_types::monad::GrindTacticM;
use lean_types::prelude::*;
use slean_meta::basic::MetaOps;
use slean_sym::expr_match::safe::{app_of, spine};
use slean_sym::name;

name! {
    TRUE = "True",
    TRUE_INTRO = "True.intro",
    EQ = "Eq",
    IFF = "Iff",
    HEQ = "HEq",
    EQ_REFL = "Eq.refl",
    IFF_REFL = "Iff.refl",
    HEQ_REFL = "HEq.refl",
}

/// The arguments of `e` when it is `n a₁ … aₖ` (`match_expr`, annotations cleaned up).
fn match_app(e: &Expr, n: &lean_types::init::prelude::Name, k: usize) -> Option<Vec<Expr>> {
    let ec = lean_calls::lean::expr::cleanup_annotations(e.clone());
    let (head, args) = spine(&ec);
    app_of(&head, &args, n, k).map(|a| a.iter().map(|x| (*x).clone()).collect())
}

/// `tryTrivialClose`: the main goal closed when its target is `True` or a reflexive
/// `Eq`/`Iff`/`HEq` (pointer equality: the target is maximally shared).
pub fn try_trivial_close(t: &mut GrindTacticM<'_>) -> Res<()> {
    let goal = get_main_goal(t)?;
    let mvar_id = goal.mvar_id().clone();
    with_mvar_context(t, &mvar_id.clone(), move |t| {
        let target = meta(t).get_mvar_decl(&mvar_id)?.r#type().clone();
        if matches!(target.view(), ExprView::Const { decl_name, .. } if decl_name == TRUE.get()) {
            slean_tactic::calls::assign(
                meta(t),
                &mvar_id,
                Expr::r#const(TRUE_INTRO.get().clone(), List::nil()),
            );
            return replace_main_goal(t, List::nil());
        }
        // `match_expr` in `do`: the target instantiated when it is a metavariable application.
        let target =
            lean_calls::lean::meta::basic::instantiate_m_vars_if_m_var_app(meta(t), target)?;
        let proof = if let Some(a) = match_app(&target, EQ.get(), 3) {
            if !a[1].ptr_eq(&a[2]) {
                return Ok(());
            }
            let u = lean_calls::lean::meta::infer_type::get_level(meta(t), a[0].clone())?;
            Expr::app(
                Expr::app(
                    Expr::r#const(EQ_REFL.get().clone(), List::cons(u, List::nil())),
                    a[0].clone(),
                ),
                a[1].clone(),
            )
        } else if let Some(a) = match_app(&target, IFF.get(), 2) {
            if !a[0].ptr_eq(&a[1]) {
                return Ok(());
            }
            Expr::app(
                Expr::r#const(IFF_REFL.get().clone(), List::nil()),
                a[0].clone(),
            )
        } else if let Some(a) = match_app(&target, HEQ.get(), 4) {
            if !(a[0].ptr_eq(&a[2]) && a[1].ptr_eq(&a[3])) {
                return Ok(());
            }
            let u = lean_calls::lean::meta::infer_type::get_level(meta(t), a[0].clone())?;
            Expr::app(
                Expr::app(
                    Expr::r#const(HEQ_REFL.get().clone(), List::cons(u, List::nil())),
                    a[0].clone(),
                ),
                a[1].clone(),
            )
        } else {
            return Ok(());
        };
        slean_tactic::calls::assign(meta(t), &mvar_id, proof);
        replace_main_goal(t, List::nil())
    })
}
