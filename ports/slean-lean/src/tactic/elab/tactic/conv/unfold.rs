//! `Lean.Elab.Tactic.Conv.Unfold` (`Lean/Elab/Tactic/Conv/Unfold.lean`): `unfold` in `conv`
//! mode.

use crate::m;
use crate::meta::basic::MetaOps;
use crate::tactic::elab::tactic::basic::with_main_context;
use crate::tactic::elab::tactic::conv::basic::{change_lhs, get_lhs};
use crate::tactic::elab::tactic::conv::simp::apply_simp_result;
use crate::tactic::elab::tactic::elab_term::elab_term_for_apply;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::runtime::{TacticCtxOps, TacticOps, TacticResult};
use crate::tactic::syntax;
use lean_obj::LArray;
use lean_types::init::prelude::Syntax;
use lean_types::lean::expr::{Expr, ExprApi, ExprView};
use lean_types::monad::TacticM;

/// `evalUnfold`: `unfold c₁ ... cₙ` on the left-hand side, a constant or a `let` variable each.
pub fn eval_unfold(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    with_main_context(t, |t| {
        for id in syntax::args(&syntax::arg(stx, 1)).iter() {
            t.with_ref_tactic(id, |t| {
                // Unfolding acts on occurrences that are already in the goal, so deprecated
                // constants are not reported.
                let e = t.without_recover(|t| {
                    crate::tactic::elab::tactic::basic::without_check_deprecated(t, |t| {
                        elab_term_for_apply(t, id, false)
                    })
                })?;
                match e.view() {
                    ExprView::Const { decl_name, .. } => {
                        let lhs = get_lhs(t)?;
                        let r = crate::tactic::meta::tactic::unfold::exports::unfold(
                            t.inner_mut().inner_mut(),
                            lhs,
                            decl_name.clone(),
                        )?;
                        apply_simp_result(t, &r)
                    }
                    ExprView::Fvar { fvar_id } => {
                        let fvar_id = fvar_id.clone();
                        if !crate::meta::meta_basic::exports::fvar_id_is_let_var(
                            t.inner_mut().inner_mut(),
                            fvar_id.clone(),
                            false,
                        )? {
                            let msg = m!(
                                "conv tactic `unfold` failed, local variable `",
                                Expr::fvar(fvar_id.clone()),
                                "` has no definition"
                            );
                            return throw_error(t.inner_mut().inner_mut(), msg);
                        }
                        let lhs = get_lhs(t)?;
                        let lhs = t.inner_mut().inner_mut().instantiate_mvars(lhs);
                        let e2 = crate::meta::transform::exports::zeta_delta_fvars(
                            t.inner_mut().inner_mut(),
                            lhs,
                            LArray::from_vec(vec![fvar_id]),
                        )?;
                        change_lhs(t, e2)
                    }
                    _ => {
                        let msg = m!(
                            "conv tactic `unfold` failed, expression ",
                            e.clone(),
                            " is not a global or local constant"
                        );
                        throw_error(t.inner_mut().inner_mut(), msg)
                    }
                }
            })?;
        }
        Ok(())
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.unfold",
        decl = "Lean.Elab.Tactic.Conv.evalUnfold",
        lean_src = "Lean/Elab/Tactic/Conv/Unfold.lean:13",
        range = "13:49-16:50",
        selection = "13:53-13:63"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalUnfold", boxed)]
    pub fn eval_unfold(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_unfold(t, stx)
    }
}
