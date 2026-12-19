//! `Lean.Elab.Tactic.Do.ProofMode.Clear` (`Lean/Elab/Tactic/Do/ProofMode/Clear.lean`): `mclear`.

use crate::m;
use crate::meta::basic::MetaOps;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{get_main_goal, replace_main_goal};
use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::meta::tactic::util::{get_type, throw_error};
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic::syntax;
use crate::tactic_do::do_::proof_mode::basic::mvar_id_bang;
use crate::tactic_do::do_::proof_mode::focus::{focus_result_rest_goal, mgoal_focus_hyp_with_info};
use crate::tactic_do::do_::proof_mode::m_goal::{mgoal_to_expr, parse_mgoal_q};
use crate::tactic_do::util::{app_c1, meta};
use crate::tactic_do_name;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::tactic::r#do::proof_mode::focus::FocusResultApi;
use lean_types::lean::elab::tactic::r#do::proof_mode::m_goal::MGoalApi;
use lean_types::monad::TacticM;
use lean_types::prelude::*;

tactic_do_name! {
    KIND_MCLEAR = "Lean.Parser.Tactic.mclear",
    CLEAR_CLEAR = "Std.Do.SPred.Tactic.Clear.clear",
}

/// `elabMClear`: `mclear h`.
pub fn elab_m_clear(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    // `(tactic| mclear $hyp:ident)`
    if !syntax::is_of_kind(stx, KIND_MCLEAR.get()) || !syntax::is_ident(&syntax::arg(stx, 1)) {
        return throw_unsupported_syntax();
    }
    let hyp = syntax::arg(stx, 1);
    let mvar = get_main_goal(t)?;
    t.with_mvar_context_tactic(&mvar, |t| {
        let ty = get_type(meta(t), &mvar)?;
        let g = meta(t).instantiate_mvars(ty);
        let Some(goal) = parse_mgoal_q(&g) else {
            return throw_error(meta(t), m!("not in proof mode"));
        };
        let res = mgoal_focus_hyp_with_info(meta(t), &goal, &hyp)?;
        let m = calls::mk_fresh_expr_synthetic_opaque_mvar(
            meta(t),
            mgoal_to_expr(&focus_result_rest_goal(&res, &goal)),
            Name::anonymous(),
        )?;
        let prf = app_c1(
            CLEAR_CLEAR.get(),
            goal.u(),
            &[
                goal.u3c3s().clone(),
                goal.hyps().clone(),
                res.rest_hyps().clone(),
                res.focus_hyp().clone(),
                goal.target().clone(),
                res.proof().clone(),
                m.clone(),
            ],
        );
        calls::assign(meta(t), &mvar, prf);
        replace_main_goal(t, &List::cons(mvar_id_bang(&m), List::nil()))
    })
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mclear",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMClear",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Clear.lean:19"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMClear", boxed)]
    pub fn elab_m_clear(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        super::elab_m_clear(t, &stx)
    }
}
