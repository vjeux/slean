//! `Lean.Elab.Tactic.Do.ProofMode.RenameI` (`Lean/Elab/Tactic/Do/ProofMode/RenameI.lean`):
//! `mrename_i`.
//!
//! Stays compiled: the monad-generic `mRenameI` (its `TacticM` use is inlined below).

use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::replace_main_goal;
use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic_do::do_::proof_mode::basic::m_start_main_goal;
use crate::tactic_do::do_::proof_mode::m_goal::{mgoal_rename_inaccessible_hyps, mgoal_to_expr};
use crate::tactic_do::util::{arg, args, is_of_kind, meta, mk_synthetic_opaque, mvar_id_bang};
use crate::tactic_do_name;
use lean_types::List;
use lean_types::init::prelude::Syntax;
use lean_types::monad::TacticM;
use lean_types::prelude::*;

tactic_do_name! { KIND_MRENAME_I = "Lean.Parser.Tactic.mrenameI" }

/// `elabMRenameI`: `mrename_i x₁ … xₙ`.
pub fn elab_m_rename_i(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    // `(tactic| mrename_i $idents:binderIdent*)`
    if !is_of_kind(stx, KIND_MRENAME_I.get()) {
        return throw_unsupported_syntax();
    }
    let idents = args(&arg(stx, 1));
    let (mvar, goal) = m_start_main_goal(t)?;
    t.with_mvar_context_tactic(&mvar, |t| {
        let m = meta(t);
        // `mRenameI goal idents fun newGoal => ...`
        let new_goal = mgoal_rename_inaccessible_hyps(m, &goal, &idents)?;
        let mv = mk_synthetic_opaque(m, mgoal_to_expr(&new_goal))?;
        let goals = List::cons(mvar_id_bang(&mv), List::nil());
        calls::assign(m, &mvar, mv);
        replace_main_goal(t, &goals)
    })
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mrenameI",
        decl = "_private.Lean.Elab.Tactic.Do.ProofMode.RenameI.0.Lean.Elab.Tactic.Do.ProofMode.elabMRenameI",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/RenameI.lean:21"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.ProofMode.RenameI.0.Lean.Elab.Tactic.Do.ProofMode.elabMRenameI",
        boxed
    )]
    pub fn elab_m_rename_i(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic_do::util::init();
        super::elab_m_rename_i(t, &stx)
    }
}
