//! Port of Lean v4.35.0's `src/Lean/Elab/PreDefinition/WF/Basic.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0): `applyCleanWfTactic`, the `clean_wf` cleanup of decreasing goals.

use crate::sym::elab::pre_definition::util::Res;
use lean_obj::LString;
use lean_types::init::prelude::{Syntax, SyntaxApi};
use lean_types::monad::TacticM;

names! {
    ALL_GOALS = "Lean.Parser.Tactic.allGoals";
    pub(crate) TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq";
    pub(crate) TACTIC_SEQ1_INDENTED = "Lean.Parser.Tactic.tacticSeq1Indented";
    NULL_KIND = "null";
    TACTIC_CLEAN_WF = "tacticClean_wf";
}

/// `applyCleanWfTactic`: `all_goals clean_wf`, unless `debug.rawDecreasingByGoal` is set.
#[lean_obj::lean_export("Lean.Elab.WF.applyCleanWfTactic", boxed)]
pub fn apply_clean_wf_tactic(m: &mut TacticM<'_>) -> Res<()> {
    use lean_types::lean::core_m::ContextApi;
    let core = m.inner().inner().inner().ctx().clone();
    let opts = crate::env::core_m_ops::checked_options(&core);
    if crate::data::data::options::get(
        &opts,
        crate::lean_globals::lean::elab::pre_definition::wf::basic::DEBUG_RAW_DECREASING_BY_GOAL
            .get(),
    ) {
        return Ok(());
    }
    // `(tactic| all_goals clean_wf)`
    let info = slean_init::core_data::init::prelude::source_info_from_ref(core.r#ref(), false);
    let atom = |s: &str| Syntax::atom(info.clone(), LString::new(s));
    let clean_wf = slean_init::core_data::init::prelude::syntax_node1(
        info.clone(),
        TACTIC_CLEAN_WF.get().clone(),
        atom("clean_wf"),
    );
    let seq = slean_init::core_data::init::prelude::syntax_node1(
        info.clone(),
        TACTIC_SEQ.get().clone(),
        slean_init::core_data::init::prelude::syntax_node1(
            info.clone(),
            TACTIC_SEQ1_INDENTED.get().clone(),
            slean_init::core_data::init::prelude::syntax_node1(
                info.clone(),
                NULL_KIND.get().clone(),
                clean_wf,
            ),
        ),
    );
    let stx = slean_init::core_data::init::prelude::syntax_node2(
        info.clone(),
        ALL_GOALS.get().clone(),
        atom("all_goals"),
        seq,
    );
    crate::tactic::elab::tactic::basic::exports::eval_tactic_export(m, stx)?;
    Ok(())
}
