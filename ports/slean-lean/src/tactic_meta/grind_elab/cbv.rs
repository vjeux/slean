//! Port of Lean v4.33.1's `src/Lean/Elab/Tactic/Grind/Cbv.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the `sym =>` mode's `cbv` tactic.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::tactic_meta::grind_elab::basic::{
    ensure_sym, get_main_goal, lift_grind_m, replace_main_goal, with_main_context,
};
use crate::tactic_meta::grind_elab::runtime::Res;
use lean_types::List;
use lean_types::init::prelude::Syntax;
use lean_types::lean::meta::tactic::grind::types::GoalApi;
use lean_types::monad::GrindTacticM;
use lean_types::prelude::*;

/// `evalSymCbv`: call-by-value evaluation of the main goal.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.symCbv",
    decl = "_private.Lean.Elab.Tactic.Grind.Cbv.0.Lean.Elab.Tactic.Grind.evalSymCbv",
    lean_src = "Lean/Elab/Tactic/Grind/Cbv.lean:13"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Cbv.0.Lean.Elab.Tactic.Grind.evalSymCbv", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn eval_sym_cbv(t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<()> {
    with_main_context(t, |t| {
        ensure_sym(t)?;
        let goal = get_main_goal(t)?;
        let mvar_id = goal.mvar_id().clone();
        let result = lift_grind_m(t, move |g| {
            crate::tactic_meta::meta::tactic::cbv::main::cbv_goal_core(
                g.inner_mut().inner_mut(),
                &mvar_id,
                true,
                &[],
            )
            .map(lean_types::Option::from_option)
        })?;
        match result.get().cloned() {
            None => replace_main_goal(t, List::nil()),
            Some(mvar_id) => {
                replace_main_goal(t, List::cons(goal.with_mvar_id(mvar_id), List::nil()))
            }
        }
    })
}
