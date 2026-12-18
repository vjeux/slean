//! Port of Lean v4.37.0's `src/Lean/Elab/Tactic/Grind/LiftLet.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): the `sym =>` mode's `lift_lets` tactic.
//!
//! Safe code over lean-types handles; each entry is its function's `#[lean_export]`.

use crate::m;
use crate::meta::basic::MetaOps;
use crate::tactic_meta::grind_elab::basic::{
    ensure_sym, get_main_goal, lift_sym_m, replace_main_goal, with_main_context,
};
use crate::tactic_meta::grind_elab::runtime::{Res, meta, throw_error};
use lean_types::List;
use lean_types::init::prelude::Syntax;
use lean_types::lean::meta::tactic::grind::types::GoalApi;
use lean_types::lean::metavar_context::MetavarDeclApi;
use lean_types::monad::GrindTacticM;
use lean_types::prelude::*;

/// `evalSymLiftLets`: the main goal's target, its metavariables instantiated (`Sym.liftLets`
/// requires it), with its `let`s lifted, which must change it.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.symLiftLets",
    decl = "_private.Lean.Elab.Tactic.Grind.LiftLet.0.Lean.Elab.Tactic.Grind.evalSymLiftLets",
    lean_src = "Lean/Elab/Tactic/Grind/LiftLet.lean:15"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.LiftLet.0.Lean.Elab.Tactic.Grind.evalSymLiftLets", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn eval_sym_lift_lets(t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<()> {
    with_main_context(t, |t| {
        ensure_sym(t)?;
        let goal = get_main_goal(t)?;
        let ty = meta(t).get_mvar_decl(goal.mvar_id())?.r#type().clone();
        let target = lift_sym_m(t, move |s| {
            crate::sym::instantiate_mvars_s::instantiate_mvars_s(s, ty)
        })?;
        let e = target.clone();
        let target_new = lift_sym_m(t, move |s| crate::sym::lift_let::lift_lets(s, e))?;
        if target.ptr_eq(&target_new) {
            return throw_error(t, m!("`lift_lets` made no progress"));
        }
        let mvar_id = crate::tactic::meta::tactic::replace::exports::replace_target_def_eq(
            meta(t),
            goal.mvar_id().clone(),
            target_new,
        )?;
        replace_main_goal(t, List::cons(goal.with_mvar_id(mvar_id), List::nil()))
    })
}
