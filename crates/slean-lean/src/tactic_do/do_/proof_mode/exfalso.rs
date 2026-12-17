//! `Lean.Elab.Tactic.Do.ProofMode.Exfalso` (`Lean/Elab/Tactic/Do/ProofMode/Exfalso.lean`):
//! `mexfalso`.

use crate::m;
use crate::meta::basic::MetaOps;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{get_main_goal, replace_main_goal};
use crate::tactic::meta::tactic::util::{get_type, throw_error};
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic_do::do_::proof_mode::basic::mvar_id_bang;
use crate::tactic_do::do_::proof_mode::m_goal::{
    mgoal_to_expr, parse_mgoal_q, spred_mk_pure, with_target,
};
use crate::tactic_do::util::{app_c1, meta};
use crate::{cexpr, tactic_do_name};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::tactic::r#do::proof_mode::m_goal::MGoalApi;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::monad::TacticM;
use lean_types::prelude::*;

tactic_do_name! { SPRED_EXFALSO = "Std.Do.SPred.exfalso" }
cexpr! { FALSE_EXPR = "False" }

/// `falseProp u σs`: `⌜False⌝`.
pub fn false_prop(u: &Level, σs: &Expr) -> Expr {
    spred_mk_pure(u, σs, FALSE_EXPR.get())
}

/// `elabMExfalso`: `mexfalso`.
pub fn elab_m_exfalso(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    let mvar = get_main_goal(t)?;
    t.with_mvar_context_tactic(&mvar, |t| {
        let ty = get_type(meta(t), &mvar)?;
        let g = meta(t).instantiate_mvars(ty);
        let Some(goal) = parse_mgoal_q(&g) else {
            return throw_error(meta(t), m!("not in proof mode"));
        };
        let new_goal = with_target(&goal, false_prop(goal.u(), goal.u3c3s()));
        let m = calls::mk_fresh_expr_synthetic_opaque_mvar(
            meta(t),
            mgoal_to_expr(&new_goal),
            Name::anonymous(),
        )?;
        let prf = app_c1(
            SPRED_EXFALSO.get(),
            goal.u(),
            &[
                goal.u3c3s().clone(),
                goal.hyps().clone(),
                goal.target().clone(),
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

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.ProofMode.Exfalso.0.Lean.Elab.Tactic.Do.ProofMode.falseProp"
    )]
    pub fn false_prop(u: Level, σs: Expr) -> Expr {
        super::false_prop(&u, &σs)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mexfalso",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMExfalso",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Exfalso.lean:24"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMExfalso", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn elab_m_exfalso(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        super::elab_m_exfalso(t, stx)
    }
}
