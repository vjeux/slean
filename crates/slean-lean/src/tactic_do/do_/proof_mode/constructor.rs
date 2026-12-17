//! `Lean.Elab.Tactic.Do.ProofMode.Constructor` (`Lean/Elab/Tactic/Do/ProofMode/Constructor.lean`):
//! `mconstructor`.

use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{get_main_goal, replace_main_goal};
use crate::tactic::meta::tactic::util::{get_type, throw_error};
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic_do::do_::proof_mode::basic::mvar_id_bang;
use crate::tactic_do::do_::proof_mode::m_goal::{mgoal_to_expr, parse_mgoal_q, with_target};
use crate::tactic_do::util::{app_c1, meta, name_eq};
use crate::tactic_do_name;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::tactic::r#do::proof_mode::m_goal::MGoalApi;
use lean_types::lean::expr::{ExprView, MVarId};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

tactic_do_name! {
    SPRED_AND = "Std.Do.SPred.and",
    SPRED_AND_INTRO = "Std.Do.SPred.and_intro",
}

/// `mkApp3 (.const c _) a b d`: the three arguments of an application of the constant `c` to
/// exactly three arguments.
pub fn match_app3_const(
    e: &lean_types::lean::expr::Expr,
    c: &Name,
) -> Option<(
    lean_types::lean::expr::Expr,
    lean_types::lean::expr::Expr,
    lean_types::lean::expr::Expr,
)> {
    let ExprView::App { r#fn: f2, arg: a3 } = e.view() else {
        return None;
    };
    let ExprView::App { r#fn: f1, arg: a2 } = f2.view() else {
        return None;
    };
    let ExprView::App { r#fn: f0, arg: a1 } = f1.view() else {
        return None;
    };
    let ExprView::Const { decl_name, .. } = f0.view() else {
        return None;
    };
    name_eq(decl_name, c).then(|| (a1.clone(), a2.clone(), a3.clone()))
}

/// `mConstructorCore mvar`: the two goals of a target `L ∧ R`.
pub fn m_constructor_core(m: &mut MetaM<'_>, mvar: &MVarId) -> MetaResult<(MVarId, MVarId)> {
    let ty = get_type(m, mvar)?;
    let g = m.instantiate_mvars(ty);
    let Some(goal) = parse_mgoal_q(&g) else {
        return throw_error(m, m!("not in proof mode"));
    };
    let Some((σs, l, r)) = match_app3_const(goal.target(), SPRED_AND.get()) else {
        return throw_error(m, m!("target is not SPred.and"));
    };
    let left_goal = calls::mk_fresh_expr_synthetic_opaque_mvar(
        m,
        mgoal_to_expr(&with_target(&goal, l.clone())),
        Name::anonymous(),
    )?;
    let right_goal = calls::mk_fresh_expr_synthetic_opaque_mvar(
        m,
        mgoal_to_expr(&with_target(&goal, r.clone())),
        Name::anonymous(),
    )?;
    let prf = app_c1(
        SPRED_AND_INTRO.get(),
        goal.u(),
        &[
            σs,
            goal.hyps().clone(),
            l,
            r,
            left_goal.clone(),
            right_goal.clone(),
        ],
    );
    calls::assign(m, mvar, prf);
    Ok((mvar_id_bang(&left_goal), mvar_id_bang(&right_goal)))
}

/// `elabMConstructor`: `mconstructor`.
pub fn elab_m_constructor(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    let mvar = get_main_goal(t)?;
    t.with_mvar_context_tactic(&mvar, |t| {
        let (left_goal, right_goal) = m_constructor_core(meta(t), &mvar)?;
        replace_main_goal(t, &List::from_vec(vec![left_goal, right_goal]))
    })
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.mConstructorCore", boxed)]
    pub fn m_constructor_core(
        m: &mut MetaM<'_>,
        mvar: MVarId,
    ) -> MetaResult<lean_types::Prod<MVarId, MVarId>> {
        let (a, b) = super::m_constructor_core(m, &mvar)?;
        Ok(lean_types::Prod::new(a, b))
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mconstructor",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMConstructor",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Constructor.lean:30"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMConstructor", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn elab_m_constructor(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        super::elab_m_constructor(t, stx)
    }
}
