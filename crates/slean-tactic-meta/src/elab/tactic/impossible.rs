//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Impossible` (Lean/Elab/Tactic/Impossible.lean):
//! `mkImpossibleNegType`, the negated reverted goal the `impossible` tactic's inner proof must
//! inhabit. Not ported yet (the compiled originals run): `evalImpossible` (with its configuration
//! elaborator and the auxiliary theorem it adds under `Elab.async := false`).

use lean_obj::LArray;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::meta::closure::MkValueTypeClosureResultApi as _;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_meta::basic::MetaOps as _;

type Res<T> = Result<T, Exception>;

slean_sym::name! {
    N_TRUE = "True",
    N_FALSE = "False",
    N_X = "x",
}

/// `mkImpossibleNegType mainGoal goalType cfg`: `∀ ms, ¬(∀ xs, body)` over the goal's expression
/// metavariables `ms` (abstracted by `mkValueTypeClosure`) and its reverted hypotheses `xs`, with
/// the metavariables' user names (`x` for anonymous ones). With `cfg.levels`, the declaration's
/// universe parameters become fresh level metavariables instead of being substituted back.
pub fn mk_impossible_neg_type(
    m: &mut MetaM<'_>,
    main_goal: &MVarId,
    goal_type: Expr,
    levels: bool,
) -> Res<Prod<Expr, LArray<Name>>> {
    m.with_mvar_context(main_goal, |m| {
        use lean_types::lean::metavar_context::MetavarDeclApi as _;
        let dummy = lean_calls::lean::meta::tactic::util::mk_fresh_expr_synthetic_opaque_m_var(
            m,
            goal_type,
            Name::anonymous(),
        )?;
        let ExprView::Mvar { mvar_id } = dummy.view() else {
            unreachable!("mkFreshExprSyntheticOpaqueMVar: a metavariable")
        };
        let reverted = lean_calls::lean::meta::tactic::revert::revert_all(m, mvar_id.clone())?;
        let reverted_type = lean_calls::lean::meta::tactic::util::get_type(m, reverted)?;
        let true_c = Expr::r#const(N_TRUE.get().clone(), List::nil());
        let r = lean_calls::lean::meta::closure::mk_value_type_closure(
            m,
            reverted_type,
            true_c,
            false,
        )?;
        let r_type_levels = if levels {
            let mut ls = Vec::new();
            for _ in r.level_params().iter() {
                ls.push(m.mk_fresh_level_mvar()?);
            }
            LArray::from_vec(ls)
        } else {
            r.level_args().clone()
        };
        let r_type =
            lean_calls::lean::util::instantiate_level_params::instantiate_level_params_array(
                r.r#type(),
                r.level_params().clone(),
                r_type_levels,
            );
        let n = r.expr_args().iter().count();
        let neg_type =
            m.forall_telescope_reducing_aux(r_type, Some(n), false, false, |m, ms, rev_body| {
                let neg_body = if lean_calls::lean::meta::infer_type::is_prop(m, rev_body.clone())?
                {
                    lean_calls::lean::expr::mk_not(rev_body)
                } else {
                    let false_c = Expr::r#const(N_FALSE.get().clone(), List::nil());
                    lean_calls::lean::core_m::mk_arrow(m.inner_mut(), rev_body, false_c)?
                };
                lean_calls::lean::meta::basic::mk_forall_f_vars(
                    m,
                    &LArray::from_vec(ms.to_vec()),
                    neg_body,
                    false,
                    true,
                    true,
                    1,
                )
            })?;
        let mut names = Vec::new();
        for e in r.expr_args().iter() {
            let ExprView::Mvar { mvar_id } = e.view() else {
                names.push(N_X.get().clone());
                continue;
            };
            let decl = lean_calls::lean::meta::basic::m_var_id_get_decl(m, mvar_id.clone())?;
            let n = decl.user_name().clone();
            names.push(
                if matches!(n.view(), lean_types::init::prelude::NameView::Anonymous) {
                    N_X.get().clone()
                } else {
                    n
                },
            );
        }
        Ok(Prod::new(neg_type, LArray::from_vec(names)))
    })
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    pub fn mk_impossible_neg_type(
        m: &mut MetaM<'_>,
        main_goal: MVarId,
        goal_type: Expr,
        levels: bool,
    ) -> Res<Prod<Expr, LArray<Name>>> {
        super::mk_impossible_neg_type(m, &main_goal, goal_type, levels)
    }
}
