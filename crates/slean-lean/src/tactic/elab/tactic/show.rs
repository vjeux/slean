//! `Lean.Elab.Tactic.Show` (`Lean/Elab/Tactic/Show.lean`): `show p`, which brings the first goal
//! `p` unifies with to the front.

use crate::tactic::elab::tactic::basic::throw_no_goals_to_be_solved;
use crate::tactic::elab::tactic::change::{DefeqError, elab_change};
use crate::tactic::elab::tactic::elab_term::{
    throw_unsupported_syntax, with_collecting_new_goals_from,
};
use crate::tactic::meta::tactic::util::{get_tag, get_type};
use crate::tactic::names;
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic::syntax;
use lean_obj::LeanStatic;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::expr::MVarId;
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

static KIND_SHOW: LeanStatic<Name> = LeanStatic::new();
static NAME_SHOW: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_SHOW.set(
        ["Lean", "Parser", "Tactic", "show"]
            .iter()
            .fold(names::anonymous(), |n, s| {
                lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
            }),
    );
    NAME_SHOW.set(names::simple("show"));
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `elabShow newType`.
pub fn elab_show(t: &mut TacticM<'_>, new_type: &Syntax) -> TacticResult<()> {
    let goals: Vec<MVarId> = t.get_goals().iter().cloned().collect();
    let Some(first) = goals.first().cloned() else {
        return throw_no_goals_to_be_solved(t);
    };
    show_go(t, new_type, &first, &goals, Vec::new())
}

fn show_go(
    t: &mut TacticM<'_>,
    new_type: &Syntax,
    first_goal: &MVarId,
    goals: &[MVarId],
    prev_rev: Vec<MVarId>,
) -> TacticResult<()> {
    let Some((goal, rest)) = goals.split_first() else {
        // Run the first goal again for the error message.
        let tail: Vec<MVarId> = t.get_goals().iter().skip(1).cloned().collect();
        return try_goal(t, new_type, first_goal, &tail, &[], DefeqError::ShowMany);
    };
    if rest.is_empty() && (prev_rev.is_empty() || !t.recover()) {
        return try_goal(t, new_type, goal, rest, &prev_rev, DefeqError::ShowSimple);
    }
    // The state saved by hand so that the info state is reverted too.
    let state = t.save_state()?;
    let prev = prev_rev.clone();
    lean_obj::except::try_catch(
        t,
        |t| t.without_recover(|t| try_goal(t, new_type, goal, rest, &prev, DefeqError::ShowSimple)),
        |t, _| {
            t.restore(&state, true)?;
            let mut prev_rev = prev_rev;
            prev_rev.insert(0, goal.clone());
            show_go(t, new_type, first_goal, rest, prev_rev)
        },
    )
}

fn try_goal(
    t: &mut TacticM<'_>,
    new_type: &Syntax,
    goal: &MVarId,
    goals: &[MVarId],
    prev_rev: &[MVarId],
    err: DefeqError,
) -> TacticResult<()> {
    let ty = get_type(meta(t), goal)?;
    let tag = get_tag(meta(t), goal)?;
    t.with_mvar_context_tactic(goal, |t| {
        let (tgt2, mvars) = with_collecting_new_goals_from(
            t,
            |t| elab_change(t, &ty, new_type, err),
            &tag,
            NAME_SHOW.get(),
            false,
        )?;
        let goal2 =
            crate::tactic::meta::tactic::replace::replace_target_def_eq(meta(t), goal, tgt2)?;
        // `goal' :: prevRev.reverseAux (mvars ++ goals)`.
        let mut new_goals = vec![goal2];
        new_goals.extend(prev_rev.iter().rev().cloned());
        new_goals.extend(mvars.iter().cloned());
        new_goals.extend(goals.iter().cloned());
        t.set_goals(List::from_vec(new_goals));
        Ok(())
    })
}

/// `evalShow`: `show p`.
pub fn eval_show(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_SHOW.get(), 2) {
        return throw_unsupported_syntax();
    }
    elab_show(t, &syntax::arg(stx, 1))
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.show",
        decl = "Lean.Elab.Tactic.evalShow",
        lean_src = "Lean/Elab/Tactic/Show.lean:68"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalShow", boxed)]
    pub fn eval_show(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_show(t, &stx)
    }
}
