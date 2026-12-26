//! `Lean.Elab.Tactic.Repeat` (`Lean/Elab/Tactic/Repeat.lean`): `repeat`, `repeat'` and
//! `repeat1'`.

use crate::meta::basic::MetaOps;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{eval_tactic, eval_tactic_at_raw};
use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::names;
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic::syntax;
use lean_obj::LeanStatic;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::expr::MVarId;
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

static KIND_TACTIC_SEQ: LeanStatic<Name> = LeanStatic::new();
static KIND_REPEAT: LeanStatic<Name> = LeanStatic::new();
static KIND_REPEAT_PRIME: LeanStatic<Name> = LeanStatic::new();
static KIND_REPEAT1_PRIME: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_TACTIC_SEQ.set(dotted(&["Lean", "Parser", "Tactic", "tacticSeq"]));
    KIND_REPEAT.set(dotted(&["Lean", "Parser", "Tactic", "tacticRepeat_"]));
    KIND_REPEAT_PRIME.set(dotted(&["Lean", "Parser", "Tactic", "repeat'"]));
    KIND_REPEAT1_PRIME.set(dotted(&["Lean", "Parser", "Tactic", "repeat1'"]));
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `(tactic| … $tac:tacticSeq)`, a node of kind `k`: its `tac`, or `None` where the pattern fails.
fn match_seq(stx: &Syntax, k: &Name) -> Option<Syntax> {
    let tac = syntax::arg(stx, 1);
    (syntax::is_of_kind(stx, k) && syntax::is_of_kind(&tac, KIND_TACTIC_SEQ.get())).then_some(tac)
}

/// `evalRepeat`: `repeat tac`, until `tac` fails (without recovery).
pub fn eval_repeat(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let Some(tac) = match_seq(stx, KIND_REPEAT.get()) else {
        return throw_unsupported_syntax();
    };
    t.without_recover(|t| {
        loop {
            let ok = t.try_catch_restore(
                |t| {
                    eval_tactic(t, tac.clone())?;
                    Ok(true)
                },
                |_, _| Ok(false),
            )?;
            if !ok {
                return Ok(());
            }
        }
    })
}

/// `Meta.repeat'Core (evalTacticAtRaw tac) goals` (`maxIters := 100000`) in `TacticM`: whether
/// `tac` succeeded once, and the goals it failed on (unassigned).
fn repeat_core(
    t: &mut TacticM<'_>,
    tac: &Syntax,
    goals: List<MVarId>,
) -> TacticResult<(bool, List<MVarId>)> {
    let mut n: usize = 100_000;
    let mut progress = false;
    let mut todo: Vec<MVarId> = goals.iter().cloned().collect();
    todo.reverse();
    // `goals :: stk`: a stack of pending lists, kept flat in reverse order.
    let mut acc: Vec<MVarId> = Vec::new();
    while let Some(g) = todo.pop() {
        if meta(t).get_expr_mvar_assignment(&g).is_some() {
            continue;
        }
        if n == 0 {
            acc.push(g);
            todo.reverse();
            acc.extend(todo.drain(..));
            break;
        }
        n -= 1;
        let tac2 = tac.clone();
        let g2 = g.clone();
        match t.observing(|t| eval_tactic_at_raw(t, tac2, g2))? {
            Some(new_goals) => {
                progress = true;
                let mut v: Vec<MVarId> = new_goals.iter().cloned().collect();
                v.reverse();
                todo.extend(v);
            }
            None => acc.push(g),
        }
    }
    let mut out = Vec::new();
    for g in acc {
        if meta(t).get_expr_mvar_assignment(&g).is_none() {
            out.push(g);
        }
    }
    Ok((progress, List::from_vec(out)))
}

/// `evalRepeat'`: `repeat' tac` on every goal and the goals it produces.
pub fn eval_repeat_prime(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let Some(tac) = match_seq(stx, KIND_REPEAT_PRIME.get()) else {
        return throw_unsupported_syntax();
    };
    let goals = t.get_goals();
    let (_, gs) = repeat_core(t, &tac, goals)?;
    t.set_goals(gs);
    Ok(())
}

/// `evalRepeat1'`: `repeat1' tac`, failing unless `tac` succeeds once.
pub fn eval_repeat1_prime(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let Some(tac) = match_seq(stx, KIND_REPEAT1_PRIME.get()) else {
        return throw_unsupported_syntax();
    };
    let goals = t.get_goals();
    let (progress, gs) = repeat_core(t, &tac, goals)?;
    if !progress {
        return throw_error(
            meta(t),
            calls::string_to_message_data("`repeat1'` made no progress"),
        );
    }
    t.set_goals(gs);
    Ok(())
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.tacticRepeat_",
        decl = "Lean.Elab.Tactic.evalRepeat",
        lean_src = "Lean/Elab/Tactic/Repeat.lean:17"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalRepeat", boxed)]
    pub fn eval_repeat(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_repeat(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.repeat'",
        decl = "Lean.Elab.Tactic.evalRepeat'",
        lean_src = "Lean/Elab/Tactic/Repeat.lean:13",
        range = "13:0-17:31",
        selection = "13:4-13:15"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalRepeat'", boxed)]
    pub fn eval_repeat_prime(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_repeat_prime(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.repeat1'",
        decl = "Lean.Elab.Tactic.evalRepeat1'",
        lean_src = "Lean/Elab/Tactic/Repeat.lean:20",
        range = "20:0-24:31",
        selection = "20:4-20:16"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalRepeat1'", boxed)]
    pub fn eval_repeat1_prime(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_repeat1_prime(t, &stx)
    }
}
