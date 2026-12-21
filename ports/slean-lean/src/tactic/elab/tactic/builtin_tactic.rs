//! `Lean.Elab.Tactic.BuiltinTactic` (`Lean/Elab/Tactic/BuiltinTactic.lean`): the built-in
//! tactics that need no tactic-script incrementality: `done`, `rotate_left`/`rotate_right`,
//! `any_goals`, `choice`, `skip`, `fail_if_success`, `assumption`, `contradiction`, `eq_refl`,
//! `intros`, `revert`, `clear`, `subst`, `subst_vars`, `left`/`right`, `first` and `fail`.

use crate::core::rt::message::{indent_d, of_syntax};
use crate::m;
use crate::meta::basic::MetaOps;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{
    done, eval_tactic, get_main_goal, get_name_of_ident_prime, get_unsolved_goals,
    lift_meta_tactic, lift_meta_tactic_aux, replace_main_goal, with_main_context,
};
use crate::tactic::elab::tactic::elab_term::{get_fvar_id, get_fvar_ids, throw_unsupported_syntax};
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::names;
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic::syntax;
use lean_obj::{LArray, LeanStatic};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::expr::{Expr, ExprApi, MVarId};
use lean_types::lean::local_context::LocalDeclView;
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

static KIND_INTROS: LeanStatic<Name> = LeanStatic::new();
static KIND_REVERT: LeanStatic<Name> = LeanStatic::new();
static KIND_CLEAR: LeanStatic<Name> = LeanStatic::new();
static KIND_SUBST: LeanStatic<Name> = LeanStatic::new();
static KIND_FAIL: LeanStatic<Name> = LeanStatic::new();
static NAME_LEFT: LeanStatic<Name> = LeanStatic::new();
static NAME_RIGHT: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_INTROS.set(dotted(&["Lean", "Parser", "Tactic", "intros"]));
    KIND_REVERT.set(dotted(&["Lean", "Parser", "Tactic", "revert"]));
    KIND_CLEAR.set(dotted(&["Lean", "Parser", "Tactic", "clear"]));
    KIND_SUBST.set(dotted(&["Lean", "Parser", "Tactic", "subst"]));
    KIND_FAIL.set(dotted(&["Lean", "Parser", "Tactic", "fail"]));
    NAME_LEFT.set(names::simple("left"));
    NAME_RIGHT.set(names::simple("right"));
    init_intro();
    KIND_BINDER_IDENT.set(dotted(&["Lean", "binderIdent"]));
    N_DIAGNOSTICS.set(dotted(&["diagnostics"]));
    KIND_TACTIC_OPEN.set(dotted(&["Lean", "Parser", "Tactic", "open"]));
    KIND_RUN_TAC.set(dotted(&["Lean", "Parser", "Tactic", "runTac"]));
    KIND_APP.set(dotted(&["Lean", "Parser", "Term", "app"]));
    KIND_DO.set(dotted(&["Lean", "Parser", "Term", "do"]));
    N_DISCARD.set(dotted(&["discard"]));
    N_FUNCTOR_DISCARD.set(dotted(&["Functor", "discard"]));
    N_TACTIC_M.set(dotted(&["Lean", "Elab", "Tactic", "TacticM"]));
    N_UNIT.set(dotted(&["Unit"]));
    KIND_REPLACE.set(dotted(&["Lean", "Parser", "Tactic", "replace"]));
    KIND_CLEAR_VALUE_ARG.set(dotted(&["Lean", "Parser", "Tactic", "clearValueArg"]));
    KIND_CLEAR_VALUE_STAR.set(dotted(&["Lean", "Parser", "Tactic", "clearValueStar"]));
    KIND_CLEAR_VALUE_HYP.set(dotted(&["Lean", "Parser", "Tactic", "clearValueHyp"]));
    KIND_TACTIC_HAVE.set(dotted(&["Lean", "Parser", "Tactic", "tacticHave__"]));
    KIND_LET_CONFIG.set(dotted(&["Lean", "Parser", "Term", "letConfig"]));
    N_GO_EVEN_DECL.set(
        ["Lean", "Elab", "Tactic", "evalSepTactics", "goEven"]
            .iter()
            .fold(
                lean_types::init::prelude::Name::num(
                    dotted(&["_private", "Lean", "Elab", "Tactic", "BuiltinTactic"]),
                    lean_obj::Nat::small(0),
                ),
                |acc, s| lean_types::init::prelude::Name::str(acc, lean_obj::LString::new(s)),
            ),
    );
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `evalDone`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.done",
    decl = "Lean.Elab.Tactic.evalDone",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:29",
    range = "29:44-30:6",
    selection = "29:48-29:56"
)]
pub fn eval_done(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    done(t)
}

/// `getOptRotation stx`: 1 when absent, else the numeral.
fn get_opt_rotation(stx: &Syntax) -> usize {
    if syntax::is_none(stx) {
        1
    } else {
        calls::syntax_to_nat(&syntax::arg(stx, 0))
    }
}

/// `List.rotateLeft xs n`.
fn rotate_left(xs: Vec<MVarId>, n: usize) -> Vec<MVarId> {
    let len = xs.len();
    if len <= 1 {
        return xs;
    }
    let n = n % len;
    let mut v = xs[n..].to_vec();
    v.extend_from_slice(&xs[..n]);
    v
}

/// `List.rotateRight xs n`.
fn rotate_right(xs: Vec<MVarId>, n: usize) -> Vec<MVarId> {
    let len = xs.len();
    if len <= 1 {
        return xs;
    }
    let n = len - n % len;
    let mut v = xs[n..].to_vec();
    v.extend_from_slice(&xs[..n]);
    v
}

/// `evalRotateLeft`: `rotate_left n`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.rotateLeft",
    decl = "Lean.Elab.Tactic.evalRotateLeft",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:217",
    range = "217:43-219:39",
    selection = "217:47-217:61"
)]
pub fn eval_rotate_left(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let n = get_opt_rotation(&syntax::arg(stx, 1));
    let goals = t.get_goals();
    let gs: Vec<MVarId> = goals.iter().cloned().collect();
    // `rotateLeft` returns the list itself when it has at most one element.
    let new = if gs.len() <= 1 {
        goals
    } else {
        List::from_vec(rotate_left(gs, n))
    };
    t.set_goals(new);
    Ok(())
}

/// `evalRotateRight`: `rotate_right n`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.rotateRight",
    decl = "Lean.Elab.Tactic.evalRotateRight",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:221",
    range = "221:44-223:40",
    selection = "221:48-221:63"
)]
pub fn eval_rotate_right(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let n = get_opt_rotation(&syntax::arg(stx, 1));
    let goals = t.get_goals();
    let gs: Vec<MVarId> = goals.iter().cloned().collect();
    // `rotateRight` returns the list itself when it has at most one element.
    let new = if gs.len() <= 1 {
        goals
    } else {
        List::from_vec(rotate_right(gs, n))
    };
    t.set_goals(new);
    Ok(())
}

/// `evalAnyGoals`: `any_goals tac`, failing only when `tac` fails on every goal.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.anyGoals",
    decl = "Lean.Elab.Tactic.evalAnyGoals",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:261",
    range = "261:41-276:28",
    selection = "261:45-261:57"
)]
pub fn eval_any_goals(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let goals: Vec<MVarId> = t.get_goals().iter().cloned().collect();
    let tac = syntax::arg(stx, 1);
    let mut new_goals: Vec<MVarId> = Vec::new();
    let mut succeeded = false;
    for g in goals {
        if meta(t).get_expr_mvar_assignment(&g).is_some() {
            continue;
        }
        t.set_goals(List::cons(g.clone(), List::nil()));
        let ok = t.try_catch_restore(
            |t| {
                eval_tactic(t, tac.clone())?;
                Ok(Some(get_unsolved_goals(t)))
            },
            |_, _| Ok(None),
        )?;
        match ok {
            Some(gs) => {
                new_goals.extend(gs.iter().cloned());
                succeeded = true;
            }
            None => new_goals.push(g),
        }
    }
    if !succeeded {
        let msg = m!("Tactic failed on all goals:", indent_d(of_syntax(&tac)));
        return throw_error(meta(t), msg);
    }
    t.set_goals(List::from_vec(new_goals));
    Ok(())
}

/// `evalChoiceAux choiceStx i`: the first alternative that does not decline the syntax.
pub fn eval_choice_aux(t: &mut TacticM<'_>, choice_stx: &Syntax, i: usize) -> TacticResult<()> {
    if i >= syntax::num_args(choice_stx) {
        return throw_unsupported_syntax();
    }
    let tactic = syntax::arg(choice_stx, i);
    lean_obj::except::catch_internal_id(
        t,
        {
            use lean_types::lean::internal_exception_id::InternalExceptionIdApi;
            crate::lean_globals::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID
                .get()
                .idx()
                .to_small()
                .expect("a small id")
        },
        |t| {
            eval_tactic(t, tactic.clone())?;
            // v4.33-v4.35 record no choice resolution (spec 036).

            calls::push_choice_resolution_info(meta(t), choice_stx, i);

            Ok(())
        },
        |t, _| eval_choice_aux(t, choice_stx, i + 1),
    )
}

/// `evalChoice`.
#[lean_obj::builtin_tactic(
    "choice",
    decl = "Lean.Elab.Tactic.evalChoice",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:291",
    range = "291:25-292:29",
    selection = "291:29-291:39"
)]
pub fn eval_choice(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    eval_choice_aux(t, stx, 0)
}

/// `evalSkip`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.skip",
    decl = "Lean.Elab.Tactic.evalSkip",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:294",
    range = "294:23-294:64",
    selection = "294:27-294:35"
)]
pub fn eval_skip(_t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    Ok(())
}

/// `evalFailIfSuccess`: `fail_if_success tac`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.failIfSuccess",
    decl = "Lean.Elab.Tactic.evalFailIfSuccess",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:299",
    range = "299:32-303:35",
    selection = "299:36-299:53"
)]
pub fn eval_fail_if_success(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use crate::tactic::runtime::TacticCtxOps;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as TermContextApi;
    let ctx = t.inner().ctx().clone().with_err_to_sorry(false);
    t.with_term_ctx_tactic(&ctx, |t| {
        t.without_recover(|t| {
            let tactic = syntax::arg(stx, 1);
            let succeeded = t.try_catch_restore(
                |t| {
                    eval_tactic(t, tactic.clone())?;
                    Ok(true)
                },
                |_, _| Ok(false),
            )?;
            if succeeded {
                let msg = m!(
                    "The tactic provided to `fail_if_success` succeeded but was expected to fail:",
                    indent_d(of_syntax(&tactic))
                );
                return throw_error(meta(t), msg);
            }
            Ok(())
        })
    })
}

/// `evalAssumption` (synthetic opaque metavariables assignable, as after `refine`).
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.assumption",
    decl = "Lean.Elab.Tactic.evalAssumption",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:314",
    range = "314:48-318:90",
    selection = "314:52-314:66"
)]
pub fn eval_assumption(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    lift_meta_tactic(t, |m, g| {
        calls::with_assignable_synthetic_opaque(m, |m| {
            crate::tactic::meta::tactic::assumption::assumption(m, &g)
        })?;
        Ok(List::nil())
    })
}

/// `evalContradiction`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.contradiction",
    decl = "Lean.Elab.Tactic.evalContradiction",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:320",
    range = "320:51-321:63",
    selection = "320:55-320:72"
)]
pub fn eval_contradiction(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    lift_meta_tactic(t, |m, g| {
        calls::contradiction(m, g)?;
        Ok(List::nil())
    })
}

/// `evalRefl` (`eq_refl`; synthetic opaque metavariables assignable, as `exact rfl`).
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.eqRefl",
    decl = "Lean.Elab.Tactic.evalRefl",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:323",
    range = "323:44-324:54",
    selection = "323:48-323:56"
)]
pub fn eval_refl(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    lift_meta_tactic(t, |m, g| {
        calls::with_assignable_synthetic_opaque(m, |m| calls::refl(m, g))?;
        Ok(List::nil())
    })
}

/// `evalIntros`: `intros` or `intros x y ...`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.intros",
    decl = "Lean.Elab.Tactic.evalIntros",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:359",
    range = "359:27-371:31",
    selection = "359:31-359:41"
)]
pub fn eval_intros(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_of_kind(stx, KIND_INTROS.get()) || syntax::num_args(stx) != 2 {
        return throw_unsupported_syntax();
    }
    let ids: Vec<Syntax> = syntax::args(&syntax::arg(stx, 1)).iter().cloned().collect();
    if ids.is_empty() {
        return lift_meta_tactic(t, |m, g| {
            let (_, g) = crate::tactic::meta::tactic::intro::intros(m, &g)?;
            Ok(List::cons(g, List::nil()))
        });
    }
    let names: List<Name> = List::from_vec(ids.iter().map(get_name_of_ident_prime).collect());
    let n = ids.len();
    let fvars = lift_meta_tactic_aux(t, |m, g| {
        let (fvars, g) = crate::tactic::meta::tactic::intro::intro_n(m, &g, n, names, false)?;
        Ok((fvars, List::cons(g, List::nil())))
    })?;
    with_main_context(t, |t| {
        for (stx, fvar) in ids.iter().zip(fvars.iter()) {
            calls::add_local_var_info(t.inner_mut(), stx.clone(), Expr::fvar(fvar.clone()))?;
        }
        Ok(())
    })
}

/// `evalRevert`: `revert h₁ ... hₙ`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.revert",
    decl = "Lean.Elab.Tactic.evalRevert",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:373",
    range = "373:44-378:51",
    selection = "373:48-373:58"
)]
pub fn eval_revert(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_REVERT.get(), 2) {
        return throw_unsupported_syntax();
    }
    let hs: Vec<Syntax> = syntax::args(&syntax::arg(stx, 1)).iter().cloned().collect();
    let g = get_main_goal(t)?;
    let fvars = get_fvar_ids(t, &hs)?;
    let (_, g) = crate::tactic::meta::tactic::revert::revert(meta(t), &g, &fvars, false, false)?;
    replace_main_goal(t, &List::cons(g, List::nil()))
}

/// `evalClear`: `clear h₁ ... hₙ`, the latest declaration first.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.clear",
    decl = "Lean.Elab.Tactic.evalClear",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:380",
    range = "380:43-389:31",
    selection = "380:47-380:56"
)]
pub fn eval_clear(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_CLEAR.get(), 2) {
        return throw_unsupported_syntax();
    }
    let hs: Vec<Syntax> = syntax::args(&syntax::arg(stx, 1)).iter().cloned().collect();
    let fvars = get_fvar_ids(t, &hs)?;
    let fvars = with_main_context(t, |t| calls::sort_fvar_ids(meta(t), &fvars))?;
    for f in fvars.iter().rev() {
        with_main_context(t, |t| {
            let g = get_main_goal(t)?;
            let g = crate::tactic::meta::tactic::clear::clear(meta(t), &g, f)?;
            replace_main_goal(t, &List::cons(g, List::nil()))
        })?;
    }
    Ok(())
}

/// `forEachVar hs tac`.
pub fn for_each_var(
    t: &mut TacticM<'_>,
    hs: &[Syntax],
    tac: impl Fn(&mut MetaM<'_>, MVarId, lean_types::lean::expr::FVarId) -> TacticResult<MVarId>,
) -> TacticResult<()> {
    for h in hs {
        with_main_context(t, |t| {
            let f = get_fvar_id(t, h)?;
            let g = get_main_goal(t)?;
            let g = tac(meta(t), g, f)?;
            replace_main_goal(t, &List::cons(g, List::nil()))
        })?;
    }
    Ok(())
}

/// `evalSubst`: `subst h₁ ... hₙ`; a `let` variable is zeta-delta-reduced away instead.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.subst",
    decl = "Lean.Elab.Tactic.evalSubst",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:398",
    range = "398:43-401:51",
    selection = "398:47-398:56"
)]
pub fn eval_subst(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_SUBST.get(), 2) {
        return throw_unsupported_syntax();
    }
    let hs: Vec<Syntax> = syntax::args(&syntax::arg(stx, 1)).iter().cloned().collect();
    for_each_var(t, &hs, |m, g, f| {
        let decl = m.get_fvar_decl(&f)?;
        // `decl.isLet`: a `let` (not a `have`).
        if !matches!(decl.view(), LocalDeclView::Ldecl { nondep: false, .. }) {
            return calls::subst(m, g, f);
        }
        let ((), g) = crate::tactic::meta::tactic::replace::with_reverted(
            m,
            &g,
            &[f],
            |m, g2, fvars| {
                m.with_mvar_context(&g2, |m| {
                    let tgt = crate::tactic::meta::tactic::util::get_type(m, &g2)?;
                    let lean_types::lean::expr::ExprView::LetE { value, body, .. } = tgt.view()
                    else {
                        unreachable!("a let target after reverting a let variable");
                    };
                    let new = calls::instantiate1(body, value);
                    let g3 =
                        crate::tactic::meta::tactic::replace::replace_target_def_eq(m, &g2, new)?;
                    let aliasing = fvars.iter().skip(1).map(|f| Some(f.clone())).collect();
                    Ok(((), aliasing, g3))
                })
            },
            false,
        )?;
        Ok(g)
    })
}

/// `evalSubstVars`: `subst_vars`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.substVars",
    decl = "Lean.Elab.Tactic.evalSubstVars",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:403",
    range = "403:47-404:58",
    selection = "403:51-403:64"
)]
pub fn eval_subst_vars(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    lift_meta_tactic(t, |m, g| {
        Ok(List::cons(calls::subst_vars(m, g)?, List::nil()))
    })
}

/// `evalFirst`: `first | tac | ...`, each alternative without recovery but the last.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.first",
    decl = "Lean.Elab.Tactic.evalFirst",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:534",
    range = "534:34-543:48",
    selection = "534:38-534:47"
)]
pub fn eval_first(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let tacs: Vec<Syntax> = syntax::args(&syntax::arg(stx, 1)).iter().cloned().collect();
    if tacs.is_empty() {
        return throw_unsupported_syntax();
    }
    first_loop(t, &tacs, 0)
}

fn first_loop(t: &mut TacticM<'_>, tacs: &[Syntax], i: usize) -> TacticResult<()> {
    let tac = syntax::arg(&tacs[i], 1);
    if i == tacs.len() - 1 {
        return eval_tactic(t, tac);
    }
    t.or_else(|t| eval_tactic(t, tac), |t| first_loop(t, tacs, i + 1))
}

/// `evalFail`: `fail` or `fail "msg"`, with the goals.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.fail",
    decl = "Lean.Elab.Tactic.evalFail",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:545",
    range = "545:25-551:31",
    selection = "545:29-545:37"
)]
pub fn eval_fail(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let goals = t.get_goals();
    let goals_msg = crate::tactic::elab::tactic::basic::exports::goals_to_message_data(goals);
    if !syntax::is_of_kind(stx, KIND_FAIL.get()) || syntax::num_args(stx) != 2 {
        return throw_unsupported_syntax();
    }
    let opt = syntax::arg(stx, 1);
    match syntax::get_optional(&opt) {
        None if syntax::is_none(&opt) => {
            let msg = m!("Failed: `fail` tactic was invoked\n", goals_msg);
            throw_error(meta(t), msg)
        }
        Some(s) if calls::is_str_lit_q(&s).is_some() => {
            let text = calls::is_str_lit_q(&s).expect("a string literal");
            let msg = m!(text, "\n", goals_msg);
            throw_error(meta(t), msg)
        }
        _ => throw_unsupported_syntax(),
    }
}

/// `evalLeft`: `left`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.left",
    decl = "Lean.Elab.Tactic.evalLeft",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:563",
    range = "563:23-564:61",
    selection = "563:27-563:35"
)]
pub fn eval_left(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    lift_meta_tactic(t, |m, g| {
        crate::tactic::meta::tactic::apply::nth_constructor(
            m,
            NAME_LEFT.get(),
            &lean_obj::Nat::small(0),
            Some(&lean_obj::Nat::small(2)),
            &g,
        )
    })
}

/// `evalRight`: `right`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.right",
    decl = "Lean.Elab.Tactic.evalRight",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:566",
    range = "566:24-567:62",
    selection = "566:28-566:37"
)]
pub fn eval_right(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    lift_meta_tactic(t, |m, g| {
        crate::tactic::meta::tactic::apply::nth_constructor(
            m,
            NAME_RIGHT.get(),
            &lean_obj::Nat::small(1),
            Some(&lean_obj::Nat::small(2)),
            &g,
        )
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
/// `evalTactic` as a Lean closure (`Syntax → TacticM Unit`).
fn eval_tactic_closure() -> lean_obj::Obj {
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};
    Closure::from_monadic_fn::<lean_types::monad::TacticFamily>(1, |t, mut args| {
        let stx = Syntax::from_obj(args.pop().expect("one argument"));
        crate::tactic::elab::tactic::basic::eval_tactic(t, stx)
            .map(|()| Obj::boxed(0))
            .map_err(|e| e.into_obj())
    })
    .into_obj()
}

/// `evalSepTactics` (the compiled original) as a Lean closure.
fn eval_sep_tactics_closure() -> lean_obj::Obj {
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};
    Closure::from_monadic_fn::<lean_types::monad::TacticFamily>(1, |t, mut args| {
        let stx = Syntax::from_obj(args.pop().expect("one argument"));
        eval_sep_tactics(t, &stx)
            .map(|()| Obj::boxed(0))
            .map_err(|e| e.into_obj())
    })
    .into_obj()
}

/// `Term.withNarrowedArgTacticReuse argIdx act stx` at `TacticM`.
pub fn with_narrowed_arg_tactic_reuse(
    t: &mut TacticM<'_>,
    arg_idx: usize,
    act: lean_obj::Obj,
    stx: &Syntax,
) -> TacticResult<()> {
    use lean_obj::Value;
    let act = lean_obj::closure::Closure::from_obj(act);
    with_narrowed_tactic_reuse(
        t,
        move |s| {
            let args: Vec<Syntax> = syntax::args(s).iter().cloned().collect();
            let n = arg_idx.min(args.len());
            (mk_null_node(args[..n].to_vec()), syntax::arg(s, arg_idx))
        },
        |t, inner| {
            act.call(t, vec![inner.clone().into_obj()])
                .map(drop)
                .map_err(lean_types::lean::exception::Exception::from_obj)
        },
        stx,
    )
}

/// `evalWithAnnotateState`: `with_annotate_state stx tac`.
pub fn eval_with_annotate_state(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    crate::tactic::elab::tactic::basic::with_tactic_info_context(t, &syntax::arg(stx, 1), |t| {
        with_narrowed_arg_tactic_reuse(t, 2, eval_tactic_closure(), stx)
    })
}

/// `evalSeq1`: `evalSepTactics stx[0]`.
pub fn eval_seq1(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    eval_sep_tactics(t, &syntax::arg(stx, 0))
}

/// `evalParen`: `(tac)`.
pub fn eval_paren(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    with_narrowed_arg_tactic_reuse(t, 1, eval_tactic_closure(), stx)
}

/// `evalTacticSeq1Indented`.
pub fn eval_tactic_seq1_indented(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    with_narrowed_arg_tactic_reuse(t, 0, eval_sep_tactics_closure(), stx)
}

/// `evalTacticSeq`.
pub fn eval_tactic_seq(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    with_narrowed_arg_tactic_reuse(t, 0, eval_tactic_closure(), stx)
}

static KIND_CASE: LeanStatic<Name> = LeanStatic::new();
static KIND_CASE_PRIME: LeanStatic<Name> = LeanStatic::new();
static KIND_RENAME_I: LeanStatic<Name> = LeanStatic::new();

/// The kinds of the `case` tactics (set by `init`).
pub fn init_case_kinds() {
    let tactic = |s: &str| {
        ["Lean", "Parser", "Tactic", s]
            .iter()
            .fold(names::anonymous(), |n, p| {
                lean_types::init::prelude::Name::str(n, lean_obj::LString::new(p))
            })
    };
    KIND_CASE.set(tactic("case"));
    KIND_CASE_PRIME.set(tactic("case'"));
    KIND_RENAME_I.set(tactic("renameI"));
}

/// `mkNullNode args`.
fn mk_null_node(args: Vec<Syntax>) -> Syntax {
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi, SyntaxApi};
    Syntax::node(
        SourceInfo::none(),
        syntax::null_kind().clone(),
        lean_obj::LArray::from_vec(args),
    )
}

/// `withTacticInfoContext stx x` with a Rust `x`.
fn with_tactic_info_context(
    t: &mut TacticM<'_>,
    stx: Syntax,
    x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<()> + 'static,
) -> TacticResult<()> {
    crate::tactic::elab::tactic::basic::with_tactic_info_context(t, &stx, x)
}

/// `closeUsingOrAdmit tac` with a Rust `tac`.
fn close_using_or_admit(
    t: &mut TacticM<'_>,
    tac: impl FnOnce(&mut TacticM<'_>) -> TacticResult<()> + 'static,
) -> TacticResult<()> {
    crate::tactic::elab::tactic::basic::close_using_or_admit(t, tac)
}

/// The `tag hs*` alternatives of a `case` tactic.
fn case_args(stx: &Syntax) -> Vec<(lean_types::init::prelude::TSyntax, Syntax)> {
    syntax::sep_args(&syntax::arg(stx, 1))
        .into_iter()
        .map(|a| {
            let tag = lean_types::init::prelude::TSyntax::from_obj(syntax::arg(&a, 0).into_obj());
            (tag, syntax::arg(&a, 1))
        })
        .collect()
}

/// `getCaseGoals tag` then `renameInaccessibles g hs`.
fn case_goal(
    t: &mut TacticM<'_>,
    tag: &lean_types::init::prelude::TSyntax,
    hs: &Syntax,
) -> TacticResult<(MVarId, List<MVarId>)> {
    use lean_obj::Value;
    let (g, gs) = get_case_goals(t, &Syntax::from_obj(tag.clone().into_obj()))?;
    let hs_arr: lean_obj::LArray<Syntax> = syntax::args(hs);
    let g = crate::tactic::elab::tactic::rename_inaccessibles::exports::rename_inaccessibles(
        t.inner_mut(),
        g,
        hs_arr.into_obj(),
    )?;
    Ok((g, gs))
}

/// `evalCase`: `case tag hs* | ... => tac`.
pub fn eval_case(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_CASE.get(), 4) {
        return throw_unsupported_syntax();
    }
    let case_tk = syntax::arg(stx, 0);
    let arr = syntax::arg(stx, 2);
    let tac = syntax::arg(stx, 3);
    let args = case_args(stx);
    crate::tactic::elab::tactic::elab_term::without_tactic_incrementality(t, args.len() > 1, |t| {
        for (tag, hs) in &args {
            let (g, gs) = case_goal(t, tag, hs)?;
            t.set_goals(List::cons(g.clone(), List::nil()));
            crate::tactic::meta::tactic::util::set_tag(
                t.inner_mut().inner_mut(),
                &g,
                names::anonymous(),
            );
            let case_ref = mk_null_node(vec![arr.clone(), tac.clone()]);
            let info_ref = mk_null_node(vec![case_tk.clone(), arr.clone()]);
            let stx2 = stx.clone();
            crate::tactic::runtime::TacticCtxOps::with_ref_tactic(t, &case_ref, |t| {
                close_using_or_admit(t, move |t| {
                    with_tactic_info_context(t, info_ref, move |t| {
                        with_narrowed_arg_tactic_reuse(t, 3, eval_tactic_closure(), &stx2)
                    })
                })
            })?;
            t.set_goals(gs);
        }
        Ok(())
    })
}

/// `evalCase'`: `case' tag hs* | ... => tac` (goals not required to be closed).
pub fn eval_case_prime(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_CASE_PRIME.get(), 4) {
        return throw_unsupported_syntax();
    }
    let case_tk = syntax::arg(stx, 0);
    let arr = syntax::arg(stx, 2);
    let tac = syntax::arg(stx, 3);
    let mut acc: Vec<MVarId> = Vec::new();
    for (tag, hs) in case_args(stx) {
        let (g, gs) = case_goal(t, &tag, &hs)?;
        let mvar_tag = crate::tactic::meta::tactic::util::get_tag(t.inner_mut().inner_mut(), &g)?;
        t.set_goals(List::cons(g, List::nil()));
        let case_ref = mk_null_node(vec![arr.clone(), tac.clone()]);
        let info_ref = mk_null_node(vec![case_tk.clone(), arr.clone()]);
        let tac2 = tac.clone();
        crate::tactic::runtime::TacticCtxOps::with_ref_tactic(t, &case_ref, |t| {
            with_tactic_info_context(t, info_ref, move |t| {
                crate::tactic::elab::tactic::basic::eval_tactic(t, tac2)
            })
        })?;
        let gs2 = crate::tactic::elab::tactic::basic::get_unsolved_goals(t);
        let gs2: Vec<MVarId> = gs2.iter().cloned().collect();
        if gs2.len() == 1 {
            crate::tactic::meta::tactic::util::set_tag(
                t.inner_mut().inner_mut(),
                &gs2[0],
                mvar_tag,
            );
        }
        acc.extend(gs2);
        t.set_goals(gs);
    }
    let mut all = acc;
    all.extend(t.get_goals().iter().cloned());
    t.set_goals(List::from_vec(all));
    Ok(())
}

/// `evalRenameInaccessibles`: `rename_i hs*`.
pub fn eval_rename_inaccessibles(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use lean_obj::Value;
    if !syntax::is_node_of(stx, KIND_RENAME_I.get(), 2) {
        return throw_unsupported_syntax();
    }
    let g = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
    let hs: lean_obj::LArray<Syntax> = syntax::args(&syntax::arg(stx, 1));
    let g = crate::tactic::elab::tactic::rename_inaccessibles::exports::rename_inaccessibles(
        t.inner_mut(),
        g,
        hs.into_obj(),
    )?;
    crate::tactic::elab::tactic::basic::replace_main_goal(t, &List::cons(g, List::nil()))
}

/// `evalSubstEqs`: `subst_eqs`.
pub fn eval_subst_eqs(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    crate::tactic::elab::tactic::basic::lift_meta_tactic1(t, |m, g| {
        crate::tactic::meta::tactic::cases::subst_eqs(m, &g)
    })
}

// ----- evalIntro, evalAllGoals and the small tactics -----

static KIND_INTRO: LeanStatic<Name> = LeanStatic::new();
static KIND_NULL: LeanStatic<Name> = LeanStatic::new();
static KIND_HOLE: LeanStatic<Name> = LeanStatic::new();
static KIND_TYPE_ASCRIPTION: LeanStatic<Name> = LeanStatic::new();
static KIND_SEQ1: LeanStatic<Name> = LeanStatic::new();
static KIND_TACTIC_MATCH: LeanStatic<Name> = LeanStatic::new();
static KIND_MATCH_DISCR: LeanStatic<Name> = LeanStatic::new();
static KIND_EXPLICIT: LeanStatic<Name> = LeanStatic::new();
static KIND_MATCH_ALTS: LeanStatic<Name> = LeanStatic::new();
static KIND_MATCH_ALT: LeanStatic<Name> = LeanStatic::new();
static KIND_SYNTHETIC_HOLE: LeanStatic<Name> = LeanStatic::new();
static KIND_TRY: LeanStatic<Name> = LeanStatic::new();
static KIND_TACTIC_SEQ: LeanStatic<Name> = LeanStatic::new();
static KIND_TACTIC_SEQ1_INDENTED: LeanStatic<Name> = LeanStatic::new();
static NAME_UNDERSCORE: LeanStatic<Name> = LeanStatic::new();
static NAME_RFL: LeanStatic<Name> = LeanStatic::new();
static NAME_H: LeanStatic<Name> = LeanStatic::new();

/// The closed terms of this section.
pub fn init_intro() {
    KIND_INTRO.set(dotted(&["Lean", "Parser", "Tactic", "intro"]));
    KIND_NULL.set(names::simple("null"));
    KIND_HOLE.set(dotted(&["Lean", "Parser", "Term", "hole"]));
    KIND_TYPE_ASCRIPTION.set(dotted(&["Lean", "Parser", "Term", "typeAscription"]));
    KIND_SEQ1.set(dotted(&["Lean", "Parser", "Tactic", "seq1"]));
    KIND_TACTIC_MATCH.set(dotted(&["Lean", "Parser", "Tactic", "match"]));
    KIND_MATCH_DISCR.set(dotted(&["Lean", "Parser", "Term", "matchDiscr"]));
    KIND_EXPLICIT.set(dotted(&["Lean", "Parser", "Term", "explicit"]));
    KIND_MATCH_ALTS.set(dotted(&["Lean", "Parser", "Term", "matchAlts"]));
    KIND_MATCH_ALT.set(dotted(&["Lean", "Parser", "Term", "matchAlt"]));
    KIND_SYNTHETIC_HOLE.set(dotted(&["Lean", "Parser", "Term", "syntheticHole"]));
    KIND_TRY.set(dotted(&["Lean", "Parser", "Tactic", "tacticTry_"]));
    KIND_TACTIC_SEQ.set(dotted(&["Lean", "Parser", "Tactic", "tacticSeq"]));
    KIND_TACTIC_SEQ1_INDENTED.set(dotted(&["Lean", "Parser", "Tactic", "tacticSeq1Indented"]));
    NAME_UNDERSCORE.set(names::simple("_"));
    NAME_RFL.set(names::simple("rfl"));
    NAME_H.set(names::simple("h"));
}

/// `evalIntro`: `intro` (one anonymous hypothesis) or `intro t₁ … tₙ`, each a name, `_`, a
/// type ascription or a pattern.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.intro",
    decl = "Lean.Elab.Tactic.evalIntro",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:326",
    range = "326:43-352:48",
    selection = "326:47-326:56"
)]
pub fn eval_intro(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_INTRO.get(), 2) {
        return throw_unsupported_syntax();
    }
    let ts: Vec<Syntax> = syntax::args(&syntax::arg(stx, 1)).iter().cloned().collect();
    if ts.is_empty() {
        return intro_step(t, stx, NAME_UNDERSCORE.get(), None);
    }
    let tk = syntax::arg(stx, 0);
    for (i, a) in ts.iter().enumerate() {
        let ctx_ref = if i == 0 {
            mk_null_node(vec![tk.clone(), a.clone()])
        } else {
            a.clone()
        };
        crate::tactic::elab::tactic::basic::with_tactic_info_context(t, &ctx_ref, |t| {
            crate::tactic::elab::tactic::basic::with_ref(t, a, |t| intro_eval_arg(t, a))
        })?;
    }
    Ok(())
}

/// `evalIntro.evalArg t`.
pub fn intro_eval_arg(t: &mut TacticM<'_>, a: &Syntax) -> TacticResult<()> {
    use lean_types::init::prelude::SyntaxView;
    if let SyntaxView::Ident { val, .. } = a.view() {
        return intro_step(t, a, &val.clone(), None);
    }
    if syntax::is_node_of(a, KIND_HOLE.get(), 1) {
        return intro_step(t, &syntax::arg(a, 0), NAME_UNDERSCORE.get(), None);
    }
    if syntax::is_node_of(a, KIND_TYPE_ASCRIPTION.get(), 5) {
        let h = syntax::arg(a, 1);
        let opt = syntax::arg(a, 3);
        let ty = syntax::args(&opt);
        let ty: Option<Syntax> = if is_null_node(&opt) && ty.iter().count() <= 1 {
            ty.iter().next().cloned()
        } else {
            None
        };
        let opt_ok = matches!(opt.view(), lean_types::init::prelude::SyntaxView::Missing)
            || (is_null_node(&opt) && syntax::args(&opt).iter().count() <= 1);
        if opt_ok {
            if let SyntaxView::Ident { val, .. } = h.view() {
                return intro_step(t, &h, &val.clone(), ty);
            }
            if syntax::is_node_of(&h, KIND_HOLE.get(), 1) {
                return intro_step(t, &syntax::arg(&h, 0), NAME_UNDERSCORE.get(), ty);
            }
        }
    }
    // A pattern: `intro h; match @h with | t => ?_; try clear h`.
    let fresh =
        crate::env::core_m_ops::mk_fresh_user_name(meta(t).inner_mut(), NAME_H.get().clone())?;
    let h = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_ident_from(a, fresh, false).into_obj(),
    );
    let q = crate::tactic::quote::Q::new(meta(t).inner().ctx());
    let seq = q.node(
        &KIND_SEQ1,
        vec![q.null(vec![
            q.node(&KIND_INTRO, vec![q.atom("intro"), q.null(vec![h.clone()])]),
            q.atom(";"),
            q.node(
                &KIND_TACTIC_MATCH,
                vec![
                    q.atom("match"),
                    q.null(vec![]),
                    q.null(vec![]),
                    q.null(vec![q.node(
                        &KIND_MATCH_DISCR,
                        vec![
                            q.null(vec![]),
                            q.node(&KIND_EXPLICIT, vec![q.atom("@"), h.clone()]),
                        ],
                    )]),
                    q.atom("with"),
                    q.node(
                        &KIND_MATCH_ALTS,
                        vec![q.null(vec![q.node(
                            &KIND_MATCH_ALT,
                            vec![
                                q.atom("|"),
                                q.null(vec![q.null(vec![a.clone()])]),
                                q.atom("=>"),
                                q.node(&KIND_SYNTHETIC_HOLE, vec![q.atom("?"), q.atom("_")]),
                            ],
                        )])],
                    ),
                ],
            ),
            q.atom(";"),
            q.node(
                &KIND_TRY,
                vec![
                    q.atom("try"),
                    q.node(
                        &KIND_TACTIC_SEQ,
                        vec![q.node(
                            &KIND_TACTIC_SEQ1_INDENTED,
                            vec![q.null(vec![
                                q.node(&KIND_CLEAR, vec![q.atom("clear"), q.null(vec![h])]),
                            ])],
                        )],
                    ),
                ],
            ),
        ])],
    );
    eval_tactic(t, seq)
}

/// `evalIntro.introStep nref n typeStx?`: introduces one hypothesis named `n` (`_`: hygienic,
/// `rfl`: hygienic then substituted), with the given type when there is one.
pub fn intro_step(
    t: &mut TacticM<'_>,
    nref: &Syntax,
    n: &Name,
    type_stx: Option<Syntax>,
) -> TacticResult<()> {
    use crate::tactic::elab::tactic::basic::lift_meta_tactic1;
    let mvar_id_orig = get_main_goal(t)?;
    let subst = calls::name_beq(n, NAME_RFL.get());
    let n = if subst {
        NAME_UNDERSCORE.get().clone()
    } else {
        n.clone()
    };
    let fvar_id = lift_meta_tactic_aux(t, |m, g| {
        let (fvar_id, g) = crate::tactic::meta::tactic::intro::intro(m, &g, n.clone())?;
        Ok((fvar_id, List::cons(g, List::nil())))
    })?;
    let fvar = Expr::fvar(fvar_id.clone());
    if let Some(type_stx) = type_stx {
        with_main_context(t, |t| {
            let saved = meta(t).with_mctx_ref(|mctx| {
                use lean_types::lean::metavar_context::MetavarContextApi;
                mctx.mvar_counter().clone()
            });
            let fvar_type = meta(t).infer_type(fvar.clone())?;
            let fvar_type2 = fvar_type.clone();
            let mvar_id_orig2 = mvar_id_orig.clone();
            let ty = crate::tactic::elab::tactic::elab_term::run_term_elab(
                t,
                move |term| {
                    let ty = with_mvar_context_term(term, &mvar_id_orig2, |term| {
                        crate::elab::term::term_elab_m::elab_type(term, type_stx.clone())
                    })?;
                    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
                        term,
                        lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(0),
                        false,
                    )?;
                    let _ =
                        calls::is_def_eq_guarded(term.inner_mut(), ty.clone(), fvar_type2.clone())?;
                    Ok(ty)
                },
                false,
            )?;
            if !calls::is_def_eq_guarded(meta(t), ty.clone(), fvar_type.clone())? {
                let tail = crate::meta::check::exports::mk_has_type_but_is_expected_msg(
                    meta(t),
                    fvar_type.clone(),
                    ty.clone(),
                    lean_types::Option::some(calls::string_to_message_data(
                        "due to the provided type annotation",
                    )),
                    &lean_obj::LArray::new(),
                )?;
                let msg = m!(
                    m!(
                        "Type mismatch: Hypothesis `",
                        crate::core::rt::message::of_expr(&fvar),
                        "` "
                    ),
                    tail
                );
                return throw_error(meta(t), msg);
            }
            let ty = meta(t).instantiate_mvars(ty);
            let mvars = calls::get_mvars(meta(t), ty.clone())?;
            let mvars: Vec<MVarId> = mvars.iter().cloned().collect();
            let mvars =
                crate::tactic::elab::tactic::elab_term::filter_old_mvars(meta(t), &mvars, &saved);
            crate::tactic::elab::tactic::elab_term::log_unassigned_and_abort(t, &mvars)?;
            lift_meta_tactic1(t, |m, g| {
                crate::tactic::meta::tactic::replace::replace_local_decl_def_eq(
                    m,
                    &g,
                    &fvar_id,
                    ty.clone(),
                )
                .map(Some)
            })
        })?;
    }
    with_main_context(t, |t| {
        if subst {
            let md = Expr::mdata(
                lean_types::lean::data::kv_map::KVMap::mk(List::nil()),
                fvar.clone(),
            );
            crate::elab::term::term_elab_m::add_term_info_prime(
                t.inner_mut(),
                nref.clone(),
                md,
                lean_types::Option::none(),
                lean_types::Option::none(),
                names::anonymous(),
                false,
                false,
            )?;
            lift_meta_tactic1(t, |m, g| {
                let (_, g) = crate::tactic::meta::tactic::subst::subst_eq(
                    m,
                    &g,
                    &fvar_id,
                    crate::tactic::meta::tactic::fvar_subst::empty(),
                )?;
                Ok(Some(g))
            })
        } else {
            calls::add_local_var_info(t.inner_mut(), nref.clone(), fvar.clone())
        }
    })
}

/// `mvarId.withContext x` at `TermElabM`.
fn with_mvar_context_term<R>(
    t: &mut lean_types::monad::TermM<'_>,
    mvar_id: &MVarId,
    f: impl FnOnce(&mut lean_types::monad::TermM<'_>) -> TacticResult<R>,
) -> TacticResult<R> {
    use lean_types::lean::meta::basic::ContextApi;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let decl = t.inner_mut().get_mvar_decl(mvar_id)?;
    let ctx = t
        .inner()
        .ctx()
        .clone()
        .with_lctx(decl.lctx().clone())
        .with_local_instances(decl.local_instances().clone());
    t.with_inner(|m| m.rebind(&ctx), f)
}

/// `evalAllGoals`: runs the tactic on every unassigned goal; with recovery, a failure is logged and
/// its goal admitted, and the whole tactic aborts at the end.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.allGoals",
    decl = "Lean.Elab.Tactic.evalAllGoals",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:244",
    range = "244:41-259:28",
    selection = "244:45-244:57"
)]
pub fn eval_all_goals(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use lean_types::lean::core_m::StateApi;
    let mvar_ids = t.get_goals();
    let mut new_goals: Vec<MVarId> = Vec::new();
    let mut abort = false;
    for g in mvar_ids.iter() {
        if crate::tactic::meta::tactic::util::is_assigned(meta(t), g) {
            continue;
        }
        t.set_goals(List::cons(g.clone(), List::nil()));
        let saved = t.save_state()?;
        let tac = syntax::arg(stx, 1);
        let abort0 = abort;
        abort = lean_obj::except::try_catch(
            t,
            |t| {
                eval_tactic(t, tac)?;
                Ok(abort0)
            },
            |t, ex| {
                if t.recover() {
                    crate::tactic::elab::tactic::basic::log_exception_tactic(t, ex)?;
                    let log = meta(t).inner().with_state(|s| s.messages().clone());
                    t.restore(&saved, false)?;
                    meta(t).inner_mut().state().update(|s| s.with_messages(log));
                    crate::tactic::elab::tactic::basic::admit_goal(meta(t), g, true)?;
                    Ok(true)
                } else {
                    Err(ex)
                }
            },
        )?;
        new_goals.extend(get_unsolved_goals(t).iter().cloned());
    }
    if abort {
        return crate::tactic::elab::tactic::basic::throw_abort_tactic();
    }
    t.set_goals(List::from_vec(new_goals));
    Ok(())
}

/// `evalUnknown`: completion info for the unknown tactic.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.unknown",
    decl = "Lean.Elab.Tactic.evalUnknown",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:296",
    range = "296:26-297:61",
    selection = "296:30-296:41"
)]
pub fn eval_unknown(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use lean_types::lean::elab::info_tree::types::{CompletionInfo, CompletionInfoApi};
    let info = CompletionInfo::tactic(stx.clone());
    crate::elab::info_tree::main::add_completion_info(t, info);
    Ok(())
}

/// `evalTraceState`: the unsolved goals as a raw trace.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.traceState",
    decl = "Lean.Elab.Tactic.evalTraceState",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:305",
    range = "305:29-307:37",
    selection = "305:33-305:47"
)]
pub fn eval_trace_state(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    let gs = get_unsolved_goals(t);
    crate::core::rt::trace::add_raw_trace(
        t,
        crate::tactic::elab::tactic::basic::goals_to_message_data(&gs),
    )
}

/// `evalTraceMessage`: `trace "msg"` as a raw trace at the tactic token.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.traceMessage",
    decl = "Lean.Elab.Tactic.evalTraceMessage",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:309",
    range = "309:31-312:49",
    selection = "309:35-309:51"
)]
pub fn eval_trace_message(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    match slean_init::core_data::init::meta::defs::syntax_is_str_lit_q(&syntax::arg(stx, 1)).get() {
        None => throw_ill_formed_syntax(t),
        Some(msg) => {
            let r = syntax::arg(stx, 0);
            let msg = calls::string_to_message_data(msg.as_str());
            crate::tactic::elab::tactic::basic::with_ref(t, &r, |t| {
                crate::core::rt::trace::add_raw_trace(t, msg)
            })
        }
    }
}

/// `evalDbgTrace`: `dbg_trace "msg"`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.dbgTrace",
    decl = "Lean.Elab.Tactic.evalDbgTrace",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:553",
    range = "553:41-556:29",
    selection = "553:45-553:57"
)]
pub fn eval_dbg_trace(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use lean_obj::Value;
    match slean_init::core_data::init::meta::defs::syntax_is_str_lit_q(&syntax::arg(stx, 1)).get() {
        None => throw_ill_formed_syntax(t),
        Some(msg) => {
            let k = lean_obj::closure::Closure::from_fn(1, |_| lean_obj::Obj::boxed(0));
            let _: lean_obj::Obj =
                lean_types::externs::init::util::dbg_trace(msg.clone(), k.into_obj());
            Ok(())
        }
    }
}

lean_obj::import! {
    fn expand_match_alts_into_match_tactic_boxed(r: lean_obj::Obj, alts: lean_obj::Obj, ctx: lean_obj::Obj, st: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Elab_Term_expandMatchAltsIntoMatchTactic___boxed";
}

/// `throwIllFormedSyntax`: `throwError "ill-formed syntax"` at `TacticM` (the default
/// `AddErrorMessageContext`: the current reference, the message in its full context).
fn throw_ill_formed_syntax(t: &mut TacticM<'_>) -> TacticResult<()> {
    use crate::core::rt::trace::TraceM as _;
    let r = crate::core::rt::core_m::CoreOps::ref_(t.inner().inner().inner());
    let msg = t.add_message_context(crate::core::rt::message::of_text("ill-formed syntax"))?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}

/// `Term.expandMatchAltsIntoMatchTactic stx matchAlts`, run with `liftMacroM`.
fn intro_match_expand(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    match_alts: &Syntax,
) -> TacticResult<Syntax> {
    use lean_obj::Value;
    let caps = vec![stx.clone().into_obj(), match_alts.clone().into_obj()];
    let x = lean_obj::closure::Closure::from_fn_with(caps, 2, |c, mut args| {
        let st = args.pop().expect("two arguments");
        let ctx = args.pop().expect("two arguments");
        expand_match_alts_into_match_tactic_boxed(c[0].clone(), c[1].clone(), ctx, st)
    });
    crate::elab::util::lift_macro_m(t, &x.into_obj()).map(Syntax::from_obj)
}

/// `evalSleep`: `sleep ms`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.sleep",
    decl = "Lean.Elab.Tactic.evalSleep",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:558",
    range = "558:24-561:35",
    selection = "558:28-558:37"
)]
pub fn eval_sleep(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    match slean_init::core_data::init::meta::defs::syntax_is_nat_lit_q(&syntax::arg(stx, 1)).get() {
        None => throw_ill_formed_syntax(t),
        Some(ms) => {
            // `UInt32.ofNat`: the value modulo 2³².
            let m = ms
                .modulo(&lean_obj::Nat::from_u64(1u64 << 32))
                .to_u64()
                .unwrap_or(0) as u32;
            let _ = slean_init::system::init::system::io::sleep(m);
            Ok(())
        }
    }
}

/// `evalIntroMatch`: `intro | alts` as `intro h; match h with alts`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.introMatch",
    decl = "Lean.Elab.Tactic.evalIntroMatch",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:354",
    range = "354:48-357:52",
    selection = "354:52-354:66"
)]
pub fn eval_intro_match(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let match_alts = syntax::arg(stx, 1);
    let stx_new = intro_match_expand(t, stx, &match_alts)?;
    crate::tactic::elab::tactic::basic::with_macro_expansion(t, stx, &stx_new, |t| {
        eval_tactic(t, stx_new.clone())
    })
}

// ----- evalSepTactics -----

lean_obj::import! {
    // The `ToSnapshotTree TacticParsedSnapshot` instance (its one field, `go`).
    pub pap fn to_snapshot_tree_tactic_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_instToSnapshotTreeTacticParsedSnapshot_go___boxed" / 2;
    fn snapshot_task_get_sep(t: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Language_SnapshotTask_get___redArg";
}

type ParsedSnap = lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot;

fn snap_get(t: &lean_types::lean::language::basic::SnapshotTask<ParsedSnap>) -> ParsedSnap {
    ParsedSnap::from_obj(snapshot_task_get_sep(t.clone().into_obj()))
}

fn cancel_rec_parsed(t: &lean_types::lean::language::basic::SnapshotTask<ParsedSnap>) {
    use lean_obj::Value;
    let inst = lean_types::lean::language::basic::ToSnapshotTree::from_obj(
        to_snapshot_tree_tactic_pap().into_obj(),
    );
    let _ =
        crate::elab::language::basic::entry_cancel_rec_full(inst, ::lean_obj::retype(t.clone()));
}

/// `Term.withReuseContext stx act`: `stx` as the reference, error suppression kept only for
/// syntax with missing parts.
fn with_reuse_context<R>(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    act: impl FnOnce(&mut TacticM<'_>) -> R,
) -> R {
    use lean_types::lean::core_m::ContextApi as _;
    let ctx = meta(t).inner().ctx().clone();
    let suppress = ctx.suppress_elab_errors() && crate::data::vocab::syntax::has_missing(stx);
    let ctx = ctx
        .with_ref(stx.clone())
        .with_suppress_elab_errors(suppress);
    t.with_inner(
        |term| term.map_inner(|m| m.map_inner(|c| c.rebind(&ctx))),
        act,
    )
}

/// `Term.withNarrowedTacticReuse split act stx` at `TacticM`: `act` on the inner syntax, the old
/// snapshot narrowed to the old inner syntax when the outer parts are identical (cancelled when
/// they are not).
pub(crate) fn with_narrowed_tactic_reuse<R>(
    t: &mut TacticM<'_>,
    split: impl Fn(&Syntax) -> (Syntax, Syntax),
    act: impl FnOnce(&mut TacticM<'_>, &Syntax) -> TacticResult<R>,
    stx: &Syntax,
) -> TacticResult<R> {
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    use lean_types::lean::language::basic::{SnapshotBundleApi, SyntaxGuardedApi};
    let (outer, inner) = split(stx);
    let opts = crate::env::core_m_ops::checked_options(meta(t).inner().ctx());
    let ctx = t.inner().ctx().clone();
    let new_snap = match ctx.tac_snap_q().get() {
        None => lean_types::Option::none(),
        Some(tac_snap) => {
            let old = tac_snap.old_q().get().and_then(|old| {
                let (old_outer, old_inner) = split(old.stx());
                if crate::data::vocab::syntax::eq_with_info_and_trace_reuse(
                    &opts,
                    outer.clone(),
                    old_outer,
                ) {
                    Some(old.clone().with_stx(old_inner))
                } else {
                    None
                }
            });
            lean_types::Option::some(
                tac_snap
                    .clone()
                    .with_old_q(lean_types::Option::from_option(old)),
            )
        }
    };
    let new_has_old = new_snap
        .get()
        .map(|s| s.old_q().get().is_some())
        .unwrap_or(false);
    with_term_ctx_bt(
        t,
        |c| c.with_tac_snap_q(new_snap),
        |t| {
            if let Some(old_outer) = ctx
                .tac_snap_q()
                .get()
                .and_then(|s| s.old_q().get().cloned())
            {
                if !new_has_old {
                    cancel_rec_parsed(old_outer.val());
                }
            }
            with_reuse_context(t, &inner, |t| act(t, &inner))
        },
    )
}

/// `f` with `Term.Context` updated by `g`.
fn with_term_ctx_bt<R>(
    t: &mut TacticM<'_>,
    g: impl FnOnce(
        lean_types::lean::elab::term::term_elab_m::Context,
    ) -> lean_types::lean::elab::term::term_elab_m::Context,
    f: impl FnOnce(&mut TacticM<'_>) -> R,
) -> R {
    let ctx = g(t.inner().ctx().clone());
    t.with_inner(|term| term.rebind(&ctx), f)
}

/// `stx[0].unsetTrailing` and the rest of the arguments as a null node.
fn split_first(stx: &Syntax, unset: bool) -> (Syntax, Syntax) {
    let args: Vec<Syntax> = syntax::args(stx).iter().cloned().collect();
    let first = args.first().cloned().unwrap_or_else(Syntax::missing);
    let first = if unset {
        slean_init::core_data::init::meta::defs::syntax_unset_trailing(first)
    } else {
        first
    };
    let rest = if args.len() > 1 {
        args[1..].to_vec()
    } else {
        Vec::new()
    };
    (first, mk_null_node(rest))
}

/// `evalSepTactics`: a tactic sequence with separators, tactic by tactic, each step with its
/// incremental snapshots.
pub fn eval_sep_tactics(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    sep_go_even(t, stx)
}

/// `evalSepTactics.goEven`.
pub fn sep_go_even(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    use lean_types::lean::elab::term::term_elab_m::{
        TacticParsedSnapshotApi, TacticParsedSnapshotInnerApi,
    };
    use lean_types::lean::language::basic::{
        SnapshotBundleApi, SyntaxGuarded, SyntaxGuardedApi, TransformedSnapApi,
    };
    if syntax::args(stx).iter().next().is_none() {
        if let Some(snap) = t.inner().ctx().tac_snap_q().get() {
            let dflt = crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_TACTIC_PARSED_SNAPSHOT_DEFAULT.get().clone();
            let _ = lean_types::externs::init::system::promise::resolve(dflt, snap.new());
        }
        return Ok(());
    }
    let untrimmed = syntax::arg(stx, 0);
    let tac = slean_init::core_data::init::meta::defs::syntax_unset_trailing(untrimmed.clone());
    let mut old_inner: Option<
        SyntaxGuarded<lean_types::lean::language::basic::SnapshotTask<ParsedSnap>>,
    > = None;
    if let Some(snap) = t.inner().ctx().tac_snap_q().get() {
        if let Some(old) = snap.old_q().get() {
            let old_parsed = snap_get(old.val());
            let raw = old_parsed.transformed().raw().clone();
            old_inner = raw
                .inner_q()
                .get()
                .map(|i| SyntaxGuarded::mk(raw.stx().clone(), i.clone()));
        }
    }
    with_narrowed_tactic_reuse(
        t,
        |s| split_first(s, true),
        move |t, stxs| sep_go_even_body(t, &untrimmed, &tac, old_inner, stxs),
        stx,
    )
}

fn sep_go_even_body(
    t: &mut TacticM<'_>,
    untrimmed: &Syntax,
    tac: &Syntax,
    old_inner: Option<
        lean_types::lean::language::basic::SyntaxGuarded<
            lean_types::lean::language::basic::SnapshotTask<ParsedSnap>,
        >,
    >,
    stxs: &Syntax,
) -> TacticResult<()> {
    use lean_obj::Value;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
    use lean_types::lean::elab::info_tree::types::InfoStateApi;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    use lean_types::lean::elab::term::term_elab_m::{
        TacticFinishedSnapshot, TacticFinishedSnapshotApi, TacticParsedSnapshotApi,
        TacticParsedSnapshotInner, TacticParsedSnapshotInnerApi,
    };
    use lean_types::lean::language::basic::{
        ReportingRange, SnapshotBundle, SnapshotBundleApi, SnapshotTask, SnapshotTaskApi,
        SyntaxGuarded, SyntaxGuardedApi, TransformedSnap, TransformedSnapApi,
    };
    let snap = match t.inner().ctx().tac_snap_q().get() {
        None => {
            eval_tactic(t, untrimmed.clone())?;
            return sep_go_odd(t, stxs);
        }
        Some(snap) => snap.clone(),
    };
    let mut reusable: Option<(
        lean_types::Option<lean_types::lean::exception::Exception>,
        lean_types::lean::elab::term::term_elab_m::TacticSavedState,
    )> = None;
    let mut old_next: Option<SyntaxGuarded<SnapshotTask<ParsedSnap>>> = None;
    if let Some(old) = snap.old_q().get() {
        let old_val = snap_get(old.val());
        let old_parsed = old_val.transformed().raw().clone();
        let finished = TacticFinishedSnapshot::from_obj(snapshot_task_get_sep(
            old_parsed.finished().clone().into_obj(),
        ));
        if let Some(state) = finished.state_q().get() {
            reusable = Some((finished.exception_q().clone(), state.clone()));
            old_next = old_val
                .next()
                .iter()
                .next()
                .map(|n| SyntaxGuarded::mk(old.stx().clone(), n.clone()));
        }
    }
    let next = lean_types::externs::init::system::promise::new::<ParsedSnap>();
    let finished = lean_types::externs::init::system::promise::new::<TacticFinishedSnapshot>();
    let inner = lean_types::externs::init::system::promise::new::<ParsedSnap>();
    let cancel_tk = meta(t).inner().ctx().to_cold().cancel_tk_q().clone();
    let trailing = slean_init::core_data::init::meta::defs::syntax_get_trailing_q(untrimmed)
        .get()
        .cloned()
        .unwrap_or_else(default_substring);
    let desc = slean_init::core_data::init::data::to_string::name::name_to_string(
        slean_init::core_data::init::prelude::syntax_get_kind(tac.clone()),
        true,
    );
    let tac_q = lean_types::Option::some(tac.clone());
    let inner_task = SnapshotTask::<ParsedSnap>::mk(
        tac_q.clone(),
        crate::elab::language::basic::default_reporting_range(&tac_q),
        cancel_tk.clone(),
        lean_types::Task::from_obj(promise_result_d_parsed(&inner)),
    );
    let finished_task = SnapshotTask::<TacticFinishedSnapshot>::mk(
        tac_q.clone(),
        ReportingRange::skip(),
        cancel_tk.clone(),
        lean_types::Task::from_obj(promise_result_d_finished(&finished)),
    );
    let raw = TacticParsedSnapshotInner::<ParsedSnap>::mk(
        snapshot_with_desc(desc),
        tac.clone(),
        lean_types::Option::some(inner_task),
        finished_task,
    );
    let transform = lean_types::lean::language::basic::SnapshotTreeTransform::mk(trailing.clone());
    let stxs_q = lean_types::Option::some(stxs.clone());
    let next_range = if syntax::args(stxs).iter().next().is_none() {
        ReportingRange::skip()
    } else {
        crate::elab::language::basic::default_reporting_range(&stxs_q)
    };
    let next_task = SnapshotTask::<ParsedSnap>::mk(
        stxs_q,
        next_range,
        cancel_tk,
        lean_types::Task::from_obj(promise_result_d_parsed(&next)),
    );
    let new_snap = ParsedSnap::mk(
        TransformedSnap::mk(raw, transform),
        LArray::from_vec(vec![next_task]),
    );
    let _ = lean_types::externs::init::system::promise::resolve(new_snap, snap.new());
    // getResetInfoTrees
    let trees = meta(t)
        .inner()
        .with_state(|s| s.info_state().trees().clone());
    meta(t).inner_mut().state().update(|s| {
        let i = s.info_state().clone().with_trees(::lean_obj::retype(
            crate::data::data::persistent_array::empty(),
        ));
        s.with_info_state(i)
    });
    let inner_bundle = SnapshotBundle::mk(lean_types::Option::from_option(old_inner), inner);
    let tac2 = tac.clone();
    let r: TacticResult<()> = (|| {
        let (exception_q, state) = crate::tactic::elab::tactic::basic::with_restore_or_save_full(
            t,
            reusable,
            lean_types::Option::some(inner_bundle),
            move |t| {
                with_reuse_context(t, &tac2, |t| match eval_tactic(t, tac2.clone()) {
                    Ok(()) => Ok(lean_types::Option::none()),
                    Err(ex) => {
                        // Lean v4.38 (`BuiltinTactic.lean`): save non-interrupt exceptions for
                        // reuse as well (`tryCatchRuntimeEx`), keeping state at the throw point.
                        if crate::env::exception::is_interrupt(&ex)
                            || crate::env::core_m::is_runtime(ex.clone())
                        {
                            Err(ex)
                        } else {
                            Ok(lean_types::Option::some(ex))
                        }
                    }
                })
            },
        )?;
        let log = meta(t).inner().with_state(|s| s.messages().clone());
        meta(t).inner_mut().state().update(|s| {
            s.with_messages(crate::data::vocab::message::mark_all_reported(log.clone()))
        });
        let diagnostics = crate::elab::language::basic::of_message_log(log);
        let info_tree =
            crate::elab::term::term_elab_m::get_info_tree_with_context_q(t.inner_mut())?;
        let more = meta(t).inner().with_state(|s| s.snapshot_tasks().clone());
        meta(t)
            .inner_mut()
            .state()
            .update(|s| s.with_snapshot_tasks(LArray::new()));
        let fin = TacticFinishedSnapshot::mk(
            snapshot_with(diagnostics, info_tree),
            lean_types::Option::some(state),
            exception_q.clone(),
            more,
        );
        let _ = lean_types::externs::init::system::promise::resolve(fin, &finished);
        if let Some(ex) = exception_q.get() {
            return Err(ex.clone());
        }
        Ok(())
    })();
    // finally
    let trailing_empty = substring_is_empty(&trailing);
    // v4.33 adds the trailing whitespace to every new tree, without substituting the info holes
    // first (spec 036).
    if !trailing_empty {
        meta(t).inner_mut().state().update(|s| {
            let st = s.info_state().clone();
            let assignment = st.assignment().clone();
            let caps = vec![assignment.into_obj(), trailing.clone().into_obj()];
            let f = lean_obj::closure::Closure::from_fn_with(caps, 1, |c, mut args| {
                let tree =
                    lean_types::lean::elab::info_tree::types::InfoTree::from_obj(args.remove(0));
                let tree = crate::elab::info_tree::basic::substitute(
                    tree,
                    lean_obj::Value::cast_ref(&c[0]),
                );
                crate::elab::info_tree::basic::add_trailing_entry(
                    lean_obj::Value::from_obj(c[1].clone()),
                    tree,
                )
                .into_obj()
            });
            let trees2 = lean_obj::retype(crate::data::data::persistent_array::map(
                f.into_obj(),
                lean_obj::retype(st.trees().clone()),
            ));
            s.with_info_state(st.with_trees(trees2))
        });
    }
    meta(t).inner_mut().state().update(|s| {
        let st = s.info_state().clone();
        let merged = crate::data::data::persistent_array::append(trees.clone(), st.trees());
        s.with_info_state(st.with_trees(merged))
    });
    r?;
    let next_bundle = SnapshotBundle::mk(lean_types::Option::from_option(old_next), next);
    with_term_ctx_bt(
        t,
        |c| c.with_tac_snap_q(lean_types::Option::some(next_bundle)),
        |t| sep_go_odd(t, stxs),
    )
}

/// `evalSepTactics.goOdd`: the separator's tactic info, then the next tactic.
pub fn sep_go_odd(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if syntax::args(stx).iter().next().is_none() {
        return Ok(());
    }
    crate::tactic::elab::tactic::basic::save_tactic_info_for_token(t, &syntax::arg(stx, 0))?;
    with_narrowed_tactic_reuse(t, |s| split_first(s, false), |t, s| sep_go_even(t, s), stx)
}

fn default_substring() -> lean_types::init::prelude::SubstringRaw {
    use lean_types::init::prelude::{PosRaw, PosRawApi, SubstringRaw, SubstringRawApi};
    SubstringRaw::mk(
        lean_obj::LString::new(""),
        PosRaw::mk(lean_obj::Nat::small(0)),
        PosRaw::mk(lean_obj::Nat::small(0)),
    )
}

fn substring_is_empty(s: &lean_types::init::prelude::SubstringRaw) -> bool {
    use lean_types::init::prelude::{PosRawApi, SubstringRawApi};
    let (a, b) = (
        s.start_pos().byte_idx().clone(),
        s.stop_pos().byte_idx().clone(),
    );
    b.sub(&a) == lean_obj::Nat::small(0)
}

/// The default `Snapshot` fields of a structure instance in `evalSepTactics.goEven`, with `desc`.
fn snapshot_with_desc(desc: lean_obj::LString) -> lean_types::lean::language::basic::Snapshot {
    use lean_types::lean::language::basic::{Snapshot, SnapshotApi};
    use lean_types::lean::util::trace::{TraceState, TraceStateApi};
    Snapshot::mk(
        desc,
        crate::lean_globals::lean::language::basic::EMPTY
            .get()
            .clone(),
        lean_types::Option::none(),
        TraceState::mk(
            0,
            ::lean_obj::retype(crate::data::data::persistent_array::empty()),
        ),
        false,
    )
}

/// The finished snapshot's `Snapshot` fields: the diagnostics and info tree, `desc` the default.
fn snapshot_with(
    diagnostics: lean_types::lean::language::basic::Diagnostics,
    info_tree: lean_types::Option<lean_types::lean::elab::info_tree::types::InfoTree>,
) -> lean_types::lean::language::basic::Snapshot {
    use lean_types::lean::language::basic::{Snapshot, SnapshotApi};
    use lean_types::lean::util::trace::{TraceState, TraceStateApi};
    let desc = slean_init::core_data::init::data::to_string::name::name_to_string(
        N_GO_EVEN_DECL.get().clone(),
        true,
    );
    Snapshot::mk(
        desc,
        diagnostics,
        info_tree,
        TraceState::mk(
            0,
            ::lean_obj::retype(crate::data::data::persistent_array::empty()),
        ),
        false,
    )
}

fn promise_result_d_parsed(
    p: &lean_types::init::system::promise::Promise<ParsedSnap>,
) -> lean_obj::Obj {
    let dflt =
        crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_TACTIC_PARSED_SNAPSHOT_DEFAULT
            .get()
            .clone();
    crate::tactic::elab::tactic::basic::promise_result_d_with(p, dflt)
}

fn promise_result_d_finished(
    p: &lean_types::init::system::promise::Promise<
        lean_types::lean::elab::term::term_elab_m::TacticFinishedSnapshot,
    >,
) -> lean_obj::Obj {
    let inst =
        crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_TACTIC_FINISHED_SNAPSHOT
            .get()
            .clone();
    let dflt = lean_types::lean::elab::term::term_elab_m::TacticFinishedSnapshot::from_obj(
        inst.into_obj(),
    );
    crate::tactic::elab::tactic::basic::promise_result_d_with(p, dflt)
}

static N_GO_EVEN_DECL: LeanStatic<Name> = LeanStatic::new();

// ----- getCaseGoals -----

lean_obj::import! {
    // `MessageData.hint msg suggestions ref? codeActionPrefix? forceList` (Lean/Meta/Hint.lean).
    #[slot]
    fn message_data_hint(m: &mut lean_types::monad::CoreM<'_>, msg: lean_types::lean::message::MessageData, suggestions: &LArray<lean_types::lean::meta::hint::Suggestion>, r: lean_types::Option<Syntax>, prefix: lean_types::Option<lean_obj::LString>, force_list: bool) -> core::result::Result<lean_types::lean::message::MessageData, lean_types::lean::exception::Exception> = "l_Lean_MessageData_hint"(msg, suggestions, r, prefix, force_list, m..2);
}

static KIND_BINDER_IDENT: LeanStatic<Name> = LeanStatic::new();
static N_DIAGNOSTICS: LeanStatic<Name> = LeanStatic::new();
static KIND_TACTIC_OPEN: LeanStatic<Name> = LeanStatic::new();
static KIND_RUN_TAC: LeanStatic<Name> = LeanStatic::new();
static KIND_APP: LeanStatic<Name> = LeanStatic::new();
static KIND_DO: LeanStatic<Name> = LeanStatic::new();
static N_DISCARD: LeanStatic<Name> = LeanStatic::new();
static N_FUNCTOR_DISCARD: LeanStatic<Name> = LeanStatic::new();
static N_TACTIC_M: LeanStatic<Name> = LeanStatic::new();
static N_UNIT: LeanStatic<Name> = LeanStatic::new();
static KIND_REPLACE: LeanStatic<Name> = LeanStatic::new();
static KIND_CLEAR_VALUE_ARG: LeanStatic<Name> = LeanStatic::new();
static KIND_CLEAR_VALUE_STAR: LeanStatic<Name> = LeanStatic::new();
static KIND_CLEAR_VALUE_HYP: LeanStatic<Name> = LeanStatic::new();
static KIND_TACTIC_HAVE: LeanStatic<Name> = LeanStatic::new();
static KIND_LET_CONFIG: LeanStatic<Name> = LeanStatic::new();

/// `getCaseGoals.getUserName mv`.
pub fn case_get_user_name(t: &mut TacticM<'_>, mv: &MVarId) -> TacticResult<Name> {
    use lean_types::lean::metavar_context::MetavarDeclApi;
    Ok(meta(t).get_mvar_decl(mv)?.user_name().clone())
}

/// `findTag? mvarIds tag`: the goal whose tag is exactly `tag`, else one whose tag has `tag` as a
/// suffix, else as a prefix (macro scopes erased).
pub fn find_tag_q(
    t: &mut TacticM<'_>,
    mvar_ids: &List<MVarId>,
    tag: &Name,
) -> TacticResult<Option<MVarId>> {
    let gs: Vec<MVarId> = mvar_ids.iter().cloned().collect();
    for pass in 0..3 {
        for g in &gs {
            let un = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                &case_get_user_name(t, g)?,
            );
            let hit = match pass {
                0 => calls::name_beq(tag, &un),
                1 => crate::data::data::name::is_suffix_of(tag, &un),
                _ => crate::data::data::name::is_prefix_of(tag, &un),
            };
            if hit {
                return Ok(Some(g.clone()));
            }
        }
    }
    Ok(None)
}

/// `getCaseGoals.mkSuggestions names` (private): one hint suggestion per tag, the code action titled
/// `Change case name: …`, each prefixed by its tag when there are several.
pub fn mk_suggestions(names: &[Name]) -> LArray<lean_types::lean::meta::hint::Suggestion> {
    use lean_obj::Value as _;
    use lean_types::lean::meta::hint::{DiffGranularity, Suggestion};
    use lean_types::lean::meta::try_this::{Suggestion as TryThisSuggestion, SuggestionText};
    let title = lean_obj::closure::Closure::from_fn(1, |mut args| {
        let s = lean_obj::LString::from_obj(args.pop().expect("one argument"));
        lean_obj::LString::new(&format!("Change case name: {}", s.as_str())).into_obj()
    });
    LArray::from_vec(
        names
            .iter()
            .map(|n| {
                let s = calls::name_to_string(n);
                let pre = if names.len() == 1 {
                    lean_types::Option::none()
                } else {
                    lean_types::Option::some(lean_obj::LString::new(&format!("`{s}`: ")))
                };
                Suggestion::mk(
                    TryThisSuggestion::mk(
                        SuggestionText::string(lean_obj::LString::new(&s)),
                        pre,
                        lean_types::Option::none(),
                        lean_types::Option::none(),
                        lean_types::Option::none(),
                        lean_types::Option::some(title.clone().into_obj()),
                    ),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    DiffGranularity::Auto,
                )
            })
            .collect(),
    )
}

/// `getCaseGoals.showTagName tagName`: ``m!"`{tagName}`"``.
pub fn show_tag_name(tag: &Name) -> lean_types::lean::message::MessageData {
    m!("`", crate::core::rt::message::of_name(tag), "`")
}

/// `getCaseGoals.commaList items`.
pub fn comma_list(
    items: Vec<lean_types::lean::message::MessageData>,
) -> lean_types::lean::message::MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let line = || crate::data::vocab::message::message_of_format(Format::line());
    let sep = MessageData::compose(
        crate::data::vocab::message::message_of_format(Format::text(lean_obj::LString::new(","))),
        line(),
    );
    let body = MessageData::compose(
        line(),
        crate::data::vocab::message::message_join_sep(List::from_vec(items), sep),
    );
    MessageData::group(MessageData::nest(lean_obj::Nat::small(2), body))
}

/// `getCaseGoals.notFound available tag tagStx`: the error, with the available tags as a hint (as
/// suggestions when the tag was written by the user).
pub fn case_not_found<T>(
    t: &mut TacticM<'_>,
    available: &List<MVarId>,
    tag: &Name,
    tag_stx: &Syntax,
) -> TacticResult<T> {
    use lean_types::init::prelude::SourceInfoView;
    use lean_types::lean::message::MessageData;
    let first_line = m!("Case tag ", show_tag_name(tag), " not found.");
    let is_original = matches!(
        slean_init::core_data::init::prelude::syntax_get_head_info(tag_stx).view(),
        SourceInfoView::Original { .. }
    );
    let mut names = Vec::new();
    for g in available.iter() {
        names.push(case_get_user_name(t, g)?);
    }
    let names: Vec<Name> = names
        .into_iter()
        .filter(|n| !calls::name_beq(n, &names::anonymous()))
        .collect();
    let hint: MessageData = match names.len() {
        0 => crate::data::vocab::message::message_note(m!("There are no cases to select.")),
        1 => {
            let msg = m!(
                "The only available case tag is ",
                show_tag_name(&names[0]),
                "."
            );
            if is_original {
                let sugg = mk_suggestions(&names);
                message_data_hint(
                    meta(t).inner_mut(),
                    msg,
                    &sugg,
                    lean_types::Option::some(tag_stx.clone()),
                    lean_types::Option::none(),
                    false,
                )?
            } else {
                crate::data::vocab::message::message_hint_prime(msg)
            }
        }
        _ => {
            let msg = "Available tags:";
            if is_original {
                let sugg = mk_suggestions(&names);
                message_data_hint(
                    meta(t).inner_mut(),
                    calls::string_to_message_data(msg),
                    &sugg,
                    lean_types::Option::some(tag_stx.clone()),
                    lean_types::Option::none(),
                    false,
                )?
            } else {
                let items: Vec<MessageData> = names.iter().map(show_tag_name).collect();
                crate::data::vocab::message::message_hint_prime(m!(msg, comma_list(items)))
            }
        }
    };
    throw_error(meta(t), m!(first_line, hint))
}

/// `getCaseGoals tag`: the goal named `tag` (the main goal for `_`) and the other unsolved goals.
pub fn get_case_goals(t: &mut TacticM<'_>, tag: &Syntax) -> TacticResult<(MVarId, List<MVarId>)> {
    use lean_types::init::prelude::SyntaxView;
    let gs = get_unsolved_goals(t);
    let tag_id = if syntax::is_node_of(tag, KIND_BINDER_IDENT.get(), 1) {
        match syntax::arg(tag, 0).view() {
            SyntaxView::Ident { val, .. } => {
                Some(slean_init::core_data::init::prelude::name_erase_macro_scopes(val))
            }
            _ => None,
        }
    } else {
        None
    };
    let g = match tag_id {
        Some(tag_id) => match find_tag_q(t, &gs, &tag_id)? {
            Some(g) => g,
            None => return case_not_found(t, &gs, &tag_id, tag),
        },
        None => get_main_goal(t)?,
    };
    // `gs.erase g`: the first occurrence removed.
    let mut rest = Vec::new();
    let mut erased = false;
    for x in gs.iter() {
        if !erased && calls::name_beq(x.name(), g.name()) {
            erased = true;
            continue;
        }
        rest.push(x.clone());
    }
    Ok((g, List::from_vec(rest)))
}

/// `TacticM`'s `MonadRef`, `MonadOptions`, `MonadEnv`, `MonadError` (the default
/// `AddErrorMessageContext`), `MonadLog`, `MonadExcept` and `MonadResolveName` for slean-elab's
/// `SetOption.lean` and `Open.lean` ports (a wrapper: the traits and the monad are both foreign to
/// this crate).
struct TacticH<'r, 'a>(&'r mut TacticM<'a>);

impl crate::elab::info_tree::main::InfoTreeM for TacticH<'_, '_> {
    fn get_info_state(&self) -> lean_types::lean::elab::info_tree::types::InfoState {
        crate::elab::info_tree::main::InfoTreeM::get_info_state(&*self.0)
    }
    fn modify_info_state(
        &mut self,
        f: impl FnOnce(
            lean_types::lean::elab::info_tree::types::InfoState,
        ) -> lean_types::lean::elab::info_tree::types::InfoState,
    ) {
        crate::elab::info_tree::main::InfoTreeM::modify_info_state(&mut *self.0, f)
    }
}

impl crate::elab::set_option::SetOptionM for TacticH<'_, '_> {
    fn get_ref(&mut self) -> Syntax {
        crate::core::rt::core_m::CoreOps::ref_(self.0.inner().inner().inner())
    }
    fn get_options(&mut self) -> lean_types::lean::data::options::Options {
        crate::env::core_m_ops::checked_options(self.0.inner().inner().inner().ctx())
    }
    fn throw_error<T>(
        &mut self,
        msg: lean_types::lean::message::MessageData,
    ) -> Result<T, lean_types::lean::exception::Exception> {
        use crate::core::rt::trace::TraceM as _;
        let r = crate::core::rt::core_m::CoreOps::ref_(self.0.inner().inner().inner());
        let msg = self.0.add_message_context(msg)?;
        Err(lean_types::lean::exception::Exception::error(r, msg))
    }
    fn log_warning(
        &mut self,
        msg: lean_types::lean::message::MessageData,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        crate::core::rt::log::log_warning(self.0, msg)
    }
    fn get_env(&mut self) -> lean_types::lean::environment::LeanEnvironment {
        crate::core::rt::core_m::CoreOps::env(self.0.inner().inner().inner())
    }
}

impl crate::elab::open::OpenDeclM for TacticH<'_, '_> {
    fn get_env(&mut self) -> lean_types::lean::environment::LeanEnvironment {
        crate::core::rt::core_m::CoreOps::env(self.0.inner().inner().inner())
    }
    fn set_env(&mut self, env: lean_types::lean::environment::LeanEnvironment) {
        // `TacticM`'s `modifyEnv` is `MetaM`'s: Core's and Meta's caches reset.
        crate::meta::imports::meta_modify_env(self.0.inner_mut().inner_mut(), |_| env);
    }
    fn get_options(&mut self) -> lean_types::lean::data::options::Options {
        crate::env::core_m_ops::checked_options(self.0.inner().inner().inner().ctx())
    }
    fn get_ref(&mut self) -> Syntax {
        crate::core::rt::core_m::CoreOps::ref_(self.0.inner().inner().inner())
    }
    fn error_at(
        &mut self,
        r: &Syntax,
        msg: lean_types::lean::message::MessageData,
    ) -> lean_types::lean::exception::Exception {
        use crate::core::rt::trace::TraceM as _;
        let cur = crate::core::rt::core_m::CoreOps::ref_(self.0.inner().inner().inner());
        let r = slean_init::core_data::init::prelude::replace_ref(r, &cur);
        match self.0.add_message_context(msg) {
            Ok(msg) => lean_types::lean::exception::Exception::error(r, msg),
            Err(e) => e,
        }
    }
    fn log_warning_at(
        &mut self,
        r: &Syntax,
        msg: lean_types::lean::message::MessageData,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        crate::core::rt::log::log_warning_at(self.0, r, msg)
    }
    fn catches(&mut self, ex: &lean_types::lean::exception::Exception) -> bool {
        // `Core.tryCatch` under `TacticM`'s: interrupts and runtime exceptions are not caught.
        !crate::env::exception::is_interrupt(ex) && !crate::env::core_m::is_runtime(ex.clone())
    }
    fn get_file_map(&mut self) -> lean_types::lean::data::position::FileMap {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        self.0
            .inner()
            .inner()
            .inner()
            .ctx()
            .to_cold()
            .file_map()
            .clone()
    }
    fn get_curr_namespace(&mut self) -> Name {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        self.0
            .inner()
            .inner()
            .inner()
            .ctx()
            .to_cold()
            .curr_namespace()
            .clone()
    }
    fn get_open_decls(&mut self) -> lean_types::List<lean_types::lean::data::open_decl::OpenDecl> {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        self.0
            .inner()
            .inner()
            .inner()
            .ctx()
            .to_cold()
            .open_decls()
            .clone()
    }
}

/// `elabSetOption`: `set_option opt val in tac`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.set_option",
    decl = "Lean.Elab.Tactic.elabSetOption",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:235",
    range = "235:43-242:18",
    selection = "235:47-235:60"
)]
#[lean_obj::builtin_registrar(
    "Lean.Elab.addBuiltinIncrementalElab",
    names = "Lean.Elab.Tactic.elabSetOption",
    decl = "Lean.Elab.Tactic.elabSetOption",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:235",
    ordinal = "1"
)]
pub fn elab_set_option(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let id = syntax::arg(stx, 1);
    let (options, decl) =
        crate::elab::set_option::elab_set_option(&mut TacticH(t), &id, &syntax::arg(stx, 3))?;
    let opt_name = slean_init::core_data::init::prelude::name_erase_macro_scopes(
        &slean_init::core_data::init::prelude::syntax_get_id(&id),
    );
    crate::tactic::elab::tactic::basic::with_ref(t, &id, |t| {
        crate::elab::set_option::check_deprecated_option(&mut TacticH(t), &opt_name, &decl)
    })?;
    let diagnostics = calls::name_beq(
        &slean_init::core_data::init::prelude::syntax_get_id(&id),
        N_DIAGNOSTICS.get(),
    );
    crate::tactic::elab::tactic::basic::with_options(
        t,
        |_| options,
        |t| {
            let r = crate::tactic::elab::tactic::basic::without_tactic_incrementality(
                t,
                diagnostics,
                |t| with_narrowed_arg_tactic_reuse(t, 5, eval_tactic_closure(), stx),
            );
            if diagnostics {
                crate::meta::diagnostics::exports::report_diag(meta(t))?;
            }
            r
        },
    )
}

/// `evalOpen`: `open decl in tac`, in a new scope with the declaration's namespaces open.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.open",
    decl = "Lean.Elab.Tactic.evalOpen",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:225",
    range = "225:37-233:12",
    selection = "225:41-225:49"
)]
pub fn eval_open(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    if !syntax::is_node_of(stx, KIND_TACTIC_OPEN.get(), 4) {
        return throw_unsupported_syntax();
    }
    let (decl, tac) = (syntax::arg(stx, 1), syntax::arg(stx, 3));
    let r = (|| -> TacticResult<()> {
        push_or_pop_scope(t, true);
        let open_decls = crate::elab::open::elab_open_decl(
            &mut TacticH(t),
            &decl,
            &mut |h, id_stx, decl_name| {
                crate::elab::open::check_deprecated_opened_name(meta(h.0), id_stx, decl_name)
            },
        )?;
        let ctx = meta(t).inner().ctx().clone();
        let cold = ctx.to_cold().clone().with_open_decls(open_decls);
        let ctx = ctx.with_to_cold(cold);
        t.with_inner(
            |term| term.map_inner(|m| m.map_inner(|c| c.rebind(&ctx))),
            |t| eval_tactic(t, tac),
        )
    })();
    // `finally popScope`
    push_or_pop_scope(t, false);
    r
}

/// `evalRunTac`: `run_tac e`, `e` evaluated as a `TacticM Unit` (`discard do e`) and run.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.runTac",
    decl = "Lean.Elab.Tactic.evalRunTac",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:583",
    range = "583:25-588:31",
    selection = "583:29-583:39"
)]
pub fn eval_run_tac(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    use lean_types::init::prelude::PreresolvedApi;
    if !syntax::is_node_of(stx, KIND_RUN_TAC.get(), 2) {
        return throw_unsupported_syntax();
    }
    let e = syntax::arg(stx, 1);
    let q = crate::tactic::quote::Q::new(meta(t).inner().ctx());
    let discard = q.ident(
        "discard",
        N_DISCARD.get(),
        vec![lean_types::init::prelude::Preresolved::decl(
            N_FUNCTOR_DISCARD.get().clone(),
            List::nil(),
        )],
    );
    let val = q.node(
        &KIND_APP,
        vec![
            discard,
            q.null(vec![q.node(&KIND_DO, vec![q.atom("do"), e])]),
        ],
    );
    let ty = lean_types::lean::expr::Expr::app(
        lean_types::lean::expr::Expr::r#const(N_TACTIC_M.get().clone(), List::nil()),
        lean_types::lean::expr::Expr::r#const(N_UNIT.get().clone(), List::nil()),
    );
    // `DefinitionSafety.safe`
    let tac: lean_obj::Obj = crate::elab::eval::entry_eval_term(
        t.inner_mut(),
        ty,
        val,
        lean_types::lean::declaration::DefinitionSafety::from_repr(1),
    )?;
    Closure::from_obj(tac)
        .call(t, vec![])
        .map(drop)
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

/// `evalReplace`: `replace decl`, `have decl` then the hypotheses it shadows cleared.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.replace",
    decl = "Lean.Elab.Tactic.evalReplace",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:569",
    range = "569:26-581:31",
    selection = "569:30-569:41"
)]
pub fn eval_replace(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use crate::meta::basic::LocalDeclExt;
    if !syntax::is_node_of(stx, KIND_REPLACE.get(), 2) {
        return throw_unsupported_syntax();
    }
    let decl = syntax::arg(stx, 1);
    crate::tactic::elab::tactic::basic::with_main_context(t, |t| {
        let vars = crate::elab_decl::do_::legacy::get_let_decl_vars(t.inner_mut(), &decl)?;
        let orig_lctx = meta(t).lctx().clone();
        let q = crate::tactic::quote::Q::new(meta(t).inner().ctx());
        let have = q.node(
            &KIND_TACTIC_HAVE,
            vec![
                q.atom("have"),
                q.node(&KIND_LET_CONFIG, vec![q.null(vec![])]),
                decl.clone(),
            ],
        );
        eval_tactic(t, have)?;
        let mut to_clear = Vec::new();
        for fv in vars.iter() {
            let id = slean_init::core_data::init::prelude::syntax_get_id(fv);
            if let Some(d) =
                crate::data::vocab::local_context::find_from_user_name_q(&orig_lctx, &id).get()
            {
                to_clear.push(d.fvar_id().clone());
            }
        }
        crate::tactic::elab::tactic::basic::lift_meta_tactic1(t, |m, g| {
            crate::tactic::meta::tactic::clear::try_clear_many(m, &g, &to_clear).map(Some)
        })
    })
}

/// `evalClearValue`: `clear_value (h : x = v)* x* *`, the values of the named local definitions
/// cleared, each `(h : x = v)` first recorded as a hypothesis `h : x = v`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.clearValue",
    decl = "Lean.Elab.Tactic.evalClearValue",
    lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:430"
)]
pub fn eval_clear_value(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use crate::meta::imports::MetaResult;
    use lean_types::lean::expr::FVarId;
    use lean_types::lean::local_context::LocalDeclView;
    use lean_types::lean::message::MessageDataApi;
    use lean_types::lean::metavar_context::MetavarContextApi;
    let args: Vec<Syntax> = syntax::args(&syntax::arg(stx, 1)).iter().cloned().collect();
    crate::tactic::elab::tactic::basic::with_main_context(t, |t| {
        // Elaboration phase
        let mvar_counter_saved = meta(t).with_state(|s| s.mctx().mvar_counter().clone());
        let mut fvar_ids: Vec<FVarId> = Vec::new();
        let mut has_star = false;
        let mut hyp_stxs: Vec<Syntax> = Vec::new();
        let mut hyps: Vec<crate::tactic::meta::tactic::assert::Hypothesis> = Vec::new();
        let push_fvar_id = |t: &mut TacticM<'_>,
                            fvar_ids: &mut Vec<FVarId>,
                            x: &Syntax,
                            f: FVarId|
         -> TacticResult<()> {
            let d = meta(t).get_fvar_decl(&f)?;
            if !matches!(d.view(), LocalDeclView::Ldecl { .. }) {
                return calls::throw_error_at(
                    meta(t),
                    x,
                    m!(
                        "Hypothesis `",
                        Expr::fvar(f.clone()),
                        "` is not a local definition."
                    ),
                );
            }
            if fvar_ids.contains(&f) {
                return calls::throw_error_at(
                    meta(t),
                    x,
                    m!(
                        "Hypothesis `",
                        Expr::fvar(f.clone()),
                        "` appears multiple times."
                    ),
                );
            }
            fvar_ids.push(f);
            Ok(())
        };
        for arg in &args {
            if !syntax::is_node_of(arg, KIND_CLEAR_VALUE_ARG.get(), 1) {
                return throw_unsupported_syntax();
            }
            let inner = syntax::arg(arg, 0);
            if syntax::is_node_of(&inner, KIND_CLEAR_VALUE_STAR.get(), 1) {
                if has_star {
                    return calls::throw_error_at(
                        meta(t),
                        arg,
                        m!("Multiple `*` arguments provided."),
                    );
                }
                has_star = true;
            } else if syntax::is_node_of(&inner, KIND_CLEAR_VALUE_HYP.get(), 7) {
                let (h, x, v) = (
                    syntax::arg(&inner, 1),
                    syntax::arg(&inner, 3),
                    syntax::arg(&inner, 5),
                );
                let f = crate::tactic::elab::tactic::elab_term::get_fvar_id(t, &x)?;
                push_fvar_id(t, &mut fvar_ids, &x, f.clone())?;
                let d = meta(t).get_fvar_decl(&f)?;
                let (e, ty) = match d.view() {
                    LocalDeclView::Ldecl { value, r#type, .. } => (value.clone(), r#type.clone()),
                    _ => unreachable!("checked a local definition"),
                };
                let e2 = crate::tactic::elab::tactic::elab_term::elab_term_ensuring_type(
                    t,
                    &v,
                    Some(ty),
                    false,
                )?;
                let ok = calls::with_assignable_synthetic_opaque(meta(t), |m| {
                    m.is_def_eq(e.clone(), e2.clone())
                })?;
                if !ok {
                    let pair = calls::with_assignable_synthetic_opaque(meta(t), |m| {
                        crate::meta::check::exports::add_pp_explicit_to_expose_diff(
                            m,
                            e.clone(),
                            e2.clone(),
                        )
                    })?;
                    let (e, e2) = (pair.fst().clone(), pair.snd().clone());
                    return calls::throw_error_at(
                        meta(t),
                        &v,
                        m!(
                            "Provided term",
                            crate::core::rt::message::indent_expr(&e2),
                            "\nis not definitionally equal to",
                            crate::core::rt::message::indent_d(m!(
                                Expr::fvar(f.clone()),
                                " := ",
                                e
                            ))
                        ),
                    );
                }
                let mvars = crate::meta::collect_mvars::exports::get_mvars(meta(t), e2.clone())?;
                let gs: Vec<MVarId> = mvars.iter().cloned().collect();
                let mvars = crate::tactic::elab::tactic::elab_term::filter_old_mvars(
                    meta(t),
                    &gs,
                    &mvar_counter_saved,
                );
                crate::tactic::elab::tactic::elab_term::exports::log_unassigned_and_abort(
                    t,
                    &LArray::from_vec(mvars),
                )?;
                let user_name = if syntax::is_node_of(&h, KIND_BINDER_IDENT.get(), 1)
                    && matches!(
                        syntax::arg(&h, 0).view(),
                        lean_types::init::prelude::SyntaxView::Ident { .. }
                    ) {
                    syntax::get_id(&syntax::arg(&h, 0))
                } else {
                    crate::tactic::meta::tactic::intro::mk_fresh_binder_name_for_tactic(
                        meta(t),
                        NAME_H.get().clone(),
                    )?
                };
                let fx = Expr::fvar(f.clone());
                let ty = crate::meta::app_builder::exports::mk_eq(meta(t), fx.clone(), e2.clone())?;
                let refl = crate::meta::app_builder::exports::mk_eq_refl(meta(t), fx)?;
                let value =
                    crate::meta::app_builder::exports::mk_expected_prop_hint_e(refl, ty.clone());
                hyps.push(crate::tactic::meta::tactic::assert::Hypothesis {
                    user_name,
                    ty,
                    value,
                    binder_info: lean_types::lean::expr::BinderInfo::Default,
                    kind: lean_types::lean::local_context::LocalDeclKind::Default,
                });
                hyp_stxs.push(h);
            } else {
                let f = crate::tactic::elab::tactic::elab_term::get_fvar_id(t, &inner)?;
                push_fvar_id(t, &mut fvar_ids, &inner, f)?;
            }
        }
        // Clearing phase
        let g = crate::tactic::elab::tactic::basic::pop_main_goal(t)?;
        let (hyp_fvar_ids, mut g) =
            crate::tactic::meta::tactic::assert::assert_hypotheses(meta(t), &g, &hyps)?;
        let g_ctx = g.clone();
        t.with_mvar_context_tactic(&g_ctx, |t| -> TacticResult<()> {
            for (hs, hf) in hyp_stxs.iter().zip(hyp_fvar_ids.iter()) {
                crate::elab::term::term_elab_m::add_term_info_prime(
                    t.inner_mut(),
                    hs.clone(),
                    Expr::fvar(hf.clone()),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    Name::anonymous(),
                    true,
                    false,
                )?;
            }
            Ok(())
        })?;
        let g0 = g.clone();
        let to_clear: Vec<FVarId> =
            meta(t).with_mvar_context(&g0, |m| -> MetaResult<Vec<FVarId>> {
                if has_star {
                    Ok(crate::tactic::elab::tactic::generalize::get_local_hyps(m))
                } else {
                    calls::sort_fvar_ids(m, &fvar_ids)
                }
            })?;
        let mut succeeded = false;
        for f in to_clear.iter().rev() {
            let gc = g.clone();
            let r: Option<MVarId> = t.try_catch_restore(
                |t| crate::tactic::meta::tactic::replace::clear_value(meta(t), &gc, f).map(Some),
                |t, _ex| {
                    if fvar_ids.contains(f) {
                        let g1 = g.clone();
                        let f1 = f.clone();
                        return meta(t).with_mvar_context(&g1, |m| {
                            crate::tactic::meta::tactic::util::throw_error(
                                m,
                                m!(
                                    "Tactic `clear_value` failed, the value of `",
                                    Expr::fvar(f1.clone()),
                                    "` cannot be cleared.\n",
                                    lean_types::lean::message::MessageData::of_goal(g1.clone())
                                ),
                            )
                        });
                    }
                    Ok(None)
                },
            )?;
            if let Some(g2) = r {
                g = g2;
                succeeded = true;
            }
        }
        if !succeeded {
            let g1 = g.clone();
            return meta(t).with_mvar_context(&g1, |m| {
                crate::tactic::meta::tactic::util::throw_error(
                    m,
                    m!(
                        "Tactic `clear_value` failed to clear any values.\n",
                        lean_types::lean::message::MessageData::of_goal(g1.clone())
                    ),
                )
            });
        }
        crate::tactic::elab::tactic::basic::push_goal(t, g);
        Ok(())
    })
}

pub mod exports {
    use super::*;

    /// `getCaseGoals.mkSuggestions names` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.BuiltinTactic.0.Lean.Elab.Tactic.getCaseGoals.mkSuggestions"
    )]
    pub fn mk_suggestions(names: LArray<Name>) -> LArray<lean_types::lean::meta::hint::Suggestion> {
        crate::tactic::init_ports();
        let names: Vec<Name> = names.iter().cloned().collect();
        super::mk_suggestions(&names)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.forEachVar", boxed)]
    pub fn for_each_var(
        t: &mut TacticM<'_>,
        hs: &LArray<Syntax>,
        tac: lean_obj::Obj,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        use lean_obj::Value;
        let tac = lean_obj::closure::Closure::from_obj(tac);
        let hs: Vec<Syntax> = hs.iter().cloned().collect();
        super::for_each_var(t, &hs, |m, g, f| {
            tac.call(m, vec![g.into_obj(), f.into_obj()])
                .map(MVarId::from_obj)
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.tacticSeqBracketed",
        decl = "Lean.Elab.Tactic.evalTacticSeqBracketed",
        lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:188",
        range = "188:0-193:68",
        selection = "188:4-188:26"
    )]
    #[lean_obj::builtin_registrar(
        "Lean.Elab.addBuiltinIncrementalElab",
        names = "Lean.Elab.Tactic.evalTacticSeqBracketed",
        decl = "Lean.Elab.Tactic.evalTacticSeqBracketed",
        lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:188",
        ordinal = "1"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalTacticSeqBracketed", boxed)]
    pub fn eval_tactic_seq_bracketed(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_tactic_seq_bracketed(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.cdot",
        decl = "Lean.Elab.Tactic.evalTacticCDot",
        lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:196",
        range = "196:0-205:64",
        selection = "196:4-196:18"
    )]
    #[lean_obj::builtin_registrar(
        "Lean.Elab.addBuiltinIncrementalElab",
        names = "Lean.Elab.Tactic.evalTacticCDot",
        decl = "Lean.Elab.Tactic.evalTacticCDot",
        lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:196",
        ordinal = "1"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalTacticCDot", boxed)]
    pub fn eval_tactic_c_dot(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_tactic_c_dot(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.focus",
        decl = "Lean.Elab.Tactic.evalFocus",
        lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:207",
        range = "207:59-212:64",
        selection = "207:63-207:72"
    )]
    #[lean_obj::builtin_registrar(
        "Lean.Elab.addBuiltinIncrementalElab",
        names = "Lean.Elab.Tactic.evalFocus",
        decl = "Lean.Elab.Tactic.evalFocus",
        lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:207",
        ordinal = "1"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalFocus", boxed)]
    pub fn eval_focus(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_focus(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.case",
        decl = "Lean.Elab.Tactic.evalCase",
        lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:501",
        range = "501:0-511:31",
        selection = "501:4-501:12"
    )]
    #[lean_obj::builtin_registrar(
        "Lean.Elab.addBuiltinIncrementalElab",
        names = "Lean.Elab.Tactic.evalCase",
        decl = "Lean.Elab.Tactic.evalCase",
        lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:501",
        ordinal = "1"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalCase", boxed)]
    pub fn eval_case(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_case(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.case'",
        decl = "Lean.Elab.Tactic.evalCase'",
        lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:513",
        range = "513:26-528:31",
        selection = "513:30-513:39"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalCase'", boxed)]
    pub fn eval_case_prime(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_case_prime(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.renameI",
        decl = "Lean.Elab.Tactic.evalRenameInaccessibles",
        lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:530",
        range = "530:28-532:31",
        selection = "530:32-530:55"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalRenameInaccessibles", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn eval_rename_inaccessibles(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_rename_inaccessibles(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.substEqs",
        decl = "Lean.Elab.Tactic.evalSubstEqs",
        lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:406",
        range = "406:46-407:42",
        selection = "406:50-406:62"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalSubstEqs", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn eval_subst_eqs(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_subst_eqs(t, stx)
    }

    /// `withNarrowedArgTacticReuse argIdx act stx` at `TacticM` (the compiled specialization at
    /// `evalWithAnnotateState`, which slean-elab's `runTactic` calls; `act` a Lean closure).
    #[lean_obj::lean_export("Lean.Elab.Term.withNarrowedArgTacticReuse._at_.Lean.Elab.Tactic.evalWithAnnotateState.spec_0", erased = [0], via = "Lean.Elab.Tactic.TacticM", boxed)]
    pub fn with_narrowed_arg_tactic_reuse_spec(
        t: &mut TacticM<'_>,
        arg_idx: lean_obj::Obj,
        act: lean_obj::Obj,
        stx: lean_obj::Obj,
    ) -> TacticResult<lean_obj::Obj> {
        use lean_obj::Value as _;
        crate::tactic::init_ports();
        let idx = lean_obj::Nat::from_obj(arg_idx)
            .to_u64()
            .map_or(usize::MAX, |v| v as usize);
        super::with_narrowed_arg_tactic_reuse(t, idx, act, &Syntax::from_obj(stx))?;
        Ok(lean_obj::Obj::boxed(0))
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.withAnnotateState",
        decl = "Lean.Elab.Tactic.evalWithAnnotateState",
        lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:24",
        range = "24:57-27:64",
        selection = "24:61-24:82"
    )]
    #[lean_obj::builtin_registrar(
        "Lean.Elab.addBuiltinIncrementalElab",
        names = "Lean.Elab.Tactic.evalWithAnnotateState",
        decl = "Lean.Elab.Tactic.evalWithAnnotateState",
        lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:24",
        ordinal = "1"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalWithAnnotateState", boxed)]
    pub fn eval_with_annotate_state(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_with_annotate_state(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.seq1",
        decl = "Lean.Elab.Tactic.evalSeq1",
        lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:113",
        range = "113:23-114:23",
        selection = "113:27-113:35"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalSeq1", boxed)]
    pub fn eval_seq1(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_seq1(t, stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.paren",
        decl = "Lean.Elab.Tactic.evalParen",
        lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:116",
        range = "116:45-117:46",
        selection = "116:49-116:58"
    )]
    #[lean_obj::builtin_registrar(
        "Lean.Elab.addBuiltinIncrementalElab",
        names = "Lean.Elab.Tactic.evalParen",
        decl = "Lean.Elab.Tactic.evalParen",
        lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:116",
        ordinal = "1"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalParen", boxed)]
    pub fn eval_paren(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_paren(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.tacticSeq1Indented",
        decl = "Lean.Elab.Tactic.evalTacticSeq1Indented",
        lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:184",
        range = "184:0-185:62",
        selection = "184:4-184:26"
    )]
    #[lean_obj::builtin_registrar(
        "Lean.Elab.addBuiltinIncrementalElab",
        names = "Lean.Elab.Tactic.evalTacticSeq1Indented",
        decl = "Lean.Elab.Tactic.evalTacticSeq1Indented",
        lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:184",
        ordinal = "1"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalTacticSeq1Indented", boxed)]
    pub fn eval_tactic_seq1_indented(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_tactic_seq1_indented(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.tacticSeq",
        decl = "Lean.Elab.Tactic.evalTacticSeq",
        lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:279",
        range = "279:0-280:58",
        selection = "279:4-279:17"
    )]
    #[lean_obj::builtin_registrar(
        "Lean.Elab.addBuiltinIncrementalElab",
        names = "Lean.Elab.Tactic.evalTacticSeq",
        decl = "Lean.Elab.Tactic.evalTacticSeq",
        lean_src = "Lean/Elab/Tactic/BuiltinTactic.lean:279",
        ordinal = "1"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalTacticSeq", boxed)]
    pub fn eval_tactic_seq(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_tactic_seq(t, &stx)
    }

    macro_rules! tactic_exports {
        (borrowed: $($(#[$b_lean:meta])* $b:ident),* ; owned: $($(#[$o_lean:meta])* $o:ident),* $(,)?) => {
            $(
                $(#[$b_lean])* pub fn $b(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
                    crate::tactic::init_ports();
                    super::$b(t, stx)
                }
            )*
            $(
                $(#[$o_lean])* pub fn $o(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
                    crate::tactic::init_ports();
                    super::$o(t, &stx)
                }
            )*
        };
    }

    tactic_exports!(
        borrowed: #[lean_obj::lean_export("Lean.Elab.Tactic.evalDone", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)] eval_done,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalRotateLeft", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)] eval_rotate_left,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalRotateRight", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)] eval_rotate_right,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalAnyGoals", boxed)] eval_any_goals,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalSkip", boxed, red_arg(void), red_arg_boxed)] eval_skip,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalFailIfSuccess", boxed)] eval_fail_if_success,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalAssumption", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)] eval_assumption,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalContradiction", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)] eval_contradiction,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalRefl", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)] eval_refl,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalSubstVars", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)] eval_subst_vars,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalFirst", boxed)] eval_first,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalLeft", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)] eval_left,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalRight", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)] eval_right,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalAllGoals", boxed)] eval_all_goals,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalTraceState", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)] eval_trace_state,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalTraceMessage", boxed)] eval_trace_message,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalDbgTrace", boxed)] eval_dbg_trace,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalSleep", boxed, red_arg(x0 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)] eval_sleep,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalClearValue", boxed)] eval_clear_value;
        owned: #[lean_obj::lean_export("Lean.Elab.Tactic.evalChoice", boxed)] eval_choice,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalIntros", boxed)] eval_intros,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalRevert", boxed)] eval_revert,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalClear", boxed)] eval_clear,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalSubst", boxed)] eval_subst,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalFail", boxed, red_arg(x0, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)] eval_fail,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalIntro", boxed)] eval_intro,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalUnknown", boxed)] eval_unknown,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalIntroMatch", boxed)] eval_intro_match,
        #[lean_obj::lean_export("Lean.Elab.Tactic.elabSetOption", boxed)] elab_set_option,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalOpen", boxed)] eval_open,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalRunTac", boxed)] eval_run_tac,
        #[lean_obj::lean_export("Lean.Elab.Tactic.evalReplace", boxed)] eval_replace,
    );

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.BuiltinTactic.0.Lean.Elab.Tactic.findTag?",
        boxed
    )]
    pub fn find_tag_q(
        t: &mut TacticM<'_>,
        mvar_ids: List<MVarId>,
        tag: &Name,
    ) -> TacticResult<lean_types::Option<MVarId>> {
        crate::tactic::init_ports();
        super::find_tag_q(t, &mvar_ids, tag).map(lean_types::Option::from_option)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.BuiltinTactic.0.Lean.Elab.Tactic.getCaseGoals",
        boxed
    )]
    pub fn get_case_goals(
        t: &mut TacticM<'_>,
        tag: lean_types::init::prelude::TSyntax,
    ) -> TacticResult<lean_types::Prod<MVarId, List<MVarId>>> {
        crate::tactic::init_ports();
        let (g, gs) = super::get_case_goals(t, &Syntax::from_obj(tag.into_obj()))?;
        Ok(lean_types::Prod::new(g, gs))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.BuiltinTactic.0.Lean.Elab.Tactic.getCaseGoals.notFound",
        boxed
    )]
    pub fn case_not_found(
        t: &mut TacticM<'_>,
        available: List<MVarId>,
        tag: Name,
        tag_stx: lean_types::init::prelude::TSyntax,
    ) -> TacticResult<MVarId> {
        crate::tactic::init_ports();
        super::case_not_found(t, &available, &tag, &Syntax::from_obj(tag_stx.into_obj()))
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.BuiltinTactic.0.Lean.Elab.Tactic.getCaseGoals.getUserName", boxed, red_arg(x0, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn case_get_user_name(t: &mut TacticM<'_>, mv: MVarId) -> TacticResult<Name> {
        crate::tactic::init_ports();
        super::case_get_user_name(t, &mv)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.BuiltinTactic.0.Lean.Elab.Tactic.getCaseGoals.showTagName"
    )]
    pub fn show_tag_name(tag: Name) -> lean_types::lean::message::MessageData {
        crate::tactic::init_ports();
        super::show_tag_name(&tag)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.BuiltinTactic.0.Lean.Elab.Tactic.getCaseGoals.commaList"
    )]
    pub fn comma_list(
        items: List<lean_types::lean::message::MessageData>,
    ) -> lean_types::lean::message::MessageData {
        crate::tactic::init_ports();
        super::comma_list(items.iter().cloned().collect())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.evalSepTactics", boxed)]
    pub fn eval_sep_tactics(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_sep_tactics(t, &stx)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.BuiltinTactic.0.Lean.Elab.Tactic.evalSepTactics.goEven",
        boxed
    )]
    pub fn sep_go_even(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::sep_go_even(t, &stx)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.BuiltinTactic.0.Lean.Elab.Tactic.evalSepTactics.goOdd",
        boxed
    )]
    pub fn sep_go_odd(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::sep_go_odd(t, &stx)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.BuiltinTactic.0.Lean.Elab.Tactic.evalIntro.evalArg",
        boxed
    )]
    pub fn intro_eval_arg(
        t: &mut TacticM<'_>,
        a: lean_types::init::prelude::TSyntax,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::intro_eval_arg(t, &Syntax::from_obj(a.into_obj()))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.BuiltinTactic.0.Lean.Elab.Tactic.evalIntro.introStep",
        boxed
    )]
    pub fn intro_step(
        t: &mut TacticM<'_>,
        nref: Syntax,
        n: Name,
        type_stx: lean_types::Option<Syntax>,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::intro_step(t, &nref, &n, type_stx.get().cloned())
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.BuiltinTactic.0.Lean.Elab.Tactic.getOptRotation",
        boxed
    )]
    pub fn get_opt_rotation(stx: &Syntax) -> lean_obj::Nat {
        crate::tactic::init_ports();
        lean_obj::Nat::small(super::get_opt_rotation(stx))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.BuiltinTactic.0.Lean.Elab.Tactic.evalFirst.loop",
        boxed
    )]
    pub fn first_loop(
        t: &mut TacticM<'_>,
        tacs: &lean_obj::LArray<Syntax>,
        i: lean_obj::Nat,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        let tacs: Vec<Syntax> = tacs.iter().cloned().collect();
        super::first_loop(t, &tacs, i.to_small().unwrap_or(usize::MAX))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.evalChoiceAux", boxed)]
    pub fn eval_choice_aux(
        t: &mut TacticM<'_>,
        choice_stx: Syntax,
        i: lean_obj::Nat,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_choice_aux(t, &choice_stx, i.to_small().unwrap_or(usize::MAX))
    }
}

// ----- The rest of `Lean.Elab.Tactic.BuiltinTactic` -----

/// `withInfoContext (pure ()) initInfo`: an empty node with `initInfo`'s info, when the info
/// state is enabled.
pub(crate) fn push_initial_info(t: &mut TacticM<'_>, init_info: lean_obj::Obj) -> TacticResult<()> {
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    use lean_types::lean::core_m::StateApi;
    use lean_types::lean::elab::info_tree::types::InfoStateApi;
    let enabled = meta(t).inner().with_state(|s| s.info_state().enabled());
    if !enabled {
        return Ok(());
    }
    let info = Closure::from_obj(init_info)
        .call(t, vec![])
        .map_err(lean_types::lean::exception::Exception::from_obj)?;
    calls::push_info_leaf(
        meta(t),
        lean_types::lean::elab::info_tree::types::Info::from_obj(info),
    );
    Ok(())
}

/// `evalTacticSeqBracketed`: `{ tacs }`.
pub fn eval_tactic_seq_bracketed(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use crate::tactic::runtime::TacticCtxOps;
    let init_info = crate::tactic::elab::tactic::basic::exports::mk_initial_tactic_info(
        t,
        syntax::arg(stx, 0),
    )?;
    let stx2 = stx.clone();
    t.with_ref_tactic(&syntax::arg(stx, 2), |t| {
        close_using_or_admit(t, move |t| {
            push_initial_info(t, init_info)?;
            with_narrowed_arg_tactic_reuse(t, 1, eval_sep_tactics_closure(), &stx2)
        })
    })
}

/// `evalTacticCDot`: `· tacs`.
pub fn eval_tactic_c_dot(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use crate::tactic::runtime::TacticCtxOps;
    let init_info = crate::tactic::elab::tactic::basic::exports::mk_initial_tactic_info(
        t,
        syntax::arg(stx, 0),
    )?;
    let stx2 = stx.clone();
    // `withCaseRef stx[0] stx[1]`: `withRef (mkNullNode #[arrow, body])`.
    let r = mk_null_node(vec![syntax::arg(stx, 0), syntax::arg(stx, 1)]);
    t.with_ref_tactic(&r, |t| {
        close_using_or_admit(t, move |t| {
            push_initial_info(t, init_info)?;
            with_narrowed_arg_tactic_reuse(t, 1, eval_tactic_closure(), &stx2)
        })
    })
}

/// `evalFocus`: `focus tac`.
pub fn eval_focus(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use crate::tactic::runtime::TacticOps;
    let init_info = crate::tactic::elab::tactic::basic::exports::mk_initial_tactic_info(
        t,
        syntax::arg(stx, 0),
    )?;
    // `focus`: only the main goal, the others put back after it.
    let goals = crate::tactic::elab::tactic::basic::get_unsolved_goals(t);
    let gv: Vec<MVarId> = goals.iter().cloned().collect();
    let Some((g, rest)) = gv.split_first() else {
        return crate::tactic::elab::tactic::basic::throw_no_goals_to_be_solved(t);
    };
    t.set_goals(List::cons(g.clone(), List::nil()));
    push_initial_info(t, init_info)?;
    with_narrowed_arg_tactic_reuse(t, 1, eval_tactic_closure(), stx)?;
    let new_goals = crate::tactic::elab::tactic::basic::get_unsolved_goals(t);
    let mut all: Vec<MVarId> = new_goals.iter().cloned().collect();
    all.extend(rest.iter().cloned());
    t.set_goals(List::from_vec(all));
    Ok(())
}

/// Whether `s` is a null node.
fn is_null_node(s: &Syntax) -> bool {
    syntax::is_node_of(s, KIND_NULL.get(), syntax::args(s).iter().count())
}

/// `pushScope` (`push`) or `popScope` at `TacticM`: each registered scoped environment extension's
/// scope pushed or popped, one `modifyEnv` each.
fn push_or_pop_scope(t: &mut TacticM<'_>, push: bool) {
    let exts = lean_obj::monad::LeanRef::<lean_obj::LArray<lean_obj::Obj>>::new(
        crate::lean_globals::lean::scoped_env_extension::SCOPED_ENV_EXTENSIONS_REF
            .get()
            .clone(),
    )
    .expect("scopedEnvExtensionsRef: an IO.Ref")
    .get();
    for ext in exts.iter() {
        let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
            lean_obj::Obj,
            lean_obj::Obj,
            lean_obj::Obj,
        >::from_obj(ext.clone());
        crate::meta::imports::meta_modify_env(meta(t), |env| {
            if push {
                crate::env::scoped_env_extension::push_scope(ext, env)
            } else {
                crate::env::scoped_env_extension::pop_scope(ext, env)
            }
        });
    }
}
