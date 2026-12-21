//! Port of Lean v4.37.0's `src/Lean/Elab/Tactic/Grind/BuiltinTactic.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the built-in `grind` tactics (sequences, `done`,
//! `sorry`, the solver checks, `focus`, `all_goals`, `any_goals`, `next`, `first`, `fail`, ...).
//!
//! The quotation patterns are matched by hand on the parser's node shapes. Stay Lean's:
//! `showStateAt` (it logs at `GrindTacticM`), `evalFinish`, `evalInstantiate`, `logAnchor`,
//! `split?`, `evalCases`, `mkCasesSuggestions` (quotations), `evalCasesTrace`, the `case` tag
//! search, `evalNestedTactic`, `elabSetOption` and `elabSetConfig`.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::core::rt::message::{indent_d, of_name, of_syntax};
use crate::m;
use crate::meta::basic::MetaOps;
use crate::name;
use crate::tactic::syntax::{arg, args, num_args};
use crate::tactic_meta::grind_elab::basic::{
    close_using_or_admit, done, eval_grind_tactic, focus, get_goals, get_main_goal,
    get_unsolved_goal_mvar_ids, get_unsolved_goals, lift_action_core, lift_goal_m, lift_grind_m,
    mk_tactic_info, or_else, replace_main_goal, save_state, save_tactic_info_for_token,
    saved_state_restore, set_goals, throw_no_goals_to_be_solved, try_catch_grind,
    try_catch_restore, with_tactic_info_context, without_recover,
};
use crate::tactic_meta::grind_elab::runtime::stx_is_of_kind as is_of_kind;
use crate::tactic_meta::grind_elab::runtime::{
    Res, add_raw_trace, get_message_log, log_exception, meta, set_message_log, term,
    throw_abort_tactic, throw_error, with_info_context, with_ref, with_term_ctx,
};
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::List;
use lean_types::containers::ListView;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::tactic::basic::ContextApi as TacticContextApi;
use lean_types::lean::elab::tactic::grind::basic::{ContextApi, LiftActionCoreResult};
use lean_types::lean::elab::term::term_elab_m::ContextApi as TermContextApi;
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::lean::meta::tactic::grind::types::{ActionResult, Goal, GoalApi, GoalStateApi};
use lean_types::monad::{GoalM, GrindFamily, GrindM, GrindTacticM, SymM};
use lean_types::prelude::*;

name! {
    GRIND_STEP = "Lean.Parser.Tactic.Grind.grindStep",
    NEXT = "Lean.Parser.Tactic.Grind.next",
    FIRST = "Lean.Parser.Tactic.Grind.first",
    FAIL = "Lean.Parser.Tactic.Grind.fail",
    RENAME_I = "Lean.Parser.Tactic.Grind.renameI",
    LIA = "lia",
    LINARITH = "linarith",
    RING = "ring",
    AC = "ac",
}

/// `throwUnsupportedSyntax`.
fn throw_unsupported_syntax<T>() -> Res<T> {
    crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax()
}

/// `mkNullNode args`.
fn mk_null_node(xs: Vec<Syntax>) -> Syntax {
    slean_init::core_data::init::prelude::mk_null_node(lean_obj::LArray::from_vec(xs))
}

/// `showStateAt ref filter?` with the filter as untyped syntax.
fn show_state_at_stx(
    t: &mut GrindTacticM<'_>,
    r: &Syntax,
    filter: lean_types::Option<Syntax>,
) -> Res<()> {
    let filter = lean_types::Option::from_option(
        filter
            .get()
            .map(|f| lean_types::init::prelude::TSyntax::from_obj(f.clone().into_obj())),
    );
    show_state_at(t, r, filter)
}

/// `evalSepTactics stx`: the steps at even positions, the separators' tactic states saved.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalSepTactics",
    boxed
)]
pub fn eval_sep_tactics(t: &mut GrindTacticM<'_>, stx: &Syntax) -> Res<()> {
    let xs = args(stx);
    for (i, a) in xs.iter().enumerate() {
        if i % 2 == 0 {
            if !is_of_kind(a, GRIND_STEP.get()) || num_args(a) != 2 {
                return throw_unsupported_syntax();
            }
            let tac = arg(a, 0);
            let opt = arg(a, 1);
            match num_args(&opt) {
                // `$tac:grind`
                0 => eval_grind_tactic(t, tac)?,
                // `$tac:grind | $[$filter?]?`
                2 => {
                    let f = arg(&opt, 1);
                    let filter = match num_args(&f) {
                        0 => lean_types::Option::none(),
                        _ => lean_types::Option::some(arg(&f, 0)),
                    };
                    show_state_at_stx(t, a, filter.clone())?;
                    eval_grind_tactic(t, tac)?;
                    show_state_at_stx(t, &arg(a, 1), filter)?;
                }
                _ => return throw_unsupported_syntax(),
            }
        } else {
            save_tactic_info_for_token(t, a)?;
        }
    }
    Ok(())
}

/// `evalGrindSeq1Indented`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.grindSeq1Indented",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalGrindSeq1Indented",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:52"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalGrindSeq1Indented",
    boxed
)]
pub fn eval_grind_seq1_indented(t: &mut GrindTacticM<'_>, stx: &Syntax) -> Res<()> {
    eval_sep_tactics(t, &arg(&stx, 0))
}

/// `evalGrindSeqBracketed`: the steps between the braces, which must close the goal.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.grindSeqBracketed",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalGrindSeqBracketed",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:56"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalGrindSeqBracketed",
    boxed
)]
pub fn eval_grind_seq_bracketed(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    let goals_before = get_unsolved_goal_mvar_ids(t)?;
    let mctx_before = if !meta(t).inner().with_state(|s| s.info_state().enabled())
        || crate::elab::info_tree::batch::elide_tactic_before_state()
    {
        crate::core::rt::imports::metavar_context_default()
    } else {
        meta(t).mctx()
    };
    let open = arg(&stx, 0);
    let body = arg(&stx, 1);
    with_ref(t, &arg(&stx, 2), move |t| {
        close_using_or_admit(t, move |t| {
            with_info_context(
                t,
                |_| Ok(()),
                move |t| mk_tactic_info(t, mctx_before, goals_before, open),
            )?;
            eval_sep_tactics(t, &body)
        })
    })
}

/// `evalGrindSeq`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.grindSeq",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalGrindSeq",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:64"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalGrindSeq",
    boxed
)]
pub fn eval_grind_seq(t: &mut GrindTacticM<'_>, stx: &Syntax) -> Res<()> {
    eval_grind_tactic(t, arg(&stx, 0))
}

/// `evalDone`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.done",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalDone",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:68"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalDone", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn eval_done(t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<()> {
    done(t)
}

/// `evalSorry`: the main goal admitted.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.sorry",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalSorry",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:71"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalSorry", boxed, red_arg(x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn eval_sorry(t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<()> {
    let goal = get_main_goal(t)?;
    crate::tactic::meta::tactic::util::exports::admit(meta(t), goal.mvar_id().clone(), true)?;
    replace_main_goal(t, List::nil())
}

/// `evalSkip`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.skip",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalSkip",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:76"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalSkip",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn eval_skip(_t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<()> {
    Ok(())
}

/// `evalShowGoals`: the unsolved goals as a raw trace.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.showGoals",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalShowGoals",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:79"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalShowGoals", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn eval_show_goals(t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<()> {
    let goals = get_unsolved_goal_mvar_ids(t)?;
    let msg = crate::tactic::elab::tactic::basic::exports::goals_to_message_data(goals);
    add_raw_trace(t, msg)
}

/// `evalParen`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.paren",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalParen",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:83"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalParen",
    boxed
)]
pub fn eval_paren(t: &mut GrindTacticM<'_>, stx: &Syntax) -> Res<()> {
    eval_grind_tactic(t, arg(&stx, 1))
}

/// A grind `Action` from a Rust function of the goal and the two continuations, in `GrindM`,
/// capturing no Lean value.
pub(crate) fn action(
    f: impl Fn(&mut GrindM<'_>, Goal, Obj, Obj) -> Res<ActionResult> + Send + Sync + 'static,
) -> Closure {
    action_with(Vec::new(), move |g, _, goal, kna, kp| f(g, goal, kna, kp))
}

/// [`action`] over the Lean values `captures` (the closure's own fixed arguments, spec 003 FR13),
/// which `f` gets borrowed.
pub(crate) fn action_with(
    captures: Vec<Obj>,
    f: impl Fn(&mut GrindM<'_>, &[Obj], Goal, Obj, Obj) -> Res<ActionResult> + Send + Sync + 'static,
) -> Closure {
    let packed = crate::tactic_meta::grind_elab::runtime::pack_captures(captures);
    Closure::from_monadic_fn_with::<GrindFamily>(packed, 3, move |g, caps, mut args| {
        let caps = crate::tactic_meta::grind_elab::runtime::unpack_captures(caps);
        let kp = args
            .pop()
            .unwrap_or_else(|| unreachable!("three arguments"));
        let kna = args
            .pop()
            .unwrap_or_else(|| unreachable!("three arguments"));
        let goal = Goal::from_obj(
            args.pop()
                .unwrap_or_else(|| unreachable!("three arguments")),
        );
        f(g, &caps, goal, kna, kp)
            .map(|r| r.into_obj())
            .map_err(|e| e.into_obj())
    })
}

/// `Action.intros generation`.
fn intros_action(generation: Nat) -> Closure {
    action_with(vec![generation.into_obj()], |g, caps, goal, kna, kp| {
        let generation = Nat::cast_ref(&caps[0]).clone();
        crate::grind::action::entry_intros(g, generation, goal, kna, kp)
    })
}

/// `x >> y` on two actions (`Action.andThen`).
pub(crate) fn and_then_action(x: Closure, y: Closure) -> Closure {
    action_with(
        vec![x.into_obj(), y.into_obj()],
        |g, caps, goal, kna, kp| {
            crate::grind::action::entry_and_then(g, caps[0].clone(), caps[1].clone(), goal, kna, kp)
        },
    )
}

/// `Action.intros generation >> Action.assertAll`.
fn intros_assert_all(generation: Nat) -> Closure {
    and_then_action(intros_action(generation), assert_all_action())
}

/// `Action.assertAll`.
pub(crate) fn assert_all_action() -> Closure {
    action(|g, goal, kna, kp| crate::grind::action::entry_assert_all(g, goal, &kna, kp))
}

/// `evalCheck tacticName k pp?`: the check `k` on the main goal, which must make progress; its
/// state printed by `pp?` when `verbose` (outside `sym =>` mode, after introducing and asserting
/// the remaining hypotheses).
pub fn eval_check(
    t: &mut GrindTacticM<'_>,
    tactic_name: &Name,
    k: impl FnOnce(&mut GoalM<'_>) -> Res<bool>,
    pp: impl FnOnce(&mut SymM<'_>, &Goal) -> Res<lean_types::Option<MessageData>>,
) -> Res<()> {
    if t.ctx().sym() {
        match lift_action_core(t, &intros_assert_all(Nat::small(0)))? {
            LiftActionCoreResult::Closed => return Ok(()),
            LiftActionCoreResult::Subgoals => {}
        }
    }
    let recover = t.ctx().to_context().recover();
    let tactic_name = tactic_name.clone();
    lift_goal_m(t, move |g| {
        let progress = k(g)?;
        if !progress {
            return crate::grind::handles::throw_error(
                g,
                m!("`", of_name(&tactic_name), "` failed"),
            );
        }
        crate::grind::core::process_to_do(g)?;
        if !crate::grind::handles::config(g).verbose() {
            return Ok(());
        }
        if !recover {
            return Ok(());
        }
        let goal = crate::grind::handles::get_goal(g);
        if goal.to_goal_state().inconsistent() {
            return Ok(());
        }
        let Some(msg) = pp(crate::grind::handles::sym(g), &goal)?.get().cloned() else {
            return Ok(());
        };
        crate::core::rt::log::log_info(g, msg)
    })
}

/// `evalLIA`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.lia",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalLIA",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:129"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalLIA", boxed, red_arg(x1 borrowed, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn eval_lia(t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<()> {
    eval_check(
        t,
        LIA.get(),
        |g| crate::grind::arith::cutsat::search::check(g),
        |s, goal| crate::grind::pp::entry_cutsat_pp_q(s.inner_mut(), goal),
    )
}

/// `evalLinarith`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.linarith",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalLinarith",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:132"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalLinarith", boxed, red_arg(x1 borrowed, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn eval_linarith(t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<()> {
    eval_check(
        t,
        LINARITH.get(),
        |g| crate::grind::arith::linear::search::check(g),
        |s, goal| crate::grind::arith::linear::pp::entry_pp_q(s.inner_mut(), goal),
    )
}

/// `evalRing`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.ring",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalRing",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:135"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalRing", boxed, red_arg(x1 borrowed, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn eval_ring(t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<()> {
    eval_check(
        t,
        RING.get(),
        crate::grind::arith::comm_ring::eq_cnstr::check_prime,
        |s, goal| {
            use lean_types::lean::meta::sym::arith::types::StateApi;
            let st = crate::sym::arith::types::get_arith_state(s)?;
            crate::grind::arith::comm_ring::pp::pp_q(s.inner_mut(), goal, st.rings())
        },
    )
}

/// `evalAC`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.ac",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalAC",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:138"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalAC", boxed, red_arg(x1 borrowed, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn eval_ac(t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<()> {
    eval_check(
        t,
        AC.get(),
        |g| crate::grind::ac::eq::check_prime(g),
        |s, goal| crate::grind::ac::pp::entry_pp_q(s.inner_mut(), goal),
    )
}

/// `logTheoremAnchor proof`: term info for `proof` at the current reference.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.logTheoremAnchor",
    boxed
)]
pub fn log_theorem_anchor(m: &mut lean_types::monad::TermM<'_>, proof: Expr) -> Res<()> {
    use crate::core::rt::core_m::CoreOps;
    let stx = m.inner().inner().ref_();
    crate::elab::term::term_elab_m::add_term_info_prime(
        m,
        stx,
        proof,
        lean_types::Option::none(),
        lean_types::Option::none(),
        Name::anonymous(),
        false,
        false,
    )
}

/// `ematchThms only thms`: the theorems instantiated on the main goal (only them with `only`),
/// then the new facts asserted.
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.ematchThms", boxed, red_arg(x0, x1, x2 borrowed, x3 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn ematch_thms(
    t: &mut GrindTacticM<'_>,
    only: bool,
    thms: lean_obj::LArray<lean_types::lean::meta::tactic::grind::extension::EMatchTheorem>,
) -> Res<()> {
    let progress = lift_goal_m(t, move |g| {
        let mut pre = Vec::with_capacity(thms.len());
        for thm in thms.iter() {
            pre.push(crate::grind::internalize_thms::preprocess_theorem(
                g,
                thm.clone(),
                Nat::small(0),
            )?);
        }
        let pre = lean_obj::LArray::from_vec(pre);
        if only {
            crate::grind::ematch_round::ematch_only(g, pre)
        } else {
            crate::grind::ematch_round::ematch(g, pre)
        }
    })?;
    if !progress {
        return throw_error(
            t,
            m!(
                "`instantiate` tactic failed to instantiate new facts, use `show_patterns` to see active theorems and their patterns."
            ),
        );
    }
    lift_action_core(t, &assert_all_action()).map(drop)
}

/// `drainRawFacts`: the pending raw facts asserted; `true` when that closed the goal.
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.drainRawFacts", boxed, red_arg(x0 borrowed, x1 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn drain_raw_facts(t: &mut GrindTacticM<'_>) -> Res<bool> {
    match lift_action_core(t, &assert_all_action())? {
        LiftActionCoreResult::Closed => Ok(true),
        LiftActionCoreResult::Subgoals => Ok(false),
    }
}

/// `evalCasesNext`: the next case split (failing when there is none).
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.casesNext",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalCasesNext",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:371"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalCasesNext", boxed, red_arg(x1 borrowed, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn eval_cases_next(t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<()> {
    if drain_raw_facts(t)? {
        return Ok(());
    }
    let split_next = action(|g, goal, kna, kp| {
        crate::grind::split_core::entry_split_next(g, false, true, goal, kna, kp)
    });
    lift_action_core(t, &split_next).map(drop)
}

/// `evalFocus`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.focus",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalFocus",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:381"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalFocus",
    boxed
)]
pub fn eval_focus(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    let goals_before = get_unsolved_goal_mvar_ids(t)?;
    let mctx_before = if !meta(t).inner().with_state(|s| s.info_state().enabled())
        || crate::elab::info_tree::batch::elide_tactic_before_state()
    {
        crate::core::rt::imports::metavar_context_default()
    } else {
        meta(t).mctx()
    };
    let head = arg(&stx, 0);
    focus(t, move |t| {
        with_info_context(
            t,
            |_| Ok(()),
            move |t| mk_tactic_info(t, mctx_before, goals_before, head),
        )?;
        eval_grind_tactic(t, arg(&stx, 1))
    })
}

/// `evalAllGoals`: the tactic on every unassigned goal; with recovery, a failing goal is
/// admitted (its messages kept) and the tactic aborts at the end.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.allGoals",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalAllGoals",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:388"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalAllGoals",
    boxed
)]
pub fn eval_all_goals(t: &mut GrindTacticM<'_>, stx: &Syntax) -> Res<()> {
    let goals = get_goals(t)?;
    let mut goals_new: Vec<Goal> = Vec::new();
    let mut abort = false;
    let tac = arg(&stx, 1);
    for goal in goals.iter() {
        if meta(t).get_expr_mvar_assignment(goal.mvar_id()).is_some() {
            continue;
        }
        set_goals(t, List::cons(goal.clone(), List::nil()))?;
        let saved = save_state(t)?;
        let tac = tac.clone();
        let cur = abort;
        abort = try_catch_grind(
            t,
            move |t| {
                eval_grind_tactic(t, tac)?;
                Ok(cur)
            },
            |t, ex| {
                if t.ctx().to_context().recover() {
                    log_exception(t, ex)?;
                    let msg_log = get_message_log(t);
                    saved_state_restore(t, &saved, false)?;
                    set_message_log(t, msg_log);
                    crate::tactic::elab::tactic::basic::admit_goal(meta(t), goal.mvar_id(), true)?;
                    Ok(true)
                } else {
                    Err(ex)
                }
            },
        )?;
        goals_new.extend(get_unsolved_goals(t)?.iter().cloned());
    }
    if abort {
        return throw_abort_tactic();
    }
    set_goals(t, List::from_vec(goals_new))
}

/// `evalWithAnnotateState`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.withAnnotateState",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalWithAnnotateState",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:415"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalWithAnnotateState",
    boxed
)]
pub fn eval_with_annotate_state(t: &mut GrindTacticM<'_>, stx: &Syntax) -> Res<()> {
    let tac = arg(&stx, 2);
    with_tactic_info_context(t, &arg(&stx, 1), move |t| eval_grind_tactic(t, tac))
}

/// `evalAnyGoals`: the tactic on every unassigned goal, which must succeed on one.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.anyGoals",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalAnyGoals",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:419"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalAnyGoals",
    boxed
)]
pub fn eval_any_goals(t: &mut GrindTacticM<'_>, stx: &Syntax) -> Res<()> {
    let goals = get_goals(t)?;
    let mut goals_new: Vec<Goal> = Vec::new();
    let mut succeeded = false;
    let tac = arg(&stx, 1);
    for goal in goals.iter() {
        if meta(t).get_expr_mvar_assignment(goal.mvar_id()).is_some() {
            continue;
        }
        set_goals(t, List::cons(goal.clone(), List::nil()))?;
        let tac = tac.clone();
        let r = try_catch_restore(
            t,
            move |t| {
                eval_grind_tactic(t, tac)?;
                Ok(Some(get_unsolved_goals(t)?))
            },
            |_, _| Ok(None),
        )?;
        match r {
            Some(gs) => {
                goals_new.extend(gs.iter().cloned());
                succeeded = true;
            }
            None => goals_new.push(goal.clone()),
        }
    }
    if !succeeded {
        return throw_error(
            t,
            m!(
                "Tactic failed on all goals:",
                indent_d(of_syntax(&arg(&stx, 1)))
            ),
        );
    }
    set_goals(t, List::from_vec(goals_new))
}

/// `renameInaccessibles mvarId hs`: the inaccessible names renamed (resetting the cached
/// anchors when any is given).
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.renameInaccessibles", boxed)]
pub fn rename_inaccessibles(t: &mut GrindTacticM<'_>, mvar_id: MVarId, hs: Obj) -> Res<MVarId> {
    let empty = lean_obj::LArray::<Syntax>::from_obj(hs.clone()).len() == 0;
    let mvar_id = crate::tactic::elab::tactic::rename_inaccessibles::exports::rename_inaccessibles(
        term(t),
        mvar_id,
        hs,
    )?;
    if !empty {
        lift_grind_m(t, |g| crate::grind::types_misc2::reset_anchors(g).map(drop))?;
    }
    Ok(mvar_id)
}

/// `withCaseRef arrow body x`: `x` at the reference `mkNullNode #[arrow, body]`.
fn with_case_ref<R>(
    t: &mut GrindTacticM<'_>,
    arrow: &Syntax,
    body: &Syntax,
    x: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<R> {
    let r = mk_null_node(vec![arrow.clone(), body.clone()]);
    with_ref(t, &r, x)
}

/// `evalNext`: `next hs* => seq` on the first unsolved goal, which `seq` must close.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.next",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalNext",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:441"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalNext",
    boxed
)]
pub fn eval_next(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    if !is_of_kind(&stx, NEXT.get()) || num_args(&stx) != 4 {
        return throw_unsupported_syntax();
    }
    let (next_tk, hs, arr, seq) = (arg(&stx, 0), arg(&stx, 1), arg(&stx, 2), arg(&stx, 3));
    let gs = get_unsolved_goals(t)?;
    let (goal, goals) = match gs.view() {
        ListView::Nil => return throw_no_goals_to_be_solved(t),
        ListView::Cons { head, tail } => (head.clone(), tail.clone()),
    };
    let mvar_id = rename_inaccessibles(t, goal.mvar_id().clone(), args(&hs).into_obj())?;
    let goal = goal.with_mvar_id(mvar_id);
    set_goals(t, List::cons(goal.clone(), List::nil()))?;
    crate::tactic::meta::tactic::util::exports::set_tag(
        meta(t),
        goal.mvar_id().clone(),
        Name::anonymous(),
    )?;
    let info_stx = mk_null_node(vec![next_tk, arr.clone()]);
    let tac = arg(&stx, 3);
    with_case_ref(t, &arr, &seq, move |t| {
        close_using_or_admit(t, move |t| {
            with_tactic_info_context(t, &info_stx, move |t| eval_grind_tactic(t, tac))
        })
    })?;
    set_goals(t, goals)
}

/// `evalFirst`: the first of the alternatives that succeeds.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.first",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalFirst",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:509"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalFirst",
    boxed
)]
pub fn eval_first(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    if !is_of_kind(&stx, FIRST.get()) || num_args(&stx) != 2 {
        return throw_unsupported_syntax();
    }
    let s: Vec<Syntax> = args(&arg(&stx, 1)).iter().map(|g| arg(g, 1)).collect();
    eval_first_loop(t, &s, 0)
}

/// `evalFirst.loop s i`.
pub fn eval_first_loop(t: &mut GrindTacticM<'_>, s: &[Syntax], i: usize) -> Res<()> {
    let get = |i: usize| {
        s.get(i)
            .cloned()
            .unwrap_or_else(crate::tactic::syntax::missing)
    };
    if i == s.len().saturating_sub(1) {
        eval_grind_tactic(t, get(i))
    } else {
        or_else(
            t,
            |t| eval_grind_tactic(t, get(i)),
            |t| eval_first_loop(t, s, i + 1),
        )
    }
}

/// The export of `evalFirst.loop`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalFirst.loop",
    boxed
)]
pub fn entry_eval_first_loop(
    t: &mut GrindTacticM<'_>,
    s: &lean_obj::LArray<lean_types::init::prelude::TSyntax>,
    i: Nat,
) -> Res<()> {
    let s: Vec<Syntax> = s
        .iter()
        .map(|x| Syntax::from_obj(x.clone().into_obj()))
        .collect();
    match i.to_small() {
        Some(i) => eval_first_loop(t, &s, i),
        // An index past every alternative: `s[i]!` is `missing`, which evaluates to nothing.
        None => Ok(()),
    }
}

/// `evalFailIfSuccess`: fails when the tactic succeeds.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.failIfSuccess",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalFailIfSuccess",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:519"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalFailIfSuccess",
    boxed
)]
pub fn eval_fail_if_success(t: &mut GrindTacticM<'_>, stx: &Syntax) -> Res<()> {
    let tc = t.inner().ctx().clone().with_err_to_sorry(false);
    with_term_ctx(t, &tc, move |t| {
        without_recover(t, move |t| {
            let tactic = arg(&stx, 1);
            let ok = try_catch_restore(
                t,
                |t| eval_grind_tactic(t, tactic).map(|_| true),
                |_, _| Ok(false),
            )?;
            if ok {
                return throw_error(
                    t,
                    m!(
                        "The tactic provided to `fail_if_success` succeeded but was expected to fail:",
                        indent_d(of_syntax(&arg(&stx, 1)))
                    ),
                );
            }
            Ok(())
        })
    })
}

/// `evalFail`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.fail",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalFail",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:525"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalFail", boxed, red_arg(x0, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn eval_fail(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    let goals = get_goals(t)?;
    let goals_msg = crate::data::vocab::message::message_join_sep(
        List::from_vec(
            goals
                .iter()
                .map(|g| MessageData::of_goal(g.mvar_id().clone()))
                .collect(),
        ),
        m!("\n\n"),
    );
    if !is_of_kind(&stx, FAIL.get()) || num_args(&stx) != 2 {
        return throw_unsupported_syntax();
    }
    let opt = arg(&stx, 1);
    match num_args(&opt) {
        0 => throw_error(t, m!("Failed: `fail` tactic was invoked\n", goals_msg)),
        1 => {
            let msg = arg(&opt, 0);
            let s = slean_init::core_data::init::meta::defs::tsyntax_get_string(
                &lean_types::init::prelude::TSyntax::from_obj(msg.into_obj()),
            );
            // `{msg.getString}`: a `String` interpolated through `stringToMessageData`.
            let s = crate::data::vocab::message_format::string_to_message_data_port(s);
            throw_error(t, m!(s, "\n", goals_msg))
        }
        _ => throw_unsupported_syntax(),
    }
}

/// `evalRenameInaccessibles`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.renameI",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalRenameInaccessibles",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:533"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalRenameInaccessibles",
    boxed
)]
pub fn eval_rename_inaccessibles(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    if !is_of_kind(&stx, RENAME_I.get()) || num_args(&stx) != 2 {
        return throw_unsupported_syntax();
    }
    let hs = args(&arg(&stx, 1));
    let goal = get_main_goal(t)?;
    let mvar_id = rename_inaccessibles(t, goal.mvar_id().clone(), hs.into_obj())?;
    replace_main_goal(t, List::cons(goal.with_mvar_id(mvar_id), List::nil()))
}

/// `evalExposeNames`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.exposeNames",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalExposeNames",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:539"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalExposeNames", boxed, red_arg(x1 borrowed, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn eval_expose_names(t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<()> {
    let goal = get_main_goal(t)?;
    let mvar_id = crate::tactic::meta::tactic::expose_names::exports::expose_names(
        meta(t),
        goal.mvar_id().clone(),
    )?;
    lift_grind_m(t, |g| crate::grind::types_misc2::reset_anchors(g).map(drop))?;
    replace_main_goal(t, List::cons(goal.with_mvar_id(mvar_id), List::nil()))
}

/// `elabMBTC`: model-based theory combination on the main goal, which must propose new splits.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.mbtc",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.elabMBTC",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:554"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.elabMBTC", boxed, red_arg(x1 borrowed, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn elab_mbtc(t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<()> {
    lift_goal_m(t, |g| {
        crate::grind::types_solvers::solvers_check(g)?;
        if crate::grind::handles::get_goal(g)
            .to_goal_state()
            .inconsistent()
        {
            return Ok(());
        }
        let progress = crate::grind::types_solvers::solvers_mbtc(g)?;
        if !progress {
            return crate::grind::handles::throw_error(
                g,
                m!("`mbtc` tactic failed to generate new candidate case-splits."),
            );
        }
        Ok(())
    })
}

name! {
    K_SET_CONFIG = "Lean.Parser.Tactic.Grind.setConfig",
    K_CASE = "Lean.Parser.Tactic.Grind.case",
}

/// `logAnchor c`: term info for the split candidate at the current reference (a constant or free
/// variable as itself, a type through `id sorry`, anything else as a displayable term).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.logAnchor",
    boxed
)]
pub fn log_anchor(
    m: &mut lean_types::monad::TermM<'_>,
    c: &lean_types::lean::meta::tactic::grind::types::SplitInfo,
) -> Res<()> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::expr::ExprView;
    let e = crate::grind::split_info::split_info_get_expr(c);
    let stx = m.inner().inner().ref_();
    let add = |m: &mut lean_types::monad::TermM<'_>, e: Expr, displayable: bool| {
        crate::elab::term::term_elab_m::add_term_info_prime(
            m,
            stx.clone(),
            e,
            lean_types::Option::none(),
            lean_types::Option::none(),
            Name::anonymous(),
            false,
            displayable,
        )
    };
    if matches!(e.view(), ExprView::Fvar { .. } | ExprView::Const { .. }) {
        add(m, e, false)
    } else if crate::meta::infer_type::exports::is_type(m.inner_mut(), e.clone())? {
        let e = crate::meta::sorry::exports::mk_sorry(m.inner_mut(), e, false)?;
        let e = crate::meta::app_builder::exports::mk_id(m.inner_mut(), e)?;
        add(m, e, false)
    } else {
        add(m, e, true)
    }
}

/// `elabSetConfig`: `set_config items in seq`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.setConfig",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.elabSetConfig",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:550"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.elabSetConfig",
    boxed
)]
pub fn elab_set_config(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    let stx = &stx;
    if !is_of_kind(stx, K_SET_CONFIG.get()) || num_args(stx) != 4 {
        return throw_unsupported_syntax();
    }
    let items = args(&arg(stx, 1));
    let seq = arg(stx, 3);
    crate::tactic_meta::grind_elab::config::with_config_items(t, items, move |t| {
        eval_grind_tactic(t, seq)
    })
}

/// `findGrindTag? goals tag`: the goal whose case tag matches `tag` exactly, else as a suffix,
/// else as a prefix (the `case` tactic's heuristic).
pub fn find_grind_tag_q(
    t: &mut GrindTacticM<'_>,
    goals: &List<Goal>,
    tag: &Name,
) -> Res<Option<Goal>> {
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let preds: [fn(&Name, &Name) -> bool; 3] = [
        |a, b| a == b,
        |a, b| crate::data::data::name::is_suffix_of(a, b),
        |a, b| crate::data::data::name::is_prefix_of(a, b),
    ];
    for p in preds {
        for g in goals.iter() {
            let user_name = meta(t).get_mvar_decl(g.mvar_id())?.user_name().clone();
            let n = slean_init::core_data::init::prelude::name_erase_macro_scopes(&user_name);
            if p(tag, &n) {
                return Ok(Some(g.clone()));
            }
        }
    }
    Ok(None)
}

/// `getCaseGoal tag`: the goal `tag` selects (the main goal for `_`) and the other unsolved goals.
pub fn get_case_goal(t: &mut GrindTacticM<'_>, tag: &Syntax) -> Res<(Goal, List<Goal>)> {
    let gs = get_unsolved_goals(t)?;
    // `binderIdent := ident <|> hole`
    let x = arg(tag, 0);
    let g = if crate::tactic::syntax::is_ident(&x) {
        let tag_id = slean_init::core_data::init::prelude::name_erase_macro_scopes(
            &crate::tactic::syntax::get_id(&x),
        );
        match find_grind_tag_q(t, &gs, &tag_id)? {
            Some(g) => g,
            None => return get_case_goal_not_found(t, &gs, &tag_id),
        }
    } else {
        get_main_goal(t)?
    };
    let rest: Vec<Goal> = gs
        .iter()
        .filter(|h| h.mvar_id() != g.mvar_id())
        .cloned()
        .collect();
    Ok((g, List::from_vec(rest)))
}

/// `getCaseGoal.notFound available tag`.
pub fn get_case_goal_not_found<A>(
    t: &mut GrindTacticM<'_>,
    available: &List<Goal>,
    tag: &Name,
) -> Res<A> {
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let mut names: Vec<Name> = Vec::new();
    for g in available.iter() {
        let n = meta(t).get_mvar_decl(g.mvar_id())?.user_name().clone();
        if n != Name::anonymous() && !names.contains(&n) {
            names.push(n);
        }
    }
    let hint = match names.as_slice() {
        [] => m!("There are no cases to select."),
        [name] => m!("The only available case tag is `", of_name(name), "`."),
        names => {
            let parts: Vec<MessageData> = names.iter().map(|n| m!("`", of_name(n), "`")).collect();
            m!(
                "Available tags: ",
                crate::data::vocab::message::message_join_sep(List::from_vec(parts), m!(", "))
            )
        }
    };
    throw_error(t, m!("Case tag `", of_name(tag), "` not found.\n", hint))
}

/// `evalCase`: `case tag hs* | ... => seq`, each selected goal closed by `seq`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.case",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalCase",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:487"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalCase",
    boxed
)]
pub fn eval_case(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    if !is_of_kind(&stx, K_CASE.get()) || num_args(&stx) != 4 {
        return throw_unsupported_syntax();
    }
    let (case_tk, args_stx, arr, seq) = (arg(&stx, 0), arg(&stx, 1), arg(&stx, 2), arg(&stx, 3));
    // `sepBy1(caseArg, " | ")`: the case arguments at even positions.
    for ca in crate::tactic::syntax::sep_args(&args_stx) {
        let (tag, hs) = (arg(&ca, 0), arg(&ca, 1));
        let (goal, goals) = get_case_goal(t, &tag)?;
        let mvar_id = rename_inaccessibles(t, goal.mvar_id().clone(), args(&hs).into_obj())?;
        let goal = goal.with_mvar_id(mvar_id);
        set_goals(t, List::cons(goal.clone(), List::nil()))?;
        crate::tactic::meta::tactic::util::exports::set_tag(
            meta(t),
            goal.mvar_id().clone(),
            Name::anonymous(),
        )?;
        let info_stx = mk_null_node(vec![case_tk.clone(), arr.clone()]);
        let seq2 = seq.clone();
        with_case_ref(t, &arr, &seq, move |t| {
            close_using_or_admit(t, move |t| {
                with_tactic_info_context(t, &info_stx, move |t| eval_grind_tactic(t, seq2))
            })
        })?;
        set_goals(t, goals)?;
    }
    Ok(())
}

/// The export of `findGrindTag?`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.findGrindTag?",
    boxed
)]
pub fn entry_find_grind_tag_q(
    t: &mut GrindTacticM<'_>,
    goals: List<Goal>,
    tag: &Name,
) -> Res<lean_types::Option<Goal>> {
    Ok(match find_grind_tag_q(t, &goals, tag)? {
        Some(g) => lean_types::Option::some(g),
        None => lean_types::Option::none(),
    })
}

/// The export of `getCaseGoal` (the pair as a `Prod`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.getCaseGoal",
    boxed
)]
pub fn entry_get_case_goal(
    t: &mut GrindTacticM<'_>,
    tag: lean_types::init::prelude::TSyntax,
) -> Res<lean_types::Prod<Goal, List<Goal>>> {
    let (g, gs) = get_case_goal(t, &Syntax::from_obj(tag.into_obj()))?;
    Ok(lean_types::Prod::new(g, gs))
}

/// The export of `getCaseGoal.notFound`.
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.getCaseGoal.notFound", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_get_case_goal_not_found(
    t: &mut GrindTacticM<'_>,
    available: List<Goal>,
    tag: Name,
) -> Res<lean_obj::Obj> {
    get_case_goal_not_found(t, &available, &tag)
}

/// `showStateAt ref filter?`: the state of the first goal, or an informational "no grind state".
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.showStateAt",
    boxed
)]
pub fn show_state_at(
    t: &mut GrindTacticM<'_>,
    r: &Syntax,
    filter: lean_types::Option<lean_types::init::prelude::TSyntax>,
) -> Res<()> {
    let goals = get_goals(t)?;
    match goals.iter().next().cloned() {
        Some(goal) => {
            let mvar_id = goal.mvar_id().clone();
            with_ref(t, r, move |t| {
                crate::tactic_meta::grind_elab::runtime::with_mvar_context(t, &mvar_id, move |t| {
                    let filter = crate::tactic_meta::grind_elab::filter::elab_filter(t, filter)?;
                    crate::tactic_meta::grind_elab::show_state::show_state(t, filter, true)
                })
            })
        }
        None => crate::core::rt::log::log_at(
            t,
            r,
            m!("no grind state"),
            lean_types::lean::message::MessageSeverity::Information,
            true,
        ),
    }
}

/// `evalFinish`: `finish items* only? [params,*]?`, the goal closed by `grind`'s search with
/// the configuration items and parameters.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.finish",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalFinish",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:88"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalFinish",
    boxed
)]
pub fn eval_finish(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::lean::elab::tactic::grind::basic::ContextApi;
    crate::tactic_meta::grind_elab::basic::with_main_context(t, move |t| {
        // `(grind| finish $[$configItems]* $[only%$only]? $[[$params?,*]]?)`
        let config_items = args(&arg(&stx, 1));
        let only = num_args(&arg(&stx, 2)) != 0;
        let opt = arg(&stx, 3);
        // `params?.getD {}`, seen as `TSyntaxArray`: the elements at even positions.
        let ps: Vec<Syntax> = if num_args(&opt) == 0 {
            Vec::new()
        } else {
            args(&arg(&opt, 1)).iter().step_by(2).cloned().collect()
        };
        let ps = lean_obj::LArray::from_vec(ps).into_obj();
        crate::tactic_meta::grind_elab::config::with_config_items(t, config_items, move |t| {
            let params = t.ctx().params().clone();
            crate::tactic_meta::grind_elab::param::with_params(t, params, &ps, only, |t| {
                let goal = get_main_goal(t)?;
                let r = lift_grind_m(t, move |g| crate::grind::finish::solve(g, goal))?;
                match r.get().cloned() {
                    Some(goal) => {
                        let params = t.ctx().params().clone();
                        let result = lift_grind_m(t, move |g| {
                            crate::grind::main_run::mk_result(
                                g,
                                &params,
                                lean_types::Option::some(goal),
                            )
                        })?;
                        let msg = crate::grind::main_result::result_to_error_message_data(
                            meta(t),
                            &result,
                            TACTIC_NAME_FINISH.get().clone(),
                        )?;
                        throw_error(t, msg)
                    }
                    None => replace_main_goal(t, List::nil()),
                }
            })
        })
    })
}

name! {
    TACTIC_NAME_FINISH = "finish",
    K_CASES = "Lean.Parser.Tactic.Grind.cases",
    K_CASES_TRACE = "Lean.Parser.Tactic.Grind.casesTrace",
    K_GRIND_REF = "Lean.Parser.Tactic.Grind.grind_ref_",
    K_GRIND_REF_ORD = "Lean.Parser.Tactic.Grind.grind_ref__/__",
    K_ANCHOR = "Lean.Parser.Tactic.anchor",
    K_HEXNUM = "hexnum",
    K_NUM = "num",
    CAT_GRIND = "grind",
}

/// `split? c`: the action splitting on the ready candidate `c`, then introducing and asserting
/// the new hypotheses (one generation up for several cases or a recursive split).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.split?",
    boxed
)]
pub fn split_q(
    g: &mut GrindM<'_>,
    c: lean_types::lean::meta::tactic::grind::types::SplitInfo,
    goal: Goal,
    kna: Obj,
    kp: Obj,
) -> Res<ActionResult> {
    use lean_types::lean::meta::tactic::grind::split::SplitStatusView;
    let c2 = c.clone();
    let (st, goal) = crate::tactic_meta::grind_elab::basic::goal_m_run(g, goal, move |gm| {
        crate::grind::split::entry_check_split_status(gm, c2)
    })?;
    let SplitStatusView::Ready {
        num_cases, is_rec, ..
    } = st.view()
    else {
        let e = crate::grind::split_info::split_info_get_expr(&c);
        return crate::tactic::meta::tactic::util::throw_error(
            g.inner_mut().inner_mut().inner_mut(),
            m!(
                "`cases` tactic failed, case-split is not ready",
                crate::core::rt::message::indent_expr(&e)
            ),
        );
    };
    let (num_cases, is_rec) = (num_cases.clone(), is_rec);
    let generation = crate::grind::goal_types::goal_get_generation(
        &goal,
        &crate::grind::split_info::split_info_get_expr(&c),
    );
    let gen_new = if num_cases > Nat::small(1) || is_rec {
        generation.add(&Nat::small(1))
    } else {
        generation
    };
    // `Action.splitCore c numCases isRec (stopAtFirstFailure := false) (compress := false) >>
    //   Action.intros genNew >> Action.assertAll` (`>>` associates to the right)
    let split_core = action_with(
        vec![c.into_obj(), num_cases.into_obj()],
        move |g, caps, goal, kna, kp| {
            crate::grind::split_core::entry_split_core(
                g,
                lean_types::lean::meta::tactic::grind::types::SplitInfo::cast_ref(&caps[0]).clone(),
                Nat::cast_ref(&caps[1]).clone(),
                is_rec,
                false,
                false,
                lean_types::Option::none(),
                goal,
                &kna,
                kp,
            )
        },
    );
    let rest = intros_assert_all(gen_new);
    crate::grind::action::entry_and_then(g, split_core.into_obj(), rest.into_obj(), goal, kna, kp)
}

/// `evalCases`: `cases #anchor` or `cases #anchor/i`, the `i`-th ready candidate the anchor
/// matches.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.cases",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalCases",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:301"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalCases",
    boxed
)]
pub fn eval_cases(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::types::{GoalStateApi, SplitStateApi};
    let r = arg(&stx, 1);
    let anchor_node = arg(&r, 0);
    let hex = arg(&anchor_node, 1);
    let shape_ok = is_of_kind(&stx, K_CASES.get())
        && is_of_kind(&anchor_node, K_ANCHOR.get())
        && is_of_kind(&hex, K_HEXNUM.get());
    let (anchor, ordinal) = if shape_ok && is_of_kind(&r, K_GRIND_REF.get()) {
        (hex, Nat::small(1))
    } else if shape_ok
        && is_of_kind(&r, K_GRIND_REF_ORD.get())
        && is_of_kind(&arg(&r, 2), K_NUM.get())
    {
        let i = arg(&r, 2);
        let n = slean_init::core_data::init::meta::defs::syntax_to_nat(&i);
        if n == Nat::small(0) {
            return crate::tactic_meta::grind_elab::runtime::throw_error_at(
                t,
                &i,
                m!("invalid anchor ordinal, it must be ≥ 1"),
            );
        }
        (hex, n)
    } else {
        return throw_unsupported_syntax();
    };
    if drain_raw_facts(t)? {
        return Ok(());
    }
    crate::tactic_meta::grind_elab::basic::with_main_context(t, move |t| {
        let anchor_t = lean_types::init::prelude::TSyntax::from_obj(anchor.clone().into_obj());
        let anchor_ref = crate::tactic_meta::grind_elab::anchor::elab_anchor_ref(
            crate::tactic_meta::grind_elab::runtime::core(t),
            &anchor_t,
        )?;
        let ord = ordinal.clone();
        let c = lift_goal_m(t, move |gm| {
            let mut remaining = ord.clone();
            let mut first = None;
            let candidates = crate::grind::handles::get_goal(gm)
                .to_goal_state()
                .split()
                .candidates()
                .clone();
            for c in candidates.iter() {
                let a = crate::grind::anchor::split_info_get_anchor(gm.inner_mut(), c)?;
                if crate::grind::anchor::anchor_ref_matches(&anchor_ref, a) {
                    if first.is_none() {
                        first = Some(c.clone());
                    }
                    let st = crate::grind::split::entry_check_split_status(gm, c.clone())?;
                    if matches!(
                        st.view(),
                        lean_types::lean::meta::tactic::grind::split::SplitStatusView::Ready { .. }
                    ) {
                        remaining = remaining.sub(&Nat::small(1));
                        if remaining == Nat::small(0) {
                            return Ok(Some(c.clone()));
                        }
                    }
                }
            }
            Ok(if ord == Nat::small(1) { first } else { None })
        })?;
        let Some(c) = c else {
            return throw_error(t, m!("`cases` tactic failed, invalid anchor"));
        };
        let goal = get_main_goal(t)?;
        let c2 = c.clone();
        crate::tactic_meta::grind_elab::runtime::with_mvar_context(
            t,
            &goal.mvar_id().clone(),
            move |t| {
                with_ref(t, &anchor, move |t| {
                    log_anchor(crate::tactic_meta::grind_elab::runtime::term(t), &c2)
                })
            },
        )?;
        crate::tactic_meta::grind_elab::basic::lift_action(
            t,
            &action_with(vec![c.into_obj()], |g, caps, goal, kna, kp| {
                let c = lean_types::lean::meta::tactic::grind::types::SplitInfo::cast_ref(&caps[0]);
                split_q(g, c.clone(), goal, kna, kp)
            }),
        )
    })
}

/// `mkCasesSuggestions candidates numDigits`: a `cases #anchor` suggestion per candidate, with
/// an ordinal when an earlier candidate shares the displayed anchor prefix.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.mkCasesSuggestions",
    boxed
)]
pub fn mk_cases_suggestions(
    m: &mut lean_types::monad::MetaM<'_>,
    candidates: &lean_obj::LArray<
        lean_types::lean::meta::tactic::grind::split::SplitCandidateWithAnchor,
    >,
    num_digits: &Nat,
) -> Res<lean_obj::LArray<lean_types::lean::meta::try_this::Suggestion>> {
    use crate::core::rt::trace::TraceM;
    use lean_types::lean::meta::tactic::grind::split::SplitCandidateWithAnchorApi;
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
    };
    // `(64 - 4*numDigits).toUInt64`
    let shift: u64 = {
        let four = num_digits
            .to_small()
            .map(|d| d.saturating_mul(4))
            .unwrap_or(usize::MAX);
        64usize.saturating_sub(four) as u64
    };
    let mut counts: std::collections::HashMap<u64, usize> = std::collections::HashMap::new();
    let mut suggestions = Vec::new();
    for cand in candidates.iter() {
        let anchor = cand.anchor();
        let anchor_stx =
            crate::grind::split_anchor::entry_mk_anchor_syntax(m.inner_mut(), num_digits, anchor)?;
        let anchor_stx = Syntax::from_obj(anchor_stx.into_obj());
        // `anchor >>> shift` (UInt64 shifts are modulo 64)
        let prefix = anchor >> (shift % 64);
        let ordinal = counts.get(&prefix).copied().unwrap_or(0);
        counts.insert(prefix, ordinal + 1);
        let q = crate::tactic_meta::grind_elab::quote::Quote::new(m.inner().ctx());
        let tac = if ordinal == 0 {
            // `(grind| cases $anchorStx:anchor)`
            q.node(
                K_CASES.get(),
                vec![q.atom("cases"), q.node(K_GRIND_REF.get(), vec![anchor_stx])],
            )
        } else {
            // `(grind| cases $anchorStx:anchor/$(quote (ordinal + 1)):num)`
            let num = slean_init::core_data::init::meta::defs::syntax_mk_num_lit(
                lean_obj::LString::new(&(ordinal + 1).to_string()),
                lean_types::init::prelude::SourceInfo::none(),
            );
            q.node(
                K_CASES.get(),
                vec![
                    q.atom("cases"),
                    q.node(
                        K_GRIND_REF_ORD.get(),
                        vec![anchor_stx, q.atom("/"), Syntax::from_obj(num.into_obj())],
                    ),
                ],
            )
        };
        let msg = m.add_message_context(m!(
            of_syntax(&tac),
            " for",
            crate::core::rt::message::indent_expr(cand.e())
        ))?;
        let tac = lean_types::init::prelude::TSyntax::from_obj(tac.into_obj());
        suggestions.push(Suggestion::mk(
            SuggestionText::tsyntax(CAT_GRIND.get().clone(), tac),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::some(msg),
            lean_types::Option::none(),
        ));
    }
    Ok(lean_obj::LArray::from_vec(suggestions))
}

/// `evalCasesTrace`: `cases? filter?`, a `cases` suggestion per split candidate the filter
/// keeps.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.casesTrace",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalCasesTrace",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:361"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalCasesTrace",
    boxed
)]
pub fn eval_cases_trace(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::split::SplitCandidateAnchorsApi;
    if !is_of_kind(&stx, K_CASES_TRACE.get()) {
        return throw_unsupported_syntax();
    }
    // `grindFilter := (colGt grind_filter)?`
    let opt = arg(&arg(&stx, 1), 0);
    let filter_q = if num_args(&opt) == 0 {
        lean_types::Option::none()
    } else {
        lean_types::Option::some(lean_types::init::prelude::TSyntax::from_obj(
            arg(&opt, 0).into_obj(),
        ))
    };
    if drain_raw_facts(t)? {
        return Ok(());
    }
    crate::tactic_meta::grind_elab::basic::with_main_context(t, move |t| {
        let filter = crate::tactic_meta::grind_elab::filter::elab_filter(t, filter_q)?;
        // `filter.eval`
        let eval = Closure::from_monadic_fn_with::<lean_types::monad::GoalFamily>(
            vec![filter.into_obj()],
            1,
            |gm, caps, mut args| {
                let filter =
                    lean_types::lean::meta::tactic::grind::filter::Filter::cast_ref(&caps[0]);
                let e = lean_types::lean::expr::Expr::from_obj(args.remove(0));
                crate::grind::filter::entry_filter_eval(gm, filter.clone(), e)
                    .map(|b| Obj::boxed(b as usize))
                    .map_err(|e| e.into_obj())
            },
        );
        let r = lift_goal_m(t, move |gm| {
            crate::grind::split_anchor::entry_get_split_candidate_anchors(
                gm,
                eval.into_obj(),
                lean_types::Option::none(),
            )
        })?;
        let suggestions = mk_cases_suggestions(meta(t), r.candidates(), r.num_digits())?;
        crate::tactic_meta::meta::tactic::try_this::exports::add_suggestions(
            crate::tactic_meta::grind_elab::runtime::core(t),
            stx.clone(),
            suggestions,
            lean_types::Option::none(),
            lean_obj::LString::new("Try these:"),
            &lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::lean::meta::hint::DiffGranularity::from_repr(4),
            crate::lean_globals::lean::message::NIL.get().clone(),
        )
        .map(drop)
    })
}

name! {
    K_INSTANTIATE = "Lean.Parser.Tactic.Grind.instantiate",
    K_THM = "Lean.Parser.Tactic.Grind.thm",
    K_THM_NS = "Lean.Parser.Tactic.Grind.thmNs",
    K_GRIND_LEMMA = "Lean.Parser.Tactic.grindLemma",
    K_GRIND_LEMMA_MIN = "Lean.Parser.Tactic.grindLemmaMin",
}

type EMatchTheorem = lean_types::lean::meta::tactic::grind::extension::EMatchTheorem;

/// `evalInstantiate`: `instantiate only? approx? [thms,*]?`, the given theorems (or every active
/// one) instantiated on the main goal.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.instantiate",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalInstantiate",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:154"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalInstantiate",
    boxed
)]
pub fn eval_instantiate(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    crate::tactic_meta::grind_elab::basic::with_main_context(t, move |t| {
        if !is_of_kind(&stx, K_INSTANTIATE.get()) {
            return throw_unsupported_syntax();
        }
        let goal = get_main_goal(t)?;
        let only = !crate::tactic_meta::grind_elab::runtime::stx_is_none(&arg(&stx, 1));
        let mut thms: Vec<EMatchTheorem> = if only {
            crate::grind::types_misc2::entry_goal_get_active_match_eq_theorems(
                crate::tactic_meta::grind_elab::runtime::core(t),
                goal.clone(),
            )?
            .iter()
            .cloned()
            .collect()
        } else {
            Vec::new()
        };
        let refs = arg(&stx, 3);
        if !crate::tactic_meta::grind_elab::runtime::stx_is_none(&refs) {
            for thm_ref in args(&arg(&refs, 1)).iter().step_by(2) {
                let inner = arg(thm_ref, 0);
                let is_thm = is_of_kind(thm_ref, K_THM.get());
                if is_thm
                    && is_of_kind(&inner, K_THM_NS.get())
                    && crate::tactic::syntax::is_ident(&arg(&inner, 1))
                {
                    let ns = crate::tactic::syntax::get_id(&arg(&inner, 1));
                    let ext = crate::lean_globals::lean::meta::tactic::grind::attr::GRIND_EXT
                        .get()
                        .clone();
                    let scoped =
                        crate::grind::e_match_theorem::extension_get_e_match_theorems_for_namespace(
                            crate::tactic_meta::grind_elab::runtime::core(t),
                            &ext,
                            &ns,
                        )?;
                    thms.extend(scoped.iter().cloned());
                } else if is_thm
                    && is_of_kind(&inner, K_ANCHOR.get())
                    && is_of_kind(&arg(&inner, 1), K_HEXNUM.get())
                {
                    let anchor = arg(&inner, 1);
                    let r = with_ref(t, thm_ref, |t| {
                        eval_instantiate_elab_local_e_match_theorem(t, anchor)
                    })?;
                    thms.extend(r.iter().cloned());
                } else if is_thm
                    && is_of_kind(&inner, K_GRIND_LEMMA.get())
                    && crate::tactic::syntax::is_ident(&arg(&inner, 1))
                {
                    let md = optional(&arg(&inner, 0));
                    let id = arg(&inner, 1);
                    let r = with_ref(t, thm_ref, |t| eval_instantiate_elab_thm(t, md, id, false))?;
                    thms.extend(r.iter().cloned());
                } else if is_thm
                    && is_of_kind(&inner, K_GRIND_LEMMA_MIN.get())
                    && crate::tactic::syntax::is_ident(&arg(&inner, 2))
                {
                    let md = optional(&arg(&inner, 1));
                    let id = arg(&inner, 2);
                    let r = with_ref(t, thm_ref, |t| eval_instantiate_elab_thm(t, md, id, true))?;
                    thms.extend(r.iter().cloned());
                } else {
                    return crate::tactic_meta::grind_elab::runtime::throw_error_at(
                        t,
                        thm_ref,
                        m!("unexpected theorem reference"),
                    );
                }
            }
        }
        ematch_thms(t, only, lean_obj::LArray::from_vec(thms))
    })
}

/// The element of an optional (`null`) node, if any.
fn optional(stx: &Syntax) -> Option<Syntax> {
    if crate::tactic_meta::grind_elab::runtime::stx_is_none(stx) {
        None
    } else {
        Some(arg(stx, 0))
    }
}

/// `evalInstantiate.collectThms anchorRef thms`: the theorems whose type's anchor `anchorRef`
/// matches pushed onto `acc`, each matching type's anchor term reported once.
pub fn eval_instantiate_collect_thms(
    t: &mut GrindTacticM<'_>,
    anchor_ref: &lean_types::lean::meta::tactic::grind::types::AnchorRef,
    thms: &Obj,
    acc: &mut Vec<EMatchTheorem>,
) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::extension::EMatchTheoremApi;
    use slean_rt::containers::PersistentArrayExt;
    let thms =
        lean_types::lean::data::persistent_array::PersistentArray::<EMatchTheorem>::cast_ref(thms);
    let mut found: Vec<Expr> = Vec::new();
    let thms: Vec<EMatchTheorem> = thms.foldl(Vec::new(), |mut acc, x| {
        acc.push(x.clone());
        acc
    });
    for thm in thms {
        let ty = meta(t).infer_type(thm.proof().clone())?;
        let ty2 = ty.clone();
        let anchor = lift_grind_m(t, move |g| crate::grind::anchor::get_anchor(g, ty2))?;
        if crate::grind::anchor::anchor_ref_matches(anchor_ref, anchor) {
            if !found
                .iter()
                .any(|f| slean_leanobj::expr_eq::expr_eqv(f, &ty))
            {
                log_theorem_anchor(term(t), thm.proof().clone())?;
                found.push(ty);
            }
            acc.push(thm);
        }
    }
    Ok(())
}

/// `evalInstantiate.elabLocalEMatchTheorem anchor`: the goal's local theorems the anchor denotes.
pub fn eval_instantiate_elab_local_e_match_theorem(
    t: &mut GrindTacticM<'_>,
    anchor: Syntax,
) -> Res<lean_obj::LArray<EMatchTheorem>> {
    use lean_types::lean::meta::tactic::grind::types::EMatchStateApi;
    let a = anchor.clone();
    with_ref(t, &anchor, move |t| {
        let anchor_ref = crate::tactic_meta::grind_elab::anchor::elab_anchor_ref(
            crate::tactic_meta::grind_elab::runtime::core(t),
            &lean_types::init::prelude::TSyntax::from_obj(a.into_obj()),
        )?;
        let goal = get_main_goal(t)?;
        let em = goal.to_goal_state().ematch().clone();
        let mut thms = Vec::new();
        eval_instantiate_collect_thms(t, &anchor_ref, em.thms(), &mut thms)?;
        eval_instantiate_collect_thms(t, &anchor_ref, em.new_thms(), &mut thms)?;
        if thms.is_empty() {
            return throw_error(t, m!("no local theorems"));
        }
        Ok(lean_obj::LArray::from_vec(thms))
    })
}

/// `evalInstantiate.elabEMatchTheorem declName kind minIndexable`: the declaration's E-matching
/// theorems (equation theorems for a definition).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalInstantiate.elabEMatchTheorem",
    boxed
)]
pub fn eval_instantiate_elab_e_match_theorem(
    t: &mut GrindTacticM<'_>,
    decl_name: Name,
    kind: lean_types::lean::meta::tactic::grind::extension::EMatchTheoremKind,
    min_indexable: bool,
) -> Res<lean_obj::LArray<EMatchTheorem>> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::environment::{AsyncConstantInfoApi, ConstantKind};
    use lean_types::lean::meta::tactic::grind::extension::{
        EMatchTheoremKind, EMatchTheoremKindApi, EMatchTheoremKindView,
    };
    use lean_types::lean::meta::tactic::grind::main::ParamsApi;
    let params = t.ctx().params().clone();
    let env = crate::tactic_meta::grind_elab::runtime::core(t).env();
    let info = match crate::env::environment::find_async_q(env, decl_name.clone(), false)
        .get()
        .cloned()
    {
        Some(info) => info,
        None => return crate::meta::imports::throw_unknown_constant(meta(t), decl_name),
    };
    let of_const_name =
        |n: &Name| crate::data::vocab::message_format::of_const_name_port(n.clone(), false);
    match info.kind() {
        ConstantKind::Thm | ConstantKind::Axiom | ConstantKind::Ctor => match kind.view() {
            EMatchTheoremKindView::EqBoth { r#gen } => {
                crate::tactic_meta::grind_elab::param::ensure_no_min_indexable(
                    meta(t),
                    min_indexable,
                )?;
                let thm1 = crate::grind::emt_eq::mk_ematch_theorem_for_decl(
                    meta(t),
                    decl_name.clone(),
                    EMatchTheoremKind::eq_lhs(r#gen),
                    params.sym_prios().clone(),
                    false,
                    false,
                )?;
                let thm2 = crate::grind::emt_eq::mk_ematch_theorem_for_decl(
                    meta(t),
                    decl_name,
                    EMatchTheoremKind::eq_rhs(r#gen),
                    params.sym_prios().clone(),
                    false,
                    false,
                )?;
                Ok(lean_obj::LArray::from_vec(vec![thm1, thm2]))
            }
            v => {
                if matches!(
                    v,
                    EMatchTheoremKindView::EqLhs { .. } | EMatchTheoremKindView::EqRhs { .. }
                ) {
                    crate::tactic_meta::grind_elab::param::ensure_no_min_indexable(
                        meta(t),
                        min_indexable,
                    )?;
                }
                let thm = crate::grind::emt_eq::mk_ematch_theorem_for_decl(
                    meta(t),
                    decl_name,
                    kind.clone(),
                    params.sym_prios().clone(),
                    false,
                    min_indexable,
                )?;
                Ok(lean_obj::LArray::from_vec(vec![thm]))
            }
        },
        ConstantKind::Defn => {
            let env = crate::tactic_meta::grind_elab::runtime::core(t).env();
            if (crate::env::reducibility_attrs::get_reducibility_status_core_ex(
                env,
                decl_name.clone(),
            ) as u8)
                == 0
            {
                return throw_error(
                    t,
                    m!(
                        "`",
                        of_const_name(&decl_name),
                        "` is a reducible definition, `grind` automatically unfolds them"
                    ),
                );
            }
            let is_eq_lhs = matches!(kind.view(), EMatchTheoremKindView::EqLhs { .. });
            let is_default = matches!(kind.view(), EMatchTheoremKindView::Default { .. });
            if !is_eq_lhs && !is_default {
                return throw_error(
                    t,
                    m!(
                        "invalid `grind` parameter, `",
                        of_const_name(&decl_name),
                        "` is a definition, the only acceptable (and redundant) modifier is '='"
                    ),
                );
            }
            crate::tactic_meta::grind_elab::param::ensure_no_min_indexable(meta(t), min_indexable)?;
            match crate::grind::emt_eq::mk_ematch_eq_theorems_for_def_q(
                meta(t),
                decl_name.clone(),
                false,
            )?
            .get()
            .cloned()
            {
                Some(thms) => Ok(thms),
                None => throw_error(
                    t,
                    m!(
                        "failed to generate equation theorems for `",
                        of_const_name(&decl_name),
                        "`"
                    ),
                ),
            }
        }
        _ => throw_error(
            t,
            m!(
                "invalid `grind` parameter, `",
                of_const_name(&decl_name),
                "` is not a theorem, definition, or inductive type"
            ),
        ),
    }
}

/// `evalInstantiate.elabThm mod? id minIndexable`.
pub fn eval_instantiate_elab_thm(
    t: &mut GrindTacticM<'_>,
    md: Option<Syntax>,
    id: Syntax,
    min_indexable: bool,
) -> Res<lean_obj::LArray<EMatchTheorem>> {
    use lean_types::lean::meta::tactic::grind::attr::{AttrKind, AttrKindApi, AttrKindView};
    use lean_types::lean::meta::tactic::grind::extension::{
        EMatchTheoremApi, EMatchTheoremKind, EMatchTheoremKindApi, EMatchTheoremKindView,
    };
    use lean_types::lean::meta::tactic::grind::main::ParamsApi;
    use lean_types::lean::meta::tactic::grind::theorems::{Origin, OriginApi};
    use lean_types::lean::meta::tactic::grind::types::EMatchStateApi;
    let id_stx = id.clone();
    let decl_name = crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
        crate::tactic_meta::grind_elab::runtime::core(t),
        id,
        lean_types::Option::none(),
    )?;
    crate::tactic_meta::grind_elab::param::check_deprecated_at_unless_defn(
        meta(t),
        &id_stx,
        &decl_name,
    )?;
    let kind = match md {
        Some(md) => crate::grind::attr::entry_get_attr_kind_core(
            crate::tactic_meta::grind_elab::runtime::core(t),
            md,
        )?,
        None => AttrKind::infer(),
    };
    let of_const_name =
        |n: &Name| crate::data::vocab::message_format::of_const_name_port(n.clone(), false);
    match kind.view() {
        AttrKindView::Ematch { k } if matches!(k.view(), EMatchTheoremKindView::User) => {
            crate::tactic_meta::grind_elab::param::ensure_no_min_indexable(meta(t), min_indexable)?;
            let params = t.ctx().params().clone();
            let thms: Vec<EMatchTheorem> =
                crate::tactic_meta::grind_elab::param::extension_state_array_find(
                    params.extensions(),
                    &Origin::decl(decl_name.clone()),
                )
                .iter()
                .filter(|thm| matches!(thm.kind().view(), EMatchTheoremKindView::User))
                .cloned()
                .collect();
            if thms.is_empty() {
                return throw_error(
                    t,
                    m!(
                        "invalid use of `usr` modifier, `",
                        of_const_name(&decl_name),
                        "` does not have patterns specified with the command `grind_pattern`"
                    ),
                );
            }
            Ok(lean_obj::LArray::from_vec(thms))
        }
        AttrKindView::Ematch { k } => {
            let k = k.clone();
            eval_instantiate_elab_e_match_theorem(t, decl_name, k, min_indexable)
        }
        AttrKindView::Infer => {
            let goal = get_main_goal(t)?;
            let em = goal.to_goal_state().ematch().clone();
            // Registered theorems are reused only if they match the requested `!` modifier.
            let thms: Vec<EMatchTheorem> = lean_obj::retype::<_, lean_types::List<EMatchTheorem>>(
                crate::grind::theorems::array_find(
                    lean_obj::Value::as_obj(em.thm_map()),
                    &Origin::decl(decl_name.clone()),
                ),
            )
            .iter()
            .filter(|thm| thm.min_indexable() == min_indexable)
            .cloned()
            .collect();
            if thms.is_empty() {
                eval_instantiate_elab_e_match_theorem(
                    t,
                    decl_name,
                    EMatchTheoremKind::default(false),
                    min_indexable,
                )
            } else {
                Ok(lean_obj::LArray::from_vec(thms))
            }
        }
        _ => throw_error(t, m!("invalid modifier")),
    }
}

/// The export of `evalInstantiate.elabThm`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalInstantiate.elabThm",
    boxed
)]
pub fn entry_eval_instantiate_elab_thm(
    t: &mut GrindTacticM<'_>,
    md: lean_types::Option<lean_types::init::prelude::TSyntax>,
    id: lean_types::init::prelude::TSyntax,
    min_indexable: bool,
) -> Res<lean_obj::LArray<EMatchTheorem>> {
    let md = md.get().map(|s| Syntax::from_obj(s.clone().into_obj()));
    eval_instantiate_elab_thm(t, md, Syntax::from_obj(id.into_obj()), min_indexable)
}

/// The export of `evalInstantiate.elabLocalEMatchTheorem`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalInstantiate.elabLocalEMatchTheorem",
    boxed
)]
pub fn entry_eval_instantiate_elab_local_e_match_theorem(
    t: &mut GrindTacticM<'_>,
    anchor: &lean_types::init::prelude::TSyntax,
) -> Res<lean_obj::LArray<EMatchTheorem>> {
    eval_instantiate_elab_local_e_match_theorem(t, Syntax::from_obj(anchor.clone().into_obj()))
}

/// `elabSetOption`: `set_option opt val in tac`, `tac` run under the new options (the option's
/// deprecation checked at its name).
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.setOption",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.elabSetOption",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:545"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.elabSetOption",
    boxed
)]
pub fn elab_set_option(t: &mut GrindTacticM<'_>, stx: &Syntax) -> Res<()> {
    let (options, decl) = crate::elab::set_option::elab_set_option(
        &mut crate::tactic_meta::grind_elab::runtime::InfoHandle(t),
        &arg(stx, 1),
        &arg(stx, 3),
    )?;
    let id = arg(stx, 1);
    let name = slean_init::core_data::init::prelude::name_erase_macro_scopes(
        &crate::tactic::syntax::get_id(&id),
    );
    with_ref(t, &id, |t| {
        crate::elab::set_option::check_deprecated_option(
            &mut crate::tactic_meta::grind_elab::runtime::InfoHandle(t),
            &name,
            &decl,
        )
    })?;
    let tac = arg(stx, 5);
    crate::tactic_meta::grind_elab::runtime::with_options(
        t,
        move |_| options,
        move |t| eval_grind_tactic(t, tac),
    )
}

name! {
    K_NESTED_TACTIC_CORE = "Lean.Parser.Tactic.Grind.nestedTacticCore",
    K_TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq",
}

/// `evalNestedTactic`: `tactic => seq`, the main goal closed by an ordinary tactic block (or
/// admitted, with the error logged), with the grind tactic's error recovery.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.nestedTacticCore",
    decl = "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalNestedTactic",
    lean_src = "Lean/Elab/Tactic/Grind/BuiltinTactic.lean:500"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalNestedTactic",
    boxed
)]
pub fn eval_nested_tactic(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::lean::elab::tactic::basic::ContextApi as TContextApi;
    let tk = arg(&stx, 0);
    let arr = arg(&stx, 1);
    let seq = arg(&stx, 2);
    if !is_of_kind(&stx, K_NESTED_TACTIC_CORE.get()) || !is_of_kind(&seq, K_TACTIC_SEQ.get()) {
        return throw_unsupported_syntax();
    }
    let goal = get_main_goal(t)?;
    let recover = t.ctx().to_context().recover();
    // `withRecover` encloses `closeUsingOrAdmit`, which admits the goal on failure only when
    // recovery is enabled; `Tactic.run` alone starts with recovery enabled.
    let x = Closure::from_monadic_fn_with::<lean_types::monad::TacticFamily>(
        vec![tk.into_obj(), arr.into_obj(), seq.into_obj()],
        0,
        move |tac, caps, _| {
            // `Tactic.withRecover recover`
            let ctx = tac.ctx().clone().with_recover(recover);
            let mut tac = tac.rebind(&ctx);
            let (arr2, seq2) = (
                Syntax::from_obj(caps[1].clone()),
                Syntax::from_obj(caps[2].clone()),
            );
            let inner = Closure::from_monadic_fn_with::<lean_types::monad::TacticFamily>(
                caps.to_vec(),
                0,
                move |tac, caps, _| {
                    let body = Closure::from_monadic_fn_with::<lean_types::monad::TacticFamily>(
                        caps.to_vec(),
                        0,
                        move |tac, caps, _| {
                            let k = Closure::from_monadic_fn_with::<lean_types::monad::TacticFamily>(
                                vec![caps[2].clone()],
                                0,
                                move |tac, caps, _| {
                                    crate::tactic::elab::tactic::basic::exports::eval_tactic_obj(
                                        tac,
                                        Syntax::from_obj(caps[0].clone()),
                                    )
                                    .map_err(|e| e.into_obj())
                                },
                            );
                            let (tk, arr) = (
                                Syntax::from_obj(caps[0].clone()),
                                Syntax::from_obj(caps[1].clone()),
                            );
                            crate::tactic::elab::tactic::basic::exports::with_tactic_info_context(
                                tac,
                                mk_null_node(vec![tk, arr]),
                                k.into_obj(),
                            )
                            .map_err(|e| e.into_obj())
                        },
                    );
                    crate::tactic::elab::tactic::basic::exports::close_using_or_admit(
                        tac,
                        body.into_obj(),
                    )
                    .map(|()| lean_obj::Obj::boxed(0))
                    .map_err(|e| e.into_obj())
                },
            );
            // `withCaseRef arr seq`: `withRef (mkNullNode #[arr, seq])`.
            crate::tactic::elab::tactic::basic::with_ref(
                &mut tac,
                &mk_null_node(vec![arr2, seq2]),
                |tac| inner.call(tac, vec![]),
            )
        },
    );
    crate::tactic::elab::tactic::basic::exports::tactic_run(
        term(t),
        goal.mvar_id().clone(),
        x.into_obj(),
    )?;
    replace_main_goal(t, List::nil())
}
