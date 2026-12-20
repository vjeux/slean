//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Action.lean`: the actions grind's search
//! runs at every step (`terminalAction`, `solverAction`, the `mbtc` action) and their helpers
//! (`saveStateIfTracing`, `closeWith`, `concatTactic`, with `src/Lean/Meta/Tactic/Grind/Types.lean`'s `Grind.saveState` and
//! `GoalM.run`). The continuations and the solvers' checks are Lean closures; `checkSeqAt`
//! (which replays a tactic script) stays Lean's.
//!
//! Safe code over the `GrindM` / `GoalM` handles and lean-types views; entries from export!.

use crate::grind::handles::Res;
use crate::meta::basic::MetaOps;
use lean_obj::closure::Closure;
use lean_obj::monad::{MonadHandle, StateLayer};
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::{Syntax, SyntaxApi, TSyntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::meta::tactic::grind::check_result::CheckResult;
use lean_types::lean::meta::tactic::grind::types::{
    ActionResult, ActionResultView, Goal, GoalApi, GoalStateApi, SavedState, SavedStateApi,
};
use lean_types::monad::{GoalM, GrindM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

crate::name! {
    MBTC_KIND = "Lean.Parser.Tactic.Grind.mbtc",
}

fn grind_meta<'b, 'a>(m: &'b mut GrindM<'a>) -> &'b mut MetaM<'a> {
    m.inner_mut().inner_mut().inner_mut()
}

fn tracing(m: &mut GrindM<'_>) -> Res<bool> {
    use lean_types::init::grind::config::ConfigApi;
    Ok(crate::grind::grind_m::get_config(m)?.trace())
}

fn call_k(m: &mut GrindM<'_>, k: &Obj, goal: Goal) -> Res<ActionResult> {
    let r = Closure::cast_ref(k)
        .call(m, vec![goal.into_obj()])
        .map_err(Exception::from_obj)?;
    Ok(ActionResult::from_obj(r))
}

fn call_mk(m: &mut GrindM<'_>, mk: &Obj) -> Res<TSyntax> {
    let r = Closure::cast_ref(mk)
        .call(m, Vec::new())
        .map_err(Exception::from_obj)?;
    Ok(TSyntax::from_obj(r))
}

fn inconsistent(goal: &Goal) -> bool {
    goal.to_goal_state().inconsistent()
}

/// `GoalM.run goal x`: `x` under the goal's local context, with its final goal.
pub fn goal_m_run<R>(
    m: &mut GrindM<'_>,
    goal: Goal,
    x: impl FnOnce(&mut GoalM<'_>) -> Res<R>,
) -> Res<(R, Goal)> {
    let id = goal.mvar_id().clone();
    let ctx = grind_meta(m).with_mvar_context(&id, |mm| Ok(mm.ctx().clone()))?;
    let mut m2 = m.map_inner(|gctx| gctx.map_inner(|sym| sym.map_inner(|meta| meta.rebind(&ctx))));
    let (r, g) = StateLayer::run(goal, m2.reborrow(), |sl| {
        let mut g = sl.reborrow();
        x(&mut g)
    });
    Ok((r?, g))
}

/// `Grind.saveState`: the meta state and the grind state.
#[lean_obj::lean_export("Lean.Meta.Grind.saveState", boxed, red_arg(x2 borrowed, x6 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn save_state(m: &mut GrindM<'_>) -> Res<SavedState> {
    let meta = crate::meta::basic_state::exports::save_state(grind_meta(m))?;
    let grind = m.inner().with_state(|s| s.clone());
    Ok(SavedState::mk(meta, grind))
}

/// `saveStateIfTracing`: the saved state when tracing (`Config.trace`).
pub fn save_state_if_tracing(m: &mut GrindM<'_>) -> Res<Option<SavedState>> {
    if tracing(m)? {
        Ok(Some(save_state(m)?))
    } else {
        Ok(None)
    }
}

/// `closeWith mk`: `.closed [← mk]` when tracing, else `.closed []`.
pub fn close_with(m: &mut GrindM<'_>, mk: &Obj) -> Res<ActionResult> {
    if tracing(m)? {
        let tac = call_mk(m, mk)?;
        Ok(ActionResult::closed(List::from_vec(vec![tac])))
    } else {
        Ok(ActionResult::closed(List::nil()))
    }
}

/// `concatTactic r mk`: `mk`'s tactic in front of a closed result's script when tracing.
pub fn concat_tactic(m: &mut GrindM<'_>, r: ActionResult, mk: &Obj) -> Res<ActionResult> {
    if tracing(m)? {
        if let ActionResultView::Closed { seq } = r.view() {
            let seq = seq.clone();
            let tac = call_mk(m, mk)?;
            return Ok(ActionResult::closed(List::cons(tac, seq)));
        }
    }
    Ok(r)
}

/// `recordIfNeeded s? goal r mkTac`: when `r` closed the goal with `seq`, `mkTac` joins the script
/// only if `seq` cannot close `goal` from the saved state `s?` without it (an unnecessary step may
/// fail to replay once non-chronological backtracking prunes the `cases` step that enabled it).
fn record_if_needed(
    m: &mut GrindM<'_>,
    saved: &Option<SavedState>,
    goal: Goal,
    r: ActionResult,
    mk_tac: impl FnOnce(&mut GrindM<'_>) -> Res<TSyntax>,
) -> Res<ActionResult> {
    if let ActionResultView::Closed { seq } = r.view() {
        let seq = seq.clone();
        if check_seq_at(m, saved, goal, seq.clone())? {
            Ok(r)
        } else {
            let tac = mk_tac(m)?;
            Ok(ActionResult::closed(List::cons(tac, seq)))
        }
    } else {
        Ok(r)
    }
}

/// `terminalAction check mkTac goal kna kp`: `check` run on the goal; `mkTac` is in the script
/// when it closed the goal, or when it made progress the rest of the script needs
/// (`recordIfNeeded`).
pub fn terminal_action(
    m: &mut GrindM<'_>,
    check: &Obj,
    mk_tac: &Obj,
    goal: Goal,
    kna: &Obj,
    kp: &Obj,
) -> Res<ActionResult> {
    let saved = save_state_if_tracing(m)?;
    let goal0 = goal.clone();
    let (progress, goal2) = goal_m_run(m, goal, |g| {
        let r = Closure::cast_ref(check)
            .call(g, Vec::new())
            .map_err(Exception::from_obj)?;
        Ok(lean_types::Boxed::<bool>::cast_ref(&r).get())
    })?;
    if progress {
        if inconsistent(&goal2) {
            close_with(m, mk_tac)
        } else if tracing(m)? {
            let r = call_k(m, kp, goal2)?;
            record_if_needed(m, &saved, goal0, r, |m| call_mk(m, mk_tac))
        } else {
            call_k(m, kp, goal2)
        }
    } else {
        call_k(m, kna, goal2)
    }
}

fn check_result_of(n: u8) -> CheckResult {
    match n {
        0 => CheckResult::None,
        1 => CheckResult::Progress,
        2 => CheckResult::Propagated,
        _ => CheckResult::Closed,
    }
}

/// `checkSeqAt s? goal seq`: whether the script `seq` closes `goal` from the saved state `s?`
/// (`true` without one), run with tracing off under `withoutModifyingState`; a failure (other than
/// an interrupt or a runtime exception) is `false`.
pub fn check_seq_at(
    m: &mut GrindM<'_>,
    saved: &Option<SavedState>,
    goal: Goal,
    seq: List<TSyntax>,
) -> Res<bool> {
    use lean_types::init::grind::config::ConfigApi;
    use lean_types::lean::meta::tactic::grind::types::ContextApi as GrindContextApi;
    let Some(s) = saved else {
        return Ok(true);
    };
    let s0 = save_state(m)?;
    let r = (|| -> Res<bool> {
        saved_state_restore(m, s)?;
        let tac = mk_grind_paren(m.inner_mut().inner_mut().inner_mut().inner_mut(), seq);
        let ctx = m.inner().ctx().clone();
        let cfg = ctx.config().clone().with_trace(false);
        let ctx = ctx.with_config(cfg);
        let mut m2 = m.map_inner(|gctx| gctx.rebind(&ctx));
        match eval_tactic(&mut m2, goal, tac) {
            Ok(subgoals) => Ok(subgoals.is_nil()),
            Err(ex) => {
                if crate::env::exception::is_interrupt(&ex)
                    || crate::env::core_m::is_runtime(ex.clone())
                {
                    Err(ex)
                } else {
                    Ok(false)
                }
            }
        }
    })();
    saved_state_restore(m, &s0)?;
    r
}

/// `checkSeqAt`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.checkSeqAt", boxed)]
pub fn entry_check_seq_at(
    m: &mut GrindM<'_>,
    saved: LOption<SavedState>,
    goal: Goal,
    seq: List<TSyntax>,
) -> Res<bool> {
    check_seq_at(m, &saved.get().cloned(), goal, seq)
}

/// `solverAction check mkTac goal kna kp`: a satellite solver's step; when it only propagated, the
/// propagation is processed, and when tracing, `mkTac` joins the script only if the script does
/// not close the goal without it.
pub fn solver_action(
    m: &mut GrindM<'_>,
    check: &Obj,
    mk_tac: &Obj,
    goal: Goal,
    kna: &Obj,
    kp: &Obj,
) -> Res<ActionResult> {
    let saved = save_state_if_tracing(m)?;
    let (result, goal2) = goal_m_run(m, goal.clone(), |g| {
        let r = Closure::cast_ref(check)
            .call(g, Vec::new())
            .map_err(Exception::from_obj)?;
        Ok(check_result_of(lean_types::Boxed::<u8>::cast_ref(&r).get()))
    })?;
    match result {
        CheckResult::None => call_k(m, kna, goal2),
        CheckResult::Progress | CheckResult::Propagated => {
            let ((), goal3) = goal_m_run(m, goal2, crate::grind::core::process_to_do)?;
            if inconsistent(&goal3) {
                close_with(m, mk_tac)
            } else if tracing(m)? {
                // The progress may be used by later steps even if no fact was propagated.
                let r = call_k(m, kp, goal3)?;
                record_if_needed(m, &saved, goal, r, |m| call_mk(m, mk_tac))
            } else {
                call_k(m, kp, goal3)
            }
        }
        CheckResult::Closed => close_with(m, mk_tac),
    }
}

/// `` `(grind| mbtc) ``, built as the quotation elaborates.
fn mbtc_syntax(m: &mut GrindM<'_>) -> TSyntax {
    let core = m.inner_mut().inner_mut().inner_mut().inner_mut();
    let r = crate::core::rt::core_m::CoreOps::ref_(core);
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
    let atom = Syntax::atom(info.clone(), lean_obj::LString::new("mbtc"));
    TSyntax::from_obj(
        Syntax::node(
            info,
            MBTC_KIND.get().clone(),
            lean_obj::LArray::from_vec(vec![atom]),
        )
        .into_obj(),
    )
}

/// `Action.mbtc goal kna kp`: model-based theory combination; when tracing, `mbtc` joins the
/// script only if the script does not close the goal without it.
pub fn mbtc(m: &mut GrindM<'_>, goal: Goal, kna: &Obj, kp: &Obj) -> Res<ActionResult> {
    let saved = save_state_if_tracing(m)?;
    let (progress, goal2) = goal_m_run(m, goal.clone(), crate::grind::types_solvers::solvers_mbtc)?;
    if !progress {
        return call_k(m, kna, goal2);
    }
    if !tracing(m)? {
        return call_k(m, kp, goal2);
    }
    let r = call_k(m, kp, goal2)?;
    record_if_needed(m, &saved, goal, r, |m| Ok(mbtc_syntax(m)))
}

// C entry signatures (the closures owned, as the compiled code passes them).

/// `saveStateIfTracing`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.saveStateIfTracing", boxed, red_arg(x1 borrowed, x2 borrowed, x6 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn entry_save_state_if_tracing(m: &mut GrindM<'_>) -> Res<LOption<SavedState>> {
    Ok(LOption::from_option(save_state_if_tracing(m)?))
}

/// `closeWith`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.closeWith", boxed)]
pub fn entry_close_with(m: &mut GrindM<'_>, mk: Obj) -> Res<ActionResult> {
    close_with(m, &mk)
}

/// `concatTactic`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.concatTactic", boxed)]
pub fn entry_concat_tactic(m: &mut GrindM<'_>, r: ActionResult, mk: Obj) -> Res<ActionResult> {
    concat_tactic(m, r, &mk)
}

/// `terminalAction`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.terminalAction", boxed)]
pub fn entry_terminal_action(
    m: &mut GrindM<'_>,
    check: Obj,
    mk_tac: Obj,
    goal: Goal,
    kna: Obj,
    kp: Obj,
) -> Res<ActionResult> {
    terminal_action(m, &check, &mk_tac, goal, &kna, &kp)
}

/// `solverAction`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.solverAction", boxed)]
pub fn entry_solver_action(
    m: &mut GrindM<'_>,
    check: Obj,
    mk_tac: Obj,
    goal: Goal,
    kna: Obj,
    kp: Obj,
) -> Res<ActionResult> {
    solver_action(m, &check, &mk_tac, goal, &kna, &kp)
}

/// `Action.mbtc`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.mbtc", boxed)]
pub fn entry_mbtc(m: &mut GrindM<'_>, goal: Goal, kna: Obj, kp: Obj) -> Res<ActionResult> {
    mbtc(m, goal, &kna, &kp)
}

// The tactic-script builders (`mkGrindStep`, `mkGrindSeq`, `mkGrindNext`, `mkGrindParen`): plain
// nodes, and quotations built as they elaborate (kinds and atoms from the compiled closed
// constants; atoms at `SourceInfo.fromRef ref false`).

crate::name! {
    K_NULL = "null",
    K_GRIND_STEP = "Lean.Parser.Tactic.Grind.grindStep",
    K_GRIND_SEQ = "Lean.Parser.Tactic.Grind.grindSeq",
    K_GRIND_SEQ1 = "Lean.Parser.Tactic.Grind.grindSeq1Indented",
    K_DONE = "Lean.Parser.Tactic.Grind.done",
    K_SKIP = "Lean.Parser.Tactic.Grind.skip",
    K_PAREN = "Lean.Parser.Tactic.Grind.paren",
    K_GRIND_NS = "Lean.Parser.Tactic.Grind",
}

fn k_next() -> lean_types::init::prelude::Name {
    // `Lean.Parser.Tactic.Grind.«grind·_»`
    lean_types::init::prelude::Name::str(
        K_GRIND_NS.get().clone(),
        lean_obj::LString::new("grind·_"),
    )
}

fn plain(kind: &lean_types::init::prelude::Name, args: Vec<Syntax>) -> Syntax {
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi};
    Syntax::node(
        SourceInfo::none(),
        kind.clone(),
        lean_obj::LArray::from_vec(args),
    )
}

/// `mkGrindStep t`.
pub fn mk_grind_step(t: &TSyntax) -> Syntax {
    plain(
        K_GRIND_STEP.get(),
        vec![
            Syntax::from_obj(t.obj().clone()),
            plain(K_NULL.get(), Vec::new()),
        ],
    )
}

/// `mkGrindSeq s`: the steps of `s`, separated by empty null nodes.
pub fn mk_grind_seq(s: &List<TSyntax>) -> Syntax {
    let mut items = Vec::new();
    for (i, t) in s.iter().enumerate() {
        if i > 0 {
            items.push(plain(K_NULL.get(), Vec::new()));
        }
        items.push(mk_grind_step(t));
    }
    plain(
        K_GRIND_SEQ.get(),
        vec![plain(K_GRIND_SEQ1.get(), vec![plain(K_NULL.get(), items)])],
    )
}

fn core_ref_info(m: &mut lean_types::monad::CoreM<'_>) -> lean_types::init::prelude::SourceInfo {
    let r = crate::core::rt::core_m::CoreOps::ref_(m);
    slean_init::core_data::init::prelude::source_info_from_ref(&r, false)
}

fn quoted(
    info: &lean_types::init::prelude::SourceInfo,
    kind: &lean_types::init::prelude::Name,
    args: Vec<Syntax>,
) -> TSyntax {
    TSyntax::from_obj(
        Syntax::node(info.clone(), kind.clone(), lean_obj::LArray::from_vec(args)).into_obj(),
    )
}

fn atom(info: &lean_types::init::prelude::SourceInfo, s: &str) -> Syntax {
    Syntax::atom(info.clone(), lean_obj::LString::new(s))
}

/// `mkGrindNext s`: `· t₁ … tₙ` (`· done` for an empty `s`).
pub fn mk_grind_next(m: &mut lean_types::monad::CoreM<'_>, s: List<TSyntax>) -> TSyntax {
    let s = if s.is_nil() {
        let info = core_ref_info(m);
        List::from_vec(vec![quoted(&info, K_DONE.get(), vec![atom(&info, "done")])])
    } else {
        s
    };
    let seq = mk_grind_seq(&s);
    let info = core_ref_info(m);
    quoted(&info, &k_next(), vec![atom(&info, "·"), seq])
}

/// `mkGrindParen s` (private): `(t₁ … tₙ)` (`(skip)` for an empty `s`).
pub fn mk_grind_paren(m: &mut lean_types::monad::CoreM<'_>, s: List<TSyntax>) -> TSyntax {
    let s = if s.is_nil() {
        let info = core_ref_info(m);
        List::from_vec(vec![quoted(&info, K_SKIP.get(), vec![atom(&info, "skip")])])
    } else {
        s
    };
    let seq = mk_grind_seq(&s);
    let info = core_ref_info(m);
    quoted(
        &info,
        K_PAREN.get(),
        vec![atom(&info, "("), seq, atom(&info, ")")],
    )
}

/// `Action.group goal kna kp`: when tracing, a closed script becomes the single `· …` step; an
/// empty script stays empty (the goal was closed without any tactic: the user never sees it).
pub fn group(m: &mut GrindM<'_>, goal: Goal, kp: &Obj) -> Res<ActionResult> {
    let r = call_k(m, kp, goal)?;
    if !tracing(m)? {
        return Ok(r);
    }
    if let ActionResultView::Closed { seq } = r.view() {
        let seq = seq.clone();
        if seq.is_nil() {
            return Ok(r);
        }
        let core = m.inner_mut().inner_mut().inner_mut().inner_mut();
        let next = mk_grind_next(core, seq);
        return Ok(ActionResult::closed(List::from_vec(vec![next])));
    }
    Ok(r)
}

/// `mkGrindStep`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.mkGrindStep")]
pub fn entry_mk_grind_step(t: TSyntax) -> Syntax {
    mk_grind_step(&t)
}

/// `mkGrindSeq`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.mkGrindSeq")]
pub fn entry_mk_grind_seq(s: List<TSyntax>) -> Syntax {
    mk_grind_seq(&s)
}

/// `mkGrindNext`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.mkGrindNext", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn entry_mk_grind_next(m: &mut lean_types::monad::CoreM<'_>, s: List<TSyntax>) -> Res<TSyntax> {
    Ok(mk_grind_next(m, s))
}

/// `mkGrindParen`'s C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Action.0.Lean.Meta.Grind.Action.mkGrindParen", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn entry_mk_grind_paren(
    m: &mut lean_types::monad::CoreM<'_>,
    s: List<TSyntax>,
) -> Res<TSyntax> {
    Ok(mk_grind_paren(m, s))
}

/// `Action.group`'s C entry signature (`kna` unused).
#[lean_obj::lean_export("Lean.Meta.Grind.Action.group", boxed, red_arg(x0, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_group(m: &mut GrindM<'_>, goal: Goal, _kna: &Obj, kp: Obj) -> Res<ActionResult> {
    group(m, goal, &kp)
}

crate::name! {
    K_NEXT = "Lean.Parser.Tactic.Grind.next",
}

fn arg(s: &Syntax, i: usize) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(s, &lean_obj::Nat::small(i))
}

fn of_kind(s: &Syntax, k: &lean_types::init::prelude::Name) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(s.clone(), k)
}

fn null_n(s: &Syntax, n: usize) -> bool {
    slean_init::core_data::init::prelude::syntax_matches_null(s.clone(), &lean_obj::Nat::small(n))
}

/// `TGrindStep.getTactic step`: the step's tactic (`$tac:grind $[| $_]?`), else an empty null
/// node (the compiled match's checks).
pub fn grind_step_get_tactic(step: &Syntax) -> TSyntax {
    let null = || TSyntax::from_obj(plain(K_NULL.get(), Vec::new()).into_obj());
    if !of_kind(step, K_GRIND_STEP.get()) {
        return null();
    }
    let tac = TSyntax::from_obj(arg(step, 0).into_obj());
    let opt = arg(step, 1);
    if slean_init::core_data::init::meta::defs::syntax_is_none(&opt) {
        return tac;
    }
    if !null_n(&opt, 2) || !null_n(&arg(&opt, 1), 1) {
        return null();
    }
    tac
}

/// The steps of `next => $seq;*` / `· $seq;*` (`seq` the `grindSeq` argument), when it has that
/// shape: `TSepArray.getElems` keeps the even positions.
fn grouped_steps(seq_stx: &Syntax) -> Option<Vec<TSyntax>> {
    if !of_kind(seq_stx, K_GRIND_SEQ.get()) {
        return None;
    }
    let inner = arg(seq_stx, 0);
    if !of_kind(&inner, K_GRIND_SEQ1.get()) {
        return None;
    }
    let args = slean_init::core_data::init::prelude::syntax_get_args(&arg(&inner, 0));
    Some(args.iter().step_by(2).map(grind_step_get_tactic).collect())
}

/// `Action.ungroup goal kna kp`: when tracing, a closed script that is a single `next => …` or
/// `· …` step is replaced by its steps.
pub fn ungroup(m: &mut GrindM<'_>, goal: Goal, kp: &Obj) -> Res<ActionResult> {
    let r = call_k(m, kp, goal)?;
    if !tracing(m)? {
        return Ok(r);
    }
    let ActionResultView::Closed { seq } = r.view() else {
        return Ok(r);
    };
    let tacs: Vec<TSyntax> = seq.iter().cloned().collect();
    if tacs.len() != 1 {
        return Ok(r);
    }
    let head = Syntax::from_obj(tacs[0].obj().clone());
    let steps = if of_kind(&head, K_NEXT.get()) {
        if !null_n(&arg(&head, 1), 0) {
            return Ok(r);
        }
        grouped_steps(&arg(&head, 3))
    } else if of_kind(&head, &k_next()) {
        grouped_steps(&arg(&head, 1))
    } else {
        None
    };
    match steps {
        Some(steps) => Ok(ActionResult::closed(List::from_vec(steps))),
        None => Ok(r),
    }
}

/// `TGrindStep.getTactic`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.TGrindStep.getTactic")]
pub fn entry_grind_step_get_tactic(step: TSyntax) -> TSyntax {
    grind_step_get_tactic(&Syntax::from_obj(step.into_obj()))
}

/// `Action.ungroup`'s C entry signature (`kna` unused).
#[lean_obj::lean_export("Lean.Meta.Grind.Action.ungroup", boxed, red_arg(x0, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_ungroup(m: &mut GrindM<'_>, goal: Goal, _kna: &Obj, kp: Obj) -> Res<ActionResult> {
    ungroup(m, goal, &kp)
}

/// `Action.skip goal kna kp`: `kp goal`.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.skip", boxed, red_arg(x0, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_skip(m: &mut GrindM<'_>, goal: Goal, _kna: &Obj, kp: Obj) -> Res<ActionResult> {
    call_k(m, &kp, goal)
}

/// `Action.done goal kna kp`: `.closed []` when the goal is inconsistent, else `kna goal`.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.done", boxed, red_arg(x0, x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_done(m: &mut GrindM<'_>, goal: Goal, kna: Obj, _kp: &Obj) -> Res<ActionResult> {
    if inconsistent(&goal) {
        Ok(ActionResult::closed(List::nil()))
    } else {
        call_k(m, &kna, goal)
    }
}

/// `Action.notApplicable goal kna kp` (`Types.lean`): `kna goal`.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.notApplicable", boxed, red_arg(x0, x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_not_applicable(
    m: &mut GrindM<'_>,
    goal: Goal,
    kna: Obj,
    _kp: &Obj,
) -> Res<ActionResult> {
    call_k(m, &kna, goal)
}

/// `Action.skipIfNA x goal kna kp`: `x goal kp kp`.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.skipIfNA", boxed, red_arg(x0, x1, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_skip_if_na(
    m: &mut GrindM<'_>,
    x: Obj,
    goal: Goal,
    _kna: &Obj,
    kp: Obj,
) -> Res<ActionResult> {
    let r = Closure::cast_ref(&x)
        .call(m, vec![goal.into_obj(), kp.clone(), kp])
        .map_err(Exception::from_obj)?;
    Ok(ActionResult::from_obj(r))
}

/// A Lean continuation `fun goal => body caps goal` in `GrindM` over the captured Lean values
/// `caps` (the closure's own fixed arguments, spec 003 FR13).
pub(crate) fn cont(
    caps: Vec<Obj>,
    body: impl Fn(&mut GrindM<'_>, &[Obj], Goal) -> Res<ActionResult> + Send + Sync + 'static,
) -> Obj {
    use lean_types::monad::GrindFamily;
    Closure::from_monadic_fn_with::<GrindFamily>(caps, 1, move |m, caps, args| {
        let g = Goal::from_obj(args[0].clone());
        body(m, caps, g)
            .map(|r| r.into_obj())
            .map_err(|e| e.into_obj())
    })
    .into_obj()
}

fn run_action(m: &mut GrindM<'_>, x: &Obj, goal: Goal, kna: Obj, kp: Obj) -> Res<ActionResult> {
    let r = Closure::cast_ref(x)
        .call(m, vec![goal.into_obj(), kna, kp])
        .map_err(Exception::from_obj)?;
    Ok(ActionResult::from_obj(r))
}

/// `Action.andThen x y goal kna kp`: `x goal kna fun goal' => y goal' kp kp`.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.andThen", boxed)]
pub fn entry_and_then(
    m: &mut GrindM<'_>,
    x: Obj,
    y: Obj,
    goal: Goal,
    kna: Obj,
    kp: Obj,
) -> Res<ActionResult> {
    let k = cont(vec![y, kp], |m, c, g| {
        run_action(m, &c[0], g, c[1].clone(), c[1].clone())
    });
    run_action(m, &x, goal, kna, k)
}

/// `Action.orElse x y goal kna kp`: `x goal (fun goal => y goal kna kp) kp`.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.orElse", boxed)]
pub fn entry_or_else(
    m: &mut GrindM<'_>,
    x: Obj,
    y: Obj,
    goal: Goal,
    kna: Obj,
    kp: Obj,
) -> Res<ActionResult> {
    let k = cont(vec![y, kna, kp.clone()], |m, c, g| {
        run_action(m, &c[0], g, c[1].clone(), c[2].clone())
    });
    run_action(m, &x, goal, k, kp)
}

/// `Action.andAlso x y goal kna kp` (`Types.lean`): `x goal (fun goal => y goal kna kp)
/// (fun goal => y goal kp kp)`.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.andAlso", boxed)]
pub fn entry_and_also(
    m: &mut GrindM<'_>,
    x: Obj,
    y: Obj,
    goal: Goal,
    kna: Obj,
    kp: Obj,
) -> Res<ActionResult> {
    let k_na = cont(vec![y.clone(), kna, kp.clone()], |m, c, g| {
        run_action(m, &c[0], g, c[1].clone(), c[2].clone())
    });
    let k_p = cont(vec![y, kp], |m, c, g| {
        run_action(m, &c[0], g, c[1].clone(), c[1].clone())
    });
    run_action(m, &x, goal, k_na, k_p)
}

/// `Action.loop n x goal kna kp`: `x` repeated up to `n` times while it applies; a heartbeat or
/// recursion-depth exception (caught as `tryCatchRuntimeEx` does) is reported and leaves the goal
/// stuck.
pub fn action_loop(m: &mut GrindM<'_>, n: Nat, x: Obj, goal: Goal, kp: Obj) -> Res<ActionResult> {
    let r = if n == Nat::small(0) {
        call_k(m, &kp, goal.clone())
    } else {
        let n1 = n.sub(&Nat::small(1));
        let k = cont(vec![n1.into_obj(), x.clone(), kp.clone()], |m, c, g| {
            action_loop(
                m,
                Nat::cast_ref(&c[0]).clone(),
                c[1].clone(),
                g,
                c[2].clone(),
            )
        });
        run_action(m, &x, goal.clone(), kp, k)
    };
    match r {
        Ok(r) => Ok(r),
        Err(ex) => {
            if crate::env::core_m::is_max_heartbeat(ex.clone())
                || crate::env::exception::is_max_rec_depth(ex.clone())
            {
                let msg = crate::env::exception::to_message_data(ex);
                let sym = m.inner_mut().inner_mut();
                crate::sym::sym_m::report_issue_if_verbose(sym, msg)?;
                Ok(ActionResult::stuck(List::from_vec(vec![goal])))
            } else {
                Err(ex)
            }
        }
    }
}

/// `Action.loop`'s C entry signature (`kna` unused).
#[lean_obj::lean_export("Lean.Meta.Grind.Action.loop", boxed, red_arg(x0 borrowed, x1, x2, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
pub fn entry_loop(
    m: &mut GrindM<'_>,
    n: &Nat,
    x: Obj,
    goal: Goal,
    _kna: &Obj,
    kp: Obj,
) -> Res<ActionResult> {
    action_loop(m, n.clone(), x, goal, kp)
}

crate::name! {
    K_SORRY = "Lean.Parser.Tactic.Grind.sorry",
}

/// `Action.run goal a`: `a` on the goal, both continuations closing an inconsistent goal, else
/// (tracing with `useSorry`) admitting it as `sorry`, else leaving it stuck.
pub fn action_run(m: &mut GrindM<'_>, goal: Goal, a: &Obj) -> Res<ActionResult> {
    let k = cont(Vec::new(), |m, _, goal| {
        use lean_types::init::grind::config::ConfigApi;
        if inconsistent(&goal) {
            return Ok(ActionResult::closed(List::nil()));
        }
        let cfg = crate::grind::grind_m::get_config(m)?;
        if cfg.trace() && cfg.use_sorry() {
            crate::meta::tactic_util::exports::admit(grind_meta(m), goal.mvar_id().clone(), true)?;
            let core = m.inner_mut().inner_mut().inner_mut().inner_mut();
            let info = core_ref_info(core);
            let tac = quoted(&info, K_SORRY.get(), vec![atom(&info, "sorry")]);
            return Ok(ActionResult::closed(List::from_vec(vec![tac])));
        }
        Ok(ActionResult::stuck(List::from_vec(vec![goal])))
    });
    run_action(m, a, goal, k.clone(), k)
}

/// `Action.run`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.run", boxed)]
pub fn entry_run(m: &mut GrindM<'_>, goal: Goal, a: Obj) -> Res<ActionResult> {
    let a = &a;
    action_run(m, goal, a)
}

use crate::grind::intro::huge_number;

/// A Lean `Action` (`goal kna kp`) built from a Rust function over the captured Lean values
/// `caps` (the closure's own fixed arguments, spec 003 FR13).
fn action_of(
    caps: Vec<Obj>,
    f: impl Fn(&mut GrindM<'_>, &[Obj], Goal, &Obj, &Obj) -> Res<ActionResult> + Send + Sync + 'static,
) -> Obj {
    use lean_types::monad::GrindFamily;
    Closure::from_monadic_fn_with::<GrindFamily>(caps, 3, move |m, caps, args| {
        let g = Goal::from_obj(args[0].clone());
        f(m, caps, g, &args[1], &args[2])
            .map(|r| r.into_obj())
            .map_err(|e| e.into_obj())
    })
    .into_obj()
}

/// `Action.intros generation goal kna kp` (`Intro.lean`): `ungroup >> (intro generation).loop
/// hugeNumber >> group`.
pub fn intros(
    m: &mut GrindM<'_>,
    generation: &Nat,
    goal: Goal,
    kna: &Obj,
    kp: &Obj,
) -> Res<ActionResult> {
    let intro = action_of(vec![generation.clone().into_obj()], |m, c, g, kna, kp| {
        crate::grind::intro::action_intro(m, Nat::cast_ref(&c[0]), g, kna, kp)
    });
    let k_group = cont(vec![kp.clone()], |m, c, g| group(m, g, &c[0]));
    let after_ungroup = cont(vec![intro, k_group], |m, c, g| {
        action_loop(m, huge_number(), c[0].clone(), g, c[1].clone())
    });
    let _ = kna;
    ungroup(m, goal, &after_ungroup)
}

/// `Action.assertAll goal kna kp` (`Intro.lean`): `assertNext.loop hugeNumber`.
pub fn assert_all(m: &mut GrindM<'_>, goal: Goal, kp: &Obj) -> Res<ActionResult> {
    let next = action_of(Vec::new(), |m, _, g, kna, kp| {
        crate::grind::intro::assert_next(m, g, kna, kp)
    });
    action_loop(m, huge_number(), next, goal, kp.clone())
}

/// `Action.intros`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.intros", boxed)]
pub fn entry_intros(
    m: &mut GrindM<'_>,
    generation: Nat,
    goal: Goal,
    kna: Obj,
    kp: Obj,
) -> Res<ActionResult> {
    let kna = &kna;
    let generation = &generation;
    intros(m, generation, goal, kna, &kp)
}

/// `Action.assertAll`'s C entry signature (`kna` unused).
#[lean_obj::lean_export("Lean.Meta.Grind.Action.assertAll", boxed, red_arg(x0, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_assert_all(m: &mut GrindM<'_>, goal: Goal, _kna: &Obj, kp: Obj) -> Res<ActionResult> {
    assert_all(m, goal, &kp)
}

/// `SavedState.restore b` (`Types.lean`): the meta state restored and the grind state set back.
pub fn saved_state_restore(m: &mut GrindM<'_>, b: &SavedState) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::types::SavedStateApi;
    crate::meta::basic_state::exports::saved_state_restore(grind_meta(m), b.meta().clone())?;
    m.inner_mut().state().set(b.grind().clone());
    Ok(())
}

/// `SavedState.restore`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.SavedState.restore", boxed, red_arg(x0, x3 borrowed, x7 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_saved_state_restore(m: &mut GrindM<'_>, b: SavedState) -> Res<()> {
    let b = &b;
    saved_state_restore(m, b)
}

/// `ActionResult.toMessageData r`: `closed [tactics]` or `stuck [goals]`.
pub fn action_result_to_message_data(r: &ActionResult) -> lean_types::lean::message::MessageData {
    use lean_types::lean::message::{MessageData, MessageDataApi};
    use lean_types::lean::meta::tactic::grind::types::ActionResultView;
    match r.view() {
        ActionResultView::Closed { seq } => {
            let ms: Vec<MessageData> = seq
                .iter()
                .map(|t| {
                    crate::data::vocab::message_format::of_syntax(
                        lean_types::init::prelude::Syntax::from_obj(t.clone().into_obj()),
                    )
                })
                .collect();
            crate::m!(
                "closed ",
                crate::core::rt::message::of_list(List::from_vec(ms))
            )
        }
        ActionResultView::Stuck { gs } => {
            let ms: Vec<MessageData> = gs
                .iter()
                .map(|g| MessageData::of_goal(g.mvar_id().clone()))
                .collect();
            crate::m!(
                "stuck ",
                crate::core::rt::message::of_list(List::from_vec(ms))
            )
        }
        _ => crate::m!(""),
    }
}

/// `ActionResult.toMessageData`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.ActionResult.toMessageData")]
pub fn entry_action_result_to_message_data(
    r: ActionResult,
) -> lean_types::lean::message::MessageData {
    let r = &r;
    action_result_to_message_data(r)
}

/// `Action.loopRef n x goal kna kp`: `x` repeated up to `n` times while it applies (`loop`
/// without its runtime-exception handler).
pub fn action_loop_ref(
    m: &mut GrindM<'_>,
    n: Nat,
    x: Obj,
    goal: Goal,
    kp: Obj,
) -> Res<ActionResult> {
    if n == Nat::small(0) {
        return call_k(m, &kp, goal);
    }
    let n1 = n.sub(&Nat::small(1));
    let k = cont(vec![n1.into_obj(), x.clone(), kp.clone()], |m, c, g| {
        action_loop_ref(
            m,
            Nat::cast_ref(&c[0]).clone(),
            c[1].clone(),
            g,
            c[2].clone(),
        )
    });
    run_action(m, &x, goal, kp, k)
}

/// `Action.loopRef`'s C entry signature (`kna` unused).
#[lean_obj::lean_export("Lean.Meta.Grind.Action.loopRef", boxed, red_arg(x0 borrowed, x1, x2, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
pub fn entry_loop_ref(
    m: &mut GrindM<'_>,
    n: &Nat,
    x: Obj,
    goal: Goal,
    _kna: &Obj,
    kp: Obj,
) -> Res<ActionResult> {
    action_loop_ref(m, n.clone(), x, goal, kp)
}

/// `evalTactic goal stx` (`Types.lean`): the `evalTactic` method on the goal.
#[lean_obj::lean_export("Lean.Meta.Grind.evalTactic", boxed)]
pub fn eval_tactic(m: &mut GrindM<'_>, goal: Goal, stx: TSyntax) -> Res<List<Goal>> {
    use lean_types::lean::meta::tactic::grind::types::MethodsApi;
    let f = m.ctx().eval_tactic().clone();
    let r = Closure::cast_ref(&f)
        .call(m, vec![goal.into_obj(), stx.into_obj()])
        .map_err(Exception::from_obj)?;
    Ok(List::from_obj(r))
}

fn call_goal_m(g: &mut GoalM<'_>, x: &Obj) -> Res<Obj> {
    Closure::cast_ref(x)
        .call(g, vec![])
        .map_err(Exception::from_obj)
}

/// `GoalM.runCore goal x` (`Types.lean`): `x` run with `goal` as its state (no local context
/// switch).
#[lean_obj::lean_export("Lean.Meta.Grind.GoalM.runCore", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_goal_m_run_core(
    m: &mut GrindM<'_>,
    goal: Goal,
    x: Obj,
) -> Res<lean_types::Prod<Obj, Goal>> {
    let (r, g) = StateLayer::run(goal, m.reborrow(), |sl| {
        let mut g = sl.reborrow();
        call_goal_m(&mut g, &x)
    });
    Ok(<lean_types::Prod<Obj, Goal> as lean_types::ProdApi<
        Obj,
        Goal,
    >>::new(r?, g))
}

/// `GoalM.run goal x` (`Types.lean`): `x` run in `goal`'s local context with `goal` as its state.
#[lean_obj::lean_export("Lean.Meta.Grind.GoalM.run", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_goal_m_run(
    m: &mut GrindM<'_>,
    goal: Goal,
    x: Obj,
) -> Res<lean_types::Prod<Obj, Goal>> {
    let (r, g) = goal_m_run(m, goal, |g| call_goal_m(g, &x))?;
    Ok(<lean_types::Prod<Obj, Goal> as lean_types::ProdApi<
        Obj,
        Goal,
    >>::new(r, g))
}

/// `GoalM.run' goal x` (`Types.lean`): the goal after running `x` in its local context.
#[lean_obj::lean_export("Lean.Meta.Grind.GoalM.run'", boxed)]
pub fn entry_goal_m_run_prime(m: &mut GrindM<'_>, goal: Goal, x: Obj) -> Res<Goal> {
    Ok(goal_m_run(m, goal, |g| call_goal_m(g, &x))?.1)
}

/// `getMethodsRef` (`Types.lean`): GrindM's `Methods` reader as a `MethodsRef`.
#[lean_obj::lean_export("Lean.Meta.Grind.getMethodsRef", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_methods_ref(m: &mut GrindM<'_>) -> Res<Obj> {
    Ok(m.ctx().clone().into_obj())
}

/// `getMethods` (`Types.lean`): GrindM's `Methods` reader.
#[lean_obj::lean_export("Lean.Meta.Grind.getMethods", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_methods(
    m: &mut GrindM<'_>,
) -> Res<lean_types::lean::meta::tactic::grind::types::Methods> {
    Ok(m.ctx().clone())
}

/// `EvalTactic.skip goal stx` (`Types.lean`): `[goal]`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.EvalTactic.skip",
    boxed,
    red_arg(x0, void),
    red_arg_boxed
)]
pub fn eval_tactic_skip(_m: &mut GrindM<'_>, goal: Goal, _stx: &TSyntax) -> Res<List<Goal>> {
    Ok(List::from_vec(vec![goal]))
}

/// `instAndThen`'s lambda (`Action.lean`): `fun x y => Action.andThen x (y ())`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Action.instAndThen._lam_0",
    via = "Lean.Meta.Grind.GrindM",
    boxed
)]
pub fn entry_inst_and_then_lam(
    m: &mut GrindM<'_>,
    x: Obj,
    y: Obj,
    goal: Obj,
    kna: Obj,
    kp: Obj,
) -> Res<Obj> {
    let y2 = Closure::cast_ref(&y).apply1(Obj::boxed(0));
    Ok(entry_and_then(m, x, y2, Goal::from_obj(goal), kna, kp)?.into_obj())
}

/// `instOrElse`'s lambda (`Action.lean`): `fun x y => Action.orElse x (y ())`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Action.instOrElse._lam_0",
    via = "Lean.Meta.Grind.GrindM",
    boxed
)]
pub fn entry_inst_or_else_lam(
    m: &mut GrindM<'_>,
    x: Obj,
    y: Obj,
    goal: Obj,
    kna: Obj,
    kp: Obj,
) -> Res<Obj> {
    let y2 = Closure::cast_ref(&y).apply1(Obj::boxed(0));
    Ok(entry_or_else(m, x, y2, Goal::from_obj(goal), kna, kp)?.into_obj())
}

mod inst_imports {
    lean_obj::import! {
        /// `instAndThen`'s lambda as compiled Lean holds it.
        pub pap fn inst_and_then_lam() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Action_instAndThen___lam__0___boxed" / 15;
        /// `instOrElse`'s lambda as compiled Lean holds it.
        pub pap fn inst_or_else_lam() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Action_instOrElse___lam__0___boxed" / 15;
        /// `ActionResult.toMessageData` as a closure.
        pub pap fn action_result_to_message_data() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_ActionResult_toMessageData" / 1;
    }
}

/// `Action.instAndThen` (`instance : AndThen Action`, a one-field class: its closure), built
/// once.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Action.instAndThen",
    module = "Lean.Meta.Tactic.Grind.Action"
)]
pub fn inst_and_then() -> Obj {
    static V: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| inst_imports::inst_and_then_lam().into_obj());
    V.get().clone()
}

/// `Action.instOrElse` (`instance : OrElse Action`), built once.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Action.instOrElse",
    module = "Lean.Meta.Tactic.Grind.Action"
)]
pub fn inst_or_else() -> Obj {
    static V: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| inst_imports::inst_or_else_lam().into_obj());
    V.get().clone()
}

/// `instToMessageDataActionResult` (`⟨ActionResult.toMessageData⟩`), built once.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instToMessageDataActionResult",
    module = "Lean.Meta.Tactic.Grind.Action"
)]
pub fn inst_to_message_data_action_result() -> Obj {
    static V: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| inst_imports::action_result_to_message_data().into_obj());
    V.get().clone()
}

/// `instMonadBacktrackSavedStateGrindM`'s lambda (`Types.lean`): `fun s => s.restore`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instMonadBacktrackSavedStateGrindM._lam_0",
    via = "Lean.Meta.Grind.GrindM",
    boxed
)]
pub fn entry_inst_monad_backtrack_lam(m: &mut GrindM<'_>, s: Obj) -> Res<Obj> {
    saved_state_restore(m, SavedState::cast_ref(&s))?;
    Ok(Obj::boxed(0))
}

mod backtrack_paps {
    lean_obj::import! {
        pub pap fn save_state() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_saveState___boxed" / 10;
        pub pap fn restore_lam() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instMonadBacktrackSavedStateGrindM___lam__0___boxed" / 11;
    }
}

/// `instMonadBacktrackSavedStateGrindM`: `{ saveState := Grind.saveState, restoreState s :=
/// s.restore }`, built once.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instMonadBacktrackSavedStateGrindM",
    module = "Lean.Meta.Tactic.Grind.Types"
)]
pub fn inst_monad_backtrack_saved_state_grind_m() -> Obj {
    static V: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                backtrack_paps::save_state().into_obj(),
                backtrack_paps::restore_lam().into_obj(),
            ],
            0,
        )
        .finish()
    });
    V.get().clone()
}

mod inhabited_paps {
    lean_obj::import! {
        pub pap fn not_applicable() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Action_notApplicable___boxed" / 13;
        pub pap fn anchor_ref_to_string() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_AnchorRef_toString___boxed" / 1;
    }
}

/// `instInhabitedAction` (`Types.lean`: `default := Action.notApplicable`, a one-field class),
/// built once.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instInhabitedAction",
    module = "Lean.Meta.Tactic.Grind.Types"
)]
pub fn inst_inhabited_action() -> Obj {
    static V: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| inhabited_paps::not_applicable().into_obj());
    V.get().clone()
}

/// `instToStringAnchorRef` (`Types.lean`: `⟨AnchorRef.toString⟩`), built once.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instToStringAnchorRef",
    module = "Lean.Meta.Tactic.Grind.Types"
)]
pub fn inst_to_string_anchor_ref() -> Obj {
    static V: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| inhabited_paps::anchor_ref_to_string().into_obj());
    V.get().clone()
}

/// `Action.checkTactic warnOnly goal _ kp`: a script that closes the goal is replayed from the
/// saved state; one that fails is reported (a warning under `warnOnly`, else an error).
#[lean_obj::lean_export("Lean.Meta.Grind.Action.checkTactic", boxed, red_arg(x0, x1, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn check_tactic(
    m: &mut GrindM<'_>,
    warn_only: bool,
    goal: Goal,
    _kna: &Obj,
    kp: Obj,
) -> Res<ActionResult> {
    let saved = save_state_if_tracing(m)?;
    let r = call_k(m, &kp, goal.clone())?;
    if let ActionResultView::Closed { seq } = r.view() {
        let seq = seq.clone();
        if !check_seq_at(m, &saved, goal.clone(), seq.clone())? {
            use lean_types::lean::meta::tactic::grind::types::GoalApi;
            let core = m.inner_mut().inner_mut().inner_mut().inner_mut();
            let next = mk_grind_next(core, seq);
            let msg = crate::m!(
                "generated tactic cannot close the goal",
                crate::core::rt::message::indent_d(crate::core::rt::message::of_syntax(
                    &lean_types::init::prelude::Syntax::from_obj(next.into_obj())
                )),
                "\nInitial goal\n",
                lean_types::lean::message::MessageData::of_goal(goal.mvar_id().clone())
            );
            let meta_m: &mut lean_types::monad::MetaM<'_> = m.inner_mut().inner_mut().inner_mut();
            if warn_only {
                crate::core::rt::log::log_warning(meta_m, msg)?;
            } else {
                use crate::core::rt::trace::TraceM;
                let r = crate::core::rt::core_m::CoreOps::ref_(meta_m.inner());
                let msg = meta_m.add_message_context(msg)?;
                return Err(lean_types::lean::exception::Exception::error(r, msg));
            }
        }
    }
    Ok(r)
}

pub mod relevance_consts {
    use lean_obj::Value as _;
    use lean_types::derive::Inhabited as _;
    lean_obj::lean_const! {
        #[lean_obj::lean_export("Lean.Meta.Grind.Relevance.instInhabitedSkippedFact.default", module = "Lean.Meta.Tactic.Grind.Types")]
        pub c_inst_inhabited_skipped_fact_default "Lean.Meta.Grind.Relevance.instInhabitedSkippedFact.default" = {
            lean_types::lean::meta::tactic::grind::types::SkippedFact::default_value().into_obj()
        }
    }
    lean_obj::lean_const! {
        #[lean_obj::lean_export("Lean.Meta.Grind.Relevance.instInhabitedSkippedFact", module = "Lean.Meta.Tactic.Grind.Types")]
        pub c_inst_inhabited_skipped_fact "Lean.Meta.Grind.Relevance.instInhabitedSkippedFact" = {
            c_inst_inhabited_skipped_fact_default()
        }
    }
    lean_obj::lean_const! {
        #[lean_obj::lean_export("Lean.Meta.Grind.Relevance.instInhabitedState.default", module = "Lean.Meta.Tactic.Grind.Types")]
        pub c_inst_inhabited_relevance_state_default "Lean.Meta.Grind.Relevance.instInhabitedState.default" = {
            lean_types::lean::meta::tactic::grind::types::RelevanceState::default_value().into_obj()
        }
    }
    lean_obj::lean_const! {
        #[lean_obj::lean_export("Lean.Meta.Grind.Relevance.instInhabitedState", module = "Lean.Meta.Tactic.Grind.Types")]
        pub c_inst_inhabited_relevance_state "Lean.Meta.Grind.Relevance.instInhabitedState" = {
            c_inst_inhabited_relevance_state_default()
        }
    }
}
