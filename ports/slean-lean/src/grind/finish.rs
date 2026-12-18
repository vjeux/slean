//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Finish.lean` and `src/Lean/Meta/Tactic/Grind/Solve.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the `finish` action every `grind` call runs
//! (the script check, intros, assertAll, then the solvers, E-matching, case splits and
//! model-based theory combination in a loop), built as Lean builds it, from closures over
//! `mkFinish`'s lambdas (exported Rust entries) and the actions' exported entries; and `solve`,
//! which runs it.

use crate::grind::action::{action_loop, action_run, entry_and_then, entry_or_else};
use crate::grind::handles::Res;
use lean_obj::{Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::lean::meta::tactic::grind::types::{ActionResult, ActionResultView, Goal};
use lean_types::monad::GrindM;
use lean_types::prelude::*;

lean_obj::import! {
    /// `Action.splitNext stopAtFirstFailure compress`.
    pap fn split_next(stop_at_first_failure: Obj, compress: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Action_splitNext___boxed" / 15;
    /// `Action.instantiate`.
    pap fn instantiate() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Action_instantiate___boxed" / 13;
    /// `Action.assertAll`.
    pap fn assert_all() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Action_assertAll___boxed" / 13;
    /// `Action.mbtc`.
    pap fn mbtc() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Action_mbtc___boxed" / 13;
    /// `Action.intros generation`.
    pap fn intros(generation: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Action_intros___boxed" / 14;
    pap fn lam_0(f: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Action_mkFinish___lam__0___boxed" / 14;
    pap fn lam_1(f: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Action_mkFinish___lam__1___boxed" / 14;
    pap fn lam_2(a: Obj, f: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Action_mkFinish___lam__2___boxed" / 15;
    pap fn lam_3(max_iterations: Obj, f: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Action_mkFinish___lam__3___boxed" / 15;
    pap fn lam_4(f: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Action_mkFinish___lam__4___boxed" / 14;
    pap fn lam_5(f: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Action_mkFinish___lam__5___boxed" / 14;
    pap fn lam_6(x: Obj, f: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Action_mkFinish___lam__6___boxed" / 15;
    /// `Action.checkTactic warnOnly`.
    pap fn check_tactic(warn_only: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Action_checkTactic___boxed" / 14;
}

/// `mkFinish`'s `_lam_0`: `splitNext <|> f`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Action.mkFinish._lam_0",
    via = "Lean.Meta.Grind.GrindM",
    boxed
)]
pub fn entry_lam_0(m: &mut GrindM<'_>, f: Obj, goal: Obj, kna: Obj, kp: Obj) -> Res<ActionResult> {
    let x = split_next(Obj::boxed(1), Obj::boxed(1)).into_obj();
    entry_or_else(m, x, f, Goal::from_obj(goal), kna, kp)
}

/// `mkFinish`'s `_lam_1`: `instantiate <|> f`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Action.mkFinish._lam_1",
    via = "Lean.Meta.Grind.GrindM",
    boxed
)]
pub fn entry_lam_1(m: &mut GrindM<'_>, f: Obj, goal: Obj, kna: Obj, kp: Obj) -> Res<ActionResult> {
    entry_or_else(
        m,
        instantiate().into_obj(),
        f,
        Goal::from_obj(goal),
        kna,
        kp,
    )
}

/// `mkFinish`'s `_lam_2`: `a <|> f`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Action.mkFinish._lam_2",
    via = "Lean.Meta.Grind.GrindM",
    boxed
)]
pub fn entry_lam_2(
    m: &mut GrindM<'_>,
    a: Obj,
    f: Obj,
    goal: Obj,
    kna: Obj,
    kp: Obj,
) -> Res<ActionResult> {
    entry_or_else(m, a, f, Goal::from_obj(goal), kna, kp)
}

/// `mkFinish`'s `_lam_3`: `f.loop maxIterations`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Action.mkFinish._lam_3",
    via = "Lean.Meta.Grind.GrindM",
    boxed
)]
pub fn entry_lam_3(
    m: &mut GrindM<'_>,
    max_iterations: &Obj,
    f: Obj,
    goal: Obj,
    _kna: &Obj,
    kp: Obj,
) -> Res<ActionResult> {
    action_loop(
        m,
        Nat::cast_ref(max_iterations).clone(),
        f,
        Goal::from_obj(goal),
        kp,
    )
}

/// `mkFinish`'s `_lam_4`: `assertAll >> f`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Action.mkFinish._lam_4",
    via = "Lean.Meta.Grind.GrindM",
    boxed
)]
pub fn entry_lam_4(m: &mut GrindM<'_>, f: Obj, goal: Obj, kna: Obj, kp: Obj) -> Res<ActionResult> {
    entry_and_then(m, assert_all().into_obj(), f, Goal::from_obj(goal), kna, kp)
}

/// `mkFinish`'s `_lam_5`: `intros 0 >> f`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Action.mkFinish._lam_5",
    via = "Lean.Meta.Grind.GrindM",
    boxed
)]
pub fn entry_lam_5(m: &mut GrindM<'_>, f: Obj, goal: Obj, kna: Obj, kp: Obj) -> Res<ActionResult> {
    entry_and_then(
        m,
        intros(Nat::small(0).into_obj()).into_obj(),
        f,
        Goal::from_obj(goal),
        kna,
        kp,
    )
}

/// `mkFinish`'s `_lam_6`: `x >> f`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Action.mkFinish._lam_6",
    via = "Lean.Meta.Grind.GrindM",
    boxed
)]
pub fn entry_lam_6(
    m: &mut GrindM<'_>,
    x: Obj,
    f: Obj,
    goal: Obj,
    kna: Obj,
    kp: Obj,
) -> Res<ActionResult> {
    entry_and_then(m, x, f, Goal::from_obj(goal), kna, kp)
}

/// `Action.mkFinish maxIterations`: `checkTactic (warnOnly := true) >> intros 0 >> assertAll >>
/// (solvers <|> instantiate <|> splitNext <|> mbtc).loop maxIterations`, the closures built as
/// Lean's compiled code builds them.
pub fn mk_finish(max_iterations: Nat) -> Result<Obj, lean_types::init::system::io_error::Error> {
    let solvers = solvers_mk_action()?;
    let split_or_mbtc = lam_0(mbtc().into_obj()).into_obj();
    let rest = lam_1(split_or_mbtc).into_obj();
    let step = lam_2(solvers, rest).into_obj();
    let looped = lam_3(max_iterations.into_obj(), step).into_obj();
    let after_intros = lam_4(looped).into_obj();
    let with_intros = lam_5(after_intros).into_obj();
    Ok(lam_6(check_tactic(Obj::boxed(1)).into_obj(), with_intros).into_obj())
}

/// `Grind.solve goal`: `none` when the `finish` action closes every subgoal, else the first
/// subgoal left (or `goal`).
#[lean_obj::lean_export("Lean.Meta.Grind.solve", boxed)]
pub fn solve(m: &mut GrindM<'_>, goal: Goal) -> Res<LOption<Goal>> {
    let a = lift_io(m, mk_finish(Nat::small(10000)))?;
    let r = action_run(m, goal.clone(), &a)?;
    match r.view() {
        ActionResultView::Closed { .. } => Ok(LOption::none()),
        ActionResultView::Stuck { gs } => match gs.view() {
            lean_types::containers::ListView::Cons { head, .. } => Ok(LOption::some(head.clone())),
            _ => Ok(LOption::some(goal)),
        },
        _ => Ok(LOption::some(goal)),
    }
}

/// `liftIOCore` (`MonadLift IO CoreM`): an `IO` error as `Exception.error ref (toString err)`.
fn lift_io<T>(
    m: &mut GrindM<'_>,
    r: Result<T, lean_types::init::system::io_error::Error>,
) -> Res<T> {
    r.map_err(|e| {
        let core = m.inner_mut().inner_mut().inner_mut().inner_mut();
        let r = crate::core::rt::core_m::CoreOps::ref_(core);
        let msg = crate::core::rt::imports::string_to_message_data(
            slean_init::system::init::system::io_error::to_string(e),
        );
        lean_types::lean::exception::Exception::error(r, msg)
    })
}

/// `Action.mkFinish`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.mkFinish", io, boxed)]
pub fn entry_mk_finish(
    max_iterations: Nat,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    mk_finish(max_iterations)
}

lean_obj::import! {
    pap fn mk_action_lam_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Solvers_mkAction___lam__0___boxed" / 13;
    pap fn mk_action_lam_1(a: Obj, f: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Solvers_mkAction___lam__1___boxed" / 15;
}

/// `Solvers.mkAction`'s `_lam_0`: `Action.assertAll`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Solvers.mkAction._lam_0",
    via = "Lean.Meta.Grind.GrindM",
    boxed
)]
pub fn entry_mk_action_lam_0(
    m: &mut GrindM<'_>,
    goal: Obj,
    _kna: &Obj,
    kp: Obj,
) -> Res<ActionResult> {
    crate::grind::action::assert_all(m, Goal::from_obj(goal), &kp)
}

/// `Solvers.mkAction`'s `_lam_1`: `a >> f`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Solvers.mkAction._lam_1",
    via = "Lean.Meta.Grind.GrindM",
    boxed
)]
pub fn entry_mk_action_lam_1(
    m: &mut GrindM<'_>,
    a: Obj,
    f: Obj,
    goal: Obj,
    kna: Obj,
    kp: Obj,
) -> Res<ActionResult> {
    entry_and_then(m, a, f, Goal::from_obj(goal), kna, kp)
}

/// `Solvers.mkAction` (`Intro.lean`): `(← Solvers.mkActionCore) >> Action.assertAll`.
#[lean_obj::lean_export("Lean.Meta.Grind.Solvers.mkAction", io, boxed)]
pub fn solvers_mk_action() -> Result<Obj, lean_types::init::system::io_error::Error> {
    let core = crate::grind::types_solvers::mk_action_core()?;
    Ok(mk_action_lam_1(core, mk_action_lam_0().into_obj()).into_obj())
}
