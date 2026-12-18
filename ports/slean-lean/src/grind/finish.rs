//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Finish.lean` and
//! `src/Lean/Meta/Tactic/Grind/Solve.lean` (Copyright Amazon.com, Inc. or its affiliates, Apache
//! 2.0): the `finish` action every `grind` call runs (the branch count reset, intros, assertAll,
//! then the solvers, E-matching, case splits and model-based theory combination in a loop), its
//! combinators Rust closures over the actions' exported entries; and `solve`, which runs it.

use crate::grind::action::{action_loop, action_run, entry_and_then, entry_or_else};
use crate::grind::handles::Res;
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::lean::meta::tactic::grind::types::{ActionResult, ActionResultView, Goal};
use lean_types::monad::GrindFamily;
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
}

/// The goal and the continuations of an action's arguments (`goal kna kp`).
fn action_args(mut args: Vec<Obj>) -> (Goal, Obj, Obj) {
    let kp = args.pop().expect("kp");
    let kna = args.pop().expect("kna");
    let goal = Goal::from_obj(args.pop().expect("goal"));
    (goal, kna, kp)
}

/// `x >> y` as an `Action` closure.
fn and_then(x: Obj, y: Obj) -> Obj {
    Closure::from_monadic_fn_with::<GrindFamily>([x, y], 3, |m, caps, args| {
        let (goal, kna, kp) = action_args(args);
        entry_and_then(m, caps[0].clone(), caps[1].clone(), goal, kna, kp)
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    })
    .into_obj()
}

/// `x <|> y` as an `Action` closure.
fn or_else(x: Obj, y: Obj) -> Obj {
    Closure::from_monadic_fn_with::<GrindFamily>([x, y], 3, |m, caps, args| {
        let (goal, kna, kp) = action_args(args);
        entry_or_else(m, caps[0].clone(), caps[1].clone(), goal, kna, kp)
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    })
    .into_obj()
}

/// `x.loop n` as an `Action` closure.
fn loop_(n: Nat, x: Obj) -> Obj {
    Closure::from_monadic_fn_with::<GrindFamily>([n.into_obj(), x], 3, |m, caps, args| {
        let (goal, _, kp) = action_args(args);
        action_loop(
            m,
            Nat::cast_ref(&caps[0]).clone(),
            caps[1].clone(),
            goal,
            kp,
        )
        .map(Value::into_obj)
        .map_err(Value::into_obj)
    })
    .into_obj()
}

/// `resetBranches goal kna kp`: the number of branches reset, so that each search has its own
/// `branches` threshold; then `kp goal`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Finish.0.Lean.Meta.Grind.Action.resetBranches",
    boxed,
    red_arg(x0, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void),
    red_arg_boxed
)]
pub fn reset_branches(m: &mut GrindM<'_>, goal: Goal, _kna: &Obj, kp: Obj) -> Res<ActionResult> {
    use lean_types::lean::meta::tactic::grind::types::GrindStateApi as _;
    crate::grind::hoist::modify_grind_state(m, |s| s.with_num_branches(Nat::small(0)));
    Closure::cast_ref(&kp)
        .call(m, vec![goal.into_obj()])
        .map(ActionResult::from_obj)
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

/// `resetBranches` as an `Action` closure.
fn reset_branches_action() -> Obj {
    Closure::from_monadic_fn::<GrindFamily>(3, |m, args| {
        let (goal, kna, kp) = action_args(args);
        reset_branches(m, goal, &kna, kp)
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    })
    .into_obj()
}

/// `Action.mkFinish maxIterations`: `resetBranches >> intros 0 >> assertAll >> (solvers <|>
/// instantiate <|> splitNext <|> mbtc).loop maxIterations` (each run starts with no branches, see
/// `Grind.Config.branches`).
pub fn mk_finish(max_iterations: Nat) -> Result<Obj, lean_types::init::system::io_error::Error> {
    let solvers = solvers_mk_action()?;
    let split = split_next(Obj::boxed(1), Obj::boxed(1)).into_obj();
    let step = or_else(
        solvers,
        or_else(instantiate().into_obj(), or_else(split, mbtc().into_obj())),
    );
    Ok(and_then(
        reset_branches_action(),
        and_then(
            intros(Nat::small(0).into_obj()).into_obj(),
            and_then(assert_all().into_obj(), loop_(max_iterations, step)),
        ),
    ))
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

/// `Solvers.mkAction` (`Intro.lean`): `(← Solvers.mkActionCore) >> Action.assertAll`.
#[lean_obj::lean_export("Lean.Meta.Grind.Solvers.mkAction", io, boxed)]
pub fn solvers_mk_action() -> Result<Obj, lean_types::init::system::io_error::Error> {
    let core = crate::grind::types_solvers::mk_action_core()?;
    Ok(and_then(core, assert_all().into_obj()))
}
