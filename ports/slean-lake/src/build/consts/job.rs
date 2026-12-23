//! The constants of `Lake/Build/Job/Basic.lean` (spec 002 FR16): `JobAction`'s order instances,
//! `Job`'s `Functor` and `Pure`, and the default `JobState`.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, LeanLazy, Nat, Obj, Value};

use crate::build::{job_basic, job_monad, trace};

lean_obj::import! {
    /// `JobAction`'s derived `Ord`.
    pap fn job_action_ord_pap() -> Closure = "l_Lake_instOrdJobAction_ord___boxed" / 2;
    /// `compare` on `JobAction` (`Ordering`: lt 0, eq 1, gt 2).
    fn job_action_ord(a: u8, b: u8) -> u8 = "l_Lake_instOrdJobAction_ord";
    /// `JobAction`'s derived `Repr`.
    pap fn job_action_repr_pap() -> Closure = "l_Lake_instReprJobAction_repr___boxed" / 2;
}

/// `Lake.JobAction.instMax` (`maxOfLe`): the first when it is greater, else the second.
#[lean_obj::lean_export("Lake.JobAction.instMax", module = "Lake.Build.Job.Basic")]
pub fn job_action_inst_max() -> Obj {
    job_action_max_lam_0_pap().into_obj()
}

/// `Lake.JobAction.instMin` (`minOfLe`): the second when the first is greater, else the first.
#[lean_obj::lean_export("Lake.JobAction.instMin", module = "Lake.Build.Job.Basic")]
pub fn job_action_inst_min() -> Obj {
    job_action_min_lam_0_pap().into_obj()
}

/// `Lake.JobAction.instLT` (`ltOfOrd`): erased.
#[lean_obj::lean_export("Lake.JobAction.instLT", module = "Lake.Build.Job.Basic")]
pub fn job_action_inst_lt() -> Obj {
    Obj::boxed(0)
}

/// `Lake.JobAction.instLE` (`leOfOrd`): erased.
#[lean_obj::lean_export("Lake.JobAction.instLE", module = "Lake.Build.Job.Basic")]
pub fn job_action_inst_le() -> Obj {
    Obj::boxed(0)
}

/// `Lake.instOrdJobAction`.
pub fn inst_ord_job_action() -> Obj {
    job_action_ord_pap().into_obj()
}

/// `Lake.instReprJobAction`.
pub fn inst_repr_job_action() -> Obj {
    job_action_repr_pap().into_obj()
}

/// `Lake.Job.instFunctor`: `map := Job.map` (anonymous kind, default priority, asynchronous) and
/// `mapConst a := map (Function.const _ a)`.
#[lean_obj::lean_export("Lake.Job.instFunctor", module = "Lake.Build.Job.Basic")]
pub fn job_inst_functor() -> Obj {
    let map = functor_map_lam_1_pap().into_obj();
    let map_const = functor_map_const_lam_0_pap(map.clone()).into_obj();
    Obj::new_ctor(0, [map, map_const], 0).finish()
}

/// `Lake.Job.instPure`: `⟨Job.pure⟩` (empty log, empty caption).
#[lean_obj::lean_export("Lake.Job.instPure", module = "Lake.Build.Job.Basic")]
pub fn job_inst_pure() -> Obj {
    pure_lam_0_pap().into_obj()
}

static JOB_STATE_DEFAULT: LeanLazy<Obj> = LeanLazy::new(|| {
    job_basic::job_state(
        LArray::<Obj>::new().into_obj(),
        trace::build_trace_nil(LString::new("<nil>")),
        Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    )
});

/// `Lake.instInhabitedJobState.default`: an empty log, the nil trace, no build time.
pub fn inst_inhabited_job_state_default() -> Obj {
    JOB_STATE_DEFAULT.get().clone()
}

/// `Lake.instInhabitedJobState`: `⟨default⟩`, the same state.
pub fn inst_inhabited_job_state() -> Obj {
    JOB_STATE_DEFAULT.get().clone()
}

// ----- The instances' lambdas, ported and exported (see `trace`'s note).

/// `Lake.JobAction.instMax._lam_0` (`maxOfLe`).
#[lean_obj::lean_export("Lake.JobAction.instMax._lam_0", boxed)]
pub fn job_action_max_lam_0(a: u8, b: u8) -> u8 {
    if job_action_ord(a, b) == 2 { a } else { b }
}

/// `Lake.JobAction.instMin._lam_0` (`minOfLe`).
#[lean_obj::lean_export("Lake.JobAction.instMin._lam_0", boxed)]
pub fn job_action_min_lam_0(a: u8, b: u8) -> u8 {
    if job_action_ord(a, b) == 2 { b } else { a }
}

/// `Lake.Job.instFunctor._lam_1`: `map := Job.map` (anonymous kind, default priority,
/// asynchronous).
#[lean_obj::lean_export("Lake.Job.instFunctor._lam_1", erased = [0, 1])]
pub fn functor_map_lam_1(f: Obj, this: Obj) -> Obj {
    job_monad::job_map(Obj::boxed(0), f, this, Nat::from_u64(0), false)
}

/// `Lake.Job.instFunctor._lam_0`: `mapConst a := map (Function.const _ a)`, over `map`.
#[lean_obj::lean_export("Lake.Job.instFunctor._lam_0", erased = [1, 2])]
pub fn functor_map_const_lam_0(map: Obj, a: Obj, x: Obj) -> Obj {
    let k = function_const_pap(Obj::boxed(0), Obj::boxed(0), a).into_obj();
    Closure::from_obj(map).into_apply(vec![Obj::boxed(0), Obj::boxed(0), k, x])
}

/// `Lake.Job.instPure._lam_0`: `Job.pure a` (empty log, empty caption).
#[lean_obj::lean_export("Lake.Job.instPure._lam_0", erased = [0])]
pub fn pure_lam_0(a: Obj) -> Obj {
    job_monad::job_pure(
        Obj::boxed(0),
        a,
        LArray::<Obj>::new().into_obj(),
        LString::new(""),
    )
}

lean_obj::import! {
    pap fn job_action_max_lam_0_pap() -> Closure = "l_Lake_JobAction_instMax___lam__0___boxed" / 2;
    pap fn job_action_min_lam_0_pap() -> Closure = "l_Lake_JobAction_instMin___lam__0___boxed" / 2;
    pap fn functor_map_lam_1_pap() -> Closure = "l_Lake_Job_instFunctor___lam__1" / 4;
    pap fn functor_map_const_lam_0_pap(map: Obj) -> Closure = "l_Lake_Job_instFunctor___lam__0" / 5;
    pap fn pure_lam_0_pap() -> Closure = "l_Lake_Job_instPure___lam__0" / 2;
    /// `Function.const`.
    pap fn function_const_pap(a: Obj, b: Obj, x: Obj) -> Closure = "l_Function_const___boxed" / 4;
}

// ----- Instance functions of `Job` (erased type parameters).

lean_obj::import! {
    /// `Job.toOpaque` (over the erased type).
    pap fn job_to_opaque_pap(erased: Obj) -> Closure = "l_Lake_Job_toOpaque" / 2;
    /// `JobTask.toOpaqueImpl` (over the erased type).
    pap fn job_task_to_opaque_pap(erased: Obj) -> Closure = "l___private_Lake_Build_Job_Basic_0__Lake_JobTask_toOpaqueImpl___boxed" / 2;
}

/// `Lake.instCoeOutJobOpaqueJob`: `⟨Job.toOpaque⟩`.
#[lean_obj::lean_export("Lake.instCoeOutJobOpaqueJob", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_coe_out_job_opaque_job() -> Obj {
    job_to_opaque_pap(Obj::boxed(0)).into_obj()
}

/// `Lake.instCoeOutJobTaskOpaqueJobTask`: `⟨JobTask.toOpaque⟩`.
#[lean_obj::lean_export("Lake.instCoeOutJobTaskOpaqueJobTask", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_coe_out_job_task_opaque_job_task() -> Obj {
    job_task_to_opaque_pap(Obj::boxed(0)).into_obj()
}

static JOB_DEFAULT: LeanLazy<Obj> = LeanLazy::new(|| {
    // `default : JobTask α` is `.pure (.error 0 default)`.
    let r = Obj::new_ctor(
        1,
        [Nat::from_u64(0).into_obj(), JOB_STATE_DEFAULT.get().clone()],
        0,
    )
    .finish();
    let task = lean_types::Task::<Obj>::pure(r).into_obj();
    Obj::new_ctor(0, [task, Obj::boxed(0), LString::new("").into_obj()], 1)
        .u8(0, 0)
        .finish()
});

/// `Lake.instInhabitedJob`: `⟨{task := default, caption := default, kind := .anonymous}⟩`.
#[lean_obj::lean_export("Lake.instInhabitedJob", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_inhabited_job() -> Obj {
    JOB_DEFAULT.get().clone()
}
