//! Port of Lake's `Lake.Build.Job.Basic` (`src/lake/Lake/Build/Job/Basic.lean`): job actions,
//! job states and results, and the `Job` structure's simple operations. The generic task
//! combinators (`mapResult`, `mapOk`, `map`) and the derived instances stay compiled.
//!
//! A `JobAction` is a byte (`unknown` 0, `reuse` 1, `replay` 2, `unpack` 3, `fetch` 4, `build`
//! 5). A `JobState` holds its log, trace and build time, then the bytes `action`,
//! `wantsRebuild` and `canceled`. A `JobResult` is an `EResult Log.Pos JobState`: `ok` (tag 0)
//! or `error` (tag 1) of a value and the state. A `Job` holds its task, data kind and caption,
//! then the byte `optional`.

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Task;
use lean_types::init::prelude::{Name, NameApi};

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

/// `Lake.JobAction.merge a b`: the larger action.
#[lean_obj::lean_export("Lake.JobAction.merge", boxed)]
pub fn job_action_merge(a: u8, b: u8) -> u8 {
    a.max(b)
}

/// `JobAction.verb failed`, as text.
pub(crate) fn verb_str(failed: bool, action: u8) -> &'static str {
    match (action, failed) {
        (0, true) => "Running",
        (0, false) => "Ran",
        (1, true) => "Reusing",
        (1, false) => "Reused",
        (2, true) => "Replaying",
        (2, false) => "Replayed",
        (3, true) => "Unpacking",
        (3, false) => "Unpacked",
        (4, true) => "Fetching",
        (4, false) => "Fetched",
        (_, true) => "Building",
        (_, false) => "Built",
    }
}

/// `Lake.JobAction.verb failed self`.
#[lean_obj::lean_export("Lake.JobAction.verb", boxed)]
pub fn job_action_verb(failed: bool, action: u8) -> LString {
    LString::new(verb_str(failed, action))
}

/// A `JobState` object.
pub(crate) fn job_state(
    log: Obj,
    trace: Obj,
    build_time: Obj,
    action: u8,
    wants_rebuild: bool,
    canceled: bool,
) -> Obj {
    Obj::new_ctor(0, [log, trace, build_time], 3)
        .u8(0, action)
        .u8(1, u8::from(wants_rebuild))
        .u8(2, u8::from(canceled))
        .finish()
}

/// A job state's bytes: `action`, `wantsRebuild`, `canceled`.
pub(crate) fn state_flags(s: &Obj) -> (u8, bool, bool) {
    let c = s.ctor().expect("a JobState");
    (c.u8(0), c.u8(1) != 0, c.u8(2) != 0)
}

/// `Lake.JobState.merge a b`: both logs, the larger action, either flag, the mixed trace and
/// the total build time.
#[lean_obj::lean_export("Lake.JobState.merge")]
pub fn job_state_merge(a: Obj, b: Obj) -> Obj {
    let (aa, aw, ac) = state_flags(&a);
    let (ba, bw, bc) = state_flags(&b);
    let time = Nat::cast_ref(field(&a, 2)).add(Nat::cast_ref(field(&b, 2)));
    // `a`'s log and trace moved out when `a` is exclusive, so that appending to them does not
    // copy them (Lean's compiled `merge` reuses `a`'s fields the same way).
    let mut a = a;
    let (a_log, a_trace) = {
        let mut m = a.make_mut().expect("a JobState");
        (m.take(0), m.take(1))
    };
    drop(a);
    let log = crate::util::log::log_append(a_log, field(&b, 0));
    let trace = crate::build::trace::build_trace_mix(a_trace, field(&b, 1).clone());
    job_state(
        log.into_obj(),
        trace,
        time.into_obj(),
        aa.max(ba),
        aw || bw,
        ac || bc,
    )
}

/// The state with its log replaced.
pub(crate) fn with_log(s: &Obj, log: Obj) -> Obj {
    let (action, wants, canceled) = state_flags(s);
    job_state(
        log,
        field(s, 1).clone(),
        field(s, 2).clone(),
        action,
        wants,
        canceled,
    )
}

/// `Lake.JobState.logEntry e s`: the entry pushed on the state's log.
#[lean_obj::lean_export("Lake.JobState.logEntry")]
pub fn job_state_log_entry(e: Obj, s: Obj) -> Obj {
    let log = crate::util::log::log_push(field(&s, 0).clone(), e);
    with_log(&s, log.into_obj())
}

/// `Lake.JobResult.prependLog log self`: `log` before the result's log; an error's position
/// shifts by its size.
#[lean_obj::lean_export("Lake.JobResult.prependLog", erased = [0], red_arg(x1, x2))]
pub fn job_result_prepend_log(log: Obj, r: Obj) -> Obj {
    let c = r.ctor().expect("a JobResult");
    let s = c.field(1);
    let merged = crate::util::log::log_append(log.clone(), field(s, 0));
    let s = with_log(s, merged.into_obj());
    if c.tag() == 0 {
        Obj::new_ctor(0, [c.field(0).clone(), s], 0).finish()
    } else {
        let size = LArray::<Obj>::cast_ref(&log).len();
        let pos = Nat::from_u64(size as u64).add(Nat::cast_ref(c.field(0)));
        Obj::new_ctor(1, [pos.into_obj(), s], 0).finish()
    }
}

/// `Lake.JobResult.isCanceled`: an error whose state was canceled.
#[lean_obj::lean_export("Lake.JobResult.isCanceled", erased = [0], boxed)]
pub fn job_result_is_canceled(r: &Obj) -> bool {
    let c = r.ctor().expect("a JobResult");
    c.tag() == 1 && state_flags(c.field(1)).2
}

/// A `Job` object.
pub(crate) fn job(task: Obj, kind: Obj, caption: Obj, optional: bool) -> Obj {
    Obj::new_ctor(0, [task, kind, caption], 1)
        .u8(0, u8::from(optional))
        .finish()
}

pub(crate) fn job_optional(j: &Obj) -> bool {
    j.ctor().expect("a Job").u8(0) != 0
}

/// `Lake.Job.setCaption caption job`.
#[lean_obj::lean_export("Lake.Job.setCaption", erased = [0])]
pub fn set_caption(caption: LString, j: Obj) -> Obj {
    job(
        field(&j, 0).clone(),
        field(&j, 1).clone(),
        caption.into_obj(),
        job_optional(&j),
    )
}

/// `Lake.Job.setCaption? caption job`: only an empty caption is replaced.
#[lean_obj::lean_export("Lake.Job.setCaption?", erased = [0])]
pub fn set_caption_q(caption: LString, j: Obj) -> Obj {
    if LString::cast_ref(field(&j, 2)).as_str().is_empty() {
        set_caption(caption, j)
    } else {
        j
    }
}

/// The task's finished result (`task.get`).
pub(crate) fn task_result(task: &Obj) -> &Obj {
    lean_obj::LTask::<Obj>::cast_ref(task).get()
}

/// `Lake.Job.getTrace job`: the trace of the job's finished state.
#[lean_obj::lean_export("Lake.Job.getTrace", erased = [0])]
pub fn get_trace(j: Obj) -> Obj {
    let r = task_result(field(&j, 0));
    field(field(r, 1), 1).clone()
}

/// A job of an already finished result.
pub(crate) fn of_result(kind: Obj, r: Obj, caption: LString) -> Obj {
    let task = lean_obj::LTask::pure(r);
    job(task.into_obj(), kind, caption.into_obj(), false)
}

fn empty_state(log: Obj) -> Obj {
    job_state(
        log,
        crate::build::trace::build_trace_nil(LString::new("<nil>")),
        Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    )
}

/// `Lake.Job.error log caption`: a failed job (at log position 0).
#[lean_obj::lean_export("Lake.Job.error", erased = [0])]
pub fn job_error(kind: Obj, log: Obj, caption: LString) -> Obj {
    let r = Obj::new_ctor(1, [Nat::from_u64(0).into_obj(), empty_state(log)], 0).finish();
    of_result(kind, r, caption)
}

/// `Job.pure a log caption`.
fn job_pure(kind: Obj, a: Obj, log: Obj, caption: LString) -> Obj {
    let r = Obj::new_ctor(0, [a, empty_state(log)], 0).finish();
    of_result(kind, r, caption)
}

/// `Lake.Job.nop log caption`: `Job.pure ()`.
#[lean_obj::lean_export("Lake.Job.nop")]
pub fn nop(log: Obj, caption: LString) -> Obj {
    job_pure(unit_kind(), Obj::boxed(0), log, caption)
}

/// `Lake.Job.nil traceCaption`: a unit job whose trace is `BuildTrace.nil traceCaption`.
#[lean_obj::lean_export("Lake.Job.nil")]
pub fn nil(trace_caption: LString) -> Obj {
    let s = job_state(
        LArray::<Obj>::new().into_obj(),
        crate::build::trace::build_trace_nil(trace_caption),
        Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    );
    let r = Obj::new_ctor(0, [Obj::boxed(0), s], 0).finish();
    of_result(unit_kind(), r, LString::new(""))
}

/// `OptDataKind Unit`: the anonymous kind.
fn unit_kind() -> Obj {
    Name::anonymous().into_obj()
}

/// `Lake.Job.toOpaque job`: the same task under the anonymous kind.
#[lean_obj::lean_export("Lake.Job.toOpaque", erased = [0], red_arg(x1))]
pub fn to_opaque(j: Obj) -> Obj {
    job(
        field(&j, 0).clone(),
        unit_kind(),
        field(&j, 2).clone(),
        job_optional(&j),
    )
}

/// `Job.wait?`: the job's value once its task finishes, if it succeeded.
pub(crate) fn wait_q(j: &Obj) -> Option<Obj> {
    let task: Task<Obj> = Task::cast_ref(field(j, 0)).clone();
    let r = lean_types::externs::init::system::io::io_wait(task);
    let c = r.ctor().expect("a JobResult");
    (c.tag() == 0).then(|| c.field(0).clone())
}

/// `Lake.Job.ofTask task caption`.
#[lean_obj::lean_export("Lake.Job.ofTask", erased = [0])]
pub fn of_task(kind: Obj, task: Obj, caption: LString) -> Obj {
    job(task, kind, caption.into_obj(), false)
}

/// `Lake.JobState.modifyLog f s`.
#[lean_obj::lean_export("Lake.JobState.modifyLog")]
pub fn modify_log(f: Obj, s: Obj) -> Obj {
    let log = lean_obj::closure::Closure::from_obj(f).into_apply1(field(&s, 0).clone());
    with_log(&s, log)
}

/// `Lake.Job.cast self h`: the job itself.
#[lean_obj::lean_export("Lake.Job.cast", erased = [0, 2], boxed)]
pub fn cast(j: &Obj) -> Obj {
    j.clone()
}

/// `Lake.JobTask.toOpaqueImpl`: the task itself (`unsafeCast`).
#[lean_obj::lean_export("_private.Lake.Build.Job.Basic.0.Lake.JobTask.toOpaqueImpl", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn to_opaque_impl(t: &Obj) -> Obj {
    t.clone()
}
