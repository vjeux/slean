//! Port of Lake's `Lake.Build.Job.Monad` (`src/lake/Lake/Build/Job/Monad.lean`), its `JobM`
//! state operations and monad lifts: the job's action and trace, cancellation, and running
//! `FetchM`, `SpawnM` and `JobM` actions inside one another. The job combinators (`async`,
//! `sync`, `mapM`, `bindM`, `mix`, `collect*`, ...) stay compiled.
//!
//! The monads' compiled forms take, after their own arguments, the index build function, the
//! current package, the call stack, the build store and the build context, then: `JobM` the job
//! state, returning `EResult Log.Pos JobState α`; `FetchM` the log, returning
//! `EResult Log.Pos Log α`; `SpawnM` the job's trace (a reader), returning `α` itself (`BaseIO`).
//! An action value is a closure of those arguments and the world.

use crate::build::job_m::{JobM, Store};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::{ListApi, OptionApi};
use lean_types::init::prelude::InhabitedApi;

/// `Lake.updateAction action`: the larger of the job's action and `action`.
#[lean_obj::lean_export("Lake.updateAction", world, boxed)]
pub fn update_action(
    action: u8,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    m.update_action(action);
    m.finish(Ok(Obj::boxed(0)))
}

/// `Lake.getTrace`.
#[lean_obj::lean_export("Lake.getTrace", world, boxed)]
pub fn get_trace(
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let m = JobM::of(fetch, pkg, stack, store, ctx, state);
    let t = m.trace().clone();
    m.finish(Ok(t))
}

/// `Lake.setTrace trace`.
#[lean_obj::lean_export("Lake.setTrace", world, boxed)]
pub fn set_trace(
    trace: Obj,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    m.set_trace(trace);
    m.finish(Ok(Obj::boxed(0)))
}

/// `Lake.newTrace caption`: `BuildTrace.nil caption`.
#[lean_obj::lean_export("Lake.newTrace", world, boxed)]
pub fn new_trace(
    caption: LString,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    m.set_trace(crate::build::trace::build_trace_nil(caption));
    m.finish(Ok(Obj::boxed(0)))
}

/// `Lake.modifyTrace f`.
#[lean_obj::lean_export("Lake.modifyTrace", world, boxed)]
pub fn modify_trace(
    f: Obj,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    let t = Closure::from_obj(f).into_apply1(m.trace().clone());
    m.set_trace(t);
    m.finish(Ok(Obj::boxed(0)))
}

/// `Lake.setTraceCaption caption`: the trace's caption replaced.
#[lean_obj::lean_export("Lake.setTraceCaption", world, boxed)]
pub fn set_trace_caption(
    caption: LString,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    let t = crate::build::trace::with_caption(caption, m.trace().clone());
    m.set_trace(t);
    m.finish(Ok(Obj::boxed(0)))
}

/// `Lake.takeTrace`: the trace, replaced by `nilTrace` (`BuildTrace.nil "<nil>"`).
#[lean_obj::lean_export("Lake.takeTrace", world, boxed)]
pub fn take_trace(
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    let t = m.trace().clone();
    m.set_trace(crate::build::trace::build_trace_nil(LString::new("<nil>")));
    m.finish(Ok(t))
}

/// `Lake.swapTrace trace`: the old trace, replaced by `trace`.
#[lean_obj::lean_export("Lake.swapTrace", world, boxed)]
pub fn swap_trace(
    trace: Obj,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    let old = m.trace().clone();
    m.set_trace(trace);
    m.finish(Ok(old))
}

/// `Lake.addTrace trace`: mixed into the job's trace.
#[lean_obj::lean_export("Lake.addTrace", world, boxed)]
pub fn add_trace(
    trace: Obj,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    m.add_trace(trace);
    m.finish(Ok(Obj::boxed(0)))
}

/// `Lake.addSubTrace caption x`: `x` under a new trace, which is then mixed into the old one.
#[lean_obj::lean_export("Lake.addSubTrace", erased = [0], world, boxed)]
pub fn add_sub_trace(
    caption: LString,
    x: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(&fetch, pkg, stack, store, ctx, state);
    let old = m.trace().clone();
    m.set_trace(crate::build::trace::build_trace_nil(caption));
    let r = m.run(&x);
    if r.is_ok() {
        let sub = m.trace().clone();
        m.set_trace(crate::build::trace::build_trace_mix(old, sub));
    }
    m.finish(r)
}

/// `Lake.Job.cancelJob`: the job marked canceled, then `failure` (at the log's end).
#[lean_obj::lean_export("Lake.Job.cancelJob", erased = [0], world, boxed, red_arg(x6, void), red_arg_boxed)]
pub fn cancel_job(
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    m.set_canceled();
    let pos = m.log.pos();
    m.finish(Err(crate::util::elog::Failed(pos)))
}

/// An `EResult` (`ok` 0 or `error` 1) of a value or position and a state.
fn eresult(tag: u8, a: Obj, s: Obj) -> Obj {
    Obj::new_ctor(tag, [a, s], 0).finish()
}

/// A `JobState` with `log` in place of the state's log.
fn with_log(s: &Obj, log: Obj) -> Obj {
    crate::build::job_basic::with_log(s, log)
}

/// `Lake.JobM.runFetchM x`: `x` run on the job's log.
#[lean_obj::lean_export("Lake.JobM.runFetchM", erased = [0], world, boxed)]
pub fn run_fetch_m(
    x: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let log = state.ctor().expect("a JobState").field(0).clone();
    let args = vec![
        fetch,
        pkg.as_obj().clone(),
        stack.clone(),
        store.as_obj().clone(),
        ctx.clone(),
        log,
        Obj::boxed(0),
    ];
    let r = Closure::from_obj(x).into_apply(args);
    let c = r.ctor().expect("an EResult");
    eresult(
        c.tag(),
        c.field(0).clone(),
        with_log(&state, c.field(1).clone()),
    )
}

/// `Lake.FetchM.runJobM x`: `x` run in a job state of the log (the other fields at their
/// defaults), keeping its log.
#[lean_obj::lean_export("Lake.FetchM.runJobM", erased = [0], world, boxed)]
pub fn run_job_m(
    x: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let s = crate::build::job_basic::job_state(
        log,
        crate::build::trace::build_trace_nil(LString::new("<nil>")),
        Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    );
    let args = vec![
        fetch,
        pkg.as_obj().clone(),
        stack.clone(),
        store.as_obj().clone(),
        ctx.clone(),
        s,
        Obj::boxed(0),
    ];
    let r = Closure::from_obj(x).into_apply(args);
    let c = r.ctor().expect("an EResult");
    let log = c.field(1).ctor().expect("a JobState").field(0).clone();
    eresult(c.tag(), c.field(0).clone(), log)
}

/// `Lake.JobM.runSpawnM x`: `x` run with the job's trace.
#[lean_obj::lean_export("Lake.JobM.runSpawnM", erased = [0], world, boxed)]
pub fn run_spawn_m(
    x: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let trace = state.ctor().expect("a JobState").field(1).clone();
    let args = vec![
        fetch,
        pkg.as_obj().clone(),
        stack.clone(),
        store.as_obj().clone(),
        ctx.clone(),
        trace,
        Obj::boxed(0),
    ];
    let a = Closure::from_obj(x).into_apply(args);
    eresult(0, a, state)
}

/// `Lake.JobM.ofFn f`: `f` applied to the context and state.
#[lean_obj::lean_export("Lake.JobM.ofFn", erased = [0], world, boxed)]
pub fn job_m_of_fn(
    f: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let args = vec![
        fetch,
        pkg.as_obj().clone(),
        stack.clone(),
        store.as_obj().clone(),
        ctx.clone(),
        state,
        Obj::boxed(0),
    ];
    Closure::from_obj(f).into_apply(args)
}

/// `Lake.JobM.toFn self`: the action applied to the context and state.
#[lean_obj::lean_export("Lake.JobM.toFn", erased = [0], world, boxed)]
pub fn job_m_to_fn(
    x: Obj,
    fetch: Obj,
    pkg: LOption<Obj>,
    stack: Obj,
    store: Obj,
    ctx: Obj,
    state: Obj,
) -> Obj {
    let args = vec![
        fetch,
        pkg.into_obj(),
        stack,
        store,
        ctx,
        state,
        Obj::boxed(0),
    ];
    Closure::from_obj(x).into_apply(args)
}

// ----- The job combinators of pure tasks: `zipResultWith`, `zipWith`, `add`, `mix` and the
// collections (`mixList`, `mixArray`, `collectList`, `collectArray`), and waiting on a job.
//
// A `Job` holds its task, its data kind (an `OptDataKind`, its name) and caption, then the
// byte `optional`; a `JobResult` is `ok` 0 [a, state] or `error` 1 [log position, state]. The
// continuations run on Lean's task threads, so every Lean value they capture is `Shared`
// (marked multi-threaded first, as Lean marks a task's closure).

lean_obj::global! {
    pub static DATA_KIND_UNIT: Obj = "l_Lake_instDataKindUnit";
}

lean_obj::import! {
    /// `Task.bind x f prio sync` (lean.h's `lean_task_bind`: not kept alive).
    fn task_bind_core(x: Obj, f: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj = "lean_task_bind_core";
    /// `Task.map f t prio sync` (lean.h's `lean_task_map`: not kept alive).
    fn task_map_core(f: Obj, t: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj = "lean_task_map_core";
}

fn job_field(j: &Obj, i: usize) -> Obj {
    j.ctor().expect("a Job").field(i).clone()
}

/// The task of an owned job, moved out when the job is exclusive (as Lean's compiled code projects
/// a consumed structure): a job whose task only it holds hands its result over unshared.
fn take_task(j: Obj) -> Obj {
    let mut j = j;
    let mut m = j.make_mut().expect("a Job");
    m.take(0)
}

/// `Job.ofTask task` with the kind (caption `""`, not optional).
fn job_of_task(task: Obj, kind: Obj) -> Obj {
    Obj::new_ctor(0, [task, kind, LString::new("").into_obj()], 1)
        .u8(0, 0)
        .finish()
}

fn prio_u32(prio: &Nat) -> u32 {
    prio.to_u64()
        .map_or(u32::MAX, |p| p.min(u64::from(u32::MAX)) as u32)
}

/// `self.task.bind (prio) (sync := true) fun rx => other.task.map (prio) (sync) fun ry => f rx ry`.
fn zip_tasks(
    self_task: Obj,
    other_task: Obj,
    prio: u32,
    sync: bool,
    f: impl Fn(Obj, Obj) -> Obj + Send + Sync + 'static,
) -> Obj {
    let other = lean_obj::Shared::new(other_task);
    let f = std::sync::Arc::new(f);
    // Both results reach `f` owned, as Lean's compiled closures move what they captured and the
    // runtime passes a finished task's value: a result only this job holds stays exclusive, so
    // `f` updates it in place (spec 031 FR21; a clone per step copied the import info's and
    // the state's arrays at every import).
    let bind = Closure::from_fn(1, move |args| {
        let rx = only_arg(args);
        // A `sync` map of a finished task runs at once (`lean_task_map_core`): `f` then gets `rx`
        // unmarked, still exclusive when only this job held it.
        let other_task = lean_types::Task::<Obj>::cast_ref(other.get());
        if sync && lean_types::externs::init::system::io::get_task_state(other_task) == 2 {
            let ry = lean_obj::LTask::<Obj>::cast_ref(other.get()).get().clone();
            return lean_obj::LTask::pure(f(rx, ry)).into_obj();
        }
        let rx = slean_base::sync::Mutex::new(Some(lean_obj::Shared::new(rx)));
        let f = f.clone();
        let map = Closure::from_fn(1, move |args| {
            let rx = rx
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .take()
                .expect("a task map runs once")
                .into_inner();
            f(rx, only_arg(args))
        });
        task_map_core(map.into_obj(), other.get().clone(), prio, u8::from(sync), 0)
    });
    task_bind_core(self_task, bind.into_obj(), prio, 1, 0)
}

fn result_parts(r: &Obj) -> (u8, Obj, Obj) {
    let c = r.ctor().expect("a JobResult");
    (c.tag(), c.field(0).clone(), c.field(1).clone())
}

/// A closure's single argument, owned.
fn only_arg(args: Vec<Obj>) -> Obj {
    args.into_iter().next().expect("one argument")
}

/// [`result_parts`] of an owned result: the value and state moved out when `r` is exclusive.
fn take_result_parts(r: Obj) -> (u8, Obj, Obj) {
    let tag = r.ctor().expect("a JobResult").tag();
    let mut r = r;
    let mut m = r.make_mut().expect("a JobResult");
    (tag, m.take(0), m.take(1))
}

fn merge(a: Obj, b: Obj) -> Obj {
    crate::build::job_basic::job_state_merge(a, b)
}

/// `{s with trace}`.
fn with_trace(s: Obj, trace: Obj) -> Obj {
    let mut s = s;
    s.make_mut().expect("a JobState").set(1, trace);
    s
}

/// `zipWith`'s combination: both values under `f` and the merged states, else an error at 0.
fn zip_with_result(f: &Obj, rx: Obj, ry: Obj) -> Obj {
    let (tx, a, sa) = take_result_parts(rx);
    let (ty, b, sb) = take_result_parts(ry);
    if tx == 0 && ty == 0 {
        eresult(0, Closure::cast_ref(f).apply2(a, b), merge(sa, sb))
    } else {
        eresult(1, Nat::from_u64(0).into_obj(), merge(sa, sb))
    }
}

/// `Lake.Job.zipResultWith f self other prio sync`.
#[lean_obj::lean_export("Lake.Job.zipResultWith", erased = [0, 1, 2], boxed)]
pub fn zip_result_with(kind: Obj, f: Obj, x: Obj, y: Obj, prio: Nat, sync: bool) -> Obj {
    let f = lean_obj::Shared::new(f);
    let t = zip_tasks(
        take_task(x),
        job_field(&y, 0),
        prio_u32(&prio),
        sync,
        move |rx, ry| Closure::cast_ref(f.get()).apply2(rx, ry),
    );
    job_of_task(t, kind)
}

/// `Lake.Job.zipWith f self other prio sync`.
#[lean_obj::lean_export("Lake.Job.zipWith", erased = [0, 1, 2], boxed)]
pub fn zip_with(kind: Obj, f: Obj, x: Obj, y: Obj, prio: Nat, sync: bool) -> Obj {
    let f = lean_obj::Shared::new(f);
    let t = zip_tasks(
        job_field(&x, 0),
        job_field(&y, 0),
        prio_u32(&prio),
        sync,
        move |rx, ry| zip_with_result(f.get(), rx, ry),
    );
    job_of_task(t, kind)
}

/// `Lake.Job.add self other`: `self`'s value and trace, after both jobs.
#[lean_obj::lean_export("Lake.Job.add", erased = [0, 1], red_arg(x2, x3))]
pub fn add(x: Obj, y: Obj) -> Obj {
    let kind = job_field(&x, 1);
    let t = zip_tasks(take_task(x), job_field(&y, 0), 0, false, |rx, ry| {
        let (tx, a, sa) = take_result_parts(rx);
        let (ty, _, sb) = take_result_parts(ry);
        let trace = sa.ctor().expect("a JobState").field(1).clone();
        let s = with_trace(merge(sa, sb), trace);
        if tx == 0 && ty == 0 {
            eresult(0, a, s)
        } else {
            eresult(1, Nat::from_u64(0).into_obj(), s)
        }
    });
    job_of_task(t, kind)
}

/// `self.zipWith (sync := true) f other` with the unit kind and the value `()`.
fn mix_core(x: Obj, y: &Obj) -> Obj {
    let t = zip_tasks(take_task(x), job_field(y, 0), 0, true, |rx, ry| {
        let (tx, _, sa) = take_result_parts(rx);
        let (ty, _, sb) = take_result_parts(ry);
        if tx == 0 && ty == 0 {
            eresult(0, Obj::boxed(0), merge(sa, sb))
        } else {
            eresult(1, Nat::from_u64(0).into_obj(), merge(sa, sb))
        }
    });
    job_of_task(t, DATA_KIND_UNIT.get().clone())
}

/// `Lake.Job.mix self other`.
#[lean_obj::lean_export("Lake.Job.mix", erased = [0, 1], red_arg(x2, x3))]
pub fn mix(x: Obj, y: Obj) -> Obj {
    mix_core(x, &y)
}

/// `Job.traceRoot a caption`: a finished job of `a` with a nil trace of the caption (anonymous
/// kind).
fn trace_root(a: Obj, caption: LString) -> Obj {
    let s = crate::build::job_basic::job_state(
        LArray::<Obj>::new().into_obj(),
        crate::build::trace::build_trace_nil(caption),
        Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    );
    let task = lean_obj::LTask::pure(eresult(0, a, s));
    job_of_task(task.into_obj(), Obj::boxed(0))
}

/// `Lake.Job.mixList jobs traceCaption`: `jobs.foldr (·.mix ·) (traceRoot () traceCaption)`.
#[lean_obj::lean_export("Lake.Job.mixList", erased = [0], red_arg(x1, x2))]
pub fn mix_list(jobs: lean_types::List<Obj>, caption: LString) -> Obj {
    let all: Vec<Obj> = jobs.iter().cloned().collect();
    all.iter()
        .rev()
        .fold(trace_root(Obj::boxed(0), caption), |acc, j| {
            mix_core(j.clone(), &acc)
        })
}

/// `jobs.foldl (fun s j => s.zipWith (sync := true) (f · i ·) j) s` (`i`: the job's index), as one
/// job of an anonymous kind: it waits for `s` and every job in order, then folds `f` and the
/// states' merges in one closure, where the accumulated value and state stay exclusive and grow in
/// place (spec 031 FR21). Its result is the steps' (a failed job: an error at position 0, every
/// state merged); only no intermediate job exists. Through one `zipWith` per job, a step whose job
/// was unfinished ran as a task, whose result is resolved multi-threaded and so never exclusive:
/// every later step copied the accumulator (Mathlib.lean's 7,000 imports).
pub(crate) fn zip_fold(
    s: Obj,
    jobs: Vec<Obj>,
    f: impl Fn(Obj, usize, Obj) -> Obj + Send + Sync + 'static,
) -> Obj {
    if jobs.is_empty() {
        return s;
    }
    let first = take_task(s);
    let tasks: Vec<lean_obj::Shared<Obj>> = jobs
        .iter()
        .map(|j| lean_obj::Shared::new(job_field(j, 0)))
        .collect();
    drop(jobs);
    // One task finished once `s` and every job are, in order (a `sync` bind of a finished task
    // is the next task itself).
    let mut wait = first.clone();
    for t in &tasks {
        let t = t.clone();
        let next = Closure::from_fn(1, move |_| t.get().clone());
        wait = task_bind_core(wait, next.into_obj(), 0, 1, 0);
    }
    let first = lean_obj::Shared::new(first);
    let fold = Closure::from_fn(1, move |_| {
        let value = |t: &Obj| lean_obj::LTask::<Obj>::cast_ref(t).get().clone();
        let (mut tag, mut acc, mut state) = take_result_parts(value(first.get()));
        for (i, t) in tasks.iter().enumerate() {
            let (ty, b, sb) = take_result_parts(value(t.get()));
            if tag == 0 && ty == 0 {
                acc = f(acc, i, b);
            } else {
                tag = 1;
                acc = Nat::from_u64(0).into_obj();
            }
            state = merge(state, sb);
        }
        eresult(tag, acc, state)
    });
    job_of_task(task_map_core(fold.into_obj(), wait, 0, 1, 0), Obj::boxed(0))
}

/// `Lake.Job.mixArray jobs traceCaption`: `jobs.foldl (·.mix ·) (traceRoot () traceCaption)`.
#[lean_obj::lean_export("Lake.Job.mixArray", erased = [0], boxed, red_arg(x1 borrowed, x2), red_arg_boxed)]
pub fn mix_array(jobs: &LArray<Obj>, caption: LString) -> Obj {
    let init = trace_root(Obj::boxed(0), caption);
    if jobs.is_empty() {
        return init;
    }
    let jobs: Vec<Obj> = jobs.iter().cloned().collect();
    let j = zip_fold(init, jobs, |_, _, _| Obj::boxed(0));
    // `mix`'s jobs are of the unit kind.
    let mut j = j;
    j.make_mut()
        .expect("a Job")
        .set(1, DATA_KIND_UNIT.get().clone());
    j
}

/// `zipWith (sync := true) g acc job` of a collection step (anonymous kind).
fn collect_step(x: Obj, y: &Obj, g: fn(Obj, Obj) -> Obj) -> Obj {
    let t = zip_tasks(take_task(x), job_field(y, 0), 0, true, move |rx, ry| {
        let (tx, a, sa) = take_result_parts(rx);
        let (ty, b, sb) = take_result_parts(ry);
        if tx == 0 && ty == 0 {
            eresult(0, g(a, b), merge(sa, sb))
        } else {
            eresult(1, Nat::from_u64(0).into_obj(), merge(sa, sb))
        }
    });
    job_of_task(t, Obj::boxed(0))
}

/// `Lake.Job.collectList jobs traceCaption`: `jobs.foldr (zipWith (sync := true) List.cons)
/// (traceRoot [] traceCaption)`.
#[lean_obj::lean_export("Lake.Job.collectList", erased = [0], red_arg(x1, x2))]
pub fn collect_list(jobs: lean_types::List<Obj>, caption: LString) -> Obj {
    let all: Vec<Obj> = jobs.iter().cloned().collect();
    all.iter()
        .rev()
        .fold(trace_root(Obj::boxed(0), caption), |acc, j| {
            collect_step(j.clone(), &acc, |a, l| Obj::new_ctor(1, [a, l], 0).finish())
        })
}

/// `Lake.Job.collectArray jobs traceCaption`: `jobs.foldl (zipWith (sync := true) Array.push)
/// (traceRoot (Array.mkEmpty jobs.size) traceCaption)`.
#[lean_obj::lean_export("Lake.Job.collectArray", erased = [0], boxed, red_arg(x1 borrowed, x2), red_arg_boxed)]
pub fn collect_array(jobs: &LArray<Obj>, caption: LString) -> Obj {
    let init = trace_root(LArray::<Obj>::new().into_obj(), caption);
    let jobs: Vec<Obj> = jobs.iter().cloned().collect();
    zip_fold(init, jobs, |arr, _, a| {
        LArray::<Obj>::from_obj(arr).push(a).into_obj()
    })
}

/// Whether the job `j` is done.
pub(crate) fn is_done(j: &Obj) -> bool {
    let task = j.ctor().expect("a Job").field(0);
    lean_types::Task::<Obj>::cast_ref(task).try_get().is_some()
}

/// The job that `end` makes of the result of the job `j`, a failure's too.
pub(crate) fn after(j: &Obj, end: impl Fn(&Obj) -> Obj + Send + Sync + 'static) -> Obj {
    let next = Closure::from_fn(1, move |args| job_field(&end(&args[0]), 0));
    let task = task_bind_core(job_field(j, 0), next.into_obj(), 0, 0, 0);
    job_of_task(task, Obj::boxed(0))
}

/// `Lake.Job.wait self`: the job's result, once its task has finished.
#[lean_obj::lean_export("Lake.Job.wait", erased = [0], world, boxed)]
pub fn wait(j: Obj) -> Obj {
    let task = lean_types::Task::<Obj>::from_obj(job_field(&j, 0));
    lean_types::externs::init::system::io::io_wait(task)
}

// ----- Spawning jobs and continuing them: `sync`, `async`, `mapM`, `bindM`, with
// `withLoggedIO` (a job's standard output and error captured into its log), cancellation and
// waiting.

lean_obj::import! {
    /// `ST.Prim.Ref.get`.
    fn st_ref_get_j(r: &Obj) -> Obj = "lean_st_ref_get";
    /// `ST.Prim.mkRef`.
    fn st_mk_ref_j(a: Obj) -> Obj = "lean_st_mk_ref";
}

/// The SpawnM/JobM context: index build function, package, call stack, store and build context,
/// shared with the task threads.
#[derive(Clone)]
pub(crate) struct Ctx {
    fetch: lean_obj::Shared<Obj>,
    pkg: lean_obj::Shared<Obj>,
    stack: lean_obj::Shared<Obj>,
    store: lean_obj::Shared<Obj>,
    ctx: lean_obj::Shared<Obj>,
}

impl Ctx {
    pub(crate) fn new(
        fetch: Obj,
        pkg: &LOption<Obj>,
        stack: &Obj,
        store: &Store,
        ctx: &Obj,
    ) -> Ctx {
        Ctx {
            fetch: lean_obj::Shared::new(fetch),
            pkg: lean_obj::Shared::new(pkg.as_obj().clone()),
            stack: lean_obj::Shared::new(stack.clone()),
            store: lean_obj::Shared::new(store.as_obj().clone()),
            ctx: lean_obj::Shared::new(ctx.clone()),
        }
    }

    /// Runs `f` with a `JobM` built from this `Ctx` and `state`.
    pub(crate) fn with_job_m<R>(
        &self,
        state: Obj,
        f: impl FnOnce(&mut crate::build::job_m::JobM<'_>) -> R,
    ) -> R {
        let pkg = LOption::<Obj>::cast_ref(self.pkg.get());
        let store = Store::cast_ref(self.store.get());
        let mut jm = crate::build::job_m::JobM::of(
            self.fetch.get(),
            pkg,
            self.stack.get(),
            store,
            self.ctx.get(),
            state,
        );
        f(&mut jm)
    }

    /// Runs `f` with what a build function is given.
    pub(crate) fn with_cx<R>(&self, f: impl FnOnce(&crate::build::in_memory::Cx<'_>) -> R) -> R {
        f(&crate::build::in_memory::Cx {
            fetch: self.fetch.get().clone(),
            pkg: LOption::<Obj>::cast_ref(self.pkg.get()),
            stack: self.stack.get(),
            store: Store::cast_ref(self.store.get()),
            ctx: self.ctx.get(),
        })
    }

    /// `act.toFn fetch pkg? stack store ctx s` (a `JobM` action).
    fn run(&self, act: &Obj, s: Obj) -> Obj {
        let args = vec![
            self.fetch.get().clone(),
            self.pkg.get().clone(),
            self.stack.get().clone(),
            self.store.get().clone(),
            self.ctx.get().clone(),
            s,
            Obj::boxed(0),
        ];
        Closure::cast_ref(act).apply(args)
    }

    /// Whether the build's cancellation token (`BuildContext.cancelTk?`, field 6) is set
    /// (`CancelToken.isSet`: its flag, field 1, an `IO.Ref Bool`).
    pub(crate) fn canceled(&self) -> bool {
        let tk = self.ctx.get().ctor().expect("a BuildContext").field(6);
        match tk.ctor() {
            Some(some) => {
                let tk = some.field(0);
                st_ref_get_j(tk.ctor().expect("a CancelToken").field(1)).unbox() == Some(1)
            }
            None => false,
        }
    }
}

/// A default `JobState` (`{}`).
fn default_state() -> Obj {
    crate::build::job_basic::job_state(
        LArray::<Obj>::new().into_obj(),
        crate::build::trace::build_trace_nil(LString::new("<nil>")),
        Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    )
}

/// `(withLoggedIO act).toFn fetch pkg? stack store ctx s`: `act` with the thread's standard
/// output and error redirected into a buffer (restored afterwards); on success, non-empty
/// output is logged as `stdout/stderr:` information.
fn with_logged_io(c: &Ctx, act: &Obj, s: Obj) -> Obj {
    use slean_init::system::init::system::io::of_buffer;
    let empty = Obj::new_ctor(
        0,
        [
            lean_obj::LByteArray::new().into_obj(),
            Nat::from_u64(0).into_obj(),
        ],
        0,
    )
    .finish();
    let buf = st_mk_ref_j(empty);
    let stream = of_buffer(buf.clone());
    let old_out = lean_types::externs::init::system::io::set_stdout(stream.clone());
    let old_err = lean_types::externs::init::system::io::set_stderr(stream);
    let r = c.run(act, s);
    let _ = lean_types::externs::init::system::io::set_stdout(old_out);
    let _ = lean_types::externs::init::system::io::set_stderr(old_err);
    let (tag, a, s) = result_parts(&r);
    if tag != 0 {
        return r;
    }
    let data = st_ref_get_j(&buf)
        .ctor()
        .expect("a Buffer")
        .field(0)
        .clone();
    let bytes = lean_obj::LByteArray::cast_ref(&data).as_slice().to_vec();
    // `String.fromUTF8!`: invalid UTF-8 panics, with the empty string as the value.
    let out = match String::from_utf8(bytes) {
        Ok(out) => out,
        Err(_) => {
            let _: Obj = lean_types::externs::init::prelude::panic_core(
                &lean_types::init::prelude::Inhabited::mk(LString::new("").into_obj()),
                LString::new(
                    "PANIC at String.fromUTF8! Init.Data.String.Basic:193:46: invalid UTF-8 string",
                ),
            );
            String::new()
        }
    };
    if out.is_empty() {
        return eresult(0, a, s);
    }
    let entry = Obj::new_ctor(
        0,
        [LString::new(&format!(
            "stdout/stderr:\n{}",
            slean_base::chars::trim_ascii(&out)
        ))
        .into_obj()],
        1,
    )
    .u8(0, crate::util::elog::INFO)
    .finish();
    eresult(0, a, crate::build::job_basic::job_state_log_entry(entry, s))
}

/// `Job.ofTask task caption` with the kind.
fn job_with(task: Obj, kind: Obj, caption: Obj) -> Obj {
    Obj::new_ctor(0, [task, kind, caption], 1).u8(0, 0).finish()
}

/// `Lake.Job.sync act caption`: `act` run now, in a new job state.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Job.sync", erased = [0], world, boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn sync(
    kind: Obj,
    act: Obj,
    caption: LString,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    _trace: &Obj,
) -> Obj {
    let c = Ctx::new(fetch, pkg, stack, store, ctx);
    let r = with_logged_io(&c, &act, default_state());
    let task = lean_obj::LTask::pure(r);
    job_with(task.into_obj(), kind, caption.into_obj())
}

/// `Lake.Job.async act prio caption`: `act` run as a task of the priority, in a new job state.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Job.async", erased = [0], world, boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn job_async(
    kind: Obj,
    act: Obj,
    prio: Nat,
    caption: LString,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    _trace: &Obj,
) -> Obj {
    let c = Ctx::new(fetch, pkg, stack, store, ctx);
    let act = lean_obj::Shared::new(act);
    let body = Closure::from_fn(1, move |_world| {
        with_logged_io(&c, act.get(), default_state())
    });
    let task: lean_types::Task<Obj> =
        lean_types::externs::init::system::io::base_io_as_task(body.into_obj(), prio);
    job_with(task.into_obj(), kind, caption.into_obj())
}

/// `_private.Lake.Build.Job.Monad.0.Lake.Job.canceledResult s`: an error at the log's end, with
/// the `canceled after earlier build failure` trace entry and the canceled flag.
#[lean_obj::lean_export("_private.Lake.Build.Job.Monad.0.Lake.Job.canceledResult", erased = [0], red_arg(x1))]
pub fn canceled_result(s: Obj) -> Obj {
    let pos = s.ctor().expect("a JobState").field(0).clone();
    let pos = Nat::from_u64(LArray::<Obj>::cast_ref(&pos).len() as u64).into_obj();
    let entry = Obj::new_ctor(
        0,
        [LString::new("canceled after earlier build failure").into_obj()],
        1,
    )
    .u8(0, 0)
    .finish();
    let mut s = crate::build::job_basic::job_state_log_entry(entry, s);
    s.make_mut().expect("a JobState").set_u8(2, 1);
    eresult(1, pos, s)
}

/// `{self with task, kind}` (`Job.bindTask`).
fn with_task(j: &Obj, task: Obj, kind: Obj) -> Obj {
    let c = j.ctor().expect("a Job");
    Obj::new_ctor(0, [task, kind, c.field(2).clone()], 1)
        .u8(0, c.u8(0))
        .finish()
}

/// `{s with trace := mixTrace trace s.trace}`.
fn mixed_state(trace: &Obj, s: Obj) -> Obj {
    let st = s.ctor().expect("a JobState").field(1).clone();
    with_trace(s, crate::build::trace::build_trace_mix(trace.clone(), st))
}

/// Outcome of a continuation passed to [`bind_job_task`]: either an already-finished `EResult`
/// (`Done`) or a `Task (EResult ...)` (`Async`, e.g. an `IO.Promise` resolved by `lean_runner`).
pub(crate) enum JobStep {
    Done(Obj),
    Async(Obj),
}

/// Creates a fresh `(promise, task)` pair where `task : Task α` resolves directly to `val` once
/// [`resolve_promise`] is called on `promise` (unwrapping `Option α` inline via `sync = 1`).
pub(crate) fn promise_task() -> (lean_obj::Shared<Obj>, Obj) {
    let p = lean_types::externs::init::system::promise::new::<Obj>();
    let opt_task = lean_types::externs::init::system::promise::result_q(&p);
    let unwrap = Closure::from_fn(1, move |args| {
        args[0]
            .ctor()
            .expect("Lake lean_runner promise dropped without resolving")
            .field(0)
            .clone()
    });
    let task = task_map_core(unwrap.into_obj(), opt_task.into_obj(), 0, 1, 0);
    (lean_obj::Shared::new(p.into_obj()), task)
}

/// Resolves a promise created by [`promise_task`] with `value`.
pub(crate) fn resolve_promise(promise: &lean_obj::Shared<Obj>, value: Obj) {
    let p = lean_types::init::system::promise::Promise::<Obj>::cast_ref(promise.get());
    let _ = lean_types::externs::init::system::promise::resolve(value, p);
}

/// Like [`map_m`], except `body` runs directly in Rust and may return either a finished `EResult`
/// (`JobStep::Done`, zero overhead) or an asynchronous `Task` (`JobStep::Async`), freeing the
/// `TaskManager` worker immediately while waiting for an external or in-process slot (spec 044 DEC-8).
#[allow(clippy::too_many_arguments)]
pub(crate) fn bind_job_task(
    kind: Obj,
    j: Obj,
    body: impl Fn(Ctx, Obj, Obj) -> JobStep + Send + Sync + 'static,
    sync: bool,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    let c = Ctx::new(fetch, pkg, stack, store, ctx);
    let trace = lean_obj::Shared::new(trace.clone());
    let k = Closure::from_fn(2, move |args| {
        let (tag, a, s) = result_parts(&args[0]);
        if tag != 0 {
            return lean_obj::LTask::pure(args[0].clone()).into_obj();
        }
        if c.canceled() {
            return lean_obj::LTask::pure(canceled_result(s)).into_obj();
        }
        let s = mixed_state(trace.get(), s);
        match body(c.clone(), a, s) {
            JobStep::Done(r) => lean_obj::LTask::pure(r).into_obj(),
            JobStep::Async(t) => t,
        }
    });
    let task = lean_types::Task::<Obj>::from_obj(job_field(&j, 0));
    let t: lean_types::Task<Obj> = lean_types::externs::init::system::io::base_io_bind_task(
        task,
        k.into_obj(),
        Nat::from_u64(0),
        sync,
    );
    with_task(&j, t.into_obj(), kind)
}

/// `Lake.Job.mapM self f prio sync`: `f` on the job's value, in a task once it has finished
/// (an error passes through; a set cancellation token cancels the continuation).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Job.mapM", erased = [0, 1], world, boxed, red_arg(x2, x3, x4, x5, x6, x7, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn map_m(
    kind: Obj,
    j: Obj,
    f: Obj,
    prio: Nat,
    sync: bool,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    let c = Ctx::new(fetch, pkg, stack, store, ctx);
    let f = lean_obj::Shared::new(f);
    let trace = lean_obj::Shared::new(trace.clone());
    let k = Closure::from_fn(2, move |args| {
        let (tag, a, s) = result_parts(&args[0]);
        if tag != 0 {
            return args[0].clone();
        }
        if c.canceled() {
            return canceled_result(s);
        }
        let s = mixed_state(trace.get(), s);
        let act = Closure::cast_ref(f.get()).apply1(a);
        with_logged_io(&c, &act, s)
    });
    let task = lean_types::Task::<Obj>::from_obj(job_field(&j, 0));
    let t: lean_types::Task<Obj> =
        lean_types::externs::init::system::io::base_io_map_task(k.into_obj(), task, prio, sync);
    with_task(&j, t.into_obj(), kind)
}

/// `Lake.Job.bindM self f prio sync`: the job `f` makes of the job's value, its result merged
/// into the first job's state (its error position offset by the first log's size).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Job.bindM", erased = [0, 1], world, boxed, red_arg(x2, x3, x4, x5, x6, x7, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn bind_m(
    kind: Obj,
    j: Obj,
    f: Obj,
    prio: Nat,
    sync: bool,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    let c = Ctx::new(fetch, pkg, stack, store, ctx);
    let f = lean_obj::Shared::new(f);
    let trace = lean_obj::Shared::new(trace.clone());
    let p = prio_u32(&prio);
    let k = Closure::from_fn(2, move |args| {
        let (tag, a, sa) = result_parts(&args[0]);
        if tag != 0 {
            return lean_obj::LTask::pure(args[0].clone()).into_obj();
        }
        if c.canceled() {
            return lean_obj::LTask::pure(canceled_result(sa)).into_obj();
        }
        let sa = mixed_state(trace.get(), sa);
        let act = Closure::cast_ref(f.get()).apply1(a);
        let r = with_logged_io(&c, &act, sa);
        let (tag, job, sa) = result_parts(&r);
        if tag != 0 {
            return lean_obj::LTask::pure(r).into_obj();
        }
        let sa = lean_obj::Shared::new(sa);
        let merge_k = Closure::from_fn(1, move |args| {
            let (tb, b, sb) = result_parts(&args[0]);
            let sa = sa.get().clone();
            let size = LArray::<Obj>::cast_ref(sa.ctor().expect("a JobState").field(0)).len();
            let tr = sb.ctor().expect("a JobState").field(1).clone();
            let s = with_trace(merge(sa, sb), tr);
            if tb == 0 {
                eresult(0, b, s)
            } else {
                let e = Nat::cast_ref(&b).to_u64().unwrap_or(0) + size as u64;
                eresult(1, Nat::from_u64(e).into_obj(), s)
            }
        });
        task_map_core(merge_k.into_obj(), job_field(&job, 0), p, 1, 0)
    });
    let task = lean_types::Task::<Obj>::from_obj(job_field(&j, 0));
    let t: lean_types::Task<Obj> =
        lean_types::externs::init::system::io::base_io_bind_task(task, k.into_obj(), prio, sync);
    with_task(&j, t.into_obj(), kind)
}

/// `Lake.Job.await self`: the job's log replayed into the current one, then its value; on its
/// failure (v4.37), the failure's position offset by the current log's position before the
/// replay, so that it points into the current log.
#[lean_obj::lean_export("Lake.Job.await", erased = [0], world, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn job_await(j: Obj, log: Obj) -> Obj {
    let r = wait(j);
    let (tag, a, s) = result_parts(&r);
    let mut log = crate::util::elog::Log::of(log);
    let ini = log.pos();
    let entries = s.ctor().expect("a JobState").field(0).clone();
    for e in LArray::<Obj>::cast_ref(&entries).iter() {
        log.push_entry(e.clone());
    }
    if tag == 0 {
        log.finish(Ok(a))
    } else {
        let n = Nat::cast_ref(&a).to_u64().unwrap_or(0) as usize;
        log.finish(Err(crate::util::elog::Failed(ini + n)))
    }
}

/// `Lake.Job.waitUnlessCanceled? self`: the job's value, `none` if it failed, or (if it was
/// canceled) the current job canceled too.
#[lean_obj::lean_export("Lake.Job.waitUnlessCanceled?", erased = [0], world, boxed, red_arg(x1, x7, void), red_arg_boxed)]
pub fn wait_unless_canceled_q(
    j: Obj,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    let r = wait(j);
    let (tag, a, s) = result_parts(&r);
    if tag == 0 {
        return m.finish(Ok(LOption::some(a).into_obj()));
    }
    if s.ctor().expect("a JobState").u8(2) != 0 {
        m.set_canceled();
        let pos = m.log.pos();
        return m.finish(Err(crate::util::elog::Failed(pos)));
    }
    m.finish(Ok(LOption::<Obj>::none().into_obj()))
}

// ----- Input file and directory jobs (`Lake.Build.Common`): a file's trace (its path, content
// hash and modification time) computed in an asynchronous job.

lean_obj::global! {
    pub static DATA_KIND_FILE_PATH: Obj = "l_Lake_instDataKindFilePath";
}

/// The `JobM` action computing the file's trace (`BuildTrace.compute`, the hash first) as the
/// job's trace, then returning the path.
fn input_file_action(path: lean_types::init::system::file_path::FilePath, text: bool) -> Obj {
    use lean_types::init::system::file_path::FilePathApi;
    let path = lean_obj::Shared::new(path);
    Closure::from_fn(7, move |args| {
        let pkg = LOption::<Obj>::cast_ref(&args[1]);
        let store = Store::cast_ref(&args[3]);
        let mut m = JobM::of(&args[0], pkg, &args[2], store, &args[4], args[5].clone());
        let p = path.get();
        let r = (|| {
            let hash = m.log.io(crate::build::trace::compute_file_hash(p, text))?;
            let mtime = m.log.io(crate::build::trace::get_file_m_time(p))?;
            Ok((hash, mtime))
        })();
        match r {
            Ok((hash, mtime)) => {
                let t = crate::build::trace::trace(
                    p.to_string().clone(),
                    crate::build::trace::no_inputs(),
                    hash,
                    mtime.into_obj(),
                );
                m.set_trace(t);
                m.finish(Ok(p.clone().into_obj()))
            }
            Err(f) => m.finish(Err(f)),
        }
    })
    .into_obj()
}

/// `Lake.inputFile path text`: `inputTextFile` or `inputBinFile`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.inputFile", world, boxed)]
pub fn input_file(
    path: lean_types::init::system::file_path::FilePath,
    text: bool,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    job_async(
        DATA_KIND_FILE_PATH.get().clone(),
        input_file_action(path, text),
        Nat::from_u64(0),
        LString::new(""),
        fetch,
        pkg,
        stack,
        store,
        ctx,
        trace,
    )
}

/// `Lake.inputBinFile path`: a job of the binary file's trace (byte-identical content).
#[lean_obj::lean_export("Lake.inputBinFile", world, boxed, red_arg(x0, x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn input_bin_file(
    path: lean_types::init::system::file_path::FilePath,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    input_file(path, false, fetch, pkg, stack, store, ctx, trace)
}

/// `Lake.inputTextFile path`: a job of the text file's trace (line endings normalized).
#[lean_obj::lean_export("Lake.inputTextFile", world, boxed, red_arg(x0, x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn input_text_file(
    path: lean_types::init::system::file_path::FilePath,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    input_file(path, true, fetch, pkg, stack, store, ctx, trace)
}

/// `Lake.inputDir path text filter`: an asynchronous job of the directory's files (walked
/// recursively, without directories, kept by `filter`, sorted by path), then the collection of
/// their input file jobs (caption: the directory).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.inputDir", world, boxed)]
pub fn input_dir(
    path: lean_types::init::system::file_path::FilePath,
    text: bool,
    filter: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    use lean_types::init::system::file_path::{FilePath, FilePathApi};
    let p = lean_obj::Shared::new(path.clone());
    let filter = lean_obj::Shared::new(filter);
    let walk = Closure::from_fn(7, move |args| {
        let pkg = LOption::<Obj>::cast_ref(&args[1]);
        let store = Store::cast_ref(&args[3]);
        let mut m = JobM::of(&args[0], pkg, &args[2], store, &args[4], args[5].clone());
        // `walkDir`'s default `enter`: every directory.
        let enter = Closure::from_fn(2, |_| lean_obj::closure::est_out(Ok(Obj::boxed(1))));
        let r = (|| {
            let all = m.log.io(slean_init::system::init::system::io::walk_dir(
                p.get().clone(),
                enter.into_obj(),
            ))?;
            let f = Closure::cast_ref(filter.get());
            let mut ps: Vec<FilePath> = all
                .iter()
                .filter(|q| {
                    !slean_init::system::init::system::io::is_dir(q)
                        && f.apply1((*q).clone().into_obj()).unbox() == Some(1)
                })
                .cloned()
                .collect();
            slean_base::sort::qsort(&mut ps, |a, b| {
                a.to_string().as_bytes() < b.to_string().as_bytes()
            });
            Ok(LArray::from_vec(ps).into_obj())
        })();
        m.finish(r)
    });
    let job = job_async(
        Obj::boxed(0),
        walk.into_obj(),
        Nat::from_u64(0),
        LString::new(""),
        fetch.clone(),
        pkg,
        stack,
        store,
        ctx,
        trace,
    );
    let dir = lean_obj::Shared::new(path);
    // `fun ps => Job.collectArray (traceCaption := path.toString) <$> ps.mapM (inputFile · text)`:
    // the files' value and the `JobM` arguments.
    let k = Closure::from_fn(8, move |args| {
        let state = args[6].clone();
        let trace = state.ctor().expect("a JobState").field(1).clone();
        let pkg = LOption::<Obj>::cast_ref(&args[2]);
        let store = Store::cast_ref(&args[4]);
        let jobs: Vec<Obj> = LArray::<FilePath>::cast_ref(&args[0])
            .iter()
            .map(|q| {
                input_file(
                    q.clone(),
                    text,
                    args[1].clone(),
                    pkg,
                    &args[3],
                    store,
                    &args[5],
                    &trace,
                )
            })
            .collect();
        let caption = dir.get().to_string().clone();
        let coll = collect_array(&LArray::from_vec(jobs), caption);
        eresult(0, coll, state)
    });
    bind_m(
        Obj::boxed(0),
        job,
        k.into_obj(),
        Nat::from_u64(0),
        false,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        trace,
    )
}

// ----- Link arguments (`Lake.Build.Common`). A `Dynlib` holds its `path`, `name`, `deps` and
// `runtimeOnlyDeps`.

fn dynlib_name(lib: &Obj) -> &LString {
    LString::cast_ref(lib.ctor().expect("a Dynlib").field(1))
}

/// `_private.Lake.Build.Common.0.Lake.mkLinkObjArgs objs libs`: the objects, then `-L<dir>`
/// (when the library has a directory) and `-l<name>` of each library.
#[lean_obj::lean_export("_private.Lake.Build.Common.0.Lake.mkLinkObjArgs", boxed)]
pub fn mk_link_obj_args(
    objs: &LArray<lean_types::init::system::file_path::FilePath>,
    libs: &LArray<Obj>,
) -> LArray<LString> {
    use lean_types::init::system::file_path::FilePathApi;
    let mut args: Vec<LString> = objs.iter().map(|o| o.to_string().clone()).collect();
    for lib in libs.iter() {
        if let Some(dir) = crate::config::dynlib::dir_q(lib.clone()).get() {
            args.push(LString::new(&format!("-L{}", dir.to_string().as_str())));
        }
        args.push(LString::new(&format!("-l{}", dynlib_name(lib).as_str())));
    }
    LArray::from_vec(args)
}

/// `mkLinkOrder.go lib ps v o`: the library pushed (every time it is reached), then, the first
/// time, its dependencies; a library on its own path `ps` is a cycle (the path from it).
fn link_order_go(
    lib: &Obj,
    ps: &mut Vec<String>,
    v: &mut std::collections::BTreeSet<String>,
    o: &mut Vec<Obj>,
) -> Result<(), Vec<String>> {
    o.push(lib.clone());
    let name = dynlib_name(lib).as_str().to_string();
    if v.contains(&name) {
        return Ok(());
    }
    if ps.contains(&name) {
        let mut cycle = vec![name];
        cycle.extend(ps.iter().rev().cloned());
        return Err(cycle);
    }
    ps.push(name.clone());
    v.insert(name);
    let deps = lib.ctor().expect("a Dynlib").field(2).clone();
    for d in LArray::<Obj>::cast_ref(&deps).iter() {
        let r = link_order_go(d, ps, v, o);
        if r.is_err() {
            ps.pop();
            return r;
        }
    }
    ps.pop();
    Ok(())
}

/// `mkLinkOrder libs`, its error written to `log`.
fn mk_link_order_in(
    log: &mut crate::util::elog::Log,
    libs: &LArray<Obj>,
) -> Result<Vec<Obj>, crate::util::elog::Failed> {
    let mut v = std::collections::BTreeSet::new();
    let mut o = Vec::new();
    for lib in libs.iter() {
        let mut ps = Vec::new();
        if let Err(cycle) = link_order_go(lib, &mut ps, &mut v, &mut o) {
            let lines: Vec<String> = cycle.iter().map(|n| format!("  {n}")).collect();
            return Err(log.error(&format!("library dependency cycle:\n{}", lines.join("\n"))));
        }
    }
    Ok(o)
}

/// `Lake.mkLinkOrder libs`: the libraries before their dependencies (by name); a dependency
/// cycle is an error.
#[lean_obj::lean_export("Lake.mkLinkOrder", world, boxed, red_arg(x0 borrowed, x6, void), red_arg_boxed)]
pub fn mk_link_order(
    libs: &LArray<Obj>,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    let r = mk_link_order_in(&mut m.log, libs).map(|o| LArray::from_vec(o).into_obj());
    m.finish(r)
}

/// `mkLinkArgs objs libs linkDeps`, its error written to `log`.
pub(crate) fn mk_link_args_in(
    log: &mut crate::util::elog::Log,
    objs: &LArray<lean_types::init::system::file_path::FilePath>,
    libs: &LArray<Obj>,
    link_deps: bool,
) -> Result<LArray<LString>, crate::util::elog::Failed> {
    let libs = if link_deps {
        LArray::from_vec(mk_link_order_in(log, libs)?)
    } else {
        LArray::new()
    };
    Ok(mk_link_obj_args(objs, &libs))
}

/// `Lake.mkLinkArgs objs libs linkDeps`: the objects' link arguments, with the libraries (in link
/// order) only when `linkDeps`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.mkLinkArgs", world, boxed)]
pub fn mk_link_args(
    objs: &LArray<lean_types::init::system::file_path::FilePath>,
    libs: &LArray<Obj>,
    link_deps: bool,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    let r = mk_link_args_in(&mut m.log, objs, libs, link_deps).map(|a| a.into_obj());
    m.finish(r)
}

/// `_private.Lake.Build.Common.0.Lake.mkLeanLinkArgs objs libs args linkDeps sharedLean`: the link
/// arguments, `args`, `-L` and Lean's library directory, then Lean's (shared or static) link
/// flags. The Lean installation is the workspace's (`BuildContext.toContext`, field 1; its
/// `lakeEnv`, field 0; its `lean`, field 1).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Common.0.Lake.mkLeanLinkArgs", world, boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x3, x4, x9 borrowed, x10, void), red_arg_boxed)]
pub fn mk_lean_link_args(
    objs: &LArray<lean_types::init::system::file_path::FilePath>,
    libs: &LArray<Obj>,
    args: &LArray<LString>,
    link_deps: bool,
    shared_lean: bool,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    use lean_types::init::system::file_path::FilePathApi;
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    let lean = {
        let ws = ctx.ctor().expect("a BuildContext").field(1);
        let env = ws.ctor().expect("a Workspace").field(0);
        env.ctor().expect("an Env").field(1).clone()
    };
    let r = mk_link_args_in(&mut m.log, objs, libs, link_deps).map(|base| {
        let mut out: Vec<LString> = base.iter().cloned().collect();
        out.extend(args.iter().cloned());
        out.push(LString::new("-L"));
        let lib_dir = lean_types::init::system::file_path::FilePath::cast_ref(
            lean.ctor().expect("a LeanInstall").field(3),
        );
        out.push(lib_dir.to_string().clone());
        out.extend(
            crate::config::install_path::lean_install_cc_link_flags(shared_lean, &lean)
                .iter()
                .cloned(),
        );
        LArray::from_vec(out).into_obj()
    });
    m.finish(r)
}

// ----- Job.Basic's mapping and constant jobs (`Lake/Build/Job/Basic.lean`).

fn job_with_task(this: &Obj, task: Obj, kind: Obj) -> Obj {
    let c = this.ctor().expect("a Job");
    Obj::new_ctor(0, [task, kind, c.field(2).clone()], 1)
        .u8(0, c.u8(0))
        .finish()
}

/// `Lake.Job.mapResult f self prio sync`: the job with its task mapped by `f` and the kind.
#[lean_obj::lean_export("Lake.Job.mapResult", erased = [0, 1], boxed)]
pub fn job_map_result(kind: Obj, f: Obj, this: Obj, prio: Nat, sync: bool) -> Obj {
    let task = this.ctor().expect("a Job").field(0).clone();
    let t = task_map_core(f, task, prio_u32(&prio), u8::from(sync), 0);
    job_with_task(&this, t, kind)
}

/// `Lake.Job.mapOk f self prio sync`: `f` on a successful result's value and state; errors
/// kept.
#[lean_obj::lean_export("Lake.Job.mapOk", erased = [0, 1], boxed)]
pub fn job_map_ok(kind: Obj, f: Obj, this: Obj, prio: Nat, sync: bool) -> Obj {
    let fs = lean_obj::Shared::new(f);
    let g = Closure::from_fn(1, move |args| {
        let c = args[0].ctor().expect("a JobResult");
        if c.tag() == 0 {
            Closure::cast_ref(fs.get()).apply2(c.field(0).clone(), c.field(1).clone())
        } else {
            args[0].clone()
        }
    })
    .into_obj();
    job_map_result(kind, g, this, prio, sync)
}

/// `Lake.Job.map f self prio sync`: `f` on a successful result's value.
#[lean_obj::lean_export("Lake.Job.map", erased = [0, 1], boxed)]
pub fn job_map(kind: Obj, f: Obj, this: Obj, prio: Nat, sync: bool) -> Obj {
    let fs = lean_obj::Shared::new(f);
    let g = Closure::from_fn(1, move |args| {
        let c = args[0].ctor().expect("a JobResult");
        if c.tag() == 0 {
            let v = Closure::cast_ref(fs.get()).apply1(c.field(0).clone());
            Obj::new_ctor(0, [v, c.field(1).clone()], 0).finish()
        } else {
            args[0].clone()
        }
    })
    .into_obj();
    job_map_result(kind, g, this, prio, sync)
}

/// `Lake.Job.pure a log caption`: a finished job of `a` with the log.
#[lean_obj::lean_export("Lake.Job.pure", erased = [0])]
pub fn job_pure(kind: Obj, a: Obj, log: Obj, caption: LString) -> Obj {
    let st = crate::build::job_basic::job_state(
        log,
        crate::build::trace::build_trace_nil(LString::new("<nil>")),
        Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    );
    let r = Obj::new_ctor(0, [a, st], 0).finish();
    crate::build::job_basic::of_task(kind, lean_obj::LTask::pure(r).into_obj(), caption)
}

/// `Lake.Job.traceRoot a caption`: a finished job of `a` whose trace is `caption`'s nil trace
/// (anonymous, uncaptioned).
#[lean_obj::lean_export("Lake.Job.traceRoot", erased = [0])]
pub fn job_trace_root(a: Obj, caption: LString) -> Obj {
    let st = crate::build::job_basic::job_state(
        LArray::<Obj>::new().into_obj(),
        crate::build::trace::build_trace_nil(caption),
        Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    );
    let r = Obj::new_ctor(0, [a, st], 0).finish();
    crate::build::job_basic::of_task(
        Obj::boxed(0),
        lean_obj::LTask::pure(r).into_obj(),
        LString::new(""),
    )
}

/// `Lake.Job.wait? self`: the job's value once finished, if it succeeded.
#[lean_obj::lean_export("Lake.Job.wait?._redArg", world, boxed)]
#[lean_obj::lean_export("Lake.Job.wait?", erased = [0], world, boxed)]
pub fn job_wait_q(this: Obj) -> Obj {
    let r = wait(this);
    let c = r.ctor().expect("a JobResult");
    if c.tag() == 0 {
        Obj::new_ctor(1, [c.field(0).clone()], 0).finish()
    } else {
        Obj::boxed(0)
    }
}

/// `Lake.SpawnM.ofFn f`: `f` over the readers and the trace.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "Lake.SpawnM.ofFn._redArg",
    world,
    boxed,
    types(
        x2 = "&lean_obj::Obj",
        x3 = "&lean_obj::Obj",
        x4 = "&lean_obj::Obj",
        x5 = "&lean_obj::Obj",
        x6 = "&lean_obj::Obj"
    )
)]
#[lean_obj::lean_export("Lake.SpawnM.ofFn", erased = [0], world, boxed, types(x3 = "&lean_types::Option<lean_obj::Obj>", x4 = "&lean_obj::Obj", x5 = "&lean_types::lean_std::sync::mutex::Mutex<lean_types::lean_std::data::d_tree_map::basic::DTreeMap<lean_obj::Obj, lean_obj::Obj>>", x6 = "&lean_obj::Obj", x7 = "&lean_obj::Obj"))]
pub fn spawn_m_of_fn(
    f: Obj,
    fetch: Obj,
    pkg: &impl Value,
    stack: &impl Value,
    store: &impl Value,
    ctx: &impl Value,
    trace: &impl Value,
) -> Obj {
    Closure::from_obj(f).into_apply(vec![
        fetch,
        pkg.as_obj().clone(),
        stack.as_obj().clone(),
        store.as_obj().clone(),
        ctx.as_obj().clone(),
        trace.as_obj().clone(),
        Obj::boxed(0),
    ])
}

/// `Lake.SpawnM.toFn self`: the action over the readers and the trace.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "Lake.SpawnM.toFn._redArg",
    world,
    boxed,
    types(
        x2 = "lean_obj::Obj",
        x3 = "lean_obj::Obj",
        x4 = "lean_obj::Obj",
        x5 = "lean_obj::Obj",
        x6 = "lean_obj::Obj"
    )
)]
#[lean_obj::lean_export("Lake.SpawnM.toFn", erased = [0], world, boxed, types(x3 = "lean_types::Option<lean_obj::Obj>", x4 = "lean_obj::Obj", x5 = "lean_obj::Obj", x6 = "lean_obj::Obj", x7 = "lean_obj::Obj"))]
pub fn spawn_m_to_fn(
    x: Obj,
    fetch: Obj,
    pkg: impl Value,
    stack: impl Value,
    store: impl Value,
    ctx: impl Value,
    trace: impl Value,
) -> Obj {
    Closure::from_obj(x).into_apply(vec![
        fetch,
        pkg.into_obj(),
        stack.into_obj(),
        store.into_obj(),
        ctx.into_obj(),
        trace.into_obj(),
        Obj::boxed(0),
    ])
}

/// `Lake.Job.bindTask f self` in a monad (`[toApplicative, toBind]`): `f` on the job's task,
/// then the job with the new task and the kind, through `bind` and `pure`.
#[lean_obj::lean_export(
    "Lake.Job.bindTask._redArg",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj")
)]
#[lean_obj::lean_export("Lake.Job.bindTask", erased = [0, 1, 2], types(x3 = "lean_types::init::prelude::Monad<lean_obj::Obj>", x4 = "lean_obj::Obj"))]
pub fn job_bind_task(monad: impl Value, kind: impl Value, f: Obj, this: Obj) -> Obj {
    let m = monad.as_obj().ctor().expect("a Monad");
    let bind = m.field(1).clone();
    let pure = m.field(0).ctor().expect("an Applicative").field(1).clone();
    let task = this.ctor().expect("a Job").field(0).clone();
    let x = Closure::from_obj(f).into_apply1(task);
    let (ts, ks, ps) = (
        lean_obj::Shared::new(this),
        lean_obj::Shared::new(kind.into_obj()),
        lean_obj::Shared::new(pure),
    );
    let k = Closure::from_fn(1, move |args| {
        let j = job_with_task(ts.get(), args[0].clone(), ks.get().clone());
        Closure::cast_ref(ps.get()).apply2(Obj::boxed(0), j)
    })
    .into_obj();
    Closure::from_obj(bind).into_apply(vec![Obj::boxed(0), Obj::boxed(0), x, k])
}

/// `Lake.Job.collectVector jobs traceCaption`: a job of the jobs' values, folded from a root
/// job of placeholders, each value set in place by a synchronous `zipWith`.
#[lean_obj::lean_export("Lake.Job.collectVector", erased = [1, 2], red_arg(x0, x3, x4), types(x3 = "lean_types::init::data::vector::basic::Vector<lean_obj::Obj>"))]
pub fn job_collect_vector(n: Nat, jobs: impl Value, caption: LString) -> Obj {
    let n = n.to_u64().unwrap_or(0) as usize;
    let placeholders = LArray::from_vec(vec![Obj::boxed(0); n]).into_obj();
    let mut job = job_trace_root(placeholders, caption);
    let js = LArray::<Obj>::cast_ref(jobs.as_obj()).clone();
    for i in 0..n {
        let set = Closure::from_fn(2, move |args| {
            let mut v: Vec<Obj> = LArray::<Obj>::cast_ref(&args[0]).iter().cloned().collect();
            v[i] = args[1].clone();
            LArray::from_vec(v).into_obj()
        })
        .into_obj();
        let other = js.get(i).cloned().expect("a job");
        job = zip_with(Obj::boxed(0), set, job, other, Nat::from_u64(0), true);
    }
    job
}

#[cfg(test)]
mod tests {
    use super::*;

    fn field(o: &Obj, i: usize) -> &Obj {
        o.ctor().expect("a structure").field(i)
    }

    fn job(value: Obj, caption: &str) -> Obj {
        let s = crate::build::job_basic::job_state(
            LArray::<Obj>::new().into_obj(),
            crate::build::trace::build_trace_nil(LString::new(caption)),
            Nat::from_u64(0).into_obj(),
            0,
            false,
            false,
        );
        job_of_task(
            lean_obj::LTask::pure(eresult(0, value, s)).into_obj(),
            Obj::boxed(0),
        )
    }

    fn result(j: &Obj) -> Obj {
        lean_obj::LTask::<Obj>::cast_ref(&job_field(j, 0))
            .get()
            .clone()
    }

    /// spec 031 FR21: `collectArray` folds its jobs in order in one job, its result the `zipWith`
    /// steps': the values in order, the state the steps' merges (the trace mixes each job's trace
    /// in order), and a failed job an error at position 0 with every state merged.
    #[test]
    fn collected_jobs_fold_in_order() {
        let jobs: LArray<Obj> = LArray::from_vec(
            (0..5)
                .map(|i| job(Obj::boxed(i), &format!("j{i}")))
                .collect(),
        );
        let r = result(&collect_array(&jobs, LString::new("all")));
        let (tag, arr, state) = take_result_parts(r);
        assert_eq!(tag, 0);
        let arr = LArray::<Obj>::from_obj(arr);
        let got: Vec<usize> = arr.iter().map(|o| o.unbox().unwrap()).collect();
        assert_eq!(got, vec![0, 1, 2, 3, 4]);
        let trace = field(&state, 1);
        // v4.37 keeps a trace's inputs in a list, the last one first.
        let mut captions: Vec<String> = lean_types::List::<Obj>::cast_ref(field(&trace, 1))
            .iter()
            .map(|t| LString::cast_ref(field(t, 0)).as_str().to_string())
            .collect();
        captions.reverse();
        assert_eq!(captions, vec!["j0", "j1", "j2", "j3", "j4"]);
        // A failed job: an error at position 0, every state still merged.
        let s = crate::build::job_basic::job_state(
            LArray::<Obj>::new().into_obj(),
            crate::build::trace::build_trace_nil(LString::new("bad")),
            Nat::from_u64(0).into_obj(),
            0,
            false,
            false,
        );
        let bad = job_of_task(
            lean_obj::LTask::pure(eresult(1, Nat::from_u64(0).into_obj(), s)).into_obj(),
            Obj::boxed(0),
        );
        let jobs: LArray<Obj> =
            LArray::from_vec(vec![job(Obj::boxed(7), "a"), bad, job(Obj::boxed(8), "b")]);
        let (tag, _, state) = take_result_parts(result(&collect_array(&jobs, LString::new("all"))));
        assert_eq!(tag, 1);
        let trace = field(&state, 1);
        assert_eq!(
            lean_types::List::<Obj>::cast_ref(field(&trace, 1))
                .iter()
                .count(),
            3
        );
    }
}
