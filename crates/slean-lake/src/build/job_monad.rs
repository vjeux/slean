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
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::Option as LOption;

/// `Lake.updateAction action`: the larger of the job's action and `action`.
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
    let t = Closure::cast_ref(&f).apply1(m.trace().clone());
    m.set_trace(t);
    m.finish(Ok(Obj::boxed(0)))
}

/// `Lake.setTraceCaption caption`: the trace's caption replaced.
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
    let r = Closure::cast_ref(&x).apply(args);
    let c = r.ctor().expect("an EResult");
    eresult(
        c.tag(),
        c.field(0).clone(),
        with_log(&state, c.field(1).clone()),
    )
}

/// `Lake.FetchM.runJobM x`: `x` run in a job state of the log (the other fields at their
/// defaults), keeping its log.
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
    let r = Closure::cast_ref(&x).apply(args);
    let c = r.ctor().expect("an EResult");
    let log = c.field(1).ctor().expect("a JobState").field(0).clone();
    eresult(c.tag(), c.field(0).clone(), log)
}

/// `Lake.JobM.runSpawnM x`: `x` run with the job's trace.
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
    let a = Closure::cast_ref(&x).apply(args);
    eresult(0, a, state)
}

/// `Lake.JobM.ofFn f`: `f` applied to the context and state.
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
    Closure::cast_ref(&f).apply(args)
}

/// `Lake.JobM.toFn self`: the action applied to the context and state.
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
    Closure::cast_ref(&x).apply(args)
}
