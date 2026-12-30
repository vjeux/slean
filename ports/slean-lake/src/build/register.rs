//! Port of Lake's `Lake.Build.Job.Register` (`src/lake/Lake/Build/Job/Register.lean`): renewing
//! jobs and registering them with the build (`BuildContext.registeredJobs`, [`REGISTERED_JOBS`]: an
//! `IO.Ref (Array OpaqueJob)`), and `ensureJob`, which turns a `FetchM` failure into a failed job.
//!
//! `FetchM` ports take the index build function, the current package, the call stack, the store
//! and the build context, then the `Log` as state, and return an `EResult` (`ok` 0 of the value
//! and the log, `error` 1 of the log position and the log).

use crate::build::job_m::Store;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{InhabitedApi, Name, NameApi};

/// `BuildContext.registeredJobs`'s field index: `BuildContext extends BuildConfig, Context` with
/// `leanTrace`, `leanIncludeDirs`, then `registeredJobs` (Lake v4.36's `Lake/Build/Context.lean`;
/// v4.34 and earlier have no `leanIncludeDirs`, so it is 3 there). Every port reaching the
/// registered jobs reads it here, so that a merge into another Lean version's branch carries the
/// name, not the number: lean-4.34.1's plan jobs read main's 4 and every second `lake build`
/// crashed (Dec 20).
pub(crate) const REGISTERED_JOBS: usize = 4;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn eresult(tag: u8, a: Obj, s: Obj) -> Obj {
    Obj::new_ctor(tag, [a, s], 0).finish()
}

lean_obj::import! {
    /// `Task.map f t prio sync` (lean.h's `lean_task_map`: not kept alive).
    fn task_map_core_r(f: Obj, t: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj = "lean_task_map_core";
    /// `ST.Prim.Ref.take`.
    fn st_ref_take_r(r: &Obj) -> Obj = "lean_st_ref_take";
    /// `ST.Prim.Ref.set` (the runtime's `lean_st_ref_put`).
    fn st_ref_put_r(r: &Obj, a: Obj) -> Obj = "lean_st_ref_put";
    /// `ST.Prim.Ref.get`.
    fn st_ref_get_r(r: &Obj) -> Obj = "lean_st_ref_get";
    /// `ST.Prim.mkRef`.
    fn st_mk_ref_r(a: Obj) -> Obj = "lean_st_mk_ref";
}

/// `Lake.JobState.renew s`: a new state (empty log, unknown action, no flags, no build time) with
/// the trace without its inputs.
#[lean_obj::lean_export("Lake.JobState.renew")]
pub fn job_state_renew(s: Obj) -> Obj {
    let trace = crate::build::trace::without_inputs(field(&s, 1).clone());
    crate::build::job_basic::job_state(
        LArray::<Obj>::new().into_obj(),
        trace,
        Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    )
}

/// `{self with task := self.task.map f (sync := true)}` (the job's own kind).
fn map_result_sync(job: Obj, f: impl Fn(Obj) -> Obj + Send + Sync + 'static) -> Obj {
    let f = Closure::from_fn(1, move |args| f(args[0].clone())).into_obj();
    let task = field(&job, 0).clone();
    let task = task_map_core_r(f, task, 0, 1, 0);
    let mut job = job;
    job.make_mut().expect("a Job").set(0, task);
    job
}

/// `Lake.Job.renew self`: the job whose result's state is renewed (an error at position 0). What a failure says goes with it
/// ([`crate::build::why`]), in its trace, which nobody else reads of one that failed.
#[lean_obj::lean_export("Lake.Job.renew", erased = [0], red_arg(x1))]
pub fn job_renew(job: Obj) -> Obj {
    use crate::build::why;
    let caption = LString::cast_ref(field(&job, 2)).as_str().to_string();
    map_result_sync(job, move |r| {
        let c = r.ctor().expect("a JobResult");
        if c.tag() == 0 {
            return eresult(0, c.field(0).clone(), job_state_renew(c.field(1).clone()));
        }
        let mut s = job_state_renew(c.field(1).clone());
        let trace = why::carried(field(&s, 1).clone(), why::of(&r, caption.as_str()));
        (s.make_mut().expect("a JobState")).set(1, trace);
        eresult(1, Nat::from_u64(0).into_obj(), s)
    })
}

/// `registerJob caption job optional` in `FetchM`: the job with the caption and the flag pushed
/// on the build's registered jobs; its renewal is returned.
fn register(ctx: &Obj, caption: LString, job: Obj, optional: bool) -> Obj {
    let c = job.ctor().expect("a Job");
    let job = Obj::new_ctor(
        0,
        [c.field(0).clone(), c.field(1).clone(), caption.into_obj()],
        1,
    )
    .u8(0, u8::from(optional))
    .finish();
    tell(ctx, [job.clone()]);
    job_renew(job)
}

/// Tells the monitor of the build `ctx` of `new`, in this order; or keeps them for it, where this thread is ahead of Lake's walk.
pub(crate) fn tell(ctx: &Obj, new: impl IntoIterator<Item = Obj>) {
    let mut new = new
        .into_iter()
        .filter(|job| !crate::build::ahead::keeps(job))
        .peekable();
    if new.peek().is_none() {
        return;
    }
    let jobs = ctx.ctor().expect("a BuildContext").field(REGISTERED_JOBS);
    let known = LArray::<Obj>::from_obj(st_ref_take_r(jobs));
    let all = new.fold(known, |all, job| all.push(job));
    let _ = st_ref_put_r(jobs, all.into_obj());
}

/// The kind of a job that has others' jobs wait which the monitor doesn't know yet ([`Apart`]).
fn made_apart() -> Name {
    Name::str(
        Name::str(Name::anonymous(), LString::new("slean")),
        LString::new("apart"),
    )
}

/// Has the monitor show `job` under `caption` while nothing runs that it knows: what runs then are the jobs that this one waits for.
pub(crate) fn show(ctx: &Obj, caption: &str, job: &Obj) {
    let mut job = job.clone();
    (job.make_mut().expect("a Job")).set(1, made_apart().into_obj());
    let _ = register(ctx, LString::new(caption), job, true);
}

/// Whether the monitor's job `j` is one of [`show`].
pub(crate) fn is_shown(j: &Obj) -> bool {
    Name::cast_ref(field(j, 1)) == &made_apart()
}

/// spec 031 FR18: jobs that the build's monitor doesn't know of until they are done, as they may fail without the build failing.
#[derive(Clone)]
pub(crate) struct Apart {
    ctx: lean_obj::Shared<Obj>,
    jobs: lean_obj::Shared<Obj>,
    monitors: lean_obj::Shared<Obj>,
}

impl Apart {
    pub(crate) fn of(ctx: &Obj) -> Apart {
        let jobs = st_mk_ref_r(LArray::<Obj>::new().into_obj());
        let monitors = field(ctx, REGISTERED_JOBS).clone();
        let mut apart = ctx.clone();
        let own = jobs.clone();
        (apart.make_mut().expect("a BuildContext")).set(REGISTERED_JOBS, own);
        Apart {
            ctx: lean_obj::Shared::new(apart),
            jobs: lean_obj::Shared::new(jobs),
            monitors: lean_obj::Shared::new(monitors),
        }
    }

    /// The build context, but that jobs are registered here.
    pub(crate) fn ctx(&self) -> Obj {
        self.ctx.get().clone()
    }

    /// The jobs registered here so far.
    pub(crate) fn jobs(&self) -> LArray<Obj> {
        LArray::from_obj(st_ref_get_r(self.jobs.get()))
    }

    /// Has the monitor know them after all, as `optional` ones where one failed: it shows those with `--verbose`.
    pub(crate) fn tell(&self, optional: bool) {
        let of = |j: &Obj| {
            let mut j = j.clone();
            let mut m = j.make_mut().expect("a Job");
            m.set_u8(0, u8::from(optional));
            j
        };
        self.add(self.jobs().iter().map(of).collect());
    }

    /// Has the monitor say `text` under `caption`.
    pub(crate) fn note(&self, caption: &str, text: &str) {
        let mut log = crate::util::elog::Log::of(LArray::<Obj>::new().into_obj());
        log.push(crate::util::elog::INFO, text);
        let state = crate::build::job_basic::job_state(
            log.take(),
            crate::build::trace::build_trace_nil(LString::new("<nil>")),
            Nat::from_u64(0).into_obj(),
            0,
            false,
            false,
        );
        let task = lean_obj::LTask::pure(eresult(0, Obj::boxed(0), state)).into_obj();
        let caption = LString::new(caption);
        self.add(vec![crate::build::job_basic::of_task(
            Obj::boxed(0),
            task,
            caption,
        )]);
    }

    fn add(&self, jobs: Vec<Obj>) {
        let known = LArray::<Obj>::from_obj(st_ref_take_r(self.monitors.get()));
        let all = jobs.into_iter().fold(known, |all, j| all.push(j));
        let _ = st_ref_put_r(self.monitors.get(), all.into_obj());
    }
}

/// `(withLoggedIO x).toFn fetch pkg? stack store ctx log` for a `FetchM` action: `x` with the
/// thread's standard output and error redirected into a buffer (restored afterwards); on
/// success, non-empty output is logged as `stdout/stderr:` information.
#[allow(clippy::too_many_arguments)]
fn with_logged_io(log: Obj, run: impl FnOnce(Obj) -> Obj) -> Obj {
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
    let buf = st_mk_ref_r(empty);
    let stream = of_buffer(buf.clone());
    let old_out = lean_types::externs::init::system::io::set_stdout(stream.clone());
    let old_err = lean_types::externs::init::system::io::set_stderr(stream);
    let r = run(log);
    let _ = lean_types::externs::init::system::io::set_stdout(old_out);
    let _ = lean_types::externs::init::system::io::set_stderr(old_err);
    let c = r.ctor().expect("an EResult");
    if c.tag() != 0 {
        return r;
    }
    let data = st_ref_get_r(&buf)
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
        return r;
    }
    let mut log = crate::util::elog::Log::of(c.field(1).clone());
    log.push(
        crate::util::elog::INFO,
        &format!("stdout/stderr:\n{}", slean_base::chars::trim_ascii(&out)),
    );
    eresult(0, c.field(0).clone(), log.take())
}

/// `ensureJob x` within a port: `x` with logged IO; the log it adds goes to the job (prepended
/// to its result), and a failure becomes a failed job (`Job.error`) holding that log.
#[allow(clippy::too_many_arguments)]
fn ensure(kind: Obj, log: Obj, run: impl FnOnce(Obj) -> Obj) -> (Obj, Obj) {
    let ini = crate::util::log::log_size(&log).into_obj();
    let r = with_logged_io(log, run);
    let c = r.ctor().expect("an EResult");
    let log = c.field(1).clone();
    let split = |log: Obj| {
        let p = crate::util::log::log_split(log, ini.clone());
        let pc = p.as_obj().ctor().expect("a Prod");
        (pc.field(0).clone(), pc.field(1).clone())
    };
    if c.tag() == 0 {
        let job = c.field(0).clone();
        let end = crate::util::log::log_size(&log);
        if Nat::cast_ref(&ini) < &end {
            let (log, job_log) = split(log);
            let job_log = lean_obj::Shared::new(job_log);
            let job = map_result_sync(job, move |r| {
                crate::build::job_basic::job_result_prepend_log(job_log.get().clone(), r)
            });
            let mut job = job;
            job.make_mut().expect("a Job").set(1, kind);
            (job, log)
        } else {
            (job, log)
        }
    } else {
        let (log, job_log) = split(log);
        let s = crate::build::job_basic::job_state(
            job_log,
            crate::build::trace::build_trace_nil(LString::new("<nil>")),
            Nat::from_u64(0).into_obj(),
            0,
            false,
            false,
        );
        let task = lean_obj::LTask::pure(eresult(1, Nat::from_u64(0).into_obj(), s)).into_obj();
        let job = Obj::new_ctor(0, [task, kind, LString::new("").into_obj()], 1)
            .u8(0, 0)
            .finish();
        (job, log)
    }
}

/// `Lake.ensureJob x`: never fails; a failure of `x` is a failed job.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.ensureJob", erased = [0], world, boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8, void), red_arg_boxed)]
pub fn ensure_job(
    kind: Obj,
    x: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let (job, log) = ensure(kind, log, |log| {
        run_fetch(&x, fetch, pkg, stack, store, ctx, log)
    });
    eresult(0, job, log)
}

/// `Lake.withRegisterJob caption x optional`: `ensureJob x`, registered under the caption.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.withRegisterJob", erased = [0], world, boxed)]
pub fn with_register_job(
    kind: Obj,
    caption: LString,
    x: Obj,
    optional: bool,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let (job, log) = ensure(kind, log, |log| {
        run_fetch(&x, fetch, pkg, stack, store, ctx, log)
    });
    eresult(0, register(ctx, caption, job, optional), log)
}

/// `Lake.maybeRegisterJob caption job`: registered under the caption unless it already has one.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.maybeRegisterJob", erased = [0], world, boxed)]
pub fn maybe_register_job(
    caption: LString,
    job: Obj,
    _fetch: &Obj,
    _pkg: &LOption<Obj>,
    _stack: &Obj,
    _store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let empty = LString::cast_ref(field(&job, 2)).as_str().is_empty();
    let job = if empty {
        register(ctx, caption, job, false)
    } else {
        job
    };
    eresult(0, job, log)
}

/// `x.toFn fetch pkg? stack store ctx log` for a `FetchM` action.
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_fetch(
    x: &Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    Closure::cast_ref(x).apply(vec![
        fetch,
        pkg.as_obj().clone(),
        stack.clone(),
        store.as_obj().clone(),
        ctx.clone(),
        log,
        Obj::boxed(0),
    ])
}

/// `withRegisterJob caption x optional` with `x` a Rust body (the log to an `EResult`).
pub(crate) fn with_register_job_rs(
    kind: Obj,
    caption: LString,
    optional: bool,
    ctx: &Obj,
    log: Obj,
    run: impl FnOnce(Obj) -> Obj,
) -> Obj {
    let (job, log) = ensure(kind, log, run);
    eresult(0, register(ctx, caption, job, optional), log)
}

/// `ensureJob x` with `x` a Rust body (the log to an `EResult`).
pub(crate) fn ensure_job_rs(kind: Obj, log: Obj, run: impl FnOnce(Obj) -> Obj) -> Obj {
    let (job, log) = ensure(kind, log, run);
    eresult(0, job, log)
}

// ----- `registerJob`, monad-generic.

lean_obj::import! {
    /// `ST.Prim.Ref.modifyUnsafe r f` (over the erased types).
    pap fn st_ref_modify_unsafe_pap(s: Obj, a: Obj, r: Obj, f: Obj) -> lean_obj::closure::Closure = "l_ST_Prim_Ref_modifyUnsafe___boxed" / 5;
}

/// `Lake.registerJob caption job optional` in a monad with a lift of `ST IO.RealWorld` and a
/// build context (`MonadBuild`, whose `read` is the instance itself): the job, captioned and
/// marked optional, pushed (opaque) onto the context's registered jobs, then renewed.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.registerJob", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5, x6, x7), red_arg_boxed, types(x2 = "lean_types::init::prelude::Monad<lean_obj::Obj>", x3 = "lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj>", x4 = "lean_obj::Obj"))]
pub fn register_job_m(
    monad: impl Value,
    lift: impl Value,
    build: impl Value,
    caption: LString,
    job: Obj,
    optional: bool,
) -> Obj {
    use lean_obj::closure::Closure;
    let m = monad.as_obj().ctor().expect("a Monad");
    let (bind, pure) = (
        m.field(1).clone(),
        m.field(0).ctor().expect("an Applicative").field(1).clone(),
    );
    let mut job = job;
    {
        let mut c = job.make_mut().expect("a Job");
        c.set(2, caption.into_obj());
        c.set_u8(0, u8::from(optional));
    }
    let s = lean_obj::Shared::new;
    let (js, bs, ps, ls) = (s(job), s(bind.clone()), s(pure), s(lift.into_obj()));
    let k = Closure::from_fn(1, move |args| {
        let jobs = args[0]
            .ctor()
            .expect("a BuildContext")
            .field(REGISTERED_JOBS)
            .clone();
        let j = s(js.get().clone());
        let push = Closure::from_fn(1, move |a| {
            let opaque = crate::build::job_basic::to_opaque(j.get().clone());
            lean_obj::LArray::<Obj>::from_obj(a[0].clone())
                .push(opaque)
                .into_obj()
        })
        .into_obj();
        let modify = st_ref_modify_unsafe_pap(Obj::boxed(0), Obj::boxed(0), jobs, push).into_obj();
        let x = Closure::cast_ref(ls.get()).apply2(Obj::boxed(0), modify);
        let (js2, ps2) = (js.clone(), ps.clone());
        let renew = Closure::from_fn(1, move |_| {
            Closure::cast_ref(ps2.get()).apply2(Obj::boxed(0), job_renew(js2.get().clone()))
        })
        .into_obj();
        Closure::cast_ref(bs.get()).apply(vec![Obj::boxed(0), Obj::boxed(0), x, renew])
    })
    .into_obj();
    Closure::from_obj(bind).into_apply(vec![Obj::boxed(0), Obj::boxed(0), build.into_obj(), k])
}

#[cfg(test)]
mod tests {
    /// spec 031 FR84: the ports reach the build's registered jobs at the field the vendored
    /// Lake's `BuildContext` gives them (its parents first, then its fields in order).
    #[test]
    fn the_registered_jobs_field_is_the_vendored_lake_s() {
        assert_eq!(super::REGISTERED_JOBS, registered_jobs_index());
    }

    /// `registeredJobs`'s index in `stdlib`'s `Lake/Build/Context.lean`.
    fn registered_jobs_index() -> usize {
        let src = include_str!("../../../../stdlib/src/lake/Lake/Build/Context.lean");
        let head = "public structure BuildContext extends ";
        let start = src.find(head).expect("BuildContext");
        let rest = &src[start + head.len()..];
        let (parents, body) = rest.split_once(" where").expect("its fields");
        let mut i = parents.split(',').count();
        for line in body.lines().skip(1) {
            let t = line.trim();
            if t.is_empty() || t.starts_with("--") || t.starts_with("/-") || t.starts_with("-/") {
                continue;
            }
            if !line.starts_with("  ") {
                break;
            }
            let Some((name, _)) = t.split_once(" :") else {
                continue;
            };
            if name.contains(' ') {
                continue;
            }
            if name == "registeredJobs" {
                return i;
            }
            i += 1;
        }
        panic!("BuildContext has no registeredJobs field")
    }
}
