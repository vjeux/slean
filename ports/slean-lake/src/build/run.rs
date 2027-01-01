//! Port of Lake's `Lake.Build.Run` (`src/lake/Lake/Build/Run.lean`): the build monitor, which
//! polls the registered jobs, prints their progress and outcomes and collects the failures, and
//! the reporting of a build's result. Starting a build (`mkBuildContext`, `startBuild`, the
//! `FetchM` runners), saving the outputs and the `MonitorM` runner stay compiled.
//!
//! Layouts:
//! - `MonitorContext`: `jobs` (the job queue, an `IO.Ref (Array OpaqueJob)`), `out`,
//!   `updateFrequency`, `cancelTk?`, then the bytes `outLv`, `failLv`, `minAction`,
//!   `showOptional`, `useAnsi`, `showProgress`, `showTime`, `failFast`.
//! - `MonitorState`: `jobNo`, `totalJobs`, `failures`, `resetCtrl`, `lastUpdate`, `spinnerIdx`,
//!   then the byte `wantsRebuild`.
//! - `MonitorResult`: `failures`, `numJobs`, then the byte `wantsRebuild`; a `BuildResult` holds
//!   its `MonitorResult` and its `out` (`Except String α`).
//! - A `MonitorM` action takes the context (borrowed) and the state, and returns the pair of
//!   its value and the new state (`BaseIO` has no errors).

use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::containers::{BoxedApi, OptionApi, ProdApi};
use lean_types::init::prelude::{Inhabited, InhabitedApi, PUnit, PUnitApi};
use lean_types::init::system::cancel_token::CancelToken;
use lean_types::init::system::io::Stream;
use lean_types::{Boxed, Option as LOption, Prod};

use crate::build::job_basic::{state_flags, task_result, verb_str};

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn byte(o: &Obj, i: usize) -> u8 {
    o.ctor().expect("a structure").u8(i)
}

// ----- Streams.

fn stream_closure(out: &Stream, i: usize) -> &Closure {
    Closure::cast_ref(field(out.as_obj(), i))
}

/// `out.putStr s`.
fn put_str(out: &Stream, s: &str) -> Result<(), Obj> {
    let r = stream_closure(out, 4).apply2(LString::new(s).into_obj(), Obj::boxed(0));
    decode_est_out(r).map(drop)
}

/// `out.flush`.
fn stream_flush(out: &Stream) -> Result<(), Obj> {
    let r = stream_closure(out, 0).apply1(Obj::boxed(0));
    decode_est_out(r).map(drop)
}

/// `_private.Lake.Build.Run.0.Lake.flush out`: flush, ignoring errors.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.flush", world, boxed)]
pub fn lake_flush(out: Stream) {
    let _ = stream_flush(&out);
}

/// `print!`'s write: a failure panics with Lean's message and continues.
fn print_str(out: &Stream, s: &str) {
    if let Err(e) = put_str(out, s) {
        let e = slean_init::system::init::system::io_error::to_string(
            lean_types::init::system::io_error::Error::from_obj(e),
        );
        let quoted = slean_init::core_data::init::data::repr::string_quote(LString::new(s));
        let msg = format!(
            "PANIC at _private.Lake.Build.Run.0.Lake.print! Lake.Build.Run:82:4: \
             [_private.Lake.Build.Run.0.Lake.print! failed: {}] {}",
            e.as_str(),
            quoted.as_str()
        );
        let _: Obj = lean_types::externs::init::prelude::panic_core(
            &Inhabited::mk(Obj::boxed(0)),
            LString::new(&msg),
        );
    }
}

/// `_private.Lake.Build.Run.0.Lake.print! out s`.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.print!", world, boxed)]
pub fn print_bang(out: Stream, s: LString) {
    print_str(&out, s.as_str());
}

/// `Lake.logToStream e out minLv useAnsi`, for each entry of `log` (`log.replay` under the
/// stream logger).
fn replay_to_stream(log: &Obj, out: &Stream, min_lv: u8, use_ansi: bool) {
    for e in LArray::<Obj>::cast_ref(log).iter() {
        if byte(e, 0) >= min_lv {
            let line = crate::util::log::entry_to_string(e, use_ansi);
            let _ = put_str(out, &format!("{}\n", line.as_str()));
        }
    }
}

// ----- The monitor's context and state.

struct Ctx<'a> {
    jobs: &'a Obj,
    out: &'a Stream,
    update_frequency: u64,
    cancel_tk: &'a LOption<CancelToken>,
    out_lv: u8,
    fail_lv: u8,
    min_action: u8,
    show_optional: bool,
    use_ansi: bool,
    show_progress: bool,
    show_time: bool,
    fail_fast: bool,
}

fn ctx_of(o: &Obj) -> Ctx<'_> {
    let c = o.ctor().expect("a MonitorContext");
    Ctx {
        jobs: c.field(0),
        out: Stream::cast_ref(c.field(1)),
        update_frequency: Nat::cast_ref(c.field(2)).to_u64().unwrap_or(u64::MAX),
        cancel_tk: LOption::cast_ref(c.field(3)),
        out_lv: c.u8(0),
        fail_lv: c.u8(1),
        min_action: c.u8(2),
        show_optional: c.u8(3) != 0,
        use_ansi: c.u8(4) != 0,
        show_progress: c.u8(5) != 0,
        show_time: c.u8(6) != 0,
        fail_fast: c.u8(7) != 0,
    }
}

/// The mutable `MonitorState`.
struct State {
    job_no: Nat,
    total_jobs: Nat,
    failures: LArray<LString>,
    reset_ctrl: LString,
    last_update: Nat,
    spinner_idx: usize,
    wants_rebuild: bool,
}

fn state_of(s: Obj) -> State {
    let c = s.ctor().expect("a MonitorState");
    State {
        job_no: Nat::cast_ref(c.field(0)).clone(),
        total_jobs: Nat::cast_ref(c.field(1)).clone(),
        failures: LArray::cast_ref(c.field(2)).clone(),
        reset_ctrl: LString::cast_ref(c.field(3)).clone(),
        last_update: Nat::cast_ref(c.field(4)).clone(),
        spinner_idx: Nat::cast_ref(c.field(5)).to_u64().unwrap_or(0) as usize,
        wants_rebuild: c.u8(0) != 0,
    }
}

fn state_obj(s: State) -> Obj {
    Obj::new_ctor(
        0,
        [
            s.job_no.into_obj(),
            s.total_jobs.into_obj(),
            s.failures.into_obj(),
            s.reset_ctrl.into_obj(),
            s.last_update.into_obj(),
            Nat::from_u64(s.spinner_idx as u64).into_obj(),
        ],
        1,
    )
    .u8(0, u8::from(s.wants_rebuild))
    .finish()
}

fn unit_and(s: State) -> Prod<PUnit, Obj> {
    Prod::new(PUnit::unit(), state_obj(s))
}

impl State {
    /// `modifyGet fun s => (s.resetCtrl, {s with resetCtrl := new})`.
    fn take_reset_ctrl(&mut self, new: &str) -> String {
        let old = self.reset_ctrl.as_str().to_string();
        self.reset_ctrl = LString::new(new);
        old
    }
}

/// `Monitor.spinnerFrames`.
const SPINNER_FRAMES: [char; 8] = ['⣾', '⣷', '⣯', '⣟', '⡿', '⢿', '⣻', '⣽'];

/// `_private.Lake.Build.Run.0.Lake.Monitor.spinnerFrames`.
#[lean_obj::lean_export(
    "_private.Lake.Build.Run.0.Lake.Monitor.spinnerFrames",
    module = "Lake.Build.Run"
)]
pub fn spinner_frames() -> LArray<Boxed<u32>> {
    LArray::from_vec(
        SPINNER_FRAMES
            .iter()
            .map(|&c| Boxed::new(c as u32))
            .collect(),
    )
}

/// `Ansi.resetLine`: erase the line and return to its start.
const RESET_LINE: &str = "\x1B[2K\r";

/// `_private.Lake.Build.Run.0.Lake.Ansi.resetLine`.
#[lean_obj::lean_export(
    "_private.Lake.Build.Run.0.Lake.Ansi.resetLine",
    module = "Lake.Build.Run"
)]
pub fn reset_line() -> LString {
    LString::new(RESET_LINE)
}

/// `_private.Lake.Build.Run.0.Lake.Monitor.print s`.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.Monitor.print", world, boxed)]
pub fn print(s: LString, ctx: &Obj, st: Obj) -> Prod<PUnit, Obj> {
    print_str(ctx_of(ctx).out, s.as_str());
    Prod::new(PUnit::unit(), st)
}

/// `_private.Lake.Build.Run.0.Lake.Monitor.flush`.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.Monitor.flush", world, boxed)]
pub fn monitor_flush(ctx: &Obj, st: Obj) -> Prod<PUnit, Obj> {
    let _ = stream_flush(ctx_of(ctx).out);
    Prod::new(PUnit::unit(), st)
}

/// A job's fields: its task, caption and `optional`.
fn job_fields(j: &Obj) -> (&Obj, &LString, bool) {
    let c = j.ctor().expect("a Job");
    (c.field(0), LString::cast_ref(c.field(2)), c.u8(0) != 0)
}

fn render_progress_core(running: &LArray<Obj>, unfinished: &LArray<Obj>, ctx: &Ctx, s: &mut State) {
    if !(ctx.show_progress && ctx.use_ansi) {
        return;
    }
    let icon = SPINNER_FRAMES[s.spinner_idx];
    s.spinner_idx = (s.spinner_idx + 1) % SPINNER_FRAMES.len();
    let reset = s.take_reset_ctrl(RESET_LINE);
    let caption = if !running.is_empty() {
        let last = running.iter().last().expect("nonempty");
        format!(
            "Running {} (+ {} more)",
            job_fields(last).1.as_str(),
            running.len() - 1
        )
    } else {
        // spec 031 FR18: a package's native part that is made apart, if there's one
        let apart = unfinished
            .iter()
            .filter(|j| crate::build::register::is_shown(j));
        let last = (apart.last()).or_else(|| unfinished.iter().last());
        let last = last.expect("nonempty");
        format!("Running {}", job_fields(last).1.as_str())
    };
    print_str(
        ctx.out,
        &format!("{reset}{icon} [{}/{}] {caption}", s.job_no, s.total_jobs),
    );
    let _ = stream_flush(ctx.out);
}

/// `_private.Lake.Build.Run.0.Lake.Monitor.renderProgress running unfinished h`.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.Monitor.renderProgress", erased = [2], world, boxed, red_arg(x0 borrowed, x1 borrowed, x3 borrowed, x4, void), red_arg_boxed)]
pub fn render_progress(
    running: &LArray<Obj>,
    unfinished: &LArray<Obj>,
    ctx: &Obj,
    st: Obj,
) -> Prod<PUnit, Obj> {
    let mut s = state_of(st);
    render_progress_core(running, unfinished, &ctx_of(ctx), &mut s);
    unit_and(s)
}

fn format_time_str(ms: &Nat) -> String {
    let n = Nat::small;
    let seconds = || ms.div(&n(1000));
    if *ms > n(10000) {
        format!("{}s", seconds())
    } else if *ms > n(1000) {
        let tenths = ms.add(&n(50)).div(&n(100)).modulo(&n(10));
        format!("{}.{tenths}s", seconds())
    } else {
        format!("{ms}ms")
    }
}

/// `_private.Lake.Build.Run.0.Lake.Monitor.reportJob.formatTime ms`.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.Monitor.reportJob.formatTime")]
pub fn format_time(ms: Nat) -> LString {
    LString::new(&format_time_str(&ms))
}

fn report_job_core(j: &Obj, ctx: &Ctx, s: &mut State) {
    let (task, caption, optional) = job_fields(j);
    let r = task_result(task);
    let state = field(r, 1);
    let log = field(state, 0);
    let build_time = Nat::cast_ref(field(state, 2));
    let (action, wants_rebuild, canceled) = state_flags(state);
    // spec 031 FR106: a job past `replay` makes the run's plan unreplayable.
    crate::plan::saw_job(action, !build_time.is_zero());
    let max_lv = crate::util::log::log_max_lv(log);
    let has_entries = crate::util::log::log_has_entries(log);
    let failed = has_entries && max_lv >= ctx.fail_lv;
    let canceled = canceled && !failed;
    if wants_rebuild && !s.wants_rebuild {
        s.wants_rebuild = true;
    }
    if failed && !optional {
        s.failures = s.failures.clone().push(caption.clone());
    }
    let has_output = failed || (has_entries && max_lv >= ctx.out_lv);
    let show_job = (!optional || ctx.show_optional)
        && (has_output
            || canceled
            || (ctx.show_progress && !ctx.use_ansi && action >= ctx.min_action));
    if !show_job {
        return;
    }
    let verb = if canceled {
        "Canceled"
    } else {
        verb_str(failed, action)
    };
    let icon = if has_output {
        crate::util::log::icon(max_lv)
    } else if canceled {
        '⊘'
    } else {
        '✔'
    };
    let opt = if optional { " (Optional)" } else { "" };
    let time = if ctx.show_time && !build_time.is_zero() {
        format!(" ({})", format_time_str(build_time))
    } else {
        String::new()
    };
    let line = format!(
        "{icon} [{}/{}]{opt} {verb} {}{time}",
        s.job_no,
        s.total_jobs,
        caption.as_str()
    );
    let line = if ctx.use_ansi {
        let color = if has_output {
            crate::util::log::ansi_color(max_lv)
        } else if canceled {
            LString::new("33")
        } else {
            LString::new("32")
        };
        crate::util::log::chalk(&color, &LString::new(&line))
            .as_str()
            .to_string()
    } else {
        line
    };
    let reset = s.take_reset_ctrl("");
    print_str(ctx.out, &format!("{reset}{line}\n"));
    if has_output {
        let lv = if failed { 0 } else { ctx.out_lv };
        replay_to_stream(log, ctx.out, lv, ctx.use_ansi);
    }
    let _ = stream_flush(ctx.out);
}

/// `_private.Lake.Build.Run.0.Lake.Monitor.reportJob job`.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.Monitor.reportJob", world, boxed)]
pub fn report_job(j: Obj, ctx: &Obj, st: Obj) -> Prod<PUnit, Obj> {
    let mut s = state_of(st);
    report_job_core(&j, &ctx_of(ctx), &mut s);
    unit_and(s)
}

fn drain_queue_core(ctx: &Ctx, s: &mut State) -> LArray<Obj> {
    let new = LArray::<Obj>::from_obj(st_ref_swap(ctx.jobs, LArray::<Obj>::new().into_obj()));
    s.total_jobs = s.total_jobs.add(&Nat::from_u64(new.len() as u64));
    new
}

/// `_private.Lake.Build.Run.0.Lake.Monitor.drainQueue`: take the newly registered jobs.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.Monitor.drainQueue", world, boxed)]
pub fn drain_queue(ctx: &Obj, st: Obj) -> Prod<LArray<Obj>, Obj> {
    let mut s = state_of(st);
    let new = drain_queue_core(&ctx_of(ctx), &mut s);
    Prod::new(new, state_obj(s))
}

fn scan_jobs_core(
    new: &LArray<Obj>,
    unfinished: &LArray<Obj>,
    ctx: &Ctx,
    s: &mut State,
) -> (LArray<Obj>, LArray<Obj>) {
    let mut running = LArray::<Obj>::new();
    let mut still = LArray::<Obj>::new();
    for j in unfinished.iter().chain(new.iter()) {
        let task = lean_types::Task::<Obj>::cast_ref(field(j, 0));
        match lean_types::externs::init::system::io::get_task_state(task) {
            2 => {
                report_job_core(j, ctx, s);
                s.job_no = s.job_no.add(&Nat::from_u64(1));
            }
            1 => {
                running = running.push(j.clone());
                still = still.push(j.clone());
            }
            _ => still = still.push(j.clone()),
        }
    }
    (running, still)
}

/// `_private.Lake.Build.Run.0.Lake.Monitor.scanJobs new unfinished`: report the finished jobs;
/// the running ones and the unfinished ones.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.Monitor.scanJobs", world, boxed)]
pub fn scan_jobs(
    new: &LArray<Obj>,
    unfinished: &LArray<Obj>,
    ctx: &Obj,
    st: Obj,
) -> Prod<Prod<LArray<Obj>, LArray<Obj>>, Obj> {
    let mut s = state_of(st);
    let (running, still) = scan_jobs_core(new, unfinished, &ctx_of(ctx), &mut s);
    Prod::new(Prod::new(running, still), state_obj(s))
}

/// The rest of the update period (`updateFrequency` since the last update), in milliseconds.
fn rest_of_period(ctx: &Ctx, s: &State) -> u64 {
    let elapsed = slean_rt::io::mono_ms().saturating_sub(s.last_update.to_u64().unwrap_or(0));
    ctx.update_frequency.saturating_sub(elapsed)
}

fn sleep_core(ctx: &Ctx, s: &mut State) {
    // spec 010 FR18, spec 031 FR147: as in `sleep_until_done_core`
    slean_rt::alloc::collect_if_due(std::time::Instant::now());
    super::lake_workers::looks();
    let sleep = rest_of_period(ctx, s);
    if sleep > 0 {
        let _ =
            slean_rt::observe::own(|| slean_init::system::init::system::io::sleep(sleep as u32));
    }
    s.last_update = lean_obj::Nat::from_u64(slean_rt::io::mono_ms());
}

/// Whether every job of `jobs` is done (`IO.getTaskState` is `finished`).
fn all_finished(jobs: &LArray<Obj>) -> bool {
    jobs.iter().all(|j| {
        lean_types::externs::init::system::io::get_task_state(lean_types::Task::<Obj>::cast_ref(
            field(j, 0),
        )) == 2
    })
}

/// Whether every job is done that there is: the ones the monitor knows, and those in the `queue`, registered since it last
/// looked. Only a job that runs registers another, and one may have done so and ended while it was asked, so the queue is
/// looked at until nothing was added (only the monitor takes from it). (With the known jobs alone the next scan found new
/// ones still running, and reported others before them that had been registered after them: in stock Lake's order, that of
/// their registration, in most builds, and in others not.)
fn all_done(
    unfinished: &LArray<Obj>,
    queue: impl Fn() -> LArray<Obj>,
    finished: impl Fn(&LArray<Obj>) -> bool,
) -> bool {
    if !finished(unfinished) {
        return false;
    }
    let mut asked = 0;
    loop {
        let queued = queue();
        if queued.len() == asked {
            return true;
        }
        if !finished(&queued) {
            return false;
        }
        asked = queued.len();
    }
}

/// `Monitor.sleep` in the monitor's loop: the rest of the update period, cut short once every
/// job is done (checked every millisecond: spec 031 FR85 step 2.3). Waiting out the
/// whole period made every build, a no-op's jobs done in milliseconds included, last at least
/// one period (100 ms). The output is a stock Lake's: the same reports, the finished jobs'
/// printed at the next scan as after any period.
fn sleep_until_done_core(ctx: &Ctx, s: &mut State, unfinished: &LArray<Obj>) {
    // spec 010 FR18: this thread waits out the whole build here: what its heap no longer uses (the
    // lakefile's import left free pages) goes back, as an idle worker's does
    slean_rt::alloc::collect_if_due(std::time::Instant::now());
    super::lake_workers::looks();
    let queue = || LArray::from_obj(st_ref_get_c(ctx.jobs));
    sleep_until(rest_of_period(ctx, s), || {
        all_done(unfinished, queue, all_finished)
    });
    s.last_update = lean_obj::Nat::from_u64(slean_rt::io::mono_ms());
}

/// Sleeps `ms` milliseconds, or until `done()` holds (checked every millisecond).
fn sleep_until(ms: u64, done: impl Fn() -> bool) {
    let deadline = std::time::Instant::now() + std::time::Duration::from_millis(ms);
    while !done() {
        let now = std::time::Instant::now();
        if now >= deadline {
            break;
        }
        std::thread::sleep((deadline - now).min(std::time::Duration::from_millis(1)));
    }
}

/// `_private.Lake.Build.Run.0.Lake.Monitor.sleep`: wait out the rest of the update period.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.Monitor.sleep", world, boxed)]
pub fn sleep(ctx: &Obj, st: Obj) -> Prod<PUnit, Obj> {
    let mut s = state_of(st);
    sleep_core(&ctx_of(ctx), &mut s);
    unit_and(s)
}

fn cancel(tk: &CancelToken) {
    // `IO.CancelToken.set` (compiled): it resolves the token's promise, then sets its flag.
    let _ = cancel_token_set(tk);
}

fn loop_core(mut new: LArray<Obj>, mut unfinished: LArray<Obj>, ctx: &Ctx, s: &mut State) {
    loop {
        let (running, still) = scan_jobs_core(&new, &unfinished, ctx, s);
        unfinished = still;
        if ctx.fail_fast {
            if let Some(tk) = ctx.cancel_tk.get() {
                if !s.failures.is_empty() {
                    cancel(tk);
                }
            }
        }
        if !unfinished.is_empty() {
            render_progress_core(&running, &unfinished, ctx, s);
            // spec 010 FR91: this thread only looks what the others do, unless there are none
            slean_base::desks::does_what_nobody_comes_for();
            sleep_until_done_core(ctx, s, &unfinished);
            new = drain_queue_core(ctx, s);
        } else {
            new = drain_queue_core(ctx, s);
            if new.is_empty() {
                return;
            }
        }
    }
}

/// `_private.Lake.Build.Run.0.Lake.Monitor.loop new unfinished`: poll until every job is done.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.Monitor.loop", world, boxed)]
pub fn r_loop(new: LArray<Obj>, unfinished: LArray<Obj>, ctx: &Obj, st: Obj) -> Prod<PUnit, Obj> {
    let mut s = state_of(st);
    loop_core(new, unfinished, &ctx_of(ctx), &mut s);
    unit_and(s)
}

fn main_core(init: LArray<Obj>, ctx: &Ctx, s: &mut State) {
    let new = drain_queue_core(ctx, s);
    loop_core(new, init, ctx, s);
    let reset = s.take_reset_ctrl("");
    if !reset.is_empty() {
        print_str(ctx.out, &reset);
        let _ = stream_flush(ctx.out);
    }
}

/// `_private.Lake.Build.Run.0.Lake.Monitor.main init`.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.Monitor.main", world, boxed)]
pub fn main(init: LArray<Obj>, ctx: &Obj, st: Obj) -> Prod<PUnit, Obj> {
    let mut s = state_of(st);
    main_core(init, &ctx_of(ctx), &mut s);
    unit_and(s)
}

// ----- Results.

fn monitor_result(failures: LArray<LString>, num_jobs: Nat, wants_rebuild: bool) -> Obj {
    Obj::new_ctor(0, [failures.into_obj(), num_jobs.into_obj()], 1)
        .u8(0, u8::from(wants_rebuild))
        .finish()
}

/// `_private.Lake.Build.Run.0.Lake.MonitorResult.isOk`: no failures.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.MonitorResult.isOk", boxed)]
pub fn monitor_result_is_ok(r: &Obj) -> bool {
    LArray::<Obj>::cast_ref(field(r, 0)).is_empty()
}

/// `_private.Lake.Build.Run.0.Lake.BuildResult.isOk`: its `out` is `ok`.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.BuildResult.isOk", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn build_result_is_ok(r: &Obj) -> bool {
    field(r, 1).ctor().is_some_and(|c| c.tag() == 1)
}

/// `_private.Lake.Build.Run.0.Lake.MonitorContext.logger ctx`: the stream logger of its output.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.MonitorContext.logger")]
pub fn logger(ctx: Obj) -> Obj {
    let c = ctx_of(&ctx);
    // `MonadLog.stream out outLv useAnsi`: its `logEntry` (the instance itself), applied to an
    // entry and the world, writes the entry and returns `()`.
    let (out, lv, ansi) = (lean_obj::Shared::new(c.out.clone()), c.out_lv, c.use_ansi);
    Closure::from_fn(2, move |args| {
        crate::util::log::log_to_stream(&args[0], out.get().clone(), lv, ansi);
        Obj::boxed(0)
    })
    .into_obj()
}

/// `BuildConfig.showProgress`: `(noBuild ∧ verbosity == verbose) ∨ verbosity != quiet`.
fn show_progress(cfg: &Obj) -> bool {
    crate::build::context::show_progress(cfg)
}

/// `_private.Lake.Build.Run.0.Lake.mkMonitorContext cfg jobs cancelTk?`.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.mkMonitorContext", world, boxed)]
pub fn mk_monitor_context(cfg: &Obj, jobs: Obj, cancel_tk_q: LOption<CancelToken>) -> Obj {
    let log_cfg = field(cfg, 0);
    let out = crate::util::log::out_stream_get(field(log_cfg, 0));
    let (fail_lv, out_lv, ansi_mode) = (byte(log_cfg, 0), byte(log_cfg, 1), byte(log_cfg, 2));
    let use_ansi = crate::util::log::ansi_mode_is_enabled(out.clone(), ansi_mode);
    let progress = show_progress(cfg);
    let verbose = byte(cfg, 4) == 2;
    let min_action = if verbose { 0 } else { 3 };
    let show_time = verbose || !use_ansi;
    let fail_fast = byte(cfg, 3) != 0;
    Obj::new_ctor(
        0,
        [
            jobs,
            out.into_obj(),
            Nat::from_u64(100).into_obj(),
            cancel_tk_q.into_obj(),
        ],
        8,
    )
    .u8(0, out_lv)
    .u8(1, fail_lv)
    .u8(2, min_action)
    .u8(3, u8::from(verbose))
    .u8(4, u8::from(use_ansi))
    .u8(5, u8::from(progress))
    .u8(6, u8::from(show_time))
    .u8(7, u8::from(fail_fast))
    .finish()
}

fn run_monitor(
    ctx: &Obj,
    init: LArray<Obj>,
    failures: LArray<LString>,
    reset_ctrl: LString,
) -> Obj {
    let mut s = State {
        job_no: Nat::from_u64(0),
        total_jobs: Nat::from_u64(0),
        failures,
        reset_ctrl,
        last_update: lean_obj::Nat::from_u64(slean_rt::io::mono_ms()),
        spinner_idx: 0,
        wants_rebuild: false,
    };
    // (it only looks what the others do)
    slean_base::desks::rests(|| main_core(init, &ctx_of(ctx), &mut s));
    monitor_result(s.failures, s.total_jobs, s.wants_rebuild)
}

/// `_private.Lake.Build.Run.0.Lake.monitorJobs' ctx initJobs initFailures resetCtrl`.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.monitorJobs'", world, boxed)]
pub fn monitor_jobs_prime(
    ctx: &Obj,
    init_jobs: LArray<Obj>,
    init_failures: LArray<LString>,
    reset_ctrl: LString,
) -> Obj {
    run_monitor(ctx, init_jobs, init_failures, reset_ctrl)
}

/// `Lake.monitorJobs` (deprecated): a context of these settings, then `monitorJobs'`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.monitorJobs", world, boxed)]
pub fn monitor_jobs(
    init_jobs: LArray<Obj>,
    jobs: Obj,
    out: Stream,
    fail_lv: u8,
    out_lv: u8,
    min_action: u8,
    show_optional: bool,
    use_ansi: bool,
    show_progress: bool,
    show_time: bool,
    reset_ctrl: LString,
    init_failures: LArray<LString>,
    update_frequency: Nat,
) -> Obj {
    let ctx = Obj::new_ctor(
        0,
        [
            jobs,
            out.into_obj(),
            update_frequency.into_obj(),
            LOption::<CancelToken>::none().into_obj(),
        ],
        8,
    )
    .u8(0, out_lv)
    .u8(1, fail_lv)
    .u8(2, min_action)
    .u8(3, u8::from(show_optional))
    .u8(4, u8::from(use_ansi))
    .u8(5, u8::from(show_progress))
    .u8(6, u8::from(show_time))
    .u8(7, 0)
    .finish();
    run_monitor(&ctx, init_jobs, init_failures, reset_ctrl)
}

/// `_private.Lake.Build.Run.0.Lake.reportResult cfg out result`: the build's closing line, or
/// its failures.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.reportResult", world, boxed)]
pub fn report_result(cfg: &Obj, out: Stream, result: Obj) {
    let failures = LArray::<LString>::cast_ref(field(&result, 0));
    if failures.is_empty() {
        if show_progress(cfg) && byte(cfg, 5) != 0 {
            let n = Nat::cast_ref(field(&result, 1));
            if n.is_zero() {
                print_str(&out, "Nothing to build.\n");
            } else {
                let jobs = if n.to_u64() == Some(1) {
                    "1 job".to_string()
                } else {
                    format!("{n} jobs")
                };
                if byte(cfg, 2) != 0 {
                    print_str(&out, &format!("All targets up-to-date ({jobs}).\n"));
                } else {
                    print_str(&out, &format!("Build completed successfully ({jobs}).\n"));
                }
            }
        }
    } else {
        print_str(&out, "Some required targets logged failures:\n");
        for f in failures.iter() {
            print_str(&out, &format!("- {}\n", f.as_str()));
        }
        let _ = stream_flush(&out);
    }
}

fn build_result(result: Obj, out: Obj) -> Obj {
    Obj::new_ctor(0, [result, out], 0).finish()
}

fn except_error(msg: &str) -> Obj {
    Obj::new_ctor(0, [LString::new(msg).into_obj()], 0).finish()
}

fn except_ok(a: Obj) -> Obj {
    Obj::new_ctor(1, [a], 0).finish()
}

fn monitor_job_core(ctx: &Obj, j: &Obj) -> Obj {
    let opaque = crate::build::job_basic::to_opaque(j.clone());
    let result = run_monitor(
        ctx,
        LArray::from_vec(vec![opaque]),
        LArray::new(),
        LString::new(""),
    );
    if monitor_result_is_ok(&result) {
        match crate::build::job_basic::wait_q(j) {
            Some(a) => build_result(result, except_ok(a)),
            None => build_result(
                result,
                except_error("uncaught top-level build failure (this is likely a bug in Lake)"),
            ),
        }
    } else {
        build_result(result, except_error("build failed"))
    }
}

/// `_private.Lake.Build.Run.0.Lake.monitorJob ctx job`: monitor the job and its dependencies,
/// then its value.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.monitorJob", erased = [0], world, boxed, red_arg(x1 borrowed, x2, void), red_arg_boxed)]
pub fn monitor_job(ctx: &Obj, j: Obj) -> Obj {
    monitor_job_core(ctx, &j)
}

/// Says why the job `j` failed, by what those say that it had to do with, as the monitor does of a job that the build needs; their
/// captions, if there is any, and whether one had to build something and may not.
fn say_why(ctx: &Ctx, j: &Obj) -> Option<(LArray<LString>, bool)> {
    use crate::util::elog::ERROR;
    let said = crate::build::why::said(&crate::build::job_monad::wait(j.clone()));
    for s in &said {
        print_str(ctx.out, &format!("✖ {}\n", s.caption));
        let text = LString::new(&s.text).into_obj();
        let entry = Obj::new_ctor(0, [text], 1).u8(0, ERROR).finish();
        replay_to_stream(
            &LArray::from_vec(vec![entry]).into_obj(),
            ctx.out,
            0,
            ctx.use_ansi,
        );
    }
    let of = |s: &crate::build::why::Said| LString::new(&s.caption);
    let wants_rebuild = said.iter().any(|s| s.wants_rebuild);
    let captions = LArray::from_vec(said.iter().map(of).collect());
    (!said.is_empty()).then_some((captions, wants_rebuild))
}

/// `_private.Lake.Build.Run.0.Lake.monitorBuild mctx job`: `monitorJob`, then the inner job's
/// value.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.monitorBuild", erased = [0], world, boxed, red_arg(x1 borrowed, x2, void), red_arg_boxed)]
pub fn monitor_build(mctx: &Obj, j: Obj) -> Obj {
    let r = monitor_job_core(mctx, &j);
    let (result, out) = (field(&r, 0).clone(), field(&r, 1));
    let c = out.ctor().expect("an Except");
    if c.tag() == 1 {
        let inner = c.field(0);
        match crate::build::job_basic::wait_q(inner) {
            Some(a) => build_result(result, except_ok(a)),
            // spec 031 FR18: only jobs failed that the build can do without, but for this one
            None if let Some((failures, wants)) = say_why(&ctx_of(mctx), inner) => {
                let c = result.ctor().expect("a MonitorResult");
                let wants_rebuild = wants || c.u8(0) != 0;
                let jobs = Nat::cast_ref(c.field(1)).clone();
                let result = monitor_result(failures, jobs, wants_rebuild);
                build_result(result, except_error("build failed"))
            }
            None => build_result(
                result,
                except_error(
                    "uncaught top-level build failure (this is likely a bug in the build script)",
                ),
            ),
        }
    } else {
        build_result(result, out.clone())
    }
}

#[allow(dead_code)]
fn _unused(_: LOption<Boxed<u8>>) {}

lean_obj::import! {
    /// `ST.Prim.Ref.swap`: the old value.
    fn st_ref_swap(r: &Obj, a: Obj) -> Obj = "lean_st_ref_swap";
    /// `IO.CancelToken.set tk`.
    fn cancel_token_set(tk: &CancelToken) -> Obj = "l_IO_CancelToken_set";
}

// ----- The build context (`mkBuildContext`).

lean_obj::import! {
    /// `IO.mkRef a` (`ST.Prim.mkRef`).
    fn st_mk_ref_c(a: Obj) -> Obj = "lean_st_mk_ref";
}

lean_obj::global! {
    /// `Lean.versionStringCore`.
    pub static LEAN_VERSION_STRING_CORE: Obj = "l_Lean_versionStringCore";
}

fn ctor_field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a constructor").field(i)
}

/// `mkBuildContext.leanIncludeDirs` for one package: for a bootstrap package, its include
/// directory with the `Lean includes` trace of `lean.h`, `config.h`, `version.h` and `mimalloc.h`
/// (text hashes; missing headers skipped, any other error drops the directory).
fn lean_include_dir_of(pkg: &Obj) -> Obj {
    use lean_types::init::system::file_path::FilePathApi;
    if !crate::config::package::bootstrap(pkg) {
        return Obj::boxed(0);
    }
    let dir = crate::config::package::bootstrap_include_dir(pkg.clone());
    let mut trace = crate::build::trace::build_trace_nil(LString::new("Lean includes"));
    for header in ["lean.h", "config.h", "version.h", "mimalloc.h"] {
        let path = crate::config::module::join_all(dir.to_string().as_str(), &["lean", header]);
        let path = lean_types::init::system::file_path::FilePath::mk(LString::new(&path));
        let r = crate::build::trace::compute_text_file_hash(&path)
            .and_then(|h| crate::build::trace::get_file_m_time(&path).map(|t| (h, t)));
        match r {
            Ok((hash, mtime)) => {
                let t = crate::build::trace::trace(
                    path.to_string().clone(),
                    crate::build::trace::no_inputs(),
                    hash,
                    mtime.into_obj(),
                );
                trace = crate::build::trace::build_trace_mix(trace, t);
            }
            Err(e) => {
                use lean_types::init::system::io_error::ErrorView;
                if matches!(e.view(), ErrorView::NoFileOrDirectory { .. }) {
                    continue;
                }
                return Obj::boxed(0);
            }
        }
    }
    LOption::some(Obj::new_ctor(0, [dir.into_obj(), trace], 0).finish()).into_obj()
}

/// `Lake.mkBuildContext ws cfg jobs cancelTk?`: the build configuration (on macOS, its
/// deployment target defaulting to `MACOSX_DEPLOYMENT_TARGET`, else `99.0`), the workspace, the
/// Lean trace (`Lean <version>, commit <githash>` over the githash's hash), the bootstrap
/// packages' include directories, the job queue, an outputs map when `-o` names a tracked
/// package, and the cancellation token. A `BuildContext` holds `[toBuildConfig, opaqueWs,
/// leanTrace, leanIncludeDirs, registeredJobs, outputsRef?, cancelTk?]`.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.mkBuildContext", world, boxed)]
pub fn mk_build_context(ws: Obj, cfg: Obj, jobs: Obj, cancel_tk_q: LOption<CancelToken>) -> Obj {
    let mut cfg = cfg;
    if cfg!(target_os = "macos")
        && LOption::<Obj>::cast_ref(ctor_field(&cfg, 4))
            .get()
            .is_none()
    {
        let v = slean_base::env::MACOSX_DEPLOYMENT_TARGET
            .text()
            .unwrap_or_else(|| "99.0".to_string());
        cfg.make_mut()
            .expect("a BuildConfig")
            .set(4, LOption::some(LString::new(&v)).into_obj());
    }
    let pkgs = LArray::<Obj>::cast_ref(ctor_field(&ws, 4)).clone();
    let outputs_idx = Nat::cast_ref(ctor_field(&cfg, 2))
        .to_u64()
        .unwrap_or(u64::MAX);
    let outputs_ref = if LOption::<Obj>::cast_ref(ctor_field(&cfg, 1))
        .get()
        .is_some()
        && (outputs_idx as usize) < pkgs.len()
    {
        LOption::some(st_mk_ref_c(slean_rt::containers::hash_map::raw::empty(8))).into_obj()
    } else {
        Obj::boxed(0)
    };
    let githash = crate::config::env::lean_githash(ctor_field(&ws, 0));
    let hash = crate::build::trace::mix(crate::build::trace::NIL, slean_rt::string::hash(&githash));
    let caption = format!(
        "Lean {}, commit {}",
        LString::cast_ref(LEAN_VERSION_STRING_CORE.get()).as_str(),
        githash.as_str()
    );
    let lean_trace = crate::build::trace::of_hash(hash, LString::new(&caption));
    let dirs: Vec<Obj> = pkgs.iter().map(lean_include_dir_of).collect();
    Obj::new_ctor(
        0,
        [
            cfg,
            ws,
            lean_trace,
            LArray::from_vec(dirs).into_obj(),
            jobs,
            outputs_ref,
            cancel_tk_q.into_obj(),
        ],
        0,
    )
    .finish()
}

/// `Workspace.startBuild bctx build caption`: `build` run asynchronously as a job (its log the
/// job's) with the index's fetch function, no current package, an empty call stack and a fresh
/// build store, in the build context.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.Workspace.startBuild", erased = [0], world, boxed, red_arg(x1 borrowed, x2, x3, void), red_arg_boxed)]
pub fn start_build(bctx: &Obj, build: Obj, caption: LString) -> Obj {
    begin(&empty_store(), bctx, build, caption)
}

/// A build's store, with no job in it yet (v4.37: `RecBuildT.run'`'s `BuildStoreRef.new {}`).
fn empty_store() -> Obj {
    use crate::build::store::{build_store_empty, build_store_ref_new};
    build_store_ref_new(build_store_empty()).into_obj()
}

/// The store of a build that's over: another thread frees it, with the jobs of all its modules, 90,000 for a project over Mathlib. That takes 0.2 s, and whoever lets go of it last does it: who
/// has the build's result waited for that, or who has the build's last job did, before the others heard of its end. A process that ends doesn't wait for such a thread; where it has a library of
/// somebody else's it would have to (spec 044 FR53), and frees the store right here.
fn let_go(store: Obj) {
    if !slean_base::natives::foreign_code() {
        slean_rt::session::free_elsewhere(std::sync::Arc::new(lean_obj::Shared::new(store)));
    }
}

/// The job of [`start_build`], in the empty store `store`. Whoever waits for its end has the store until then ([`let_go`]).
fn begin(store: &Obj, bctx: &Obj, build: Obj, caption: LString) -> Obj {
    slean_rt::runs::targets_run();
    let fetch = Closure::from_fn(7, |args| {
        let pkg = LOption::<Obj>::cast_ref(&args[1]);
        let store = crate::build::job_m::Store::cast_ref(&args[3]);
        crate::build::fetch::rec_fetch_with_index(
            args[0].clone(),
            pkg,
            &args[2],
            store,
            &args[4],
            args[5].clone(),
        )
    })
    .into_obj();
    let build = lean_obj::Shared::new(build);
    // The `FetchM` build as the job's `JobM` action: it runs over the job state's log.
    let act = Closure::from_fn(7, move |args| {
        let st = args[5].clone();
        let log = ctor_field(&st, 0).clone();
        let r = Closure::cast_ref(build.get()).apply(vec![
            args[0].clone(),
            args[1].clone(),
            args[2].clone(),
            args[3].clone(),
            args[4].clone(),
            log,
            Obj::boxed(0),
        ]);
        let c = r.ctor().expect("an EResult");
        let mut st = st;
        st.make_mut()
            .expect("a JobState")
            .set(0, c.field(1).clone());
        Obj::new_ctor(c.tag(), [c.field(0).clone(), st], 0).finish()
    })
    .into_obj();
    crate::build::job_monad::job_async(
        Obj::boxed(0),
        act,
        Nat::from_u64(0),
        caption,
        fetch,
        &LOption::none(),
        &Obj::boxed(0),
        crate::build::job_m::Store::cast_ref(store),
        bctx,
        &crate::build::trace::build_trace_nil(LString::new("<nil>")),
    )
}

/// What `build` comes to in the workspace `ws`, by `monitor`: its contexts and its result. Where it finds a module that would have stayed as it was wrongly, it's
/// done once more, and what that comes to is what counts (spec 043 FR34, [`crate::build::finds`]): that one leaves no module as it is, and so it finds none.
/// So it is where a module's files import something that its source doesn't (spec 031 FR150, [`crate::build::beyond`]).
fn until_nothing_is_found(
    ws: Obj,
    build: Obj,
    cfg: &Obj,
    caption: LString,
    monitor: fn(&Obj, Obj) -> Obj,
) -> (Obj, Obj, Obj) {
    let known = std::sync::Arc::<crate::build::beyond::Known>::default();
    loop {
        let jobs = crate::build::context::mk_job_queue();
        let tk = cancel_token_for(cfg);
        let mctx = mk_monitor_context(cfg, jobs.clone(), tk.clone());
        let bctx = mk_build_context(ws.clone(), cfg.clone(), jobs, tk);
        let store = empty_store();
        let left = crate::build::finds::of(crate::build::job_m::Store::cast_ref(&store));
        let pass = known.begins(crate::build::job_m::Store::cast_ref(&store));
        let job = begin(&store, &bctx, build.clone(), caption.clone());
        let result = monitor(&mctx, job);
        crate::build::early::ends(crate::build::job_m::Store::cast_ref(&store));
        let is_again =
            crate::build::beyond::Known::again(&pass, crate::build::job_m::Store::cast_ref(&store));
        let_go(store);
        match crate::build::finds::news(&left) {
            // (it's no job's warning: `--wfail` doesn't end the build for it)
            Some(news) => slean_base::eprintln!("warning: {news}"),
            None if is_again => {}
            None => return (bctx, mctx, result),
        }
    }
}

lean_obj::import! {
    /// `ST.Ref.get r`.
    fn st_ref_get_c(r: &Obj) -> Obj = "lean_st_ref_get";
}

/// `BuildContext.saveOutputs bctx out outputsFile` (with the monitor's logger): the build's
/// input-to-output mappings written to the file for the tracked package (warning when its
/// artifact cache is off), any issues printed and, when verbose, replayed through the logger.
#[lean_obj::lean_export(
    "_private.Lake.Build.Run.0.Lake.BuildContext.saveOutputs",
    world,
    boxed
)]
pub fn save_outputs(
    logger: Obj,
    bctx: Obj,
    out: Stream,
    outputs_file: lean_types::init::system::file_path::FilePath,
) {
    let log_entry = |e: Obj| {
        let _ = Closure::cast_ref(&logger).apply2(e, Obj::boxed(0));
    };
    let Some(r) = LOption::<Obj>::cast_ref(ctor_field(&bctx, 5))
        .get()
        .cloned()
    else {
        print_bang(
            out,
            LString::new(
                "Build missing input-to-output mappings. (This is likely a bug in Lake.)\n",
            ),
        );
        return;
    };
    let ws = ctor_field(&bctx, 1).clone();
    let cfg = ctor_field(&bctx, 0).clone();
    let idx = Nat::cast_ref(ctor_field(&cfg, 2))
        .to_u64()
        .unwrap_or(u64::MAX) as usize;
    let Some(pkg) = LArray::<Obj>::cast_ref(ctor_field(&ws, 4))
        .get(idx)
        .cloned()
    else {
        print_bang(
            out,
            LString::new("Tracked package not found. (This is likely a bug in Lake.)\n"),
        );
        return;
    };
    let writable = crate::config::package::enable_artifact_cache_q(&pkg)
        .get()
        .or(crate::config::workspace::enable_artifact_cache_q(&ws).get())
        .is_some_and(|b| b.get());
    if !writable {
        let msg = format!(
            "{}: the artifact cache is not enabled for this package, so the artifacts described by the mappings produced by `-o` will not necessarily be available in the cache.",
            crate::config::package::pretty_name(pkg.clone()).as_str()
        );
        log_entry(
            Obj::new_ctor(0, [LString::new(&msg).into_obj()], 1)
                .u8(0, 2)
                .finish(),
        );
    }
    let verbose = cfg.ctor().expect("a BuildConfig").u8(4) == 2;
    let map = st_ref_get_c(&r);
    let res = crate::config::cache::cache_map_write_file(
        outputs_file,
        Value::from_obj(map),
        crate::config::package::is_platform_independent(pkg),
        LArray::<Obj>::new().into_obj(),
    );
    let c = res.ctor().expect("an EResult");
    let log = LArray::<Obj>::cast_ref(c.field(1)).clone();
    let replay = || {
        for e in log.iter() {
            log_entry(e.clone());
        }
    };
    if c.tag() == 0 {
        if !log.is_empty() && verbose {
            print_bang(
                out,
                LString::new("There were issues saving input-to-output mappings from the build:\n"),
            );
            replay();
        }
    } else {
        print_bang(
            out,
            LString::new("Failed to save input-to-output mappings from the build.\n"),
        );
        if verbose {
            replay();
        }
    }
}

/// `finalizeBuild cfg bctx mctx result`: the result reported, the outputs saved when `-o` was
/// given, then its value; a failure exits with `noBuildCode` (3) when `--no-build` wanted a
/// rebuild, else is thrown as a user error. A `BuildResult` holds `[toMonitorResult, out]`.
#[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.finalizeBuild", erased = [0], io, boxed, red_arg(x1, x2, x3, x4, void), red_arg_boxed)]
pub fn finalize_build(
    cfg: Obj,
    bctx: Obj,
    mctx: Obj,
    result: Obj,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    use lean_types::init::system::io_error::ErrorApi;
    let out = Stream::cast_ref(ctor_field(&mctx, 1)).clone();
    let mres = ctor_field(&result, 0).clone();
    report_result(&cfg, out.clone(), mres.clone());
    if let Some(f) = LOption::<Obj>::cast_ref(ctor_field(&cfg, 1)).get() {
        let f = lean_types::init::system::file_path::FilePath::cast_ref(f).clone();
        save_outputs(logger(mctx.clone()), bctx, out, f);
    }
    let r = ctor_field(&result, 1);
    let rc = r.ctor().expect("an Except");
    if rc.tag() == 1 {
        return Ok(rc.field(0).clone());
    }
    let wants_rebuild = mres.ctor().expect("a MonitorResult").u8(0) != 0;
    if cfg.ctor().expect("a BuildConfig").u8(2) != 0 && wants_rebuild {
        return lean_types::externs::init::system::io::exit::<Obj>(3);
    }
    Err(lean_types::init::system::io_error::Error::user_error(
        LString::cast_ref(rc.field(0)).clone(),
    ))
}

// ----- The build entry points (`runFetchM`, `runBuild`, `checkNoBuild`).

/// A cancellation token where the configuration fails fast (`BuildConfig.failFast`, byte 3).
fn cancel_token_for(cfg: &Obj) -> LOption<CancelToken> {
    if cfg.ctor().expect("a BuildConfig").u8(3) != 0 {
        LOption::some(slean_init::system::init::system::cancel_token::new())
    } else {
        LOption::none()
    }
}

/// `Lake.Workspace.runFetchM ws build cfg caption`: the build run in a fresh build context and
/// monitored, its result reported and returned.
#[lean_obj::lean_export("Lake.Workspace.runFetchM", erased = [0], io, boxed, red_arg(x1, x2, x3, x4, void), red_arg_boxed)]
pub fn workspace_run_fetch_m(
    ws: Obj,
    build: Obj,
    cfg: Obj,
    caption: LString,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    let (bctx, mctx, result) = until_nothing_is_found(ws, build, &cfg, caption, monitor_job);
    finalize_build(cfg, bctx, mctx, result)
}

/// `Lake.Workspace.runBuild ws build cfg`: like `runFetchM` over a build returning a job, whose
/// value is awaited (`monitorBuild`).
#[lean_obj::lean_export("Lake.Workspace.runBuild", erased = [0], io, boxed, red_arg(x1, x2, x3, void), red_arg_boxed)]
pub fn workspace_run_build(
    ws: Obj,
    build: Obj,
    cfg: Obj,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    let caption = LString::new("job computation");
    let (bctx, mctx, result) = until_nothing_is_found(ws, build, &cfg, caption, monitor_build);
    finalize_build(cfg, bctx, mctx, result)
}

/// The default `BuildConfig` with `noBuild` set: log to stderr at `info` (failing on errors,
/// automatic ANSI), trusting hashes, normal verbosity.
pub(crate) fn no_build_config() -> Obj {
    let log_cfg = Obj::new_ctor(0, [Obj::boxed(1)], 3)
        .u8(0, 3)
        .u8(1, 1)
        .u8(2, 0)
        .finish();
    // `[toLogConfig, outputsFile?, outputsIdx, leanOptOverrides, macosxDeploymentTarget?,
    // maxRevs]` (v4.37's sixth object field, default 100) and the six bytes.
    Obj::new_ctor(
        0,
        [
            log_cfg,
            Obj::boxed(0),
            Obj::boxed(0),
            Obj::boxed(1),
            Obj::boxed(0),
            Nat::from_u64(100).into_obj(),
        ],
        6,
    )
    .u8(0, 0)
    .u8(1, 1)
    .u8(2, 1)
    .u8(3, 0)
    .u8(4, 1)
    .u8(5, 0)
    .finish()
}

/// `Lake.Workspace.checkNoBuild ws build`: whether the build succeeds with `--no-build` (no
/// failures).
#[lean_obj::lean_export("Lake.Workspace.checkNoBuild", erased = [0], world, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn workspace_check_no_build(ws: Obj, build: Obj) -> bool {
    let jobs = crate::build::context::mk_job_queue();
    let cfg = no_build_config();
    let mctx = mk_monitor_context(&cfg, jobs.clone(), LOption::none());
    let bctx = mk_build_context(ws, cfg, jobs, LOption::none());
    let store = empty_store();
    let job = begin(&store, &bctx, build, LString::new("job computation"));
    let result = monitor_build(&mctx, job);
    let_go(store);
    let r = ctor_field(&result, 1);
    r.ctor().expect("an Except").tag() == 1
}

/// `Lake.runBuild build cfg` in `LakeT IO`: the workspace's `runBuild` (the `Lake.Context`'s
/// workspace, field 1).
#[lean_obj::lean_export("Lake.runBuild", erased = [0], io, boxed)]
pub fn lake_run_build(
    build: Obj,
    cfg: Obj,
    ctx: &Obj,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    workspace_run_build(ctx.clone(), build, cfg)
}

#[cfg(test)]
mod tests {
    use super::{all_done, all_finished, sleep_until};
    use lean_obj::{LArray, Obj, Value as _};
    use lean_types::externs::init::system::promise;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::time::{Duration, Instant};

    /// spec 031 FR148: who has a build's result goes on while its jobs are freed, however long that takes; and they are.
    #[test]
    fn a_build_s_jobs_are_freed_by_nobody_who_waits_for_it() {
        use lean_obj::external::{ExternalClass, ExternalValue};
        use slean_base::sync::Mutex;
        /// The jobs are being freed until this is let go.
        static BUSY: Mutex<()> = Mutex::new(());
        static FREED_BY: Mutex<Option<std::thread::ThreadId>> = Mutex::new(None);
        struct Slow;
        impl ExternalValue for Slow {}
        impl Drop for Slow {
            fn drop(&mut self) {
                drop(BUSY.lock());
                *FREED_BY.lock().unwrap() = Some(std::thread::current().id());
            }
        }
        let busy = BUSY.lock();
        super::let_go(super::st_mk_ref_c(ExternalClass::of().wrap(Slow)));
        assert!(FREED_BY.lock().unwrap().is_none(), "and this goes on");
        drop(busy);
        let end = Instant::now() + Duration::from_secs(60);
        while FREED_BY.lock().unwrap().is_none() {
            assert!(Instant::now() < end, "nobody frees them");
            slean_base::desks::rests(|| std::thread::sleep(Duration::from_millis(1)));
        }
        assert_ne!(*FREED_BY.lock().unwrap(), Some(std::thread::current().id()));
    }

    /// spec 031 FR85 step 2.3: the monitor goes on sleeping while a job runs that was registered after it last looked, or its
    /// next scan would report the others first, though they were registered later. (`lake setup-file` on a file below an import
    /// cycle did so about twice in a thousand times on a loaded machine.)
    #[test]
    fn the_monitor_waits_for_the_jobs_registered_meanwhile() {
        slean_rt::task::keep_or_init_task_manager(1, true);
        let promised = [(); 3].map(|()| promise::new::<Obj>());
        let job = |i: usize| {
            let task = promise::result_q(&promised[i]);
            Obj::new_ctor(0, [task.into_obj(), Obj::boxed(0), Obj::boxed(0)], 0).finish()
        };
        let known = LArray::from_vec(vec![job(0)]);
        let queue = || LArray::from_vec(vec![job(1), job(2)]);
        for i in [0, 2, 1] {
            assert!(!all_done(&known, queue, all_finished), "job {i} runs");
            promise::resolve(Obj::boxed(0), &promised[i]);
        }
        assert!(all_done(&known, queue, all_finished));

        // The queue's job registers another and ends, just as it's asked: that one still runs.
        let queued = std::cell::RefCell::new(vec!["ends as it's asked"]);
        let asked = |jobs: &LArray<Obj>| {
            let last = jobs.len() == queued.borrow().len();
            if jobs.len() == 1 && last {
                queued.borrow_mut().push("runs");
            }
            jobs.len() < 2
        };
        let queue = || queued.borrow().iter().map(|_| Obj::boxed(0)).collect();
        assert!(!all_done(&LArray::new(), queue, asked));
    }

    /// spec 031 FR85 step 2.3: the monitor's sleep ends once every unfinished job is done, not
    /// at the end of its update period (a no-op build lasted at least one period, 100 ms); it
    /// still waits the period out while a job runs.
    #[test]
    fn the_monitor_wakes_when_the_jobs_are_done() {
        let t = Instant::now();
        sleep_until(10_000, || true);
        assert!(
            t.elapsed() < Duration::from_secs(1),
            "done jobs end the sleep at once"
        );

        let t = Instant::now();
        sleep_until(30, || false);
        assert!(
            t.elapsed() >= Duration::from_millis(30),
            "running jobs wait the period"
        );

        let done = Arc::new(AtomicBool::new(false));
        let flag = done.clone();
        let finisher = slean_base::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(20));
            flag.store(true, Ordering::SeqCst);
        });
        let t = Instant::now();
        sleep_until(10_000, || done.load(Ordering::SeqCst));
        assert!(
            t.elapsed() < Duration::from_secs(5),
            "a job finishing mid-period ends it"
        );
        finisher.join().unwrap();
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    /// `Lake.noBuildCode`
    #[lean_obj::lean_export("Lake.noBuildCode", module = "Lake.Build.Run")]
    pub fn c_l_lake_nobuildcode() -> u32 {
        3u32
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.Monitor.spinnerFrames._closed_0._boxed_const_1", module = "Lake.Build.Run")] pub c_l_private_lake_build_run_0_lake_monitor_spinnerframes_closed_0_boxed_const_1 "_private.Lake.Build.Run.0.Lake.Monitor.spinnerFrames._closed_0._boxed_const_1" = {
        let x_1 = 10493u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.Monitor.spinnerFrames._closed_0._boxed_const_2", module = "Lake.Build.Run")] pub c_l_private_lake_build_run_0_lake_monitor_spinnerframes_closed_0_boxed_const_2 "_private.Lake.Build.Run.0.Lake.Monitor.spinnerFrames._closed_0._boxed_const_2" = {
        let x_1 = 10491u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.Monitor.spinnerFrames._closed_0._boxed_const_3", module = "Lake.Build.Run")] pub c_l_private_lake_build_run_0_lake_monitor_spinnerframes_closed_0_boxed_const_3 "_private.Lake.Build.Run.0.Lake.Monitor.spinnerFrames._closed_0._boxed_const_3" = {
        let x_1 = 10431u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.Monitor.spinnerFrames._closed_0._boxed_const_4", module = "Lake.Build.Run")] pub c_l_private_lake_build_run_0_lake_monitor_spinnerframes_closed_0_boxed_const_4 "_private.Lake.Build.Run.0.Lake.Monitor.spinnerFrames._closed_0._boxed_const_4" = {
        let x_1 = 10367u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.Monitor.spinnerFrames._closed_0._boxed_const_5", module = "Lake.Build.Run")] pub c_l_private_lake_build_run_0_lake_monitor_spinnerframes_closed_0_boxed_const_5 "_private.Lake.Build.Run.0.Lake.Monitor.spinnerFrames._closed_0._boxed_const_5" = {
        let x_1 = 10463u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.Monitor.spinnerFrames._closed_0._boxed_const_6", module = "Lake.Build.Run")] pub c_l_private_lake_build_run_0_lake_monitor_spinnerframes_closed_0_boxed_const_6 "_private.Lake.Build.Run.0.Lake.Monitor.spinnerFrames._closed_0._boxed_const_6" = {
        let x_1 = 10479u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.Monitor.spinnerFrames._closed_0._boxed_const_7", module = "Lake.Build.Run")] pub c_l_private_lake_build_run_0_lake_monitor_spinnerframes_closed_0_boxed_const_7 "_private.Lake.Build.Run.0.Lake.Monitor.spinnerFrames._closed_0._boxed_const_7" = {
        let x_1 = 10487u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lake.Build.Run.0.Lake.Monitor.spinnerFrames._closed_0._boxed_const_8", module = "Lake.Build.Run")] pub c_l_private_lake_build_run_0_lake_monitor_spinnerframes_closed_0_boxed_const_8 "_private.Lake.Build.Run.0.Lake.Monitor.spinnerFrames._closed_0._boxed_const_8" = {
        let x_1 = 10494u32;
        boxed(x_1 as usize)
    } }
}
