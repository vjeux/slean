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

/// `out.isTty`.
fn is_tty(out: &Stream) -> bool {
    let r = stream_closure(out, 5).apply1(Obj::boxed(0));
    match decode_est_out(r) {
        Ok(b) => Boxed::<bool>::cast_ref(&b).get(),
        Err(_) => false,
    }
}

/// `_private.Lake.Build.Run.0.Lake.flush out`: flush, ignoring errors.
pub fn lake_flush(out: Stream) {
    let _ = stream_flush(&out);
}

/// `print!`'s write: a failure panics with Lean's message and continues.
fn print_str(out: &Stream, s: &str) {
    if let Err(e) = put_str(out, s) {
        let e = lean_calls::init::system::io_error::to_string(
            lean_types::init::system::io_error::Error::from_obj(e),
        );
        let quoted = lean_calls::init::data::repr::string_quote(LString::new(s));
        let msg = format!(
            "PANIC at _private.Lake.Build.Run.0.Lake.print! Lake.Build.Run:82:4: \
             [_private.Lake.Build.Run.0.Lake.print! failed: {}] {}",
            e.as_str(),
            quoted.as_str()
        );
        let _: Obj = lean_calls::init::prelude::panic_core(
            &Inhabited::mk(Obj::boxed(0)),
            LString::new(&msg),
        );
    }
}

/// `_private.Lake.Build.Run.0.Lake.print! out s`.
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
pub fn reset_line() -> LString {
    LString::new(RESET_LINE)
}

/// `_private.Lake.Build.Run.0.Lake.Monitor.print s`.
pub fn print(s: LString, ctx: &Obj, st: Obj) -> Prod<PUnit, Obj> {
    print_str(ctx_of(ctx).out, s.as_str());
    Prod::new(PUnit::unit(), st)
}

/// `_private.Lake.Build.Run.0.Lake.Monitor.flush`.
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
        let last = unfinished.iter().last().expect("nonempty");
        format!("Running {}", job_fields(last).1.as_str())
    };
    print_str(
        ctx.out,
        &format!("{reset}{icon} [{}/{}] {caption}", s.job_no, s.total_jobs),
    );
    let _ = stream_flush(ctx.out);
}

/// `_private.Lake.Build.Run.0.Lake.Monitor.renderProgress running unfinished h`.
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
    let ms = ms.to_u64().unwrap_or(u64::MAX);
    if ms > 10000 {
        format!("{}s", ms / 1000)
    } else if ms > 1000 {
        format!("{}.{}s", ms / 1000, (ms + 50) / 100 % 10)
    } else {
        format!("{ms}ms")
    }
}

/// `_private.Lake.Build.Run.0.Lake.Monitor.reportJob.formatTime ms`.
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
        match lean_calls::init::system::io::get_task_state(task) {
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

fn sleep_core(ctx: &Ctx, s: &mut State) {
    let now = lean_calls::init::system::io::mono_ms_now();
    let elapsed = now
        .to_u64()
        .unwrap_or(u64::MAX)
        .saturating_sub(s.last_update.to_u64().unwrap_or(0));
    let sleep = ctx.update_frequency.saturating_sub(elapsed);
    if sleep > 0 {
        let _ = lean_calls::init::system::io::sleep(sleep as u32);
    }
    s.last_update = lean_calls::init::system::io::mono_ms_now();
}

/// `_private.Lake.Build.Run.0.Lake.Monitor.sleep`: wait out the rest of the update period.
pub fn sleep(ctx: &Obj, st: Obj) -> Prod<PUnit, Obj> {
    let mut s = state_of(st);
    sleep_core(&ctx_of(ctx), &mut s);
    unit_and(s)
}

fn cancel(tk: &CancelToken) {
    // `IO.CancelToken.set`: its (unboxed) `IO.Ref Bool` set to `true`.
    let _ = st_ref_set(tk.as_obj(), Obj::boxed(1));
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
            sleep_core(ctx, s);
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
pub fn monitor_result_is_ok(r: &Obj) -> bool {
    LArray::<Obj>::cast_ref(field(r, 0)).is_empty()
}

/// `_private.Lake.Build.Run.0.Lake.BuildResult.isOk`: its `out` is `ok`.
pub fn build_result_is_ok(r: &Obj) -> bool {
    field(r, 1).ctor().is_some_and(|c| c.tag() == 1)
}

/// `_private.Lake.Build.Run.0.Lake.MonitorContext.logger ctx`: the stream logger of its output.
pub fn logger(ctx: Obj) -> Obj {
    let c = ctx_of(&ctx);
    monad_log_stream(c.out.clone(), c.out_lv, c.use_ansi)
}

lean_obj::import! {
    /// `Lake.MonadLog.stream out minLv useAnsi`.
    fn monad_log_stream(out: Stream, min_lv: u8, use_ansi: bool) -> Obj = "l_Lake_MonadLog_stream";
    /// `Lake.OutStream.get`.
    fn out_stream_get(out: &Obj) -> Stream = "l_Lake_OutStream_get";
}

/// `AnsiMode.isEnabled out mode` (`auto` 0, `ansi` 1, `noAnsi` 2).
fn ansi_enabled(out: &Stream, mode: u8) -> bool {
    match mode {
        0 => is_tty(out),
        1 => true,
        _ => false,
    }
}

/// `BuildConfig.showProgress`: `(noBuild ∧ verbosity == verbose) ∨ verbosity != quiet`.
fn show_progress(cfg: &Obj) -> bool {
    let (no_build, verbosity) = (byte(cfg, 2) != 0, byte(cfg, 4));
    (no_build && verbosity == 2) || verbosity != 0
}

/// `_private.Lake.Build.Run.0.Lake.mkMonitorContext cfg jobs cancelTk?`.
pub fn mk_monitor_context(cfg: &Obj, jobs: Obj, cancel_tk_q: LOption<CancelToken>) -> Obj {
    let log_cfg = field(cfg, 0);
    let out = out_stream_get(field(log_cfg, 0));
    let (fail_lv, out_lv, ansi_mode) = (byte(log_cfg, 0), byte(log_cfg, 1), byte(log_cfg, 2));
    let use_ansi = ansi_enabled(&out, ansi_mode);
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
        last_update: lean_calls::init::system::io::mono_ms_now(),
        spinner_idx: 0,
        wants_rebuild: false,
    };
    main_core(init, &ctx_of(ctx), &mut s);
    monitor_result(s.failures, s.total_jobs, s.wants_rebuild)
}

/// `_private.Lake.Build.Run.0.Lake.monitorJobs' ctx initJobs initFailures resetCtrl`.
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
pub fn monitor_job(ctx: &Obj, j: Obj) -> Obj {
    monitor_job_core(ctx, &j)
}

/// `_private.Lake.Build.Run.0.Lake.monitorBuild mctx job`: `monitorJob`, then the inner job's
/// value.
pub fn monitor_build(mctx: &Obj, j: Obj) -> Obj {
    let r = monitor_job_core(mctx, &j);
    let (result, out) = (field(&r, 0).clone(), field(&r, 1));
    let c = out.ctor().expect("an Except");
    if c.tag() == 1 {
        match crate::build::job_basic::wait_q(c.field(0)) {
            Some(a) => build_result(result, except_ok(a)),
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
    /// `ST.Prim.Ref.set`.
    fn st_ref_set(r: &Obj, a: Obj) -> Obj = "lean_st_ref_set";
}
