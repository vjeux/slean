//! `profileit`, the profiler's cumulative times and the time `Task.get` blocks. Ported from Lean
//! v4.37.0's `src/library/time_task.cpp`, `src/library/profiling.cpp`, `src/util/timeit.cpp`
//! (`display_profiling_time`) and the blocked-time report of `src/util/shell.cpp` (Copyright
//! Microsoft Corporation, Apache 2.0).

use crate::frame::Borrowed;
use crate::lean::*;
use std::cell::Cell;
use std::collections::BTreeMap;
use std::sync::Mutex;
use std::sync::atomic::AtomicBool;
use std::time::{Duration, Instant};

/// A running `profileit` with the profiler on (`time_task`): the innermost one of each thread is
/// `CURRENT`, and each excludes the inclusive time of the tasks nested in it.
struct TimeTask {
    category: String,
    start: Instant,
    /// seconds
    excluded: f64,
    threshold: f64,
    decl: *mut lean_object,
    parent: *mut TimeTask,
}

thread_local! {
    static CURRENT: Cell<*mut TimeTask> = const { Cell::new(std::ptr::null_mut()) };
}

/// A run's profiling (`lean --profile`): each session's own (spec 044 FR3), as each `lean` process
/// has its own; in a process of sessions, one run's profile counted the other runs' times and
/// made every later run report its blocked waits.
#[derive(Default)]
pub(crate) struct Profiling {
    /// Cumulative seconds per category (`g_cum_times`), in byte order of the category like
    /// `std::map<std::string, _>`.
    times: Mutex<BTreeMap<String, f64>>,
    /// Whether `Task.get` reports the time it blocks (`g_lean_report_task_get_blocked_time`, set
    /// by the `lean` executable when the profiler is on).
    pub(crate) report_blocked: AtomicBool,
}

pub(crate) static PROFILING: crate::session::SessionLocal<Profiling> =
    crate::session::SessionLocal::new();

/// `report_profiling_time`
pub fn report_profiling_time(category: &str, secs: f64) {
    PROFILING.with(|p| {
        *p.times
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .entry(category.to_owned())
            .or_insert(0.0) += secs;
    });
}

/// `has_no_block_profiling_task`
fn has_no_block_profiling_task() -> bool {
    let t = CURRENT.with(|c| c.get());
    // SAFETY: CURRENT points at a live `TimeTask` on this thread's stack (unlinked on drop).
    !t.is_null() && unsafe { (*t).category != "blocked" }
}

/// `exclude_profiling_time_from_current_task`
fn exclude_profiling_time_from_current_task(secs: f64) {
    let t = CURRENT.with(|c| c.get());
    if !t.is_null() {
        // SAFETY: as above.
        unsafe { (*t).excluded += secs };
    }
}

/// `report_task_get_blocked_time` (the `lean` executable's hook, `src/util/shell.cpp`).
pub(crate) fn report_task_get_blocked_time(d: Duration) {
    static TRACE: std::sync::LazyLock<bool> =
        std::sync::LazyLock::new(|| std::env::var_os("LEAN_TRACE_TASK_GET_BLOCKED").is_some());
    if has_no_block_profiling_task() {
        report_profiling_time("blocked (unaccounted)", d.as_secs_f64());
        exclude_profiling_time_from_current_task(d.as_secs_f64());
        if *TRACE {
            // `duration_cast<duration<float, std::milli>>(d).count()`, printed by an ostream
            let ms = d.as_nanos() as f32 / 1_000_000f32;
            let msg = format!("Task.get blocked for {}ms\0", fmt_g(ms as f64, 6));
            // using a panic for reporting is a bit of a hack, but good enough for this
            // `lean`-specific use case
            // SAFETY: a NUL-terminated message.
            unsafe { crate::object::lean_panic(msg.as_ptr().cast(), true) };
        }
    }
}

/// `x` as C++'s ostream prints a double with precision `prec` in the default float format
/// (`printf("%.{prec}g")`).
pub(crate) fn fmt_g(x: f64, prec: usize) -> String {
    if x.is_nan() {
        return if x.is_sign_negative() { "-nan" } else { "nan" }.into();
    }
    if x.is_infinite() {
        return if x < 0.0 { "-inf" } else { "inf" }.into();
    }
    if x == 0.0 {
        return if x.is_sign_negative() { "-0" } else { "0" }.into();
    }
    let p = prec.max(1);
    let trim = |s: String| -> String {
        if s.contains('.') {
            s.trim_end_matches('0').trim_end_matches('.').to_owned()
        } else {
            s
        }
    };
    // the exponent of `x` rounded to `p` significant digits
    let e = format!("{:.*e}", p - 1, x);
    let (mantissa, exp) = e.split_once('e').unwrap();
    let exp: i32 = exp.parse().unwrap();
    if exp < -4 || exp >= p as i32 {
        let sign = if exp < 0 { '-' } else { '+' };
        format!(
            "{}e{sign}{:02}",
            trim(mantissa.to_owned()),
            exp.unsigned_abs()
        )
    } else {
        trim(format!("{:.*}", (p as i32 - 1 - exp) as usize, x))
    }
}

/// `display_profiling_time`: milliseconds under a second, else seconds, 3 significant digits.
pub fn display_profiling_time(secs: f64) -> String {
    if secs < 1.0 {
        format!("{}ms", fmt_g(secs * 1000.0, 3))
    } else {
        format!("{}s", fmt_g(secs, 3))
    }
}

/// `operator<<(std::ostream &, name const &)` (`src/util/name.cpp`): components separated by
/// `.`, an empty string component as `«»`, `[anonymous]` for the anonymous name.
pub(crate) fn display_name(n: Borrowed<'_>) -> String {
    /// A non-anonymous `Name`: its prefix (field 0), then its component (field 1): a string for
    /// `str` (tag 1), a `Nat` for `num`.
    fn core(n: Borrowed<'_>, out: &mut String) {
        let pre = n.field(0);
        if pre.ctor_tag().is_some() {
            core(pre, out);
            out.push('.');
        }
        let c = n.field(1);
        if n.ctor_tag() == Some(1) {
            match c.str_bytes().unwrap_or_default() {
                [] => out.push_str("«»"),
                s => out.push_str(&String::from_utf8_lossy(s)),
            }
        } else {
            out.push_str(&c.nat_to_string().unwrap_or_default());
        }
    }
    let mut out = String::new();
    if n.ctor_tag().is_some() {
        core(n, &mut out);
    } else {
        out.push_str("[anonymous]");
    }
    out
}

/// `tout`: a message printed through Lean's `IO.eprint` (so `IO.setStderr` redirects it).
unsafe fn tout(s: &str) {
    unsafe extern "C-unwind" {
        // `IO.eprint` (Init.System.IO); argument owned.
        fn lean_io_eprint(s: lean_obj_arg) -> lean_obj_res;
    }
    // SAFETY: a fresh string passed owned to the compiled `IO.eprint`; its result is consumed.
    unsafe {
        let r = lean_io_eprint(lean_mk_string_from_bytes(s.as_ptr().cast(), s.len()));
        if !lean_io_result_is_ok(r) {
            lean_io_result_show_error(r);
        }
        lean_dec(r);
    }
}

impl Drop for TimeTask {
    /// `~time_task`, then its `xtimeit`'s destructor, then its name's.
    fn drop(&mut self) {
        CURRENT.with(|c| c.set(self.parent));
        report_profiling_time(
            &self.category,
            self.start.elapsed().as_secs_f64() - self.excluded,
        );
        if !self.parent.is_null() {
            // report exclusive times
            // SAFETY: the parent outlives its nested tasks (stack discipline).
            unsafe { (*self.parent).excluded += self.start.elapsed().as_secs_f64() };
        }
        let diff = self.start.elapsed().as_secs_f64() - self.excluded;
        if diff >= self.threshold {
            let mut msg = self.category.clone();
            // SAFETY: `decl` is the name `profileit` was given, owned by this task.
            unsafe {
                if !lean_is_scalar(self.decl) {
                    msg.push_str(" of ");
                    msg.push_str(&display_name(crate::frame::FromC::from_c(self.decl)));
                }
                msg.push_str(" took ");
                msg.push_str(&display_profiling_time(diff));
                msg.push('\n');
                // output atomically, like IO.print
                tout(&msg);
            }
        }
        // SAFETY: the task owns `decl` (`profileit`'s argument) and releases it once, here.
        unsafe { lean_dec(self.decl) };
    }
}

/// `profileit {α : Type} (category : String) (opts : Options) (fn : Unit → α) (decl : Name) : α`
#[cfg(feature = "lean-lib")]
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_profileit(
    category: b_lean_obj_arg,
    opts: b_lean_obj_arg,
    f: lean_obj_arg,
    decl: lean_obj_arg,
) -> lean_obj_res {
    unsafe extern "C-unwind" {
        // Lean.Util.Profile; arguments owned.
        fn lean_get_profiler(opts: lean_obj_arg) -> u8;
        fn lean_get_profiler_threshold(opts: lean_obj_arg) -> f64;
    }
    // SAFETY: `opts` and `category` are borrowed (`opts` gets a reference for each owned call;
    // `category` is valid UTF-8 with a NUL after it); `f` and `decl` are owned: `f` is applied
    // once, `decl` released or handed to the task.
    unsafe {
        lean_inc(opts);
        if lean_get_profiler(opts) == 0 {
            let r = lean_apply_1(f, lean_box(0));
            lean_dec(decl);
            return r;
        }
        lean_inc(opts);
        let threshold = lean_get_profiler_threshold(opts);
        let category = std::str::from_utf8_unchecked(std::slice::from_raw_parts(
            lean_string_cstr(category).cast::<u8>(),
            lean_string_size(category) - 1,
        ))
        .to_owned();
        let mut task = TimeTask {
            category,
            start: Instant::now(),
            excluded: 0.0,
            threshold,
            decl,
            parent: CURRENT.with(|c| c.get()),
        };
        CURRENT.with(|c| c.set(&mut task));
        lean_apply_1(f, lean_box(0))
    }
}

/// `displayCumulativeProfilingTimes : BaseIO Unit`: written to the process's standard error as
/// `std::cerr` writes it, `stdout` flushed first (spec 010 FR15).
#[cfg(feature = "lean-lib")]
#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_display_cumulative_profiling_times() -> lean_obj_res {
    let p = PROFILING.get();
    let times = p.times.lock().unwrap_or_else(|e| e.into_inner());
    if !times.is_empty() {
        let mut s = String::from("cumulative profiling times:\n");
        for (category, secs) in times.iter() {
            s.push('\t');
            s.push_str(category);
            s.push(' ');
            s.push_str(&display_profiling_time(*secs));
            s.push('\n');
        }
        // output atomically, like IO.print
        crate::object::cerr(s.as_bytes());
    }
    lean_box(0)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 044 FR3, spec 010 FR15: each session's profile is its own, as each `lean` process's
    /// is: one run's times and its profiler's blocked-wait reports stay out of another run's.
    #[test]
    fn each_session_profiles_its_own_run() {
        use crate::session::Session;
        use std::sync::atomic::Ordering;
        let (a, b) = (Session::new(), Session::new());
        a.run(|| {
            report_profiling_time("elaboration", 1.5);
            PROFILING.with(|p| p.report_blocked.store(true, Ordering::Relaxed));
        })
        .ok()
        .expect("a session");
        b.run(|| report_profiling_time("elaboration", 0.25))
            .ok()
            .expect("a session");
        let seen = |s: &std::sync::Arc<Session>| {
            s.run(|| {
                PROFILING.with(|p| {
                    (
                        p.times.lock().unwrap().get("elaboration").copied(),
                        p.report_blocked.load(Ordering::Relaxed),
                    )
                })
            })
            .ok()
            .expect("a session")
        };
        assert_eq!(seen(&a), (Some(1.5), true));
        assert_eq!(seen(&b), (Some(0.25), false));
    }

    /// spec 010 FR3: Lean's float operations and printing.
    #[test]
    fn floats_print_like_ostream_with_precision() {
        for (x, p, s) in [
            (12.3456, 3, "12.3"),
            (0.5, 3, "0.5"),
            (100.0, 3, "100"),
            (99.95, 3, "100"),
            (1234.5, 3, "1.23e+03"),
            (0.000012345, 3, "1.23e-05"),
            (0.00012345, 3, "0.000123"),
            (1.0, 3, "1"),
            (2.5e10, 6, "2.5e+10"),
            (123.456789, 6, "123.457"),
        ] {
            assert_eq!(fmt_g(x, p), s, "{x} with precision {p}");
        }
        assert_eq!(display_profiling_time(0.0123), "12.3ms");
        assert_eq!(display_profiling_time(1.5), "1.5s");
        assert_eq!(display_profiling_time(0.0), "0ms");
    }
}

// Tests that allocate objects: the allocator's C entries link only with the `abi` feature.
#[cfg(all(test, feature = "abi"))]
mod allocating_tests {
    use super::*;

    /// spec 003 FR19: a profiled declaration's name prints as Lean's C++ prints a `Name`, read through
    /// the frame's checked accessors: string and number components, an empty string as `«»`, the
    /// largest scalar number in decimal, the anonymous name as `[anonymous]`.
    #[test]
    fn names_print_like_lean_s() {
        use crate::frame::Owned;
        // `Name.str` (tag 1) and `Name.num` (tag 2), with their hash (not read here)
        let str_ =
            |p: Owned, s: &str| Owned::ctor(1, vec![p, Owned::string(s.as_bytes())], &[0; 8]);
        let num = |p: Owned, n: Owned| Owned::ctor(2, vec![p, n], &[0; 8]);
        let n = num(str_(str_(Owned::boxed(0), "Foo"), ""), Owned::boxed(3));
        assert_eq!(display_name(n.borrow()), "Foo.«».3");
        assert_eq!(display_name(Owned::boxed(0).borrow()), "[anonymous]");
        let anonymous = Owned::boxed(0);
        assert_eq!(
            display_name(num(anonymous, Owned::boxed(usize::MAX >> 1)).borrow()),
            (usize::MAX >> 1).to_string()
        );
    }
}
