//! libuv's entries over `#[abi(frame)]` (spec 003 FR19): this binary links slean-rt-core alone,
//! initializes its runtime (the event loop starts with the first use) and calls the C entries as
//! compiled Lean code does.
#![cfg(feature = "abi")]

use slean_rt_core::lean::*;
use slean_rt_core::uv::timer::*;

mod frame_stubs;

/// The runtime and its task manager (promises need it) initialized, once, the other tests waiting
/// for them.
fn init() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    // SAFETY: the runtime's initialization and the task manager's start, once per process.
    ONCE.call_once(|| unsafe {
        slean_rt_core::init::lean_initialize_runtime_module();
        slean_rt_core::task::lean_init_task_manager_using(2);
    });
}

/// The owned `IO` result `r`'s value, retained (and `r` released); panics on an error.
unsafe fn value(r: *mut lean_object) -> *mut lean_object {
    // SAFETY: an owned result.
    unsafe {
        assert!(lean_io_result_is_ok(r));
        let v = lean_io_result_get_value(r);
        lean_inc(v);
        lean_dec(r);
        v
    }
}

/// Whether the promise `p` (borrowed) is resolved within `ms` milliseconds.
fn resolved_within(p: *mut lean_object, ms: u64) -> bool {
    let deadline = std::time::Instant::now() + std::time::Duration::from_millis(ms);
    loop {
        // SAFETY: a live promise's result task, its state read.
        let state = unsafe {
            slean_rt_core::task::lean_io_get_task_state_core(
                (*lean_to_promise(p)).m_result as *mut lean_object,
            )
        };
        if state == LEAN_TASK_STATE_FINISHED {
            return true;
        }
        if std::time::Instant::now() >= deadline {
            return false;
        }
        std::thread::sleep(std::time::Duration::from_millis(1));
    }
}

/// spec 003 FR19: `Std.Internal.UV.Timer`'s entries over the frame: a one-shot timer's promise is
/// resolved and stays its promise; a repeating timer's next tick comes with a new promise; a stopped
/// timer's `next` is never resolved; a canceled one-shot timer drops its promise and starts again.
#[test]
fn timers_tick_stop_and_cancel() {
    init();
    // SAFETY: the entries' Lean signatures: borrowed timers, owned results.
    unsafe {
        let once = value(lean_uv_timer_mk(5, 0));
        let p = value(lean_uv_timer_next(once));
        assert!(resolved_within(p, 5000), "a one-shot tick");
        let again = value(lean_uv_timer_next(once));
        assert_eq!(again, p, "a finished one-shot timer keeps its promise");
        let every = value(lean_uv_timer_mk(1, 1));
        let t1 = value(lean_uv_timer_next(every));
        assert!(resolved_within(t1, 5000), "a first repeating tick");
        let t2 = value(lean_uv_timer_next(every));
        assert_ne!(t2, t1, "the next tick's promise");
        assert!(resolved_within(t2, 5000), "a second repeating tick");
        assert!(lean_io_result_is_ok(lean_uv_timer_stop(every)));
        let stopped = value(lean_uv_timer_next(every));
        assert!(
            !resolved_within(stopped, 50),
            "a stopped timer ticks no more"
        );
        let slow = value(lean_uv_timer_mk(60_000, 0));
        let pending = value(lean_uv_timer_next(slow));
        assert!(lean_io_result_is_ok(lean_uv_timer_reset(slow)));
        assert!(lean_io_result_is_ok(lean_uv_timer_cancel(slow)));
        assert!(!resolved_within(pending, 20), "canceled");
        let fresh = value(lean_uv_timer_next(slow));
        assert_ne!(fresh, pending, "a canceled one-shot timer starts again");
        assert!(lean_io_result_is_ok(lean_uv_timer_stop(slow)));
        for o in [once, p, again, every, t1, t2, stopped, slow, pending, fresh] {
            lean_dec(o);
        }
    }
}

/// spec 003 FR19: `Std.Internal.UV.Signal`'s entries over the frame: a one-shot signal's promise is
/// resolved with Lean's signal number when the signal arrives; a canceled repeating signal keeps
/// listening (a signal before the next `next` is kept); a stopped one's `next` is never resolved.
#[cfg(unix)]
#[test]
fn signals_arrive_cancel_and_stop() {
    use slean_rt_core::uv::signal::*;
    init();
    // Lean's numbers (`Std.Signal`): SIGUSR1 is 10, SIGUSR2 12
    // SAFETY: the entries' Lean signatures: borrowed signals, owned results; `kill` sends this
    // process a signal its handler (installed by `next`) takes.
    unsafe {
        let once = value(lean_uv_signal_mk(10, 0));
        let p = value(lean_uv_signal_next(once));
        assert!(!resolved_within(p, 10), "no signal yet");
        libc::kill(libc::getpid(), libc::SIGUSR1);
        assert!(resolved_within(p, 5000), "SIGUSR1 arrived");
        // the promise's value: `Option Int`'s `some 10`
        let task = (*lean_to_promise(p)).m_result;
        let got = (*task).m_value.load(core::sync::atomic::Ordering::Acquire);
        assert_eq!(lean_unbox(lean_ctor_get(got, 0)), 10);
        let every = value(lean_uv_signal_mk(12, 1));
        let first = value(lean_uv_signal_next(every));
        assert!(lean_io_result_is_ok(lean_uv_signal_cancel(every)));
        libc::kill(libc::getpid(), libc::SIGUSR2);
        std::thread::sleep(std::time::Duration::from_millis(20));
        let second = value(lean_uv_signal_next(every));
        assert!(
            resolved_within(second, 5000),
            "the signal that came while canceled is kept"
        );
        assert!(lean_io_result_is_ok(lean_uv_signal_stop(every)));
        let stopped = value(lean_uv_signal_next(every));
        assert!(
            !resolved_within(stopped, 20),
            "a stopped signal resolves nothing"
        );
        for o in [once, p, every, first, second, stopped] {
            lean_dec(o);
        }
    }
}

/// spec 003 FR19: the event loop's and DNS entries over the frame: the loop takes its options and
/// answers whether it has work; `localhost` resolves to a loopback address, and a name that is not
/// ASCII, or empty, is an `IO` error at once.
#[test]
fn the_loop_answers_and_names_resolve() {
    use slean_rt_core::uv::dns::*;
    use slean_rt_core::uv::event_loop::*;
    init();
    let s = |t: &str| slean_rt_core::string::mk_string(t);
    // SAFETY: the entries' Lean signatures: borrowed options and strings, owned results.
    unsafe {
        let opts = lean_alloc_ctor(0, 0, 2);
        lean_ctor_set_uint8(opts, 0, 0);
        lean_ctor_set_uint8(opts, 1, 0);
        assert!(lean_io_result_is_ok(lean_uv_event_loop_configure(opts)));
        let _ = lean_uv_event_loop_alive();
        let (host, none) = (s("localhost"), s(""));
        let p = value(lean_uv_dns_get_info(host, none, 1));
        assert!(resolved_within(p, 10_000), "localhost looked up");
        let task = (*lean_to_promise(p)).m_result;
        let got = (*task).m_value.load(core::sync::atomic::Ordering::Acquire);
        // `Except.ok` (constructor 1) of a non-empty array of addresses
        assert_eq!(lean_ptr_tag(got), 1, "found");
        assert!(lean_array_size(lean_ctor_get(got, 0)) >= 1);
        let bad = s("l\u{f6}calhost");
        assert!(!lean_io_result_is_ok(lean_uv_dns_get_info(bad, none, 0)));
        assert!(!lean_io_result_is_ok(lean_uv_dns_get_info(none, none, 0)));
        for o in [opts, host, none, p, bad] {
            lean_dec(o);
        }
    }
}
