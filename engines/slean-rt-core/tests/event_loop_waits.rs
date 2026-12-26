//! spec 010 FR97: what a program asks of the event loop doesn't interrupt the wait of the loop's thread. Its own process: there's one
//! loop.
#![cfg(all(feature = "abi", target_os = "linux"))]

use slean_rt_core::lean::*;
use slean_rt_core::uv::timer::*;
use std::time::{Duration, Instant};

mod frame_stubs;

/// How many times the event loop's thread has waited.
fn waits_of_the_loop() -> Option<u64> {
    let mut threads = std::fs::read_dir("/proc/self/task").unwrap();
    let of = |dir: std::path::PathBuf| {
        let name = std::fs::read_to_string(dir.join("comm")).ok()?;
        let status = std::fs::read_to_string(dir.join("status")).ok()?;
        let line = status
            .lines()
            .find_map(|l| l.strip_prefix("voluntary_ctxt_switches:"))?;
        (name.trim() == "lean-uv-loop").then(|| line.trim().parse().unwrap())
    };
    threads.find_map(|t| of(t.unwrap().path()))
}

/// The value of the owned `IO` result `r`.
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

/// spec 010 FR97: a thousand timers that aren't due for an hour, started and stopped by one thread, wake the loop's thread a few times
/// at most: before, each of them did, and each of the two waited for the other. One that is due before all of
/// them comes in time.
#[test]
fn a_timer_that_is_due_later_leaves_the_loop_waiting() {
    // SAFETY: the runtime's initialization and the task manager's start, once; the timers' entries by their Lean signatures.
    unsafe {
        slean_rt_core::init::lean_initialize_runtime_module();
        slean_rt_core::task::lean_init_task_manager_using(2);
        let hour = 3_600_000;
        let mut all = Vec::new();
        let start = |all: &mut Vec<*mut lean_object>, ms| {
            let timer = value(lean_uv_timer_mk(ms, 0));
            let promise = value(lean_uv_timer_next(timer));
            all.extend([timer, promise]);
            promise
        };
        start(&mut all, hour);
        std::thread::sleep(Duration::from_millis(100));
        let before = waits_of_the_loop().expect("the loop's thread");
        for _ in 0..1000 {
            start(&mut all, hour);
            let timer = all[all.len() - 2];
            lean_dec(value(lean_uv_timer_cancel(timer)));
        }
        let waits = waits_of_the_loop().unwrap() - before;
        assert!(waits <= 20, "the loop's thread was woken {waits} times");
        let since = Instant::now();
        let soon = lean_io_promise_result_opt(start(&mut all, 50));
        lean_dec(slean_rt_core::task::lean_io_wait(soon));
        let took = since.elapsed();
        // (the loop's clock counts whole milliseconds, one of which may be nearly over, and the system's coarse one may be one behind)
        assert!(
            took >= Duration::from_millis(48) && took < Duration::from_secs(5),
            "{took:?}"
        );
        for o in all {
            lean_dec(o);
        }
    }
}
