//! A child started by `fork` (spec 010 FR50) while another thread changes the environment: between `fork` and `exec` the
//! child may only do what allocates nothing and takes no lock, since a lock that another thread held at the fork is never
//! given back in it. A binary of its own: its thread changes this process's environment while the test runs.
#![cfg(all(feature = "abi", target_os = "linux"))]

use core::ffi::c_char;
use slean_rt_core::lean::*;
use slean_rt_core::process::{lean_io_process_child_wait, lean_io_process_spawn};
// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

/// A fresh Lean string.
unsafe fn string(s: &str) -> lean_obj_res {
    let c = std::ffi::CString::new(s).unwrap();
    // SAFETY: a NUL-terminated C string the call copies.
    unsafe { lean_mk_string(c.as_ptr() as *const c_char) }
}

/// `IO.Process.spawn` of `cmd` with every stream at the null device, the variable `SLEAN_SPAWN_RACE=1` set over this
/// process's environment, then waited for: its exit code.
fn run(cmd: &str) -> u32 {
    // SAFETY: a `SpawnArgs` built as Lean lays it out (its stdio config's three modes, five object fields, then
    // `inheritEnv` and `setsid`), passed owned; the result's `Child` waited for and released.
    unsafe {
        let cfg = lean_alloc_ctor(0, 0, 3);
        for i in 0..3 {
            lean_ctor_set_uint8(cfg, i, 2);
        }
        let pair = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(pair, 0, string("SLEAN_SPAWN_RACE"));
        let one = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(one, 0, string("1"));
        lean_ctor_set(pair, 1, one);
        let envs = lean_array_push(lean_mk_empty_array(), pair);
        let sa = lean_alloc_ctor(0, 5, 2);
        lean_ctor_set(sa, 0, cfg);
        lean_ctor_set(sa, 1, string(cmd));
        lean_ctor_set(sa, 2, lean_mk_empty_array());
        lean_ctor_set(sa, 3, lean_box(0));
        lean_ctor_set(sa, 4, envs);
        lean_ctor_set_uint8(sa, 5 * 8, 1);
        lean_ctor_set_uint8(sa, 5 * 8 + 1, 0);
        let r = lean_io_process_spawn(sa);
        assert!(lean_io_result_is_ok(r));
        let w = lean_io_process_child_wait(lean_box(0), lean_io_result_get_value(r));
        assert!(lean_io_result_is_ok(w));
        let exit = lean_unbox_uint32(lean_io_result_get_value(w));
        lean_dec(w);
        lean_dec(r);
        exit
    }
}

/// spec 010 FR50: 300 children started by `fork` (a file without `#!`, which only the shell runs) each with a variable of
/// its own, while another thread sets and unsets a variable as fast as it can: each one starts and ends with 0, within
/// the minute that the test gives them (a child that waits for the environment's lock stands still for ever).
#[test]
fn forked_children_start_while_the_environment_changes() {
    // SAFETY: once, before any Lean object of this test: the handle class and Lean's signals.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    let dir = std::env::temp_dir().join(format!("slean-spawn-race-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let script = dir.join("ok");
    std::fs::write(&script, "exit 0\n").unwrap();
    std::fs::set_permissions(&script, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
    let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let churn = {
        let stop = stop.clone();
        std::thread::spawn(move || {
            while !stop.load(std::sync::atomic::Ordering::Relaxed) {
                // SAFETY: the process's environment changed through std's lock, which its own reads take too
                // (the child's environment is read so in this process); the C library's own lock, which
                // `setenv` takes, is what a forked child must not wait for.
                unsafe {
                    std::env::set_var("SLEAN_CHURN", "some value that is long enough");
                    std::env::remove_var("SLEAN_CHURN");
                }
            }
        })
    };
    let (done, finished) = std::sync::mpsc::channel();
    let path = script.to_str().unwrap().to_string();
    std::thread::spawn(move || {
        let codes: Vec<u32> = (0..300).map(|_| run(&path)).collect();
        let _ = done.send(codes);
    });
    let codes = finished
        .recv_timeout(std::time::Duration::from_secs(60))
        .expect("a child that was started stood still");
    stop.store(true, std::sync::atomic::Ordering::Relaxed);
    churn.join().unwrap();
    assert!(codes.iter().all(|&c| c == 0), "{codes:?}");
    let _ = std::fs::remove_dir_all(&dir);
}
