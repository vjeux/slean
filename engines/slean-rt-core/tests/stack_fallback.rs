//! Threads that run Lean code fall back to smaller stacks when the system refuses Lean's 1 GiB
//! (spec 010 FR21).
// a limit on the address space, which Linux alone keeps: macOS takes one (`setrlimit`) and gives more all the same
#![cfg(target_os = "linux")]

use std::sync::{Arc, Mutex};

/// The address space this process has mapped, in bytes (`VmSize` in `/proc/self/status`).
fn mapped() -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    status
        .lines()
        .find_map(|l| l.strip_prefix("VmSize:"))
        .and_then(|v| v.trim().trim_end_matches("kB").trim().parse::<u64>().ok())
        .unwrap_or(0)
        * 1024
}

/// spec 010 FR21: under an address-space limit (`RLIMIT_AS`) with room for two or three of Lean's
/// 1 GiB stacks, twelve threads that are alive at the same time all start, with smaller stacks, and leave
/// room for what they allocate. (Red first: the first ones took it all.) A plain spawn with the full size is
/// refused at that point, so the limit is in force. The limit is set in a child process (this test, run again).
#[test]
fn threads_fall_back_to_smaller_stacks_under_an_address_space_limit() {
    if std::env::var_os("SLEAN_STACK_CHILD").is_some() {
        let limit = mapped() + (3 << 30);
        let lim = libc::rlimit {
            rlim_cur: limit,
            rlim_max: limit,
        };
        // SAFETY: a valid limit for this process.
        assert_eq!(unsafe { libc::setrlimit(libc::RLIMIT_AS, &lim) }, 0);
        let (tx, rx) = std::sync::mpsc::channel::<()>();
        let rx = Arc::new(Mutex::new(rx));
        let threads: Vec<_> = (0..12usize)
            .map(|i| {
                let rx = rx.clone();
                slean_rt_core::init::spawn_lean_thread(None, move || {
                    // alive until every thread has started
                    let _ = rx.lock().unwrap_or_else(|e| e.into_inner()).recv();
                    i
                })
                .expect("a thread, with a smaller stack if need be")
            })
            .collect();
        assert!(
            std::thread::Builder::new()
                .stack_size(slean_rt_core::init::thread_stack_size())
                .spawn(|| ())
                .is_err(),
            "the limit leaves no room for a full-size stack"
        );
        assert!(slean_os::has_room_for(1 << 28), "all taken");
        drop(tx);
        let ids: usize = threads.into_iter().map(|t| t.join().unwrap()).sum();
        assert_eq!(ids, (0..12).sum::<usize>());
        return;
    }
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "threads_fall_back_to_smaller_stacks_under_an_address_space_limit",
        ])
        .env("SLEAN_STACK_CHILD", "1")
        // one malloc arena: each thread's own arena would reserve 64 MiB of the limited address
        // space at its first allocation, racing the stacks for it (1 run in 4 failed to start a
        // thread at all)
        .env("MALLOC_ARENA_MAX", "1")
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

/// spec 010 FR21: a worker that got a smaller stack, as there was no room for a whole one, runs the task it was started
/// for and ends once there is room: the tasks after that run on whole ones. The limit is set in a child process
/// (this test, run again), and lifted there.
#[cfg(feature = "abi")]
#[test]
fn a_worker_keeps_a_small_stack_only_while_there_is_no_room() {
    use slean_rt_core::lean::{
        lean_box, lean_dec, lean_io_as_task, lean_obj_arg, lean_obj_res, lean_task_get, lean_unbox,
    };
    if std::env::var_os("SLEAN_STACK_CHILD").is_none() {
        let test = "a_worker_keeps_a_small_stack_only_while_there_is_no_room";
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test])
            .env("SLEAN_STACK_CHILD", "1")
            .env("MALLOC_ARENA_MAX", "1")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{said}");
        return;
    }
    /// The size of the stack that the task runs on, in MiB.
    unsafe extern "C-unwind" fn stack(_: lean_obj_arg) -> lean_obj_res {
        lean_box(slean_os::stack().expect("the system says").1 >> 20)
    }
    let run = || {
        // SAFETY: a closure of one argument that ignores it; the task's value is a scalar.
        unsafe {
            let c = slean_rt_core::lean::lean_alloc_closure(stack as *mut _, 1, 0);
            let t = lean_io_as_task(c, lean_box(0));
            let size = lean_unbox(lean_task_get(t));
            lean_dec(t);
            size
        }
    };
    let limit = |soft: libc::rlim_t| {
        let hard = libc::RLIM_INFINITY;
        let lim = libc::rlimit {
            rlim_cur: soft,
            rlim_max: hard,
        };
        // SAFETY: a valid limit for this process.
        assert_eq!(unsafe { libc::setrlimit(libc::RLIMIT_AS, &lim) }, 0);
    };
    limit(mapped() + (1 << 29));
    slean_rt_core::task::lean_init_task_manager_using(1);
    let small = run();
    assert!((8..1024).contains(&small), "{small}");
    assert_eq!(run(), small, "no room still");
    limit(libc::RLIM_INFINITY);
    // (it finds the room after a task: after this one, or after the one before if it was still looking then)
    let whole = slean_rt_core::init::thread_stack_size() >> 20;
    assert!([small, whole].contains(&run()));
    assert_eq!([run(), run()], [whole, whole]);
}
