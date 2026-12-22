//! Threads that run Lean code fall back to smaller stacks when the system refuses Lean's 1 GiB
//! (spec 010 FR21).
// resource limits (`setrlimit`) are Unix's
#![cfg(unix)]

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
/// 1 GiB stacks, eight threads that are alive at the same time all start, with smaller stacks once
/// the large ones no longer fit. A plain spawn with the full size is refused at that point, so the
/// limit is in force. The limit is set in a child process (this test, run again).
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
        let threads: Vec<_> = (0..8usize)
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
        drop(tx);
        let ids: usize = threads.into_iter().map(|t| t.join().unwrap()).sum();
        assert_eq!(ids, (0..8).sum::<usize>());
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
