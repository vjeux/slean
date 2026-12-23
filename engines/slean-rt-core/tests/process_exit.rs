//! Process-exit integration test (spec 010 FR41, spec 035 FR11).
#![cfg(feature = "abi")]
#![forbid(unsafe_code)]

// The Init functions the runtime calls (`IO.userError` for an error result): this test links them,
// as its siblings do, rather than relying on not pulling the code that calls them.
use slean_init as _;

#[global_allocator]
static GLOBAL: slean_rt_core::alloc::RustAlloc = slean_rt_core::alloc::RustAlloc;

/// spec 010 FR41: `lean_io_exit` runs `at_exit` hooks, flushes stdout/stderr, and returns the exact
/// exit code even while background threads and task-manager workers are actively allocating (on
/// Windows, `TerminateProcess` avoids `ExitProcess` `DLL_PROCESS_DETACH`/FLS deadlocks);
/// `lean_io_force_exit` exits immediately with its status code without running hooks.
#[test]
fn process_exit_flushes_and_returns_code_with_live_workers() {
    if let Ok(mode) = std::env::var("SLEAN_EXIT_CHILD") {
        slean_rt_core::task::lean_init_task_manager_using(2);
        // Spawn a live thread continually allocating through `RustAlloc` so a Windows `ExitProcess`
        // suspend-then-detach path would race against it.
        std::thread::spawn(|| {
            loop {
                let mut v = Vec::with_capacity(1024);
                v.extend(0u64..128);
                std::hint::black_box(&v);
            }
        });
        std::thread::sleep(std::time::Duration::from_millis(10));
        match mode.as_str() {
            "exit" => {
                use std::io::Write as _;
                fn hook() {
                    let _ = std::io::stdout().write_all(b"hook-ran\n");
                }
                slean_rt_core::ending::at_exit(hook);
                let _ = std::io::stdout().write_all(b"flushed-stdout\n");
                let _ = slean_rt_core::io::lean_io_exit(42);
            }
            "force" => {
                use std::io::Write as _;
                fn skipped_hook() {
                    let _ = std::io::stdout().write_all(b"hook-should-not-run\n");
                }
                slean_rt_core::ending::at_exit(skipped_hook);
                let _ = slean_rt_core::io::lean_io_force_exit(7);
            }
            other => panic!("unexpected mode {other}"),
        }
        unreachable!("process exit returned");
    }

    for (mode, expected_code, expect_stdout, forbid_stdout) in [
        ("exit", 42, &["flushed-stdout", "hook-ran"][..], &[][..]),
        ("force", 7, &[][..], &["hook-should-not-run"][..]),
    ] {
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "--nocapture",
                "process_exit_flushes_and_returns_code_with_live_workers",
            ])
            .env("SLEAN_EXIT_CHILD", mode)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(
            out.status.code(),
            Some(expected_code),
            "mode={mode} stdout={stdout} stderr={stderr}"
        );
        for needle in expect_stdout {
            assert!(
                stdout.contains(needle),
                "mode={mode}: missing {needle:?} in stdout={stdout:?}"
            );
        }
        for needle in forbid_stdout {
            assert!(
                !stdout.contains(needle),
                "mode={mode}: unexpected {needle:?} in stdout={stdout:?}"
            );
        }
    }
}
