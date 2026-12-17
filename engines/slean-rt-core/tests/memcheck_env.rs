//! The memory checks configured from the environment in a binary whose Rust allocations come from
//! the runtime's heaps, as slean's do: the configuration is read at the first allocation, and
//! reading the environment allocates.
#![cfg(feature = "memcheck")]

use std::time::{Duration, Instant};

#[global_allocator]
static GLOBAL: slean_rt_core::alloc::RustAlloc = slean_rt_core::alloc::RustAlloc;

/// spec 010 FR9: with `SLEAN_TUNE=memcheck-quarantine-mib` and `SLEAN_DEBUG=memcheck-sites` set, a
/// process allocates and finishes (it hung at its first allocation: the configuration's read of the
/// environment allocated, re-entering the checks inside the configuration's initialization).
#[test]
fn checks_configured_from_the_environment() {
    if std::env::var_os("SLEAN_MEMCHECK_ENV_CHILD").is_some() {
        let v: Vec<u64> = (0..10_000).collect();
        assert_eq!(v.iter().sum::<u64>(), 49_995_000);
        return;
    }
    let mut child = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["checks_configured_from_the_environment", "--exact"])
        .env("SLEAN_MEMCHECK_ENV_CHILD", "1")
        .env("SLEAN_TUNE", "memcheck-quarantine-mib=1")
        .env("SLEAN_DEBUG", "memcheck-sites")
        .stdout(std::process::Stdio::null())
        .spawn()
        .unwrap();
    let start = Instant::now();
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            assert!(status.success(), "the child failed: {status}");
            return;
        }
        if start.elapsed() > Duration::from_secs(60) {
            let _ = child.kill();
            panic!("the child hung for 60 s");
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}
