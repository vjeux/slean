//! Out of memory ends the process at once (spec 010 FR14): this binary's Rust allocations come
//! from the runtime's heaps, as slean's do.
#![cfg(feature = "abi")]

#[global_allocator]
static GLOBAL: slean_rt_core::alloc::RustAlloc = slean_rt_core::alloc::RustAlloc;

/// spec 010 FR14: an allocation the system refuses ends the process at once, with status 1 and
/// Lean's "INTERNAL PANIC: out of memory", never through Rust's allocation error handler. Its
/// report takes std's backtrace lock, which a thread printing a panic's backtrace holds: builds
/// under `ulimit -d` hung for good when symbolizing a backtrace ran out of memory, every other
/// thread then waiting on the task manager's lock that thread held.
#[test]
fn out_of_memory_ends_the_process_at_once() {
    if std::env::var_os("SLEAN_OOM_CHILD").is_some() {
        // At most 1 GiB of data, then 4 GiB asked for. (Only Linux keeps such a limit: more than any process can have is asked for on the other two.)
        #[cfg(target_os = "linux")]
        let much = {
            let lim = libc::rlimit {
                rlim_cur: 1 << 30,
                rlim_max: 1 << 30,
            };
            // SAFETY: a valid limit for this process.
            assert_eq!(unsafe { libc::setrlimit(libc::RLIMIT_DATA, &lim) }, 0);
            4 << 30
        };
        #[cfg(not(target_os = "linux"))]
        let much = isize::MAX as usize;
        let v: Vec<u8> = Vec::with_capacity(much);
        std::hint::black_box(&v);
        unreachable!("allocated past the limit");
    }
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "out_of_memory_ends_the_process_at_once"])
        .env("SLEAN_OOM_CHILD", "1")
        .env("RUST_BACKTRACE", "full")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{}", stderr);
    assert!(
        stderr.contains("INTERNAL PANIC: out of memory"),
        "{}",
        stderr
    );
}
