//! The first sweep that gives memory back, in a binary whose Rust allocations come from the runtime's heaps, as slean's do:
//! it reads the purge delay from the environment, which allocates.

use slean_rt_core::alloc::{RustAlloc, after_declaration, alloc_small, free_small};
use slean_rt_core::lean::lean_object;
use std::time::{Duration, Instant};

#[global_allocator]
static GLOBAL: RustAlloc = RustAlloc;

/// spec 010 FR18: with `SLEAN_TUNE` set, a process whose first sweep is a declaration's end finishes. (It hung: the delay
/// was first asked for with the segment pool locked, and the allocation in it waited for that lock.)
#[test]
fn the_first_sweep_reads_the_delay_and_ends() {
    if std::env::var_os("SLEAN_FIRST_SWEEP_CHILD").is_some() {
        // (on a thread whose segments all go to the pool: what it allocates next needs one from there)
        let sweeps = std::thread::spawn(|| {
            // SAFETY: fresh blocks, each freed once, on the thread that has them.
            unsafe {
                let blocks: Vec<usize> = (0..(64 << 20) / 4096)
                    .map(|_| alloc_small(4096) as usize)
                    .collect();
                for p in blocks {
                    free_small(p as *mut lean_object);
                }
            }
            after_declaration();
        });
        return sweeps.join().unwrap();
    }
    let mut child = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["the_first_sweep_reads_the_delay_and_ends", "--exact"])
        .env("SLEAN_FIRST_SWEEP_CHILD", "1")
        .env("SLEAN_TUNE", "burst-mib=1")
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
