//! spec 010 FR91, FR116: a build's modules where the system gives slean no thread for them. Each case is a process of its own, whose limit that is. As in
//! lake_workers.rs, the module is included on its own.
#![cfg(target_os = "linux")]

#[allow(dead_code)]
#[path = "../src/build/lake_workers.rs"]
mod lake_workers;
#[allow(dead_code)]
#[path = "../src/build/signals.rs"]
mod signals;

use lake_workers::{enqueue_lean_job, shutdown};
use slean_base::desks::does_what_nobody_comes_for;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

static RAN: AtomicUsize = AtomicUsize::new(0);

fn module() {
    RAN.fetch_add(1, Ordering::SeqCst);
}

/// `case` in a process of its own, which has to end by itself.
fn alone(test: &str, case: impl FnOnce()) {
    if std::env::var_os("SLEAN_TEST_ALONE").is_some() {
        case();
        println!("all well");
        return;
    }
    let mut child = std::process::Command::new(std::env::current_exe().unwrap());
    child.args(["--exact", test, "--nocapture", "--test-threads=1"]);
    child
        .env("SLEAN_TEST_ALONE", "1")
        .env("LEAN_NUM_THREADS", "4");
    child.stdout(std::process::Stdio::piped());
    let mut child = child.spawn().unwrap();
    let start = Instant::now();
    while child.try_wait().unwrap().is_none() {
        if start.elapsed() > Duration::from_secs(60) {
            child.kill().unwrap();
            panic!("it stands still");
        }
        std::thread::sleep(Duration::from_millis(10));
    }
    let out = child.wait_with_output().unwrap();
    assert!(String::from_utf8_lossy(&out.stdout).contains("all well"));
}

/// This process may have 2 MiB more of addresses than it has now, which is no thread's stack, or as many as it likes.
fn limit(is_there: bool) {
    use nix::sys::resource::{Resource, getrlimit, setrlimit};
    let statm = std::fs::read_to_string("/proc/self/statm").unwrap();
    let pages: u64 = statm.split(' ').next().unwrap().parse().unwrap();
    let (_, hard) = getrlimit(Resource::RLIMIT_AS).unwrap();
    let soft = if is_there {
        pages * 4096 + (2 << 20)
    } else {
        hard
    };
    setrlimit(Resource::RLIMIT_AS, soft, hard).unwrap();
}

/// Whoever looks at the build does a module that no thread comes for. With threads again, they do the others, and nobody else has to.
#[test]
fn whoever_looks_at_the_build_does_what_nobody_comes_for() {
    alone(
        "whoever_looks_at_the_build_does_what_nobody_comes_for",
        || {
            limit(true);
            for n in 1..4 {
                enqueue_lean_job(0, module);
                assert_eq!(RAN.load(Ordering::SeqCst), n - 1);
                does_what_nobody_comes_for();
                assert_eq!(RAN.load(Ordering::SeqCst), n);
            }
            limit(false);
            enqueue_lean_job(0, module);
            let start = Instant::now();
            while RAN.load(Ordering::SeqCst) < 4 {
                assert!(start.elapsed() < Duration::from_secs(20), "nobody came");
                std::thread::sleep(Duration::from_millis(1));
            }
            shutdown();
            assert_eq!(RAN.load(Ordering::SeqCst), 4);
        },
    );
}

/// The end of a build does the modules that no thread came for, by itself.
#[test]
fn the_end_of_a_build_does_what_nobody_came_for() {
    alone("the_end_of_a_build_does_what_nobody_came_for", || {
        limit(true);
        for _ in 0..3 {
            enqueue_lean_job(0, module);
        }
        shutdown();
        assert_eq!(RAN.load(Ordering::SeqCst), 3);
        limit(false);
        enqueue_lean_job(0, module);
        shutdown();
        assert_eq!(RAN.load(Ordering::SeqCst), 4);
    });
}
