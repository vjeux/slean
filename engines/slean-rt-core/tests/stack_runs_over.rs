//! What a program says whose stack has run over, on each system (spec 010 FR103).
#![cfg(feature = "abi")]

mod frame_stubs;

use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::time::{Duration, Instant};

const WHICH: &str = "SLEAN_TEST_RUNS_OVER";

/// The lowest address that a recursion may come to.
static LOWEST: AtomicUsize = AtomicUsize::new(0);

/// It never ends. (The compiler isn't told.)
#[inline(never)]
fn down(n: u64) -> u64 {
    if slean_os::stack_pointer() < LOWEST.load(Relaxed) {
        println!("it goes on below the stack's end");
        std::process::exit(3);
    }
    match std::hint::black_box(n) {
        u64::MAX => 0,
        0 => 0,
        n => std::hint::black_box(down(n - 1)) + 1,
    }
}

/// spec 010 FR103: a program ends with stock Lean's words where a stack has run over, on its first thread and on one that it has started, and says nothing else: Rust's standard library has a
/// handler for that as well. (It came first on Windows. In wine the thread was gone then, and whoever waited for it stood still.) So it does where the stack ends earlier (FR116), whether it had
/// grown further before or not.
#[test]
fn a_program_says_that_its_stack_has_run_over() {
    if let Some(which) = std::env::var_os(WHICH) {
        slean_rt_core::stack_overflow::initialize_stack_overflow();
        let _signal_stack = slean_os::SignalStack::new();
        if which == "this" {
            down(u64::MAX - 1);
        }
        let ends_earlier = which != "other";
        let size = if ends_earlier { 64 << 20 } else { 1 << 20 };
        let other = std::thread::Builder::new().stack_size(size);
        let other = other.spawn(move || {
            let _signal_stack = slean_os::SignalStack::new();
            if which == "earlier than it was" {
                // (some 30 bytes for each call at least, and less than 200 in the tests' own build)
                down(300_000);
            }
            if ends_earlier {
                slean_base::stack::ends_below(1 << 20);
                LOWEST.store(slean_base::stack::end(), Relaxed);
                assert!(slean_os::stack_pointer() - slean_base::stack::end() < 2 << 20);
            }
            down(u64::MAX - 1)
        });
        panic!("{:?}", other.unwrap().join().is_ok());
    }
    for which in ["this", "other", "earlier", "earlier than it was"] {
        let mut program = Command::new(std::env::current_exe().unwrap());
        program.args(["--exact", "a_program_says_that_its_stack_has_run_over"]);
        let since = Instant::now();
        let out = program.arg("--nocapture").env(WHICH, which);
        let out = out.output().expect("it starts");
        let said = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{which}: {said}");
        let words = "\nStack overflow detected. Aborting.\n";
        assert_eq!(said.replace('\r', ""), words, "{which}, {}", out.status);
        assert!(since.elapsed() < Duration::from_secs(30), "{which}");
    }
}
