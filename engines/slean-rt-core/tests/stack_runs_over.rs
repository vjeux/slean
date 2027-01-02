//! What a program says whose stack has run over, on each system (spec 010 FR103).
#![cfg(feature = "abi")]

mod frame_stubs;

use slean_os::late;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::time::{Duration, Instant};

const WHICH: &str = "SLEAN_TEST_RUNS_OVER";

/// The lowest address that a recursion may come to.
static LOWEST: AtomicUsize = AtomicUsize::new(0);

/// What's made in the late memory in the test below: its first bytes, each a 7, once somebody reads one.
static LATE: std::sync::OnceLock<late::Bytes> = std::sync::OnceLock::new();

fn makes(_: usize) -> late::Answer {
    let (its, sevens) = (LATE.get().unwrap(), vec![7; late::least()]);
    match its.write(0, &sevens) && its.let_read(0, sevens.len()) {
        true => late::Answer::Ready,
        false => late::Answer::Ends("the test", "there's no memory for it"),
    }
}

/// What's at `at`, read where `left` bytes of the stack are left, whose lowest address is `low`.
#[inline(never)]
fn read_down_there(low: usize, left: usize, at: usize) -> u8 {
    let some = std::hint::black_box([0u8; 64]);
    if slean_os::stack_pointer() < low + left {
        // SAFETY: an address in the late memory, whose bytes are made for whoever reads there.
        return unsafe { std::ptr::with_exposed_provenance::<u8>(at).read_volatile() };
    }
    std::hint::black_box(read_down_there(low, left, at)) + some[3]
}

/// `f`, on a thread that C code starts: its stack is as the system makes it, and nobody has asked for anything there. (Rust's standard library has Windows keep 20 KiB at the end of each thread's that it starts.)
fn on_a_thread_of_cs(f: impl FnOnce() -> u8 + Send + 'static) -> u8 {
    #[cfg(unix)]
    return std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap();
    #[cfg(windows)]
    {
        use core::ffi::c_void;
        use windows_sys::Win32::System::Threading::{
            CreateThread, GetExitCodeThread, INFINITE, STACK_SIZE_PARAM_IS_A_RESERVATION,
            WaitForSingleObject,
        };
        type Work = Box<dyn FnOnce() -> u8 + Send>;
        unsafe extern "system" fn runs(work: *mut c_void) -> u32 {
            // SAFETY: the box that the caller gave it, which it forgot.
            u32::from(unsafe { Box::from_raw(work.cast::<Work>()) }())
        }
        let work: Work = Box::new(f);
        let work = Box::into_raw(Box::new(work)).cast::<c_void>();
        let (none, mut its) = (core::ptr::null(), 0);
        // SAFETY: a function of that type, with what it takes; and the thread's own handle.
        unsafe {
            let how = STACK_SIZE_PARAM_IS_A_RESERVATION;
            let thread = CreateThread(none, 1 << 20, Some(runs), work, how, core::ptr::null_mut());
            assert!(!thread.is_null());
            WaitForSingleObject(thread, INFINITE);
            assert_ne!(GetExitCodeThread(thread, &mut its), 0);
        }
        u8::try_from(its).unwrap()
    }
}

/// spec 017 FR83: whoever reads what isn't there yet finds it there, however little is left of his stack: a signal's handler has a stack of its own. On Windows it runs on the thread's: where it has no room
/// there any more the stack has run over, and the program says so, with nothing left half done. A thread that C code has started is none of slean's: nothing is set aside there for a handler, and nothing is kept
/// at the end of its stack, so it finds what it reads with less than slean's own threads have left at their end.
#[test]
fn what_is_read_at_a_stacks_end_is_there_or_the_stack_has_run_over() {
    if let Some(left) = std::env::var_os(WHICH) {
        let left = left.to_str().unwrap();
        let (left, is_sleans) = match left.strip_suffix(" of C's") {
            Some(left) => (left, false),
            None => (left, true),
        };
        let left: usize = left.parse().unwrap();
        slean_rt_core::stack_overflow::initialize_stack_overflow();
        let room = late::room().expect("addresses");
        let (bytes, mut parts) = late::Bytes::of(room);
        assert!(bytes.has_room(&mut parts, 0..late::least()) && LATE.set(bytes).is_ok());
        late::made_by(late::Maker {
            read: makes,
            all_now: || (),
        });
        let reads = move || {
            let _signal_stack = is_sleans.then(slean_os::SignalStack::new);
            #[cfg(windows)]
            {
                let kept = slean_os::kept_at_the_stacks_end();
                assert!(
                    if is_sleans {
                        kept >= 64 << 10
                    } else {
                        kept == 0
                    },
                    "{kept}"
                );
            }
            let (low, _) = slean_os::stack().expect("its stack");
            read_down_there(low, left, room.at)
        };
        let its = match is_sleans {
            true => {
                let thread = std::thread::Builder::new().stack_size(1 << 20);
                thread.spawn(reads).unwrap().join().unwrap()
            }
            false => on_a_thread_of_cs(reads),
        };
        println!("read: {its}");
        return;
    }
    // (the third is what code of Lean's leaves free, which looks at how much there is)
    let margin = slean_base::stack::MARGIN;
    for (left, is_there) in [
        ("500000", true),
        ("160000", true),
        (&margin.to_string(), true),
        ("90000", cfg!(unix)),
        ("60000 of C's", true),
    ] {
        let mut program = Command::new(std::env::current_exe().unwrap());
        let test = "what_is_read_at_a_stacks_end_is_there_or_the_stack_has_run_over";
        program.args(["--exact", test, "--nocapture"]);
        let out = program.env(WHICH, left).output();
        let out = out.expect("it starts");
        let (said, err) = (
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr).replace('\r', ""),
        );
        assert_eq!(out.status.success(), is_there, "{left}: {said}{err}");
        assert_eq!(said.contains("read: 7"), is_there, "{left}: {said}{err}");
        let words = "\nStack overflow detected. Aborting.\n";
        assert_eq!(err == words, !is_there, "{left}: {err}");
    }
}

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
