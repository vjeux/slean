//! spec 010 FR121: a pipe to a program ends with that program, whatever other threads start meanwhile. This binary links slean-rt-core alone and calls
//! `IO.Process.spawn`'s C entry as compiled Lean code does.
#![cfg(feature = "abi")]

use slean_rt_core::io::lean_io_prim_handle_read;
use slean_rt_core::lean::*;
use slean_rt_core::process::{
    lean_io_process_child_kill, lean_io_process_child_wait, lean_io_process_spawn,
};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};
// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call (big-number arithmetic, float printing)
use slean_rt as _;

/// How long the programs that sleep do so, and how long whoever reads a pipe may wait for its end: much less.
const LONG: Duration = Duration::from_secs(30);
const SOON: Duration = Duration::from_secs(10);

/// What another process of this program does: nothing.
#[test]
#[ignore = "another test starts it"]
fn ends_at_once() {}

/// What another process of this program does: it sleeps.
#[test]
#[ignore = "another test starts it"]
fn sleeps() {
    std::thread::sleep(LONG);
}

/// The arguments by which another process of this program runs the test `name` alone.
fn alone(name: &str) -> [&str; 3] {
    [name, "--exact", "--ignored"]
}

/// `IO.Process.spawn {cmd, args, stdout := .piped, stdin and stderr := .null}`: its result, with the `Child` in it.
fn spawned(cmd: &str, args: &[&str]) -> *mut lean_object {
    const PIPED: u8 = 0;
    const NUL: u8 = 2;
    // SAFETY: a `SpawnArgs` as Lean lays it out (its three modes, five object fields, then two `Bool`s), passed owned.
    unsafe {
        let modes = lean_alloc_ctor(0, 0, 3);
        for (i, mode) in (0..).zip([NUL, PIPED, NUL]) {
            lean_ctor_set_uint8(modes, i, mode);
        }
        let args = args.iter().fold(lean_mk_empty_array(), |all, arg| {
            lean_array_push(all, mk_string(arg))
        });
        let asked = lean_alloc_ctor(0, 5, 2);
        let fields = [
            modes,
            mk_string(cmd),
            args,
            lean_box(0),
            lean_mk_empty_array(),
        ];
        for (i, field) in (0..).zip(fields) {
            lean_ctor_set(asked, i, field);
        }
        lean_ctor_set_uint8(asked, 5 * 8, 1);
        lean_ctor_set_uint8(asked, 5 * 8 + 1, 0);
        let r = lean_io_process_spawn(asked);
        assert!(lean_io_result_is_ok(r));
        r
    }
}

/// The program that [`spawned`] has started, its output read to the end, and its exit waited for: how long that took.
fn runs_to_the_end_of_its_pipe(cmd: &str, args: &[&str]) -> Duration {
    let from = Instant::now();
    let r = spawned(cmd, args);
    // SAFETY: the `Child` in the result is read as Lean lays it out, its output read to the end, waited for and released.
    unsafe {
        let child = lean_io_result_get_value(r);
        loop {
            let read = lean_io_prim_handle_read(lean_ctor_get(child, 1), 1 << 10);
            assert!(lean_io_result_is_ok(read));
            let n = lean_sarray_size(lean_io_result_get_value(read));
            lean_dec(read);
            if n == 0 {
                break;
            }
        }
        let took = from.elapsed();
        lean_dec(lean_io_process_child_wait(lean_box(0), child));
        lean_dec(r);
        took
    }
}

/// A program that [`spawned`] has started is ended, and waited for.
fn is_ended(r: usize) {
    let r = r as *mut lean_object;
    // SAFETY: the owned result of a start, which nobody else has.
    unsafe {
        let child = lean_io_result_get_value(r);
        lean_dec(lean_io_process_child_kill(lean_box(0), child, 1));
        lean_dec(lean_io_process_child_wait(lean_box(0), child));
        lean_dec(r);
    }
}

/// While some threads start programs by `IO.Process.spawn` and read their pipes, others start programs that sleep, with a pipe of its own each, one as Lean's code does, too, and one
/// by std's `Command` as slean's (`slean_base::starts`): none of the sleeping ones has an end of the others' pipes. (On Windows any handle that may be inherited is, and on macOS
/// a pipe that isn't marked yet.)
#[test]
fn a_pipe_ends_with_its_program_whatever_others_start() {
    let own = std::env::current_exe().unwrap();
    let own = own.to_str().unwrap();
    // SAFETY: once, before any Lean object of this test: the handle class and Lean's signals.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    let (over, most) = (AtomicBool::new(false), AtomicUsize::new(0));
    let goes_on = |begun: usize| !over.load(Ordering::Relaxed) && begun < 100;
    std::thread::scope(|s| {
        let sleeping = s.spawn(|| {
            let mut all = Vec::new();
            while goes_on(all.len()) {
                let mut c = Command::new(own);
                let c = c.args(alone("sleeps"));
                let c = c.stdin(Stdio::null()).stdout(Stdio::piped());
                all.push(slean_base::starts::spawn(c.stderr(Stdio::null())).unwrap());
            }
            all
        });
        let as_leans = s.spawn(|| {
            let mut all = Vec::new();
            while goes_on(all.len()) {
                all.push(spawned(own, &alone("sleeps")) as usize);
            }
            all
        });
        let reading = (0..4).map(|_| {
            s.spawn(|| {
                for _ in 0..50 {
                    let took = runs_to_the_end_of_its_pipe(own, &alone("ends_at_once")).as_millis()
                        as usize;
                    most.fetch_max(took, Ordering::Relaxed);
                    if took > SOON.as_millis() as usize {
                        break;
                    }
                }
            })
        });
        for t in reading.collect::<Vec<_>>() {
            t.join().unwrap();
        }
        over.store(true, Ordering::Relaxed);
        as_leans.join().unwrap().into_iter().for_each(is_ended);
        for mut asleep in sleeping.join().unwrap() {
            asleep.kill().unwrap();
            asleep.wait().unwrap();
        }
    });
    let most = Duration::from_millis(most.into_inner() as u64);
    assert!(
        most < SOON,
        "a pipe ended {most:?} after its program was started"
    );
}
