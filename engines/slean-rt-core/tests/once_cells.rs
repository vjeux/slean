//! spec 010 FR88: threads that wait for a closed term. Its own process: its processor time is measured.
#![cfg(all(feature = "abi", unix))]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use slean_rt_core::lean::*;
use slean_rt_core::object::lean_obj_once_cold;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

/// How often the constant was computed.
static COMPUTED: AtomicUsize = AtomicUsize::new(0);

unsafe extern "C-unwind" fn slow() -> *mut lean_object {
    COMPUTED.fetch_add(1, Ordering::SeqCst);
    std::thread::sleep(Duration::from_millis(300));
    // SAFETY: a fresh string, owned.
    unsafe { lean_mk_string(c"slow".as_ptr()) }
}

struct Cell {
    value: *mut lean_object,
    token: lean_once_cell_t,
}
// SAFETY: written by the one thread that has the token's lock.
unsafe impl Sync for Cell {}
struct At(*mut Cell);
// SAFETY: the cell is the process's.
unsafe impl Send for At {}

fn processor_time() -> Duration {
    // SAFETY: `t` is written by the call.
    unsafe {
        let mut t: libc::timespec = std::mem::zeroed();
        libc::clock_gettime(libc::CLOCK_PROCESS_CPUTIME_ID, &mut t);
        Duration::new(t.tv_sec.try_into().unwrap(), t.tv_nsec.try_into().unwrap())
    }
}

/// spec 010 FR88: 32 threads ask for a constant that takes 300 ms: one computes it, once, and the others sleep. (Red first:
/// they took 9 s of processor time.)
#[test]
fn who_waits_for_a_constant_sleeps() {
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    // SAFETY: a null value and a token of zeros, as compiled code has them.
    let cell: &'static mut Cell = Box::leak(Box::new(unsafe { std::mem::zeroed() }));
    let cell: *mut Cell = cell;
    let (start, before) = (Instant::now(), processor_time());
    let threads: Vec<_> = (0..32)
        .map(|_| {
            let at = At(cell);
            std::thread::spawn(move || {
                let at = at;
                // SAFETY: the cell's value and token, and what computes it.
                unsafe {
                    let v =
                        lean_obj_once_cold(&raw mut (*at.0).value, &raw mut (*at.0).token, slow);
                    assert_eq!(lean_string_size(v), 5);
                }
            })
        })
        .collect();
    threads.into_iter().for_each(|t| t.join().unwrap());
    let (took, processors) = (start.elapsed(), processor_time() - before);
    assert_eq!(COMPUTED.load(Ordering::SeqCst), 1);
    assert!(took < Duration::from_secs(3), "{took:?}");
    assert!(processors < Duration::from_millis(200), "{processors:?}");
}

/// How often the constant that needs itself was asked for, and its cell.
static ASKED: AtomicUsize = AtomicUsize::new(0);
static ITS_CELL: std::sync::atomic::AtomicPtr<Cell> =
    std::sync::atomic::AtomicPtr::new(std::ptr::null_mut());

/// A value that asks for itself 50 times, and then is there.
unsafe extern "C-unwind" fn of_itself() -> *mut lean_object {
    let at = ITS_CELL.load(Ordering::SeqCst);
    if ASKED.fetch_add(1, Ordering::SeqCst) < 50 {
        // SAFETY: the cell's value and token, and what computes it.
        return unsafe {
            lean_obj_once_cold(&raw mut (*at).value, &raw mut (*at).token, of_itself)
        };
    }
    // SAFETY: a fresh string, owned.
    unsafe { lean_mk_string(c"itself".as_ptr()) }
}

/// spec 010 FR109: a constant whose definition needs itself is computed again, as an interpreter does; its thread doesn't wait for itself.
/// (Red first: it never ended.)
#[test]
fn a_constant_that_needs_itself_is_computed_again() {
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    // SAFETY: a null value and a token of zeros, as compiled code has them.
    let cell: *mut Cell = Box::leak(Box::new(unsafe { std::mem::zeroed() }));
    ITS_CELL.store(cell, Ordering::SeqCst);
    // SAFETY: the cell's value and token, and what computes it.
    let ask =
        || unsafe { lean_obj_once_cold(&raw mut (*cell).value, &raw mut (*cell).token, of_itself) };
    let v = ask();
    // SAFETY: a live string.
    assert_eq!(unsafe { lean_string_size(v) }, 7);
    assert_eq!(ASKED.load(Ordering::SeqCst), 51);
    // it's there now, for this thread and for any other
    assert_eq!(ask(), v);
    let at = At(cell);
    let other = std::thread::spawn(move || {
        let at = at;
        // SAFETY: as above.
        unsafe {
            lean_obj_once_cold(&raw mut (*at.0).value, &raw mut (*at.0).token, of_itself) as usize
        }
    });
    assert_eq!(other.join().unwrap(), v as usize);
    assert_eq!(ASKED.load(Ordering::SeqCst), 51);
}
