//! The task manager's workers give back their heaps on request (spec 010 FR16): a binary of its own,
//! since it counts the process's segments.

use core::ffi::c_void;
use slean_rt::alloc::{alloc_small, free_small, segment_count};
use slean_rt::lean::*;
use slean_rt_full as _;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut lean_object) -> *mut lean_object {
    lean_box(0)
}

const TASKS: usize = 32;
const HEAVY: usize = 4;

/// The blocks the tasks of a round allocated, freed by the main thread after the round.
static KEPT: Mutex<Vec<usize>> = Mutex::new(Vec::new());
static ROUND: AtomicUsize = AtomicUsize::new(0);

/// Task `t` of the current round: heavy (60,000 blocks) for `HEAVY` tasks that move every round,
/// light (200 blocks) for the others; the sizes move from round to round, so the bins do too.
unsafe extern "C-unwind" fn work(t: *mut lean_object, _unit: *mut lean_object) -> *mut lean_object {
    let t = lean_unbox(t);
    let r = ROUND.load(Ordering::Relaxed);
    let n = if (t + r * HEAVY) % TASKS < HEAVY {
        60_000
    } else {
        200
    };
    let shift = (r * 13 + t) % 48;
    let mine: Vec<usize> = (0..n)
        // SAFETY: a fresh block of 16 to 520 bytes (a multiple of 8).
        .map(|i| unsafe { alloc_small(16 + ((i + shift) % 64) * 8) as usize })
        .collect();
    KEPT.lock().unwrap().extend(mine);
    lean_box(0)
}

/// spec 010 FR16: rounds of tasks on the task manager's workers, whose blocks the main thread frees
/// after each round, map few segments once the first rounds have when `collect_all` follows each
/// round: every worker's heap gives back what was freed into it, though back-to-back rounds never
/// leave a worker idle the 100 ms after which it collects by itself. Without it (the positive
/// control, `SLEAN_TEST_NO_COLLECT=1`), every worker kept its heaviest round's pages.
#[test]
fn collect_all_reaches_the_task_manager_s_workers() {
    lean_init_task_manager();
    let collect = std::env::var_os("SLEAN_TEST_NO_COLLECT").is_none();
    let rounds = 2 * TASKS / HEAVY;
    let mut settled = 0;
    for r in 0..rounds {
        ROUND.store(r, Ordering::Relaxed);
        // SAFETY: fresh closures of arity 2 with the task's index fixed; the tasks are owned here,
        // waited for and released.
        unsafe {
            let tasks: Vec<_> = (0..TASKS)
                .map(|t| {
                    let c = lean_alloc_closure(work as *mut c_void, 2, 1);
                    lean_closure_set(c, 0, lean_box(t));
                    lean_task_spawn_core(c, 0, false)
                })
                .collect();
            for t in tasks {
                lean_task_get(t);
                lean_dec(t);
            }
        }
        for p in KEPT.lock().unwrap().drain(..) {
            // SAFETY: freed once, by another thread than the one that allocated it.
            unsafe { free_small(p as *mut lean_object) };
        }
        if collect {
            slean_rt::task::collect_all();
        }
        if r == 3 {
            settled = segment_count();
        }
    }
    let grown = segment_count() - settled;
    eprintln!("{grown} segments mapped after round 3 ({settled} then)");
    assert!(
        grown < 32,
        "{grown} segments mapped in {} rounds after the first 4 ({settled} then): the workers must give back what was freed into their heaps",
        rounds - 4
    );
}
