//! What a process that came out of another one by a `fork`, and goes on, has of the objects that an import made and somebody fills later (`slean_rt_core::given`).
#![cfg(target_os = "linux")]

use slean_rt_core::given::{arrays, fill};
use slean_rt_core::lean::{
    lean_array_get_core, lean_array_size, lean_box, lean_is_array, lean_object, lean_to_array,
};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};

fn elements(o: *mut lean_object) -> Vec<usize> {
    // SAFETY: an array that's never freed, of numbers.
    unsafe {
        (0..lean_array_size(o))
            .map(|i| lean_array_get_core(o, i).addr() >> 1)
            .collect()
    }
}

/// Runs `child` in a process that came out of this one, `parent` here meanwhile, and gives back how that process ended (0: right; a signal's number below 0).
fn forked(child: impl FnOnce() -> bool, parent: impl FnOnce()) -> i32 {
    let mut pipe = [0; 2];
    // SAFETY: a pipe of this test's, and a process that runs `child` and ends.
    unsafe {
        assert_eq!(libc::pipe(pipe.as_mut_ptr()), 0);
        let pid = libc::fork();
        if pid == 0 {
            libc::read(pipe[0], [0u8].as_mut_ptr().cast(), 1);
            let right = std::panic::catch_unwind(std::panic::AssertUnwindSafe(child));
            libc::_exit(match right {
                Ok(true) => 0,
                Ok(false) => 1,
                Err(_) => 2,
            });
        }
        parent();
        libc::write(pipe[1], [0u8].as_ptr().cast(), 1);
        let mut how = 0;
        libc::waitpid(pid, &mut how, 0);
        if libc::WIFEXITED(how) {
            libc::WEXITSTATUS(how)
        } else {
            -libc::WTERMSIG(how)
        }
    }
}

/// What the one process fills after the `fork` isn't the other's: its elements are objects of the first one's own memory.
#[test]
fn what_one_process_fills_is_not_the_other_s() {
    let o = arrays(&[3])[0];
    // SAFETY: that array, and numbers.
    let how = forked(
        || elements(o).is_empty(),
        || _ = unsafe { fill(o, (0..3).map(lean_box)) },
    );
    assert_eq!(
        how, 0,
        "the process that came out of this one has what this one has filled since"
    );
}

/// A process has each object, and all of it, that anybody knew of in the one that it came out of, though other threads were making some at that moment. (Red first: the bytes were copied for it while a
/// thread was writing its arrays' first words, and that thread had said that they're there before the process forked.)
#[test]
fn what_other_threads_made_is_there_whole() {
    const ROUNDS: usize = 300;
    const MAKERS: usize = 3;
    /// What each of them has made in each round, once it's there.
    static MADE: [OnceLock<Vec<usize>>; ROUNDS * MAKERS] =
        [const { OnceLock::new() }; ROUNDS * MAKERS];
    static ROUND: AtomicUsize = AtomicUsize::new(0);
    let is_whole = |o: &usize| {
        let o = *o as *mut lean_object;
        // SAFETY: an array that's never freed, or zeros where one should be.
        unsafe { lean_is_array(o) && (*lean_to_array(o)).m_capacity == 2 }
    };
    std::thread::scope(|s| {
        for maker in 0..MAKERS {
            s.spawn(move || {
                for round in 0..ROUNDS {
                    while ROUND.load(SeqCst) <= round {
                        std::hint::spin_loop();
                    }
                    let its = arrays(&[2; 500]).into_iter().map(|o| o.addr());
                    let _ = MADE[round * MAKERS + maker].set(its.collect());
                }
            });
        }
        let mut wrong = 0;
        for round in 0..ROUNDS {
            ROUND.store(round + 1, SeqCst);
            (0..round % 100 * 5).for_each(|_| std::hint::spin_loop());
            let all_are = || {
                MADE.iter()
                    .filter_map(OnceLock::get)
                    .flatten()
                    .all(is_whole)
            };
            wrong += usize::from(forked(all_are, || ()) != 0);
        }
        assert_eq!(wrong, 0, "of {ROUNDS} processes");
    });
    assert!(
        MADE.iter()
            .all(|its| its.get().unwrap().iter().all(is_whole))
    );
}

/// A process that came out of another one can fill what waited then.
#[test]
fn both_processes_fill_what_waited() {
    let o = arrays(&[3])[0];
    // SAFETY: that array, and numbers.
    let how = forked(
        || unsafe { fill(o, (5..8).map(lean_box)) } && elements(o) == [5, 6, 7],
        || (),
    );
    assert_eq!(how, 0, "2: it can't, 1: it has something else");
}
