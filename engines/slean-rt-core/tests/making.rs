//! Who hands out what several threads make together (`slean_rt_core::making`, spec 003 FR33).
//! Not in a `memcheck` build, whose objects are as any other.
#![cfg(not(feature = "memcheck"))]

use slean_rt_core::alloc::{close, lean_alloc_object, persistent, persistent_of};
use slean_rt_core::making::{Of, breathes, closed_of, closed_of_each, makes, making, stores};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::time::Duration;

/// The threads of one test are all that there are.
static ONE_TEST: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Whether the process may write at `p`.
#[cfg(target_os = "linux")]
fn writable(p: usize) -> bool {
    let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
    let of = |line: &str| {
        let mut words = line.split(' ');
        let (from, to) = words.next()?.split_once('-')?;
        let [from, to] = [from, to].map(|at| usize::from_str_radix(at, 16).unwrap());
        let access = words.next()?;
        (from <= p && p < to).then(|| access.starts_with("rw"))
    };
    maps.lines().find_map(of).expect("mapped memory")
}

/// A fresh object that is never freed.
fn object() -> usize {
    // SAFETY: a fresh object of a header and more.
    unsafe {
        let o = lean_alloc_object(1000);
        (*o).m_rc = 0;
        o as usize
    }
}

fn wait_for(it: &AtomicBool) {
    while !it.load(SeqCst) {
        std::thread::sleep(Duration::from_micros(50));
    }
}

/// Whoever hands out something waits for a thread that's in the middle of making a part of it, and nobody can write there then; and he waits for none that has begun since.
#[test]
#[cfg(target_os = "linux")]
fn who_hands_out_waits_for_who_makes() {
    let _one = ONE_TEST.lock().unwrap_or_else(|e| e.into_inner());
    let (made, goes_on, is_over) = (
        AtomicUsize::new(0),
        AtomicBool::new(false),
        AtomicBool::new(false),
    );
    let (began, ends) = (AtomicBool::new(false), AtomicBool::new(false));
    std::thread::scope(|s| {
        s.spawn(|| {
            persistent(|| {
                made.store(object(), SeqCst);
                wait_for(&goes_on);
            });
        });
        while made.load(SeqCst) == 0 {
            std::thread::yield_now();
        }
        let hands_out = s.spawn(|| {
            closed_of(Of::NO_FILE);
            is_over.store(true, SeqCst);
            assert!(!writable(made.load(SeqCst)));
        });
        std::thread::sleep(Duration::from_millis(30));
        assert!(!is_over.load(SeqCst) && writable(made.load(SeqCst)));
        // (one that begins later)
        s.spawn(|| {
            persistent(|| {
                object();
                began.store(true, SeqCst);
                wait_for(&ends);
            });
        });
        wait_for(&began);
        goes_on.store(true, SeqCst);
        hands_out.join().unwrap();
        ends.store(true, SeqCst);
    });
}

/// Who hands out what's of one file waits for nobody who makes something of another one, and for each of the files that he names.
#[test]
#[cfg(target_os = "linux")]
fn who_hands_out_waits_for_the_file_s_makers_alone() {
    let _one = ONE_TEST.lock().unwrap_or_else(|e| e.into_inner());
    let [one, other] = [1, 2].map(Of::file);
    let (made, goes_on) = (AtomicUsize::new(0), AtomicBool::new(false));
    std::thread::scope(|s| {
        s.spawn(|| {
            persistent_of(one, || {
                made.store(object(), SeqCst);
                wait_for(&goes_on);
            });
        });
        while made.load(SeqCst) == 0 {
            std::thread::yield_now();
        }
        closed_of(other);
        closed_of(Of::NO_FILE);
        assert!(writable(made.load(SeqCst)));
        s.spawn(|| {
            std::thread::sleep(Duration::from_millis(20));
            goes_on.store(true, SeqCst);
        });
        closed_of_each([other, one].into_iter());
        assert!(goes_on.load(SeqCst) && !writable(made.load(SeqCst)));
    });
}

/// Whoever hands out something waits, too, for a thread that puts what it makes where nobody can write (`for_good`), until it has stored that.
#[test]
fn who_hands_out_waits_until_all_is_stored() {
    let _one = ONE_TEST.lock().unwrap_or_else(|e| e.into_inner());
    let of = Of::file(3);
    let (begun, goes_on, stored) = [(); 3].map(|()| AtomicBool::new(false)).into();
    std::thread::scope(|s| {
        s.spawn(|| {
            // (who's on no list, and stores something all the same)
            let ended = || std::panic::catch_unwind(stores).is_err();
            assert_eq!(ended(), cfg!(debug_assertions));
            makes(of, || {
                stores();
                begun.store(true, SeqCst);
                wait_for(&goes_on);
                stored.store(true, SeqCst);
            });
            assert_eq!(ended(), cfg!(debug_assertions));
        });
        wait_for(&begun);
        s.spawn(|| {
            std::thread::sleep(Duration::from_millis(20));
            goes_on.store(true, SeqCst);
        });
        closed_of(of);
        assert!(stored.load(SeqCst));
    });
}

/// Who makes many things one after the other closes them once somebody waits, between two of them, and else all at the end.
#[test]
#[cfg(target_os = "linux")]
fn who_makes_many_closes_them_for_who_waits() {
    let _one = ONE_TEST.lock().unwrap_or_else(|e| e.into_inner());
    for by_making in [true, false] {
        let (made, is_over) = (AtomicUsize::new(0), AtomicBool::new(false));
        std::thread::scope(|s| {
            s.spawn(|| {
                let _making = making();
                let first = persistent(object);
                assert!(writable(first));
                made.store(first, SeqCst);
                // (it never comes to its end before the other one is through)
                while !is_over.load(SeqCst) {
                    match by_making {
                        true => drop(persistent(object)),
                        false => breathes(),
                    }
                }
            });
            while made.load(SeqCst) == 0 {
                std::thread::yield_now();
            }
            closed_of(Of::NO_FILE);
            is_over.store(true, SeqCst);
            assert!(!writable(made.load(SeqCst)));
        });
    }
}

/// Threads that make, wait and hand out all the time: each comes to its end, and what's handed out can't be written.
#[test]
#[cfg(target_os = "linux")]
fn threads_that_make_and_wait_come_to_their_ends() {
    let _one = ONE_TEST.lock().unwrap_or_else(|e| e.into_inner());
    let table: Vec<AtomicUsize> = (0..4000).map(|_| AtomicUsize::new(0)).collect();
    std::thread::scope(|s| {
        for t in 0..16 {
            let table = &table;
            s.spawn(move || {
                let _making = (t % 4 == 0).then(making);
                for i in 0..table.len() {
                    if table[i].load(SeqCst) == 0 {
                        persistent(|| {
                            let mine = object();
                            let _ = table[i].compare_exchange(0, mine, SeqCst, SeqCst);
                        });
                    }
                    if i % 16 == t {
                        closed_of(Of::NO_FILE);
                    }
                    if i % 400 == t {
                        let some = [i, i / 2, i / 3].map(|i| table[i].load(SeqCst));
                        assert!(!some.into_iter().any(writable));
                    }
                }
            });
        }
    });
    close();
}

/// A process that comes out of this one by a `fork`, and goes on, has none of the threads that were making something: it doesn't wait for them, and what they made isn't handed out there.
#[test]
#[cfg(target_os = "linux")]
fn a_process_that_came_out_of_this_one_waits_for_nobody() {
    let _one = ONE_TEST.lock().unwrap_or_else(|e| e.into_inner());
    let (made, goes_on) = (AtomicUsize::new(0), AtomicBool::new(false));
    std::thread::scope(|s| {
        s.spawn(|| {
            persistent(|| {
                made.store(object(), SeqCst);
                wait_for(&goes_on);
            });
        });
        while made.load(SeqCst) == 0 {
            std::thread::yield_now();
        }
        // SAFETY: the new process makes something, waits for whoever makes something, and ends; it has a minute for that.
        let child = unsafe { libc::fork() };
        if child == 0 {
            // SAFETY: as said.
            unsafe { libc::alarm(60) };
            let mine = persistent(object);
            closed_of(Of::NO_FILE);
            // SAFETY: as said.
            unsafe { libc::_exit(i32::from(writable(mine))) };
        }
        let mut how = 1;
        // SAFETY: this test's child.
        unsafe { libc::waitpid(child, &mut how, 0) };
        goes_on.store(true, SeqCst);
        assert_eq!(how, 0);
    });
}
