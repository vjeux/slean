//! `ST.Ref`s shared between threads (slean-rt-core's object.rs): `take`/`put` exclude each other
//! and `get` never sees a freed or missing value, with many threads on one reference.

use slean_rt::lean::*;
use slean_rt_full as _;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut lean_object) -> *mut lean_object {
    lean_box(0)
}

/// A pointer that may cross threads (the reference is multi-threaded).
#[derive(Clone, Copy)]
struct Shared(*mut lean_object);
unsafe impl Send for Shared {}
unsafe impl Sync for Shared {}

/// A heap object holding `n` (a constructor with one `usize` field).
fn boxed_count(n: usize) -> *mut lean_object {
    // SAFETY: a fresh constructor with no object fields and one usize scalar field.
    unsafe {
        let o = lean_alloc_ctor(0, 0, 8);
        lean_ctor_set_usize(o, 0, n);
        o
    }
}

fn count_of(o: *mut lean_object) -> usize {
    // SAFETY: `o` is a live object made by `boxed_count`.
    unsafe { lean_ctor_get_usize(o, 0) }
}

/// spec 010 FR1: with eight threads on one multi-threaded reference, every `take`/`put` pair is
/// exclusive (no increment is lost) and every `get` returns a live value of the reference, as
/// in Lean's runtime.
#[test]
fn multi_threaded_references_exclude_and_stay_alive() {
    const THREADS: usize = 8;
    const ROUNDS: usize = 20_000;
    // SAFETY: the reference is made multi-threaded before any other thread sees it; every value
    // a thread takes out it puts back or releases.
    let r = unsafe {
        let r = lean_st_mk_ref(boxed_count(0));
        lean_mark_mt(r);
        assert!(lean_is_mt(r));
        Shared(r)
    };
    let reads = Arc::new(AtomicUsize::new(0));
    let handles: Vec<_> = (0..THREADS)
        .map(|t| {
            let reads = reads.clone();
            std::thread::spawn(move || {
                let r = r;
                for i in 0..ROUNDS {
                    // SAFETY: `r` is a live multi-threaded reference to `boxed_count` objects.
                    unsafe {
                        if (t + i) % 4 == 0 {
                            let v = lean_st_ref_get(r.0);
                            assert!(count_of(v) <= THREADS * ROUNDS);
                            lean_dec(v);
                            reads.fetch_add(1, Ordering::Relaxed);
                        } else {
                            let v = lean_st_ref_take(r.0);
                            let n = count_of(v);
                            lean_dec(v);
                            let next = boxed_count(n + 1);
                            lean_mark_mt(next);
                            lean_st_ref_put(r.0, next);
                        }
                    }
                }
            })
        })
        .collect();
    for h in handles {
        h.join().unwrap();
    }
    let increments = THREADS * ROUNDS - reads.load(Ordering::Relaxed);
    // SAFETY: every thread has finished.
    let v = unsafe { lean_st_ref_get(r.0) };
    assert_eq!(count_of(v), increments, "no increment lost");
}
