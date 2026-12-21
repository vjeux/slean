//! spec 010 FR61: a value written into a reference shared between threads is never lost to a
//! concurrent read. A read takes the value out of the slot, counts a reference to it and puts it
//! back; `lean_st_ref_put` (v4.33's and v4.34's `ST.Ref.set`) stores into the slot whatever it
//! holds, a taken slot included. The read's put-back used to swap its value back over a value
//! written meanwhile, and released that value: the write was lost (Lean's runtime does the same).
#![cfg(feature = "abi")]

use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use slean_rt_core::lean::*;
use slean_rt_core::object::{lean_mark_mt, lean_st_mk_ref, lean_st_ref_get, lean_st_ref_put};
use std::sync::Arc;

/// A cell's address, sent to the threads that share it.
#[derive(Clone, Copy)]
struct Cell(usize);
// SAFETY: the cell is multi-threaded (marked so before it is shared) and outlives the threads.
unsafe impl Send for Cell {}

/// The `UInt64` in cell `r` (a heap object: a read takes it out of the slot and puts it back).
unsafe fn read(r: *mut lean_object) -> u64 {
    unsafe {
        let v = lean_st_ref_get(r);
        let n = lean_unbox_uint64(v);
        lean_dec(v);
        n
    }
}

/// spec 010 FR61: one thread writes 1, 2, 3, ... into a shared cell, and reads it back after each
/// write, while three threads read it in a loop: the writer always reads its last value, as no
/// other thread writes. Positive control: with the put-back that swapped its value back, the
/// writer read an older value back within a few thousand writes (each a lost write).
#[test]
fn a_write_is_never_lost_to_a_concurrent_read() {
    const WRITES: u64 = 200_000;
    // SAFETY: the cell is made here, marked multi-threaded before any thread shares it, and
    // released once every thread is done with it.
    unsafe {
        let r = lean_st_mk_ref(lean_box_uint64(0));
        lean_mark_mt(r);
        let cell = Cell(r as usize);
        let done = Arc::new(AtomicBool::new(false));
        let reads = Arc::new(AtomicUsize::new(0));
        let readers: Vec<_> = (0..3)
            .map(|_| {
                let (done, reads) = (done.clone(), reads.clone());
                std::thread::spawn(move || {
                    let cell = cell;
                    while !done.load(Ordering::Relaxed) {
                        // SAFETY: the shared cell, alive until the readers are joined.
                        unsafe { read(cell.0 as *mut lean_object) };
                        reads.fetch_add(1, Ordering::Relaxed);
                    }
                })
            })
            .collect();
        let mut lost = Vec::new();
        for n in 1..=WRITES {
            lean_dec(lean_st_ref_put(r, lean_box_uint64(n)));
            let back = read(r);
            if back != n {
                lost.push((n, back));
            }
        }
        done.store(true, Ordering::Relaxed);
        for t in readers {
            t.join().unwrap();
        }
        assert!(
            reads.load(Ordering::Relaxed) > 0,
            "the readers never ran beside the writer"
        );
        assert!(
            lost.is_empty(),
            "{} writes lost to a concurrent read (written, then read back): {:?}",
            lost.len(),
            &lost[..lost.len().min(5)]
        );
        assert_eq!(read(r), WRITES);
        lean_dec(r);
    }
}

/// spec 010 FR61: `modify` (a take, then a put of the new value) on a shared cell still fills the
/// slot it emptied at once (its put does not wait for a value only it can put back): four threads
/// each adding 1 to the cell 20,000 times leave it at 80,000, with a fifth thread reading it
/// meanwhile.
#[test]
fn modify_fills_the_slot_it_emptied() {
    const THREADS: u64 = 4;
    const ADDS: u64 = 20_000;
    // SAFETY: the cell is made here, marked multi-threaded before any thread shares it, and
    // released once every thread is done with it.
    unsafe {
        let r = lean_st_mk_ref(lean_box_uint64(0));
        lean_mark_mt(r);
        let cell = Cell(r as usize);
        let done = Arc::new(AtomicBool::new(false));
        let adders: Vec<_> = (0..THREADS)
            .map(|_| {
                std::thread::spawn(move || {
                    let cell = cell;
                    for _ in 0..ADDS {
                        // SAFETY: the shared cell, alive until the threads are joined; the
                        // take and put are `ST.Ref.modify`'s.
                        unsafe {
                            let r = cell.0 as *mut lean_object;
                            let v = slean_rt_core::object::lean_st_ref_take(r);
                            let n = lean_unbox_uint64(v);
                            lean_dec(v);
                            lean_dec(lean_st_ref_put(r, lean_box_uint64(n + 1)));
                        }
                    }
                })
            })
            .collect();
        let reader = {
            let done = done.clone();
            std::thread::spawn(move || {
                let cell = cell;
                while !done.load(Ordering::Relaxed) {
                    // SAFETY: the shared cell, alive until the threads are joined.
                    unsafe { read(cell.0 as *mut lean_object) };
                }
            })
        };
        for t in adders {
            t.join().unwrap();
        }
        done.store(true, Ordering::Relaxed);
        reader.join().unwrap();
        assert_eq!(read(r), THREADS * ADDS);
        lean_dec(r);
    }
}
