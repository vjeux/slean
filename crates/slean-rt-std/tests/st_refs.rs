//! `ST.Ref`s shared between threads (slean-rt-core's object.rs): `take`/`put` exclude each other
//! and `get` never sees a freed or missing value, with many threads on one reference.

use slean_rt::lean::*;
use slean_rt_full as _;
use std::sync::Arc;
use std::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};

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

/// Timing of the waiting strategies of a contended reference slot (`cargo test -p slean-rt-std
/// --release --test st_refs -- --ignored --nocapture`): swapping the null slot in a loop, as the
/// runtime did, against reading it with a pause and yielding after a while (`mt_take`), with
/// eight threads each taking and putting back one slot 200,000 times.
#[test]
#[ignore]
fn contended_slot_timing() {
    /// The process's user and system CPU time so far, in clock ticks (`/proc/self/stat`).
    fn cpu_ticks() -> u64 {
        let stat = std::fs::read_to_string("/proc/self/stat").unwrap_or_default();
        let after = stat.rsplit_once(')').map_or("", |(_, s)| s);
        let f: Vec<&str> = after.split_whitespace().collect();
        // fields 14 and 15 of the line (utime, stime), counted after the command name
        f.get(11).and_then(|s| s.parse::<u64>().ok()).unwrap_or(0)
            + f.get(12).and_then(|s| s.parse::<u64>().ok()).unwrap_or(0)
    }
    fn run(name: &str, work: u64, take: fn(&AtomicPtr<u8>) -> *mut u8) {
        let slot = Arc::new(AtomicPtr::new(Box::into_raw(Box::new(0u8))));
        let (t, cpu) = (std::time::Instant::now(), cpu_ticks());
        let hs: Vec<_> = (0..8)
            .map(|_| {
                let slot = slot.clone();
                std::thread::spawn(move || {
                    for _ in 0..200_000 / (1 + work / 100) {
                        let v = take(&slot);
                        // the holder's work before putting the value back (`ST.Ref.modify`)
                        let mut x = v as u64;
                        for _ in 0..work {
                            x = std::hint::black_box(x.wrapping_mul(6364136223846793005) + 1);
                        }
                        std::hint::black_box(x);
                        slot.store(v, Ordering::SeqCst);
                    }
                })
            })
            .collect();
        for h in hs {
            h.join().unwrap();
        }
        eprintln!(
            "{name}, {work} steps held: wall {:?}, CPU {} ticks",
            t.elapsed(),
            cpu_ticks() - cpu
        );
    }
    let swap_loop: fn(&AtomicPtr<u8>) -> *mut u8 = |s| loop {
        let v = s.swap(std::ptr::null_mut(), Ordering::SeqCst);
        if !v.is_null() {
            return v;
        }
    };
    let read_pause_yield: fn(&AtomicPtr<u8>) -> *mut u8 = |s| loop {
        let v = s.swap(std::ptr::null_mut(), Ordering::SeqCst);
        if !v.is_null() {
            return v;
        }
        let mut spins = 0;
        while s.load(Ordering::Relaxed).is_null() {
            if spins < 128 {
                std::hint::spin_loop();
                spins += 1;
            } else {
                std::thread::yield_now();
            }
        }
    };
    for work in [0, 2_000] {
        run("swap loop", work, swap_loop);
        run("read, pause, yield", work, read_pause_yield);
    }
}

/// Waiting strategies under many threads with short, frequent holds (`ST.Ref.get` traffic on one
/// shared cache, perf-db's LazyDiscrTree build: ~30 threads): `cargo test -p slean-rt-std
/// --release --test st_refs -- --ignored --nocapture get_heavy`. Prints wall time and the
/// process's user and system CPU ticks per strategy.
#[test]
#[ignore]
fn get_heavy_slot_timing() {
    /// The process's (user, system) CPU time so far, in clock ticks (`/proc/self/stat`).
    fn cpu() -> (u64, u64) {
        let stat = std::fs::read_to_string("/proc/self/stat").unwrap_or_default();
        let after = stat.rsplit_once(')').map_or("", |(_, s)| s);
        let f: Vec<&str> = after.split_whitespace().collect();
        let n = |i: usize| f.get(i).and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
        (n(11), n(12))
    }
    type Take = fn(&AtomicPtr<u8>) -> *mut u8;
    fn run(name: &str, threads: usize, take: Take) {
        let slot = Arc::new(AtomicPtr::new(Box::into_raw(Box::new(0u8))));
        let (t, (u0, s0)) = (std::time::Instant::now(), cpu());
        let hs: Vec<_> = (0..threads)
            .map(|_| {
                let slot = slot.clone();
                std::thread::spawn(move || {
                    let mut x = 1u64;
                    for _ in 0..100_000 {
                        // `get`: the value out, a count, the value back
                        let v = take(&slot);
                        x = std::hint::black_box(x.wrapping_mul(3) + v as u64);
                        slot.store(v, Ordering::SeqCst);
                        // the caller's own work between two gets
                        for _ in 0..200 {
                            x = std::hint::black_box(x.wrapping_mul(6364136223846793005) + 1);
                        }
                    }
                    std::hint::black_box(x);
                })
            })
            .collect();
        for h in hs {
            h.join().unwrap();
        }
        let (u1, s1) = cpu();
        eprintln!(
            "{name}, {threads} threads: wall {:?}, user {} ticks, system {} ticks",
            t.elapsed(),
            u1 - u0,
            s1 - s0
        );
    }
    let swap_loop: Take = |s| loop {
        let v = s.swap(std::ptr::null_mut(), Ordering::SeqCst);
        if !v.is_null() {
            return v;
        }
    };
    let yield_after_128: Take = |s| loop {
        let v = s.swap(std::ptr::null_mut(), Ordering::SeqCst);
        if !v.is_null() {
            return v;
        }
        let mut spins = 0;
        while s.load(Ordering::Relaxed).is_null() {
            if spins < 128 {
                std::hint::spin_loop();
                spins += 1;
            } else {
                std::thread::yield_now();
            }
        }
    };
    let yield_after_1024: Take = |s| loop {
        let v = s.swap(std::ptr::null_mut(), Ordering::SeqCst);
        if !v.is_null() {
            return v;
        }
        let mut spins = 0;
        while s.load(Ordering::Relaxed).is_null() {
            if spins < 1024 {
                std::hint::spin_loop();
                spins += 1;
            } else {
                std::thread::yield_now();
            }
        }
    };
    let reads_then_pauses: Take = |s| {
        let mut spins = 0u32;
        loop {
            let v = s.swap(std::ptr::null_mut(), Ordering::SeqCst);
            if !v.is_null() {
                return v;
            }
            while s.load(Ordering::Relaxed).is_null() {
                spins += 1;
                if spins < 1024 {
                    // plain reads first: a pause can exit to the hypervisor on a VM
                } else if spins < 2048 {
                    std::hint::spin_loop();
                } else {
                    std::thread::yield_now();
                }
            }
        }
    };
    let spin_only: Take = |s| loop {
        let v = s.swap(std::ptr::null_mut(), Ordering::SeqCst);
        if !v.is_null() {
            return v;
        }
        while s.load(Ordering::Relaxed).is_null() {
            std::hint::spin_loop();
        }
    };
    for threads in [8, 24] {
        run("swap loop", threads, swap_loop);
        run("read, pause, yield after 128", threads, yield_after_128);
        run("read, pause, yield after 1024", threads, yield_after_1024);
        run(
            "1024 reads, 1024 pauses, then yield",
            threads,
            reads_then_pauses,
        );
        run("read, pause, never yield", threads, spin_only);
    }
}

/// The cost of one pause instruction on this machine (`cargo test -p slean-rt-std --release
/// --test st_refs -- --ignored --nocapture pause_cost`).
#[test]
#[ignore]
fn pause_cost() {
    let t = std::time::Instant::now();
    for _ in 0..10_000_000 {
        std::hint::spin_loop();
    }
    eprintln!("pause: {:.1} ns each", t.elapsed().as_nanos() as f64 / 1e7);
}
