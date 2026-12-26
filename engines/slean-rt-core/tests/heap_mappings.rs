//! spec 010 FR93: a process's heaps have many segments in one mapping, as the system allows it only so many of these.
#![cfg(target_os = "linux")]

use slean_rt_core::alloc::{RustAlloc, alloc_small};
use std::sync::Barrier;

#[global_allocator]
static GLOBAL: RustAlloc = RustAlloc;

const SEGMENT: usize = 4 << 20;
const THREADS: usize = 16;
const EACH: usize = 25;

/// How many of the process's mappings hold one of `segments`.
fn mappings(segments: &[usize]) -> usize {
    let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
    let holds_one = |l: &&str| {
        let (range, _) = l.split_once(' ').unwrap();
        let (from, to) = range.split_once('-').unwrap();
        let [from, to] = [from, to].map(|x| usize::from_str_radix(x, 16).unwrap());
        segments.iter().any(|s| (from..to).contains(s))
    };
    maps.lines().filter(holds_one).count()
}

/// 16 threads that take 25 segments each, all at the same time: some with huge pages and some without, none given twice, each its owner's to write.
#[test]
fn many_segments_are_one_mapping() {
    let all_there = Barrier::new(THREADS);
    let mut segments = Vec::new();
    std::thread::scope(|s| {
        let takes = |t: usize| {
            let mut own: Vec<usize> = Vec::new();
            let mut objects = Vec::new();
            while own.len() < EACH {
                // SAFETY: a fresh object of 1,024 bytes, which nobody else has.
                let at = unsafe {
                    let at = alloc_small(1024) as *mut u64;
                    at.add(100).write((t << 32 | objects.len()) as u64);
                    at as usize
                };
                objects.push(at);
                let segment = at & !(SEGMENT - 1);
                if own.last() != Some(&segment) && !own.contains(&segment) {
                    own.push(segment);
                }
            }
            all_there.wait();
            for (i, &at) in objects.iter().enumerate() {
                // SAFETY: this thread's own objects, which it keeps.
                let there = unsafe { (at as *const u64).add(100).read() };
                assert_eq!(there, (t << 32 | i) as u64);
            }
            own
        };
        let threads: Vec<_> = (0..THREADS).map(|t| s.spawn(move || takes(t))).collect();
        for t in threads {
            segments.extend(t.join().unwrap());
        }
    });
    let n = segments.len();
    segments.sort_unstable();
    segments.dedup();
    assert_eq!(
        (n, segments.len()),
        (THREADS * EACH, n),
        "none is two threads'"
    );
    // (each was one of its own before)
    let mappings = mappings(&segments);
    println!("{n} segments in {mappings} mappings");
    assert!(mappings <= n / 4, "{n} segments in {mappings} mappings");
}
