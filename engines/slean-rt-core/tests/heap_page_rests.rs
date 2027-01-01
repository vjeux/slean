//! spec 010 FR129: what lies behind the last block in use of a page goes back to the system, once the page hasn't changed for the purge delay. A binary of its own: it measures
//! the whole process, and its global allocator is the C library's. Not in a `memcheck` build, whose quarantine keeps freed blocks off their pages.
#![cfg(not(feature = "memcheck"))]

use slean_rt_core::alloc::{
    alloc_small, collect, collect_all_free, collect_at_a_runs_end, free_small, purge_delay_ms,
};
use slean_rt_core::lean::lean_object;
use slean_test_env::in_memory;
use std::time::Duration;

const SIZE: usize = 64;
/// 128 MiB of blocks.
const BLOCKS: usize = (128 << 20) / SIZE;

/// A block, each byte of which is written with `what`.
fn block(what: u8) -> usize {
    // SAFETY: a fresh block of that size.
    unsafe {
        let p = alloc_small(SIZE) as *mut u8;
        p.write_bytes(what, SIZE);
        p as usize
    }
}

fn free(p: usize) {
    // SAFETY: a block of [`block`]'s, freed once.
    unsafe { free_small(p as *mut lean_object) };
}

fn is_all(p: usize, what: u8) -> bool {
    // SAFETY: a block of [`block`]'s that nobody has freed.
    let its = unsafe { core::slice::from_raw_parts(p as *const u8, SIZE) };
    its.iter().all(|b| *b == what)
}

/// spec 010 FR129: of 128 MiB of blocks the first one of each page stays, and `by` frees the others: this thread, or another one. A sweep that sees the pages so for the first time
/// leaves them as they are, and so does one before the purge delay is over (the positive controls). One after it gives back all but the first 4 KiB of each page (on a system with larger
/// pages of its own: its first one). What stayed is as it was; and new blocks fill the same pages again, none of them a second time, and none of them where one is that stayed.
fn rests_go_back(by: fn(Vec<usize>)) {
    let at_first = in_memory();
    let more = || in_memory().saturating_sub(at_first);
    let all: Vec<usize> = (0..BLOCKS).map(|_| block(1)).collect();
    // (the first block of each page of 64 KiB, by where they lie)
    let mut last = 0;
    let (stay, go): (Vec<usize>, Vec<usize>) =
        (all.into_iter()).partition(|p| std::mem::replace(&mut last, p >> 16) != p >> 16);
    let most = more();
    assert!(most > 120 << 20, "the blocks made {most} bytes resident");
    by(go);
    assert!(collect(), "there's something for a later sweep");
    assert!(collect(), "still");
    let before = more();
    assert!(before > most / 2, "{before} of {most} bytes: gone at once");
    std::thread::sleep(Duration::from_millis(u64::from(purge_delay_ms()) + 200));
    collect();
    let after = more();
    let rest = (64 << 10) - slean_os::page_size();
    let pages = BLOCKS * SIZE / (64 << 10);
    assert!(
        after + pages * rest / 10 * 9 < before,
        "{before} bytes before, {after} after: {} could go back",
        pages * rest
    );
    // (a second one finds nothing: no page waits for a third)
    assert!(!collect());
    assert!(stay.iter().all(|p| is_all(*p, 1)));
    let again: Vec<usize> = (0..BLOCKS).map(|_| block(2)).collect();
    assert!(
        more() < most + most / 4,
        "{} bytes: on pages of their own",
        more()
    );
    assert!(stay.iter().all(|p| is_all(*p, 1)) && again.iter().all(|p| is_all(*p, 2)));
    let mut each: Vec<usize> = stay.iter().chain(&again).copied().collect();
    each.sort_unstable();
    each.dedup();
    assert_eq!(
        each.len(),
        stay.len() + again.len(),
        "a block was given out twice"
    );
    each.into_iter().for_each(free);
    collect();
}

/// 128 MiB of blocks of which the calling thread has freed all but the first one of each page: those, and how many bytes could go back at the most.
fn sparse() -> (Vec<usize>, usize) {
    let all: Vec<usize> = (0..BLOCKS).map(|_| block(1)).collect();
    let mut last = 0;
    let (stay, go): (Vec<usize>, Vec<usize>) =
        (all.into_iter()).partition(|p| std::mem::replace(&mut last, p >> 16) != p >> 16);
    go.into_iter().for_each(free);
    (
        stay,
        BLOCKS * SIZE / (64 << 10) * ((64 << 10) - slean_os::page_size()),
    )
}

/// spec 010 FR129: a worker that hears of a run's end may be at another one's tasks in a moment: it leaves the pages that it has just changed as they are, and gives back what's free of those that
/// were as they are when it did so last. A thread that lies down for want of work waits for nothing.
fn a_worker_hears_of_a_runs_end() {
    let at_first = in_memory();
    let more = || in_memory().saturating_sub(at_first);
    let (stay, all) = sparse();
    let before = more();
    collect_at_a_runs_end();
    let once = more();
    assert!(once + all / 10 > before, "{before} bytes, then {once}");
    // (a page with a block that's taken again and given back in between is one that it works on)
    let works = block(3);
    free(works);
    collect_at_a_runs_end();
    let twice = more();
    assert!(twice + all / 10 * 9 < once, "{once} bytes, then {twice}");
    assert!(stay.iter().all(|p| is_all(*p, 1)));
    stay.into_iter().for_each(free);
    collect_all_free();

    let (stay, all) = sparse();
    let before = more();
    collect_all_free();
    let at_once = more();
    assert!(
        at_once + all / 10 * 9 < before,
        "{before} bytes, then {at_once}"
    );
    stay.into_iter().for_each(free);
    collect_all_free();
}

#[test]
fn a_pages_rest_goes_back_once_nothing_changes() {
    // SAFETY: set before any thread of this binary reads the environment for it.
    unsafe { std::env::set_var("SLEAN_TUNE", "purge-delay-ms=1000") };
    let by_this: fn(Vec<usize>) = |these| these.into_iter().for_each(free);
    let by_another: fn(Vec<usize>) = |these| {
        std::thread::spawn(|| these.into_iter().for_each(free))
            .join()
            .unwrap();
    };
    for by in [by_this, by_another] {
        std::thread::spawn(move || rests_go_back(by))
            .join()
            .unwrap();
    }
    std::thread::spawn(a_worker_hears_of_a_runs_end)
        .join()
        .unwrap();
}
