//! spec 044 FR51: a session's memory comes from heaps of its own, which give their free pages back once it
//! ended, and never one that still holds a block. This binary allocates from slean-rt-core's heap
//! explicitly (its global allocator is the C library's) and reads the process's resident set. Not in a
//! `memcheck` build, whose quarantine keeps freed blocks off their pages.
#![cfg(all(target_os = "linux", feature = "abi", not(feature = "memcheck")))]

use slean_rt_core::alloc::{
    HeapKind, HeapUse, alloc_small, free_small, heap_stats, pages_sessions_left,
    pool_reserve_segments, segment_count,
};
use slean_rt_core::session::{self, Session};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::channel;
use std::sync::{Arc, Mutex, MutexGuard};

mod frame_stubs;

/// One test at a time: each measures the whole process.
fn turn() -> MutexGuard<'static, ()> {
    static TURN: Mutex<()> = Mutex::new(());
    TURN.lock().unwrap_or_else(|e| e.into_inner())
}

/// The process's resident memory in bytes (`/proc/self/statm`'s second field, in 4 KiB pages).
fn resident() -> usize {
    let s = std::fs::read_to_string("/proc/self/statm").expect("/proc/self/statm");
    let pages = s.split_whitespace().nth(1).and_then(|f| f.parse().ok());
    pages.map_or(0, |p: usize| p * 4096)
}

/// A block of `words` words, each holding `mark`.
#[derive(Clone, Copy)]
struct Block {
    at: usize,
    words: usize,
    mark: u64,
}

impl Block {
    fn new(words: usize, mark: u64) -> Block {
        // SAFETY: a fresh block of `8 * words` bytes, at most 4096.
        let at = unsafe {
            let p = alloc_small(8 * words) as *mut u64;
            for i in 0..words {
                p.add(i).write(mark);
            }
            p as usize
        };
        Block { at, words, mark }
    }

    /// Whether it holds what was written.
    fn whole(&self) -> bool {
        // SAFETY: a block of the test's, not freed yet.
        (0..self.words).all(|i| unsafe { (self.at as *const u64).add(i).read() } == self.mark)
    }

    fn free(self) {
        // SAFETY: allocated by `new`, freed once.
        unsafe { free_small(self.at as *mut slean_rt_core::lean::lean_object) }
    }
}

/// 128 MiB of 64-byte blocks, all freed but one a MiB, which are returned.
fn work(mark: u64) -> Vec<Block> {
    let n = 2 << 20;
    let blocks: Vec<Block> = (0..n).map(|_| Block::new(8, mark)).collect();
    let mut kept = Vec::new();
    for (i, b) in blocks.into_iter().enumerate() {
        if i % (16 << 10) == 0 {
            kept.push(b);
        } else {
            b.free();
        }
    }
    kept
}

/// The memory of the sessions' heaps.
fn sessions_heaps() -> HeapUse {
    let mut all = HeapUse::default();
    for h in heap_stats().heaps {
        if h.kind == HeapKind::Session {
            all.live += h.usage.live;
            all.free_pages += h.usage.free_pages;
            all.segments += h.usage.segments;
        }
    }
    all
}

/// Drops `session` and waits until what it and the sessions that ended before left is freed, one after the
/// other on a thread of its own (spec 044 FR47).
fn end(session: Arc<Session>) {
    static LAST: AtomicU64 = AtomicU64::new(0);
    session::on_session_end(|id| {
        LAST.fetch_max(id, Ordering::SeqCst);
    });
    // (it never runs, so that it takes no heap)
    let next = Session::new();
    let id = next.id();
    drop(session);
    drop(next);
    while LAST.load(Ordering::SeqCst) < id {
        std::thread::yield_now();
    }
}

/// The memory of the sessions' heaps once more sessions ran, one in each of them (there are fewer than 200):
/// a heap gives back the pages of what was freed since its session ended when the next one that
/// takes it ends.
fn after_more_sessions() -> HeapUse {
    end(Session::new());
    let sessions: Vec<_> = (0..200).map(|_| Session::new()).collect();
    // each bound at a time of its own, but alive with the others: each keeps the heap it took
    for s in &sessions {
        s.run(|| Block::new(1, 0).free()).unwrap();
    }
    for s in sessions {
        end(s);
    }
    sessions_heaps()
}

/// spec 044 FR51: a session that ended gives its memory back, all but the pages of what outlives it: 128 of
/// 2 Mi blocks here, spread over its pages. The next session works in the gaps of those pages and leaves
/// what is there as it is. The same work outside a session keeps its memory (the positive control).
#[test]
fn a_session_s_memory_goes_back_when_it_ends_but_for_what_outlives_it() {
    let _turn = turn();
    std::thread::spawn(|| {
        // what may stay: the pool's reserve, the kept blocks' pages, and the test's own lists
        let most = pool_reserve_segments() * (4 << 20) + (32 << 20);
        let base = resident();
        let outside = work(1);
        let stays = resident().saturating_sub(base);
        assert!(stays > most, "outside a session only {stays} bytes stay");
        let base = resident();
        let session = Session::new();
        let first = session.run(|| work(2)).unwrap();
        end(session);
        let left = resident().saturating_sub(base);
        assert!(left < most, "{left} bytes stay after the session's end");
        let u = sessions_heaps();
        assert_eq!((u.live, u.free_pages), (first.len() * 64, 0));
        // (each on a page of its own)
        assert_eq!(pages_sessions_left(), (first.len(), first.len() * 64));
        let session = Session::new();
        let second = session.run(|| work(3)).unwrap();
        end(session);
        for b in outside.iter().chain(&first).chain(&second) {
            assert!(
                b.whole(),
                "a block that outlives its session was written over"
            );
        }
        let page = |b: &Block| b.at >> 16;
        let pages: std::collections::HashSet<usize> = first.iter().map(page).collect();
        assert!(second.iter().any(|b| pages.contains(&page(b))));
        for b in outside.into_iter().chain(first).chain(second) {
            b.free();
        }
        assert_eq!(after_more_sessions().segments, 0);
    })
    .join()
    .unwrap();
}

/// spec 044 FR51: sessions end on several threads at once, each with a second thread that ran its work, while
/// other threads hold some of their blocks past their end, look at them and free them, and later sessions
/// work in the same heaps: every block stays whole until it is freed, no memory is left in a session's
/// heap once all are, and the segments of the first half of the sessions serve the second.
#[test]
fn blocks_that_outlive_their_sessions_stay_whole_until_they_are_freed() {
    let _turn = turn();
    const RUNNERS: u64 = 8;
    const SESSIONS: u64 = 120;
    let (give, take) = channel::<Vec<Block>>();
    let take = Mutex::new(take);
    let half = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| {
                // blocks of the last few sessions held at a time
                let mut held = std::collections::VecDeque::new();
                loop {
                    let next = take.lock().unwrap().recv();
                    let last = next.is_err();
                    held.extend(next);
                    while held.len() > if last { 0 } else { 8 } {
                        for b in held.pop_front().unwrap() {
                            assert!(
                                b.whole(),
                                "a block was written over after its session ended"
                            );
                            b.free();
                        }
                    }
                    if last {
                        return;
                    }
                }
            });
        }
        let runners: Vec<_> = (0..RUNNERS)
            .map(|r| {
                let (give, half) = (give.clone(), &half);
                s.spawn(move || {
                    for n in 0..SESSIONS {
                        let mark = (r << 32) | n;
                        let session = Session::new();
                        let part = move |k: u64| {
                            let mut kept = Vec::new();
                            for i in 0..4000u64 {
                                let b = Block::new(1 + ((i * 7 + k) % 60) as usize, mark ^ i << 16);
                                if i % 8 == 0 { kept.push(b) } else { b.free() }
                            }
                            kept
                        };
                        let second = session.clone();
                        let kept = std::thread::scope(|t| {
                            let other = t.spawn(move || {
                                let _bound = session::bind(second);
                                part(1)
                            });
                            let mut kept = session.run(|| part(0)).unwrap();
                            // some of the other thread's blocks freed here, in the session
                            let more = other.join().unwrap();
                            session
                                .run(|| more.iter().step_by(2).for_each(|b| b.free()))
                                .unwrap();
                            kept.extend(more.into_iter().skip(1).step_by(2));
                            kept
                        });
                        give.send(kept).unwrap();
                        drop(session);
                        while session::free_an_ended_session() {}
                        if r == 0 && n == SESSIONS / 2 {
                            half.store(segment_count(), Ordering::Release);
                        }
                    }
                })
            })
            .collect();
        for r in runners {
            r.join().unwrap();
        }
        drop(give);
    });
    let (then, now) = (half.load(Ordering::Acquire), segment_count());
    let u = after_more_sessions();
    assert_eq!((u.live, u.segments), (0, 0));
    assert!(
        now <= then * 2,
        "{now} segments, {then} after half of the sessions"
    );
}
