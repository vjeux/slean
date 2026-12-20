//! spec 003 FR23: the allocator under threads that allocate, free each other's blocks, sweep their
//! heaps and come and go. Every block is tagged when it is handed out (its address and size, at
//! both ends) and checked when it is freed: a block handed out twice, written after it was freed,
//! or carved from a page another heap still uses breaks a tag, and a corrupt free list ends in a
//! crash. The paths: the owner's free and the remote free (`free_remote`, with its page count of
//! threads still inside), the owner's collection of remote frees (`collect_thread_free`, spec 010
//! FR16), sweeps (`collect`, `after_declaration`: `sweep_heap`, empty pages and segments to the
//! pool, purges), a thread's exit (its heap abandoned) and a new thread (an abandoned heap
//! adopted), and Rust's blocks through `RustAlloc`, 16-aligned ones included (spec 010 FR52).
//!
//! The rounds last `SLEAN_ALLOC_STRESS_MS` milliseconds (a short default for `cargo test`; `cargo
//! xtask alloc-stress` runs it longer under AddressSanitizer and ThreadSanitizer). The threads
//! hand blocks to each other through rings of atomic slots only, so that ThreadSanitizer sees
//! every hand-over.

use core::alloc::{GlobalAlloc, Layout};
use slean_rt_core::alloc::{
    MEDIUM_MAX, RustAlloc, after_declaration, alloc_small, collect, free_small,
};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

#[global_allocator]
static GLOBAL: RustAlloc = RustAlloc;

/// Slots of a thread's ring (blocks other threads give it to free).
const RING: usize = 1024;

/// A block given to another thread: its address, size and kind.
#[derive(Clone, Copy)]
struct Block {
    p: usize,
    size: usize,
    /// 0: a Lean object (`alloc_small`), else the alignment of a `RustAlloc` block.
    align: usize,
}

/// One thread's ring: slots holding a `Block` boxed (its address), 0 when empty.
struct Ring {
    slots: Vec<AtomicUsize>,
}

impl Ring {
    fn new() -> Ring {
        Ring {
            slots: (0..RING).map(|_| AtomicUsize::new(0)).collect(),
        }
    }

    /// Puts `b` in a free slot from `start`, or gives it back when the ring is full.
    fn put(&self, b: Block, start: usize) -> Option<Block> {
        let boxed = Box::into_raw(Box::new(b)) as usize;
        for k in 0..RING {
            let s = &self.slots[(start + k) % RING];
            if s.compare_exchange(0, boxed, Ordering::Release, Ordering::Relaxed)
                .is_ok()
            {
                return None;
            }
        }
        // SAFETY: the box made above, in no slot.
        Some(*unsafe { Box::from_raw(boxed as *mut Block) })
    }

    /// Takes every block in the ring.
    fn take_all(&self, out: &mut Vec<Block>) {
        for s in &self.slots {
            let v = s.swap(0, Ordering::Acquire);
            if v != 0 {
                // SAFETY: a box `put` made and published with its Release store.
                out.push(*unsafe { Box::from_raw(v as *mut Block) });
            }
        }
    }
}

/// The tag at both ends of a block.
fn tag(p: usize, size: usize) -> (u64, u64) {
    let a = (p as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0xa110_c8ed;
    (a, a ^ size as u64)
}

/// Writes `b`'s tag; a block of fewer than 16 bytes holds its first word only.
unsafe fn write_tag(b: Block) {
    let (head, tail) = tag(b.p, b.size);
    // SAFETY: `b` is a live block of `b.size` bytes, at least 8, 8-aligned.
    unsafe {
        (b.p as *mut u64).write(head);
        if b.size >= 16 {
            ((b.p + b.size - 8) as *mut u64).write_unaligned(tail);
        }
    }
}

/// Checks `b`'s tag.
unsafe fn check_tag(b: Block) {
    let (head, tail) = tag(b.p, b.size);
    // SAFETY: as `write_tag`.
    unsafe {
        assert_eq!(
            (b.p as *const u64).read(),
            head,
            "the block {:#x} ({} bytes) was written by another owner",
            b.p,
            b.size
        );
        if b.size >= 16 {
            assert_eq!(
                ((b.p + b.size - 8) as *const u64).read_unaligned(),
                tail,
                "the block {:#x} ({} bytes) was written at its end",
                b.p,
                b.size
            );
        }
    }
}

/// A fresh tagged block of a size and kind drawn from `r`.
fn alloc_block(r: &mut u64) -> Block {
    let x = next(r);
    let b = if x % 4 == 0 {
        let size = 16 + (x as usize >> 8) % 512 * 8;
        // SAFETY: a Lean object of at most 4096 bytes, a multiple of 8.
        let p = unsafe { alloc_small(size) } as usize;
        Block { p, size, align: 0 }
    } else {
        let align = [8, 16, 16, 32][(x as usize >> 4) % 4];
        let size = match (x >> 12) % 8 {
            0 => MEDIUM_MAX + 1 + (x as usize >> 20) % 4096,
            1..=3 => 8 + (x as usize >> 20) % 2048,
            _ => 8 + (x as usize >> 20) % MEDIUM_MAX,
        };
        let l = Layout::from_size_align(size, align).unwrap();
        // SAFETY: a nonzero size.
        let p = unsafe { RustAlloc.alloc(l) } as usize;
        assert!(p != 0 && p % align == 0, "{size} bytes aligned to {align}");
        Block { p, size, align }
    };
    // SAFETY: the fresh block.
    unsafe { write_tag(b) };
    b
}

/// Checks and frees `b`.
fn free_block(b: Block) {
    // SAFETY: a live block, freed once, with the layout it was allocated with.
    unsafe {
        check_tag(b);
        if b.align == 0 {
            free_small(b.p as *mut _);
        } else {
            RustAlloc.dealloc(
                b.p as *mut u8,
                Layout::from_size_align_unchecked(b.size, b.align),
            );
        }
    }
}

fn next(r: &mut u64) -> u64 {
    *r ^= *r << 13;
    *r ^= *r >> 7;
    *r ^= *r << 17;
    *r
}

fn millis() -> u64 {
    std::env::var("SLEAN_ALLOC_STRESS_MS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(1500)
}

/// spec 003 FR23: threads allocating Lean objects and Rust blocks (16-aligned ones among them),
/// keeping some, freeing others' through their rings, collecting and sweeping, exiting and being
/// replaced by threads that adopt their heaps, round after round: every block keeps its tag until
/// it is freed, once.
#[test]
fn threads_free_each_others_blocks_while_heaps_come_and_go() {
    let threads = std::thread::available_parallelism()
        .map_or(4, |n| n.get())
        .clamp(4, 16);
    let rings: Arc<Vec<Ring>> = Arc::new((0..threads).map(|_| Ring::new()).collect());
    let rounds = 6;
    let per_round = std::time::Duration::from_millis(millis() / rounds as u64);
    let freed = Arc::new(AtomicUsize::new(0));
    for round in 0..rounds {
        let stop = Arc::new(AtomicBool::new(false));
        let handles: Vec<_> = (0..threads)
            .map(|t| {
                let (rings, stop, freed) = (rings.clone(), stop.clone(), freed.clone());
                std::thread::spawn(move || {
                    let mut r = 0x5eed_0000_0000_0001u64 ^ ((round * threads + t) as u64) << 20;
                    let mut kept: Vec<Block> = Vec::new();
                    let mut mine: Vec<Block> = Vec::new();
                    let mut i = 0u64;
                    while !stop.load(Ordering::Relaxed) {
                        i += 1;
                        let b = alloc_block(&mut r);
                        let x = next(&mut r);
                        if x % 3 == 0 {
                            kept.push(b);
                        } else {
                            let to = (x as usize >> 8) % threads;
                            if let Some(b) = rings[to].put(b, (x as usize >> 20) % RING) {
                                free_block(b);
                            }
                        }
                        if kept.len() > 256 {
                            // a run freed in an order of its own, some at the end
                            let k = (next(&mut r) as usize) % kept.len();
                            free_block(kept.swap_remove(k));
                        }
                        if i % 64 == 0 {
                            rings[t].take_all(&mut mine);
                            freed.fetch_add(mine.len(), Ordering::Relaxed);
                            for b in mine.drain(..) {
                                free_block(b);
                            }
                        }
                        if i % 4096 == 0 {
                            collect();
                        }
                        if i % 8192 == 0 {
                            after_declaration();
                        }
                    }
                    // half the threads leave their kept blocks to the others: freed remotely, into
                    // a heap this thread abandons as it exits
                    if t % 2 == 0 {
                        for (k, b) in kept.drain(..).enumerate() {
                            if let Some(b) = rings[(t + 1 + k) % threads].put(b, k % RING) {
                                free_block(b);
                            }
                        }
                    }
                    for b in kept {
                        free_block(b);
                    }
                })
            })
            .collect();
        std::thread::sleep(per_round);
        stop.store(true, Ordering::Relaxed);
        for h in handles {
            h.join().expect("a stress thread");
        }
    }
    // what the rings still hold: blocks of heaps whose threads are gone
    let mut rest = Vec::new();
    for ring in rings.iter() {
        ring.take_all(&mut rest);
    }
    for b in rest {
        free_block(b);
    }
    collect();
    assert!(
        freed.load(Ordering::Relaxed) > 0,
        "blocks went from thread to thread"
    );
}

/// spec 003 FR23: pages whose every block another thread frees while their owner sweeps: pairs of
/// threads where one fills pages of two 32 KiB blocks and hands both to its partner, then collects
/// its heap (the sweep frees a page found empty) while the partner frees them (`free_remote`, which
/// for a full page goes on to push it on its heap's list: spec 010 FR4's window, where a page freed
/// under a remote free still at work was carved by two threads). Every block keeps its tag.
#[test]
fn pages_freed_remotely_while_their_owner_sweeps() {
    let pairs = std::thread::available_parallelism()
        .map_or(2, |n| n.get() / 2)
        .clamp(2, 8);
    let stop = Arc::new(AtomicBool::new(false));
    let rings: Arc<Vec<Ring>> = Arc::new((0..pairs).map(|_| Ring::new()).collect());
    let mut handles = Vec::new();
    for p in 0..pairs {
        // the owner: fills pages, gives their blocks away, sweeps
        let (rings_o, stop_o) = (rings.clone(), stop.clone());
        handles.push(std::thread::spawn(move || {
            let size = MEDIUM_MAX;
            let l = Layout::from_size_align(size, 8).unwrap();
            let mut i = 0usize;
            while !stop_o.load(Ordering::Relaxed) {
                for _ in 0..2 {
                    // SAFETY: a nonzero size.
                    let b = Block {
                        p: unsafe { RustAlloc.alloc(l) } as usize,
                        size,
                        align: 8,
                    };
                    // SAFETY: the fresh block.
                    unsafe { write_tag(b) };
                    if let Some(b) = rings_o[p].put(b, i % RING) {
                        free_block(b);
                    }
                    i += 1;
                }
                collect();
            }
        }));
        // the partner: frees what the owner gives it
        let (rings_f, stop_f) = (rings.clone(), stop.clone());
        handles.push(std::thread::spawn(move || {
            let mut got = Vec::new();
            while !stop_f.load(Ordering::Relaxed) {
                rings_f[p].take_all(&mut got);
                for b in got.drain(..) {
                    free_block(b);
                }
            }
        }));
    }
    std::thread::sleep(std::time::Duration::from_millis(millis() / 2));
    stop.store(true, Ordering::Relaxed);
    for h in handles {
        h.join().expect("a stress thread");
    }
    let mut rest = Vec::new();
    for ring in rings.iter() {
        ring.take_all(&mut rest);
    }
    for b in rest {
        free_block(b);
    }
}

/// spec 010 FR56, spec 003 FR23: runs of blocks freed into another thread's pages: owners fill
/// pages with small Lean objects (one size per owner, so consecutive blocks share pages), keep
/// allocating (their pages fill, are marked full and are claimed by the chains pushed into them),
/// and hand batches of consecutive blocks to freeing threads, which free them in order (chains of
/// up to 64 blocks of a page, pushed by one compare-and-swap) and flush when idle; every block keeps
/// its tag until it is freed, once.
#[test]
fn runs_of_blocks_freed_into_another_threads_pages_go_back_as_chains() {
    let pairs = std::thread::available_parallelism()
        .map_or(2, |n| n.get() / 2)
        .clamp(2, 8);
    let stop = Arc::new(AtomicBool::new(false));
    let mut handles = Vec::new();
    for p in 0..pairs {
        let (tx, rx) = std::sync::mpsc::sync_channel::<Vec<Block>>(8);
        let stop_o = stop.clone();
        handles.push(std::thread::spawn(move || {
            let size = 16 + 16 * (p % 8);
            let mut kept: Vec<Block> = Vec::new();
            let mut i = 0usize;
            while !stop_o.load(Ordering::Relaxed) {
                let mut batch = Vec::with_capacity(300);
                for _ in 0..300 {
                    // SAFETY: a Lean object of a multiple of 8 bytes.
                    let b = Block {
                        p: unsafe { alloc_small(size) } as usize,
                        size,
                        align: 0,
                    };
                    // SAFETY: the fresh block.
                    unsafe { write_tag(b) };
                    batch.push(b);
                }
                // some stay with the owner, freed locally later: pages hold both kinds
                i += 1;
                if i % 3 == 0 {
                    kept.extend(batch.drain(..100));
                }
                if tx.send(batch).is_err() {
                    break;
                }
                if kept.len() > 3000 {
                    for b in kept.drain(..1500) {
                        free_block(b);
                    }
                }
                if i % 64 == 0 {
                    collect();
                }
            }
            for b in kept {
                free_block(b);
            }
        }));
        handles.push(std::thread::spawn(move || {
            // a heap of its own: its remote frees wait in chains
            let own = alloc_small_block(64);
            let mut n = 0usize;
            while let Ok(batch) = rx.recv() {
                for b in batch {
                    free_block(b);
                }
                n += 1;
                if n % 16 == 0 {
                    slean_rt_core::alloc::flush_remote_frees();
                }
            }
            free_block(own);
        }));
    }
    std::thread::sleep(std::time::Duration::from_millis(millis()));
    stop.store(true, Ordering::Relaxed);
    for h in handles {
        h.join().expect("a stress thread");
    }
}

/// A fresh tagged Lean object of `size` bytes.
fn alloc_small_block(size: usize) -> Block {
    // SAFETY: a Lean object of a multiple of 8 bytes.
    let b = Block {
        p: unsafe { alloc_small(size) } as usize,
        size,
        align: 0,
    };
    // SAFETY: the fresh block.
    unsafe { write_tag(b) };
    b
}
