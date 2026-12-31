//! A thread's persistent heap (spec 010 FR64): this binary allocates from slean-rt-core's heap
//! explicitly (its global allocator is the C library's), so the census sees only what it does. A
//! binary of its own: it counts the whole process's heaps, its tests one at a time.
//! Not in a `memcheck` build, whose quarantine keeps freed blocks off their pages.
#![cfg(not(feature = "memcheck"))]

use slean_rt_core::alloc::{HeapStats, HeapUse, alloc_small, free_small, heap_stats, persistent};
use slean_rt_core::lean::lean_object;
use slean_rt_core::making::Of;

/// A file, of which the objects here are.
const FILE: Of = Of::file(0);

/// The tests count the whole process's heaps: one at a time.
static SERIAL: std::sync::Mutex<()> = std::sync::Mutex::new(());

fn alloc64() -> usize {
    // SAFETY: a fresh 64-byte block, written in full so that its page is resident.
    unsafe {
        let p = alloc_small(64) as *mut u8;
        p.write_bytes(1, 64);
        p as usize
    }
}

fn free(p: usize) {
    // SAFETY: a block `alloc64` returned, freed once, on the thread that allocated it.
    unsafe { free_small(p as *mut lean_object) };
}

/// The calling thread's heap's usage, and that of the memory of the objects made in `persistent` (in this binary only the
/// thread under test makes any).
fn usage(s: &HeapStats) -> (HeapUse, HeapUse) {
    let mine = s.heaps.iter().find(|h| h.mine);
    (mine.map(|h| h.usage).unwrap_or_default(), s.persistent)
}

/// spec 010 FR64: 64 MiB of 64-byte blocks, one in 16 kept, the others freed. Made in `persistent`, the kept blocks leave the
/// thread's heap with almost nothing live and few free blocks in its pages, and lie one behind the other. The positive
/// control, the same blocks kept without `persistent`: they keep their pages, with fifteen free blocks for each live one.
#[test]
fn objects_made_persistent_keep_no_page_of_the_objects_that_die() {
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    std::thread::spawn(|| {
        const N: usize = 1 << 20;
        const KEEP_EVERY: usize = 16;
        let mut kept = Vec::with_capacity(N / KEEP_EVERY);
        let mut dying = Vec::with_capacity(N);
        for i in 0..N {
            let p = alloc64();
            if i % KEEP_EVERY == 0 {
                kept.push(p);
            } else {
                dying.push(p);
            }
        }
        dying.drain(..).for_each(free);
        let (mine, before) = usage(&heap_stats());
        assert!(
            mine.free_in_pages > 10 * mine.live,
            "kept in the thread's heap, the blocks keep their pages: {mine:?}"
        );
        kept.drain(..).for_each(free);
        let mut last = 0;
        // (each is closed by itself without that, and the next one lies on another page)
        let making = slean_rt_core::making::making();
        for i in 0..N {
            if i % KEEP_EVERY == 0 {
                let p = persistent(FILE, alloc64);
                assert!(
                    last == 0 || p == last + 64 || p & !((4 << 20) - 1) != last & !((4 << 20) - 1)
                );
                last = p;
            } else {
                dying.push(alloc64());
            }
        }
        drop(making);
        dying.drain(..).for_each(free);
        let (mine, after) = usage(&heap_stats());
        assert!(
            mine.live < 1 << 20 && mine.free_in_pages < 4 << 20,
            "the thread's heap keeps the pages of the objects that died: {mine:?}"
        );
        let kept_bytes = N / KEEP_EVERY * 64;
        let live = after.live - before.live;
        assert!(
            live >= kept_bytes && live < kept_bytes + (64 << 10),
            "the kept blocks lie densely: {after:?}"
        );
    })
    .join()
    .unwrap();
}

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

/// A fresh object of `size` bytes that is never freed.
#[cfg(target_os = "linux")]
fn object(size: usize) -> usize {
    // SAFETY: a fresh object of a header at least.
    unsafe {
        let o = slean_rt_core::alloc::lean_alloc_object(size);
        (*o).m_rc = 0;
        o as usize
    }
}

/// spec 003 FR33: what a thread made in `persistent` is read-only once that's over, or the `Making` that it's in, small, medium and large objects alike, with
/// the header of a segment that is full; what it makes there later isn't until it's closed too, nor is the object made in
/// `not_persistent`, nor a block of Rust's.
#[test]
#[cfg(target_os = "linux")]
fn what_is_closed_is_read_only() {
    use slean_rt_core::alloc::{RustAlloc, close, not_persistent};
    use std::alloc::{GlobalAlloc, Layout};
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    std::thread::spawn(|| {
        let making = slean_rt_core::making::making();
        // (three segments of small ones)
        let small: Vec<usize> = persistent(FILE, || (0..12 << 10).map(|_| object(1000)).collect());
        let others = persistent(FILE, || [object(20_000), object(100_000)]);
        let (later, rusts) = persistent(FILE, || {
            let block = Layout::new::<[u64; 4]>();
            // SAFETY: a block with a size.
            let rusts = unsafe { RustAlloc.alloc(block) as usize };
            (not_persistent(|| object(64)), rusts)
        });
        let all = || small.iter().chain(&others);
        assert!(all().all(|&p| writable(p)));
        drop(making);
        assert!(!all().any(|&p| writable(p)));
        assert!(writable(later) && writable(rusts));
        let segment = |p: usize| p & !((4 << 20) - 1);
        assert!(!writable(segment(small[small.len() / 2])), "closed whole");
        let next = persistent(FILE, || {
            let next = object(1000);
            assert!(writable(next));
            next
        });
        assert!(!writable(next));
        // (a second time there's nothing to do)
        close();
    })
    .join()
    .unwrap();
}

/// spec 003 FR33 (Lean v4.37): memory that C code gets from `lean_alloc_memory` in `persistent` is the thread's, not the
/// region's: still writable once the region is closed, and `lean_dealloc` frees it; and it's aligned as the C library's
/// `malloc` aligns it, to 16 bytes from 16 bytes up. The positive control: an object made beside it is closed.
#[test]
#[cfg(target_os = "linux")]
fn memory_for_c_code_is_never_closed() {
    use slean_rt_core::alloc::{close, lean_alloc_memory, lean_dealloc};
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    std::thread::spawn(|| {
        let sizes = [
            1,
            8,
            15,
            16,
            24,
            24,
            40,
            100,
            1000,
            1500,
            4096,
            20_000,
            32 << 10,
            (32 << 10) + 1,
            100_000,
        ];
        let (blocks, beside) = persistent(FILE, || {
            // SAFETY: fresh blocks of these sizes.
            let blocks: Vec<(usize, usize)> = sizes
                .iter()
                .map(|&s| (s, unsafe { lean_alloc_memory(s) } as usize))
                .collect();
            (blocks, object(1000))
        });
        close();
        assert!(!writable(beside));
        for &(s, p) in &blocks {
            assert_eq!(p % if s >= 16 { 16 } else { 8 }, 0, "{s} bytes at {p:#x}");
        }
        for (s, p) in blocks {
            assert!(writable(p), "{s} bytes at {p:#x}");
            // SAFETY: the block of `s` bytes, written in full and freed once.
            unsafe {
                (p as *mut u8).write_bytes(7, s);
                lean_dealloc(p as *mut core::ffi::c_void, s);
            }
        }
    })
    .join()
    .unwrap();
}

/// spec 010 FR64: a thread that makes little costs little, though it closes it at once, and one that ends leaves the rest of its
/// segment to the next: a process that imports again and again, each time on a thread of its own, takes a page or two for
/// each, no segment. No object of one lies on a page that another closed.
#[test]
#[cfg(target_os = "linux")]
fn who_closes_little_leaves_the_rest_to_others() {
    use slean_rt_core::alloc::segment_count;
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let once = || {
        let make = || {
            let made = persistent(FILE, || [64, 1000, 64, 64, 64, 1000].map(object));
            assert!(!made.iter().any(|&p| writable(p)));
            made[0]
        };
        std::thread::spawn(make).join().unwrap()
    };
    once();
    let segments = segment_count();
    let made: Vec<usize> = (0..200).map(|_| once()).collect();
    assert!(
        segment_count() <= segments + 1,
        "{} segments",
        segment_count()
    );
    // SAFETY: a question without an argument that could be wrong.
    let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) as usize };
    assert!(made.iter().all(|&p| p % page == 0));
}
