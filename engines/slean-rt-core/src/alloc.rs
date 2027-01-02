//! The small-object allocator and heartbeats.
//!
//! Design (after mimalloc and Lean's earlier small-object allocator): every thread owns a heap of
//! 4 MiB-aligned segments split into 64 KiB pages; a page serves one size class, keeps a free list
//! for its owner thread and an atomic list for frees from other threads. The page of a block is
//! found from its address (segment alignment), so `free` needs no size. Blocks above
//! `MEDIUM_MAX` are only big objects (arrays, strings, ...) and Rust's, whose size is known when they are freed: those of up to
//! 2 MiB lie in segments that all threads share ([`shared`]), and the C library has the longer ones.
//!
//! Heartbeats (`lean_inc_heartbeat`, one per small-object allocation) live next to the heap pointer
//! so the allocation fast path reaches both with one thread-local access. Ported from
//! `src/runtime/alloc.cpp` and `src/runtime/mimalloc.cpp` (Lean 4, Apache 2.0).

use crate::abi;
use crate::layout;
#[cfg(feature = "runtime")]
use crate::lean::*;
use core::cell::Cell;
use core::mem::ManuallyDrop;
use core::ptr::null_mut;
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU64, AtomicUsize, Ordering};
use slean_os::large_blocks::{self, HUGE_PAGE};
use std::time::Instant;

mod shared;

const SEG_SHIFT: usize = 22;
const SEG_SIZE: usize = 1 << SEG_SHIFT;
const PAGE_SHIFT: usize = 16;
const PAGE_SIZE: usize = 1 << PAGE_SHIFT;
const PAGES_PER_SEG: usize = SEG_SIZE / PAGE_SIZE;
/// Largest size served from a thread's pages; larger blocks are everybody's ([`shared`]) or the C library's.
pub const MEDIUM_MAX: usize = 32 * 1024;
/// Size classes: multiples of 8 up to 1024, then 8 classes per power of two up to `MEDIUM_MAX`.
const NBINS: usize = 128 + 8 * 5;

#[inline(always)]
const fn bin_of(sz: usize) -> usize {
    if sz <= 1024 {
        sz.saturating_sub(1) >> 3
    } else {
        // sz in (2^k, 2^(k+1)] with k >= 10: 8 classes of 2^(k-3) bytes
        let k = (usize::BITS - 1 - (sz - 1).leading_zeros()) as usize;
        128 + (k - 10) * 8 + (((sz - 1) >> (k - 3)) & 7)
    }
}

/// The largest small block: `lean.h`'s `LEAN_MAX_SMALL_OBJECT_SIZE`, which the heap's own build
/// (spec 010 FR51, without the runtime) does not import.
const SMALL_MAX: usize = 4096;
#[cfg(feature = "runtime")]
const _: () = assert!(SMALL_MAX == LEAN_MAX_SMALL_OBJECT_SIZE);

/// The bin of each small block's size by its 8-byte slot (`sz / 8`, up to [`SMALL_MAX`]; a class
/// boundary is a multiple of 8, so every size of a slot is in one bin): [`bin_of`] at compile time,
/// so that [`alloc_small`] looks its bin up in one load instead of computing it (`lean.h`'s
/// `lean_get_slot_idx`), as [`RustAlloc`] does a small block's.
static SMALL_BINS: [u8; SMALL_MAX / 8 + 1] = {
    let mut t = [0u8; SMALL_MAX / 8 + 1];
    let mut i = 1;
    while i < t.len() {
        t[i] = bin_of(i * 8) as u8;
        i += 1;
    }
    t
};

const fn bin_size(bin: usize) -> usize {
    if bin < 128 {
        (bin + 1) * 8
    } else {
        let k = (bin - 128) / 8 + 10;
        let j = (bin - 128) % 8;
        (1 << k) + (j + 1) * (1 << (k - 3))
    }
}

/// spec 010 FR38: what the C library is asked for where a block of `size` bytes is needed ([`asked_of_glibc`]).
#[inline]
fn asked_of_c(size: usize) -> usize {
    match cfg!(all(target_os = "linux", target_env = "gnu")) && size > MEDIUM_MAX {
        true => asked_of_glibc(size, large_blocks::above()),
        false => size,
    }
}

/// What glibc is asked for where a block of `size` bytes is needed, above [`MEDIUM_MAX`], and those above `own_pages` get pages of their own.
///
/// **An arena** gets one of eight sizes to each power of two, as this allocator's own classes go on ([`bin_size`]), so at most an eighth more.
///
/// An arena keeps what's freed in lists by size, and those of a kilobyte and more in one with an entry for each different size,
/// which it walks to file a freed block and to find a new one, with its lock held. Rust's vectors, tables and buffers are of every
/// size there is: with 150 threads at Lean modules, 98% of the time that a thread held one of the two arenas' locks it walked
/// such a list, and 74 threads waited for that. By classes, 11 did.
///
/// **A block with pages of its own** gets whole huge pages, if it's longer than one. Linux puts such a mapping where a huge page begins (since 6.7), and a page fault brings a whole one. Any other length begins and
/// ends in the middle of one, and those two parts come by small pages, one fault each: in a build of lean-web, whose tables of the kernel's are of 2 to 32 MiB, that was 28 million faults for 16.
const fn asked_of_glibc(size: usize, own_pages: usize) -> usize {
    if size <= own_pages || size <= HUGE_PAGE {
        return bin_size(bin_of(size));
    }
    match size.checked_add(GLIBCS_WORDS) {
        Some(all) if all <= usize::MAX - HUGE_PAGE => {
            all.next_multiple_of(HUGE_PAGE) - GLIBCS_WORDS
        }
        // (nobody has so much: who asks for it is told so)
        _ => size,
    }
}

/// More than glibc adds to a block with pages of its own for itself: 24 bytes, and a new version may have others.
const GLIBCS_WORDS: usize = 64;

#[repr(C)]
struct Block {
    next: *mut Block,
}

#[repr(C)]
struct Page {
    /// Free blocks for the owner thread.
    free: *mut Block,
    /// Blocks handed out and not yet returned to `free`.
    used: u32,
    block_size: u32,
    /// Blocks in `[bump, end)` were never used, or count as such again ([`settles`]).
    bump: *mut u8,
    end: *mut u8,
    /// Blocks freed by other threads: a list's head, with [`TF_FULL`] and [`TF_CLAIMED`] in its
    /// low bits (blocks are 8-aligned).
    thread_free: AtomicUsize,
    /// Bin queue links (owner thread only).
    next: *mut Page,
    prev: *mut Page,
    bin: u16,
    /// The page had no free blocks and left its bin queue (owner thread only; other threads read
    /// [`TF_FULL`]).
    in_full: bool,
    assigned: bool,
    /// The page's memory was given back to the system while it was free ([`give_back`]), until the page is assigned
    /// again ([`take_back`]), or nobody ever touched it (owner thread only).
    purged: bool,
    /// What lies behind `bump` was given back to the system ([`settles`]), until blocks come from there again ([`extend_free`]; owner thread only).
    rest_purged: bool,
    /// A sweep has looked for what's free of this page, which has blocks in use, and nothing of it has changed since ([`settles`]; owner thread only).
    settled: bool,
    /// For the purge delay ([`now_ms`]; owner thread only): when the page last became free; of one that has blocks in use, when a sweep first saw it as it
    /// is, which is `seen` ([`looks`]).
    since: u32,
    seen: u32,
    remote_next: *mut Page,
    start: *mut u8,
}

/// spec 010 FR4: [`Page::thread_free`]'s flag: the owner marked the page full (it left its bin
/// queue), set only while the list is empty, so that the next thread to free a block of it claims
/// it ([`TF_CLAIMED`]).
const TF_FULL: usize = 1;
/// spec 010 FR4: [`Page::thread_free`]'s flag: a thread freeing a block of the full page claimed it,
/// with the same compare-and-swap that put its block on the list, and pushes it on its heap's
/// remote page stack. Until the owner takes it off that stack (`drain_remote_pages`) it frees the
/// page, marks it full or queues it no more: the claiming thread may still be linking it. Any other
/// thread freeing a block touches the page no more once its block is on the list (a page whose
/// blocks are all back is no thread's to touch).
const TF_CLAIMED: usize = 2;
const TF_FLAGS: usize = TF_FULL | TF_CLAIMED;
/// [`Page::thread_free`]'s count of the blocks on the list (bits 2-17; a page holds at most 8,192)
/// and its head's offset in the page in 8-byte units (bits 18-31): the owner takes the list whole,
/// head and count, without walking it (spec 010 FR4: a walk is a coherence miss per block, last
/// written by the thread that freed it; collections walking the lists were 2.9% of an in-process
/// stdlib build's cycles, perf-jit's profile).
const TF_COUNT_SHIFT: u32 = 2;
const TF_OFF_SHIFT: u32 = 18;

/// The number of blocks on the remote list `w` holds.
#[inline(always)]
fn tf_count(w: usize) -> u32 {
    ((w >> TF_COUNT_SHIFT) & 0xffff) as u32
}

/// The 64 KiB-aligned start of the page `pg` (its blocks' offsets in [`Page::thread_free`] are from
/// there).
#[inline(always)]
unsafe fn page_base(pg: *mut Page) -> usize {
    // SAFETY: I1: a page header's `start` lies in its page (after the segment header for page 0).
    unsafe { (*pg).start as usize & !(PAGE_SIZE - 1) }
}

/// The head block of the remote list `w` holds (of `pg`), or null.
#[inline(always)]
unsafe fn tf_head(pg: *mut Page, w: usize) -> *mut Block {
    if tf_count(w) == 0 {
        return null_mut();
    }
    // SAFETY: as `page_base`.
    unsafe { (page_base(pg) + (((w >> TF_OFF_SHIFT) & 0x3fff) << 3)) as *mut Block }
}

#[repr(C)]
struct Segment {
    /// Thread id of the owner heap's thread; 0 while the heap is abandoned.
    owner: AtomicUsize,
    heap: *mut Heap,
    next_free_seg: *mut Segment,
    /// The next segment of the registry (`SEGMENTS`).
    registered_next: *mut Segment,
    /// The next segment of its heap's list (`Heap::segments`; owner thread only).
    heap_next: *mut Segment,
    /// The segment is on its heap's `segs_with_free` list.
    in_free_list: bool,
    /// The system got some of its memory back ([`give_back`]): who takes a purged page asks for it ([`take_back`]).
    gave_back: bool,
    /// spec 010 FR130: which of its large pages the system has split, as a part of one went back, and none has gone back whole since ([`give_back`]).
    split: [bool; PAGES_PER_SEG / RANGE_PAGES],
    /// When the segment went to [`POOL`] ([`now_ms`]), and the one that went there after it, while both have their memory
    /// (under the pool's lock).
    pooled_since: u32,
    pooled_next: *mut Segment,
    /// spec 010 FR64: of a [`Region`]: the next objects go to `at`, and those before `open` are read-only ([`close`]).
    at: usize,
    open: usize,
    free_pages: *mut Page,
    pages: [Page; PAGES_PER_SEG],
}

const SEG_HEADER: usize = (core::mem::size_of::<Segment>() + 255) & !255;
const _: () = assert!(SEG_HEADER < PAGE_SIZE);

/// What a segment with objects made in [`persistent`] begins with (spec 010 FR64), on pages of memory that hold nothing else.
/// Its heap is [`persistent_heap`]: it's no thread's for good.
#[repr(C)]
struct Region {
    seg: Segment,
    /// What the thread that has it takes its objects from: a heap whose first bins lead to the segment's pages. A page is no
    /// more than a list of free blocks here, a few at a time ([`next_persistent`]). The other bins have none.
    heap: Heap,
}

#[repr(C)]
struct Heap {
    /// Head of each bin queue: the page allocations come from (`EMPTY_PAGE` when none).
    direct: [*mut Page; NBINS],
    /// Last page of each bin queue (null when empty).
    tail: [*mut Page; NBINS],
    /// Segments with free pages.
    segs_with_free: *mut Segment,
    /// Full pages that received frees from other threads (atomic stack).
    remote_pages: AtomicPtr<Page>,
    tid: usize,
    abandoned_next: *mut Heap,
    /// The heap's segments, through `Segment::heap_next` (owner thread only).
    segments: *mut Segment,
    /// How many segments the heap holds, and how many it took since it was last swept.
    seg_count: usize,
    grown_since_sweep: usize,
    /// spec 010 FR31: how many segments it took since the last declaration ended
    /// ([`after_declaration`]).
    grown_since_declaration: usize,
    /// spec 010 FR18: when a sweep last gave memory back or could have ([`now_ms`]; a growing
    /// heap's sweep does not count), for [`collect_if_due`].
    swept_at: u32,
    /// spec 010 FR64: whether it stands for a thread's heap in [`persistent`]: a [`Region`]'s, or [`persistent_heap`].
    persistent: bool,
    /// spec 010 FR120: whether it's a heap for what stays as long as the process ([`for_the_process`]): it is that for good, whichever thread has it.
    is_the_second: bool,
    /// The heap that its thread took before it, or null ([`HEAP_KEY`]; its thread's alone).
    before: *mut Heap,
}

// The invariants the `unsafe` blocks of this file rely on, cited as I1-I5:
// I1. Segments: a `*mut Segment` is the start of a live `SEG_SIZE`-aligned mapping made by
//     `os_alloc_segment` and registered in `SEGMENTS`. Segments are never unmapped, so a pointer
//     into one finds its header with `segment_of` and its page header with `page_of`.
// I2. Ownership: a heap's bin queues, its segments' free page lists and its pages' owner fields
//     (`free`, `used`, `bump`, `end`, `next`, `prev`, `assigned`) are touched only by the thread
//     owning the heap (whose id is in `Segment::owner`, and the heap in its `TLS`, one of two there). Other threads
//     touch a page only through its atomic `thread_free` word and, once their compare-and-swap
//     claimed it (`TF_CLAIMED`), its `remote_next` link, which the `remote_pages` CAS publishes.
// I3. Heaps: each of the two in `TLS` is `empty_heap()` or a heap from `init_heap`, live for the rest of the
//     process (an exiting thread abandons its heaps, later threads adopt them; none is freed).
//     `EMPTY_HEAP`'s queues hold only `EMPTY_PAGE`, which is never written: its null free list
//     sends every allocation to `alloc_slow`, which installs a real heap first. So do `PERSISTENT_HEAP`'s: its
//     blocks come from a region that the thread has to itself ([`next_persistent`]).
// I4. Blocks: a page's free lists and its unused range `[bump, end)` hold blocks of
//     `block_size` bytes inside the page; a free block's first word is its `next` link; a block
//     handed out is on no list.
// I5. The entry points' callers pass blocks this allocator handed out, with the size they asked
//     for where the entry point takes one.

struct SyncCell<T>(T);
// SAFETY: the only statics wrapped are `EMPTY_PAGE`, `EMPTY_HEAP` and `PERSISTENT_HEAP`, never written (I3).
unsafe impl<T> Sync for SyncCell<T> {}

static EMPTY_PAGE: SyncCell<Page> = SyncCell(Page {
    free: null_mut(),
    used: 0,
    block_size: 0,
    bump: null_mut(),
    end: null_mut(),
    thread_free: AtomicUsize::new(0),
    next: null_mut(),
    prev: null_mut(),
    bin: 0,
    in_full: false,
    assigned: false,
    purged: false,
    rest_purged: false,
    settled: false,
    since: 0,
    seen: 0,
    remote_next: null_mut(),
    start: null_mut(),
});

const fn empty_page() -> *mut Page {
    &EMPTY_PAGE.0 as *const Page as *mut Page
}

/// spec 010 FR18: how long a wholly free 2 MiB range of a segment (or a pooled empty segment) keeps
/// its memory before a sweep may give it back to the system. A daemon serving back-to-back requests
/// (half a second each on 166 CPUs) reuses its heaps' free pages from one request to the next:
/// purging them at every `collect` made each request fault them back in (722 ms instead of 500 ms);
/// only memory that stays unused this long goes back, as mimalloc's purge delay does. 5 s: with 1 s,
/// a process running heavy jobs 1 to 2 s apart purged between them and faulted their pages back,
/// 4 KiB at a time where they had been huge pages (perf-snapshot: 4.6 times the page faults, 1.94 M
/// against 0.42 M, and 1.9 s more system time). `SLEAN_TUNE=purge-delay-ms=<ms>` overrides it
/// ([`purge_delay_ms`]).
pub const PURGE_DELAY_MS: u32 = 5000;

/// Reads the allocator's settings, which it otherwise reads as it first needs each.
pub(crate) fn read_settings() {
    purge_delay_ms();
    now_ms();
    pool_reserve_segments();
    burst_segments();
}

/// The pages of a 2 MiB range, the transparent huge page a segment's memory is made of.
const RANGE_PAGES: usize = (2 << 20) / PAGE_SIZE;

/// The purge delay in effect: `SLEAN_TUNE=purge-delay-ms` (milliseconds), else [`PURGE_DELAY_MS`];
/// read once.
pub fn purge_delay_ms() -> u32 {
    static DELAY: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
    *DELAY.get_or_init(|| slean_base::tune::<u32>("purge-delay-ms").unwrap_or(PURGE_DELAY_MS))
}

/// Milliseconds of a monotonic clock since the first call (wrapping), for the purge delay.
fn now_ms() -> u32 {
    ms_at(Instant::now())
}

/// [`now_ms`] at the time `now`.
fn ms_at(now: Instant) -> u32 {
    static BASE: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();
    let base = *BASE.get_or_init(|| now);
    now.saturating_duration_since(base).as_millis() as u32
}

/// How many milliseconds before `now` something came at `since` ([`now_ms`]): none for what came later, which a sweep that
/// goes by the clock as it began finds too: the pages that it frees itself, and the segments that others put into the pool
/// meanwhile. (Their difference wraps around to 49 days. Such pages went back at once, whatever the delay.)
fn age(since: u32, now: u32) -> u32 {
    match now.wrapping_sub(since) {
        later if later > u32::MAX / 2 => 0,
        age => age,
    }
}

/// A heap of the thread `tid` that has nothing.
const fn heap_without_pages(tid: usize, swept_at: u32) -> Heap {
    Heap {
        direct: [empty_page(); NBINS],
        tail: [null_mut(); NBINS],
        segs_with_free: null_mut(),
        remote_pages: AtomicPtr::new(null_mut()),
        tid,
        abandoned_next: null_mut(),
        segments: null_mut(),
        seg_count: 0,
        grown_since_sweep: 0,
        grown_since_declaration: 0,
        swept_at,
        persistent: false,
        is_the_second: false,
        before: null_mut(),
    }
}

static EMPTY_HEAP: SyncCell<Heap> = SyncCell(heap_without_pages(0, 0));

/// spec 010 FR64: what stands for the heap of a thread without a [`Region`] in [`persistent`]. It has no pages, so that the
/// first block that's asked of it comes to [`alloc_slow`]. The regions' segments are its own.
static PERSISTENT_HEAP: SyncCell<Heap> = SyncCell(Heap {
    persistent: true,
    ..heap_without_pages(0, 0)
});

const fn persistent_heap() -> *mut Heap {
    &PERSISTENT_HEAP.0 as *const Heap as *mut Heap
}

const fn empty_heap() -> *mut Heap {
    &EMPTY_HEAP.0 as *const Heap as *mut Heap
}

/// The allocator's hot thread-local state.
struct Tls {
    heartbeat: Cell<u64>,
    /// The thread's heap for what it does now: Rust's blocks come from it. It has a second one for what stays as long as the process
    /// ([`for_the_process`]), so that this doesn't keep the pages on which other blocks lay.
    heap: Cell<*mut Heap>,
    /// The other one of the two.
    other: Cell<*mut Heap>,
    /// Whether `heap` is that second one.
    is_for_the_process: Cell<bool>,
    /// Where Lean's objects come from: that heap too, or in [`persistent`] the region's, else [`persistent_heap`].
    objects: Cell<*mut Heap>,
    /// spec 010 FR64: where the thread's persistent objects go to, null for nowhere yet, and the segments that it filled since
    /// it last closed them ([`close`]), linked by `Segment::heap_next`.
    region: Cell<*mut Region>,
    filled: Cell<*mut Segment>,
    /// spec 010 FR56: the bytes this thread allocates before its next sampled Rust allocation, and
    /// whether it is in the census's own code (whose allocations it does not sample).
    sample_left: Cell<isize>,
    in_sites: Cell<bool>,
}

thread_local! {
    static TLS: Tls = const {
        Tls {
            heartbeat: Cell::new(0),
            heap: Cell::new(empty_heap()),
            other: Cell::new(empty_heap()),
            is_for_the_process: Cell::new(false),
            objects: Cell::new(empty_heap()),
            region: Cell::new(null_mut()),
            filled: Cell::new(null_mut()),
            sample_left: Cell::new(crate::heap_sites::SAMPLE_BYTES as isize),
            in_sites: Cell::new(false),
        }
    };
}

/// spec 010 FR56: counts a Rust allocation of `size` bytes at `p` toward the thread's next sample
/// (`SLEAN_LOG=heap-sites`): the allocation that ends a countdown of
/// [`crate::heap_sites::SAMPLE_BYTES`] is sampled, weighted by the larger of its size and the
/// countdown (each byte allocated has one chance in that many to be sampled).
#[inline(never)]
fn sites_alloc(p: *mut u8, size: usize) {
    let _ = TLS.try_with(|t| {
        if t.in_sites.get() {
            return;
        }
        let left = t.sample_left.get() - size as isize;
        if left > 0 {
            t.sample_left.set(left);
            return;
        }
        t.sample_left.set(crate::heap_sites::SAMPLE_BYTES as isize);
        t.in_sites.set(true);
        crate::heap_sites::sample(p, size.max(crate::heap_sites::SAMPLE_BYTES));
        t.in_sites.set(false);
    });
}

/// spec 010 FR56: runs `f` as the census's own code: its allocations are not sampled.
pub(crate) fn in_heap_sites<R>(f: impl FnOnce() -> R) -> R {
    let was = TLS.try_with(|t| t.in_sites.replace(true)).unwrap_or(true);
    let r = f();
    let _ = TLS.try_with(|t| t.in_sites.set(was));
    r
}

// An exiting thread abandons its heap from a POSIX thread-specific data destructor (spec 010
// FR13): those run after the thread's thread-local destructors (C++'s and Rust's `thread_local!`,
// glibc's `__call_tls_dtors`; dyld's terminators, themselves such a destructor, on macOS), which
// may allocate: a heap abandoned by one of them was adopted again by a later one's allocation and
// then never abandoned, and its segments leaked at every thread exit (daemon builds lost several
// MB per request). A destructor that allocates after this one sets the key again, and the C
// library runs the destructors again (up to `PTHREAD_DESTRUCTOR_ITERATIONS` rounds).

/// The key whose value is the heap that the thread took last, which knows the one before it (`Heap::before`), plus one (0: not created yet).
///
/// **On macOS** nothing else leads to a thread's heaps once it ends: the memory of its thread-local variables is another key's value, which is freed before, and whoever asks for one of them afterwards gets it as it
/// is in a new thread. (1.29.0 looked for the two heaps there, and found none: whatever ended threads had left was nobody's.)
///
/// **On Windows** the value belongs to a fiber, of which a thread can have several ([`crate::second_stack`]), and another thread may be the one that deletes it. It only says that there's a heap, and the thread's
/// variables, which stay until it has ended, say which.
static HEAP_KEY: AtomicUsize = AtomicUsize::new(0);

#[cfg(unix)]
fn heap_key() -> libc::pthread_key_t {
    let k = HEAP_KEY.load(Ordering::Acquire);
    if k != 0 {
        return (k - 1) as libc::pthread_key_t;
    }
    // SAFETY: `pthread_key_create` writes the key, with `abandon_at_exit` as its destructor; a key
    // that lost the race to be the process's is deleted before anything used it.
    unsafe {
        let mut key: libc::pthread_key_t = 0;
        if libc::pthread_key_create(&mut key, Some(abandon_at_exit)) != 0 {
            internal_panic(b"pthread_key_create failed");
        }
        match HEAP_KEY.compare_exchange(0, key as usize + 1, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => key,
            Err(winner) => {
                libc::pthread_key_delete(key);
                (winner - 1) as libc::pthread_key_t
            }
        }
    }
}

#[cfg(windows)]
fn heap_key() -> u32 {
    use windows_sys::Win32::System::Threading::{FLS_OUT_OF_INDEXES, FlsAlloc, FlsFree};
    let k = HEAP_KEY.load(Ordering::Acquire);
    if k != 0 {
        // fits: a `u32` key and one
        return (k - 1) as u32;
    }
    // SAFETY: `FlsAlloc` allocates a fiber-local slot whose destructor runs when a thread exits;
    // a slot that lost the race is freed before anything used it.
    unsafe {
        let key = FlsAlloc(Some(abandon_at_exit_win));
        if key == FLS_OUT_OF_INDEXES {
            internal_panic(b"FlsAlloc failed");
        }
        match HEAP_KEY.compare_exchange(0, key as usize + 1, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => key,
            Err(winner) => {
                FlsFree(key);
                (winner - 1) as u32
            }
        }
    }
}

#[cfg(windows)]
unsafe extern "system" fn abandon_at_exit_win(h: *const core::ffi::c_void) {
    if !h.is_null() {
        for heap in own_heaps() {
            // SAFETY: the thread's own live heaps, each by itself (none has one before it: [`init_heap`]).
            unsafe { abandon_at_exit(heap as *mut libc::c_void) };
        }
    }
}

/// The thread-specific data destructor of `HEAP_KEY`: abandons the exiting thread's heaps, `last` and those that it took before.
unsafe extern "C" fn abandon_at_exit(last: *mut libc::c_void) {
    // (where its variables are still there: a later allocation takes a heap anew, and sets the key, for which the C library calls this again)
    let _ = TLS.try_with(|t| {
        t.is_for_the_process.set(false);
        t.heap.set(empty_heap());
        t.other.set(empty_heap());
        // (after that: whoever leaves a region goes on taking his objects from `heap`)
        t.objects.set(empty_heap());
        leave_region(t);
    });
    let mut heap = last as *mut Heap;
    while !heap.is_null() {
        // SAFETY: I3: a live heap of the exiting thread's, in none of its places any more, so that nothing is allocated from it. What it took before is read first: another thread may have this one from then on.
        unsafe {
            let before = (*heap).before;
            abandon_heap(heap);
            heap = before;
        }
    }
}

/// A unique id of the current thread, never 0, until the last of its code has run. spec 010 FR29: it's read with an instruction or two; a thread-local access would be a
/// `__tls_get_addr` call in the static runtime archive (position-independent code), which made the
/// free path save four registers around it even where the linker relaxes the call away.
#[inline(always)]
pub(crate) fn thread_id() -> usize {
    slean_os::this_thread()
}

// ---------------------------------------------------------------------------------------------
// Heartbeats

/// This thread's: the small objects that it made, what was added, and the engine's numbers that Lean has as objects
/// ([`slean_base::heartbeats`]).
pub fn get_num_heartbeats() -> u64 {
    let made = slean_base::heartbeats::made();
    TLS.with(|t| t.heartbeat.get()).wrapping_add(made)
}

pub fn set_heartbeats(count: u64) {
    slean_base::heartbeats::start_again();
    TLS.with(|t| t.heartbeat.set(count));
}

/// `uint64_t lean::get_num_heartbeats()` and `void lean::set_heartbeats(uint64_t)` under the C++
/// names of Lean's runtime, which code written against it looks up with `dlsym` (slean-ir keeps the
/// allocations of its own lookups out of the count with them).
#[cfg(feature = "abi")]
#[unsafe(export_name = "_ZN4lean18get_num_heartbeatsEv")]
pub extern "C" fn cxx_get_num_heartbeats() -> u64 {
    get_num_heartbeats()
}

#[cfg(feature = "abi")]
// `uint64_t` mangles as `unsigned long` (`m`) on Linux and `unsigned long long` (`y`) on macOS
// and Windows (LLP64), where stock `libleanshared` exports `_ZN4lean14set_heartbeatsEy` (spec 035
// FR7, FR11).
#[cfg_attr(
    not(any(target_vendor = "apple", target_os = "windows")),
    unsafe(export_name = "_ZN4lean14set_heartbeatsEm")
)]
#[cfg_attr(
    any(target_vendor = "apple", target_os = "windows"),
    unsafe(export_name = "_ZN4lean14set_heartbeatsEy")
)]
pub extern "C" fn cxx_set_heartbeats(count: u64) {
    set_heartbeats(count)
}

pub fn add_heartbeats(count: u64) {
    TLS.with(|t| t.heartbeat.set(t.heartbeat.get().wrapping_add(count)));
}

#[cfg(feature = "runtime")]
#[abi]
pub extern "C-unwind" fn lean_inc_heartbeat() {
    add_heartbeats(1);
}

/// Adds `n` heartbeats at once (for code that charges the heartbeats of allocations it elides).
#[cfg(feature = "runtime")]
#[abi]
pub extern "C-unwind" fn lean_add_heartbeats(n: u64) {
    add_heartbeats(n);
}

// ---------------------------------------------------------------------------------------------
// Segments and pages

#[inline(always)]
unsafe fn segment_of(p: *mut u8) -> *mut Segment {
    (p as usize & !(SEG_SIZE - 1)) as *mut Segment
}

#[inline(always)]
unsafe fn page_of(seg: *mut Segment, p: *mut u8) -> *mut Page {
    // SAFETY: I1: `p` lies in segment `seg` (the caller's contract), so its page index is below
    // `PAGES_PER_SEG`.
    unsafe { &raw mut (*seg).pages[(p as usize - seg as usize) >> PAGE_SHIFT] }
}

/// Segments that the system gave with others and that no heap has had yet, by whether they get huge pages: where the first one lies, and in the bits that
/// are 0 in that how many there are, one behind the other.
#[cfg(unix)]
static SPARE: [AtomicUsize; 2] = [const { AtomicUsize::new(0) }; 2];

/// A segment, zeros, that nobody has had yet, with huge pages if it's `huge` ([`huge_pages_for`]).
///
/// What lies beside each other and is alike from the start is one mapping to Linux, which allows a process only so many (spec 010 FR93: a `lake build`
/// had 10,000 for its segments). So the system is asked for up to [`TOGETHER`] at a time, the more the process has.
#[cfg(unix)]
unsafe fn os_alloc_segment(huge: bool) -> *mut Segment {
    const TOGETHER: usize = 16;
    static GIVEN: AtomicUsize = AtomicUsize::new(0);
    use Ordering::Relaxed;
    let spare = &SPARE[usize::from(huge)];
    let left = |spare: usize| spare % SEG_SIZE;
    let next = |spare: usize| (left(spare) > 0).then(|| spare + SEG_SIZE - 1);
    if let Ok(first) = spare.try_update(Relaxed, Relaxed, next) {
        return (first - left(first)) as *mut Segment;
    }
    let many = (GIVEN.load(Relaxed) / 8).clamp(1, TOGETHER);
    // (where there's no room for so many there may be for one)
    let given = os_segments(many).or_else(|_| os_segments(1).map(|(at, _)| (at, 1)));
    let (first, n) = given.unwrap_or_else(|error| out_of_memory(2 * SEG_SIZE, error));
    GIVEN.fetch_add(n, Relaxed);
    // SAFETY: new segments, this thread's alone until the others are spare.
    unsafe {
        huge_pages_for(huge, first as *mut Segment, n);
        if n > 1 {
            let others = first + SEG_SIZE;
            let is_none = |spare: usize| (left(spare) == 0).then_some(others + n - 1);
            // (another thread has put some there meanwhile)
            if spare.try_update(Relaxed, Relaxed, is_none).is_err() {
                libc::munmap(others as *mut libc::c_void, (n - 1) * SEG_SIZE);
            }
        }
    }
    first as *mut Segment
}

/// `n` new segments beside each other, and how many: where the first one lies, or the system's error.
#[cfg(unix)]
fn os_segments(n: usize) -> Result<(usize, usize), i32> {
    // SAFETY: a fresh private anonymous mapping of a segment more, trimmed to its aligned
    // segments: the `munmap`s release only the unaligned head and tail of that mapping.
    unsafe {
        let size = (n + 1) * SEG_SIZE;
        // No address hint (unlike mimalloc's 2-6 TiB hint area): the kernel's top-down
        // placement puts segments below `mmap_base`, near the top of the address space and above
        // the window [0, 0x7f00_0000_0000) where Lean's compactor puts .olean regions (base =
        // hash(module) % 0x7f00_0000_0000), so imported regions map at their base addresses.
        let p = libc::mmap(
            null_mut(),
            size,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
            -1,
            0,
        );
        if p == libc::MAP_FAILED {
            return Err(last_error());
        }
        let start = p as usize;
        let aligned = (start + SEG_SIZE - 1) & !(SEG_SIZE - 1);
        if aligned > start {
            libc::munmap(p, aligned - start);
        }
        let end = aligned + n * SEG_SIZE;
        let tail = start + size - end;
        if tail > 0 {
            libc::munmap(end as *mut libc::c_void, tail);
        }
        Ok((aligned, n))
    }
}

#[cfg(windows)]
unsafe fn os_alloc_segment(_huge: bool) -> *mut Segment {
    use windows_sys::Win32::System::Memory::{
        MEM_COMMIT, MEM_RELEASE, MEM_RESERVE, PAGE_READWRITE, VirtualAlloc, VirtualFree,
    };
    // SAFETY: Windows cannot partially unmap a `VirtualAlloc` region, so we probe a 2x reservation
    // to locate a free `SEG_SIZE`-aligned range, release the probe, and reserve+commit the exact
    // aligned segment (looping if another thread raced into the slot).
    unsafe {
        let p = VirtualAlloc(
            null_mut(),
            SEG_SIZE,
            MEM_RESERVE | MEM_COMMIT,
            PAGE_READWRITE,
        );
        if p.is_null() {
            out_of_memory(SEG_SIZE, last_error());
        }
        if (p as usize) & (SEG_SIZE - 1) == 0 {
            return p as *mut Segment;
        }
        VirtualFree(p, 0, MEM_RELEASE);
        for _ in 0..64 {
            let probe = VirtualAlloc(null_mut(), 2 * SEG_SIZE, MEM_RESERVE, PAGE_READWRITE);
            if probe.is_null() {
                out_of_memory(2 * SEG_SIZE, last_error());
            }
            let aligned = ((probe as usize) + SEG_SIZE - 1) & !(SEG_SIZE - 1);
            VirtualFree(probe, 0, MEM_RELEASE);
            let seg = VirtualAlloc(
                aligned as *mut core::ffi::c_void,
                SEG_SIZE,
                MEM_RESERVE | MEM_COMMIT,
                PAGE_READWRITE,
            );
            if !seg.is_null() {
                return seg as *mut Segment;
            }
        }
        out_of_memory(SEG_SIZE, last_error())
    }
}

/// spec 010 FR55: how many segments a heap holds before the next ones it takes are backed by
/// transparent huge pages (2: 8 MiB). With 4, a cold in-process Mathlib cone faulted 55% more
/// pages and took 2% more CPU time (its worker heaps' hot pages on 4 KiB pages); with 2, its CPU
/// time stayed as it was.
pub const HUGE_AFTER_SEGMENTS: usize = 2;

/// spec 010 FR55: asks for transparent huge pages on `seg` (one fault per 2 MiB, fewer TLB misses)
/// when its heap already holds [`HUGE_AFTER_SEGMENTS`] segments (`huge`), and for none otherwise: a huge
/// page makes its whole 2 MiB resident at its first touch, so a small heap's partly carved pages
/// and free pages cost their whole ranges. A parallel build's ~170 worker heaps hold 2 to 3
/// segments each, whose untouched page tails were resident (lake-parallel: 565 MiB "untouched"
/// in assigned pages, and 447 MiB of free pages); a heap that grows past 8 MiB (an elaboration's
/// main heap) gets huge pages for the rest, as before. A segment taken from the pool is advised
/// again for its new heap. (`n` segments beside each other, alike.)
unsafe fn huge_pages_for(huge: bool, seg: *mut Segment, n: usize) {
    #[cfg(target_os = "linux")]
    // SAFETY: `seg` is the first of `n` whole mapped segments (I1); advice only changes how the kernel backs them.
    unsafe {
        let advice = if huge {
            libc::MADV_HUGEPAGE
        } else {
            libc::MADV_NOHUGEPAGE
        };
        libc::madvise(seg as *mut libc::c_void, n * SEG_SIZE, advice);
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (huge, seg, n);
}

unsafe fn new_segment(heap: *mut Heap) -> *mut Segment {
    // SAFETY: I1, I2: an empty segment of the pool (every page free, on its free page list, no
    // heap's: `sweep_heap` put it there under the pool's lock) or a fresh zeroed one, for `heap`,
    // this thread's: its header and page headers are set before the segment goes on the heap's
    // list.
    unsafe {
        let huge = (*heap).seg_count >= HUGE_AFTER_SEGMENTS;
        let pooled = POOL.take();
        if !pooled.is_null() {
            huge_pages_for(huge, pooled, 1);
            (*pooled).owner.store((*heap).tid, Ordering::SeqCst);
            // under the registry's lock, which the census reads `heap` under
            {
                let _registry = SEGMENTS.lock();
                (*pooled).heap = heap;
            }
            (*pooled).in_free_list = true;
            (*pooled).next_free_seg = (*heap).segs_with_free;
            (*heap).segs_with_free = pooled;
            (*pooled).heap_next = (*heap).segments;
            (*heap).segments = pooled;
            (*heap).seg_count += 1;
            return pooled;
        }
        let seg = os_alloc_segment(huge);
        // mmap'd memory is zeroed: all page fields start null/0/false. Its owner and heap are
        // written before the registry publishes it (the census reads `heap` under its lock).
        (*seg).owner = AtomicUsize::new((*heap).tid);
        (*seg).heap = heap;
        register_segment(seg as usize);
        let mut free = null_mut();
        for i in (0..PAGES_PER_SEG).rev() {
            let pg = &raw mut (*seg).pages[i];
            (*pg).start = if i == 0 {
                (seg as *mut u8).add(SEG_HEADER)
            } else {
                (seg as *mut u8).add(i * PAGE_SIZE)
            };
            // never touched: nothing of it is resident to give back
            (*pg).purged = true;
            (*pg).next = free;
            free = pg;
        }
        (*seg).free_pages = free;
        (*seg).in_free_list = true;
        (*seg).next_free_seg = (*heap).segs_with_free;
        (*heap).segs_with_free = seg;
        (*seg).heap_next = (*heap).segments;
        (*heap).segments = seg;
        (*heap).seg_count += 1;
        seg
    }
}

/// Takes an unassigned page from the heap and prepares it for `bin`.
unsafe fn alloc_page(heap: *mut Heap, bin: usize) -> *mut Page {
    // SAFETY: I1, I2: `heap` is this thread's, and so are its segments and their free pages; the
    // page's blocks end within its 64 KiB (the first page starts after the segment header).
    unsafe {
        let mut seg = (*heap).segs_with_free;
        while !seg.is_null() && (*seg).free_pages.is_null() {
            (*seg).in_free_list = false;
            seg = (*seg).next_free_seg;
            (*heap).segs_with_free = seg;
        }
        if seg.is_null() && (*heap).grown_since_sweep >= ((*heap).seg_count / 8).max(1) {
            // spec 010 FR16: before taking another segment, what the heap's pages got back (blocks
            // freed by other threads, which only its owner collects); a heap that grows sweeps
            // once per eighth of its size, so sweeping stays a constant cost per segment. A
            // growing heap keeps its free pages' memory: it is about to use them.
            sweep_heap(heap, Purge::No);
            seg = (*heap).segs_with_free;
        }
        if seg.is_null() {
            seg = new_segment(heap);
            (*heap).grown_since_sweep += 1;
            (*heap).grown_since_declaration += 1;
        }
        let pg = (*seg).free_pages;
        (*seg).free_pages = (*pg).next;
        let bsize = bin_size(bin);
        let page_end = (seg as *mut u8)
            .add(((((*pg).start as usize - seg as usize) >> PAGE_SHIFT) + 1) * PAGE_SIZE);
        let n = (page_end as usize - (*pg).start as usize) / bsize;
        (*pg).free = null_mut();
        (*pg).used = 0;
        // fits: a block of at most `MEDIUM_MAX` bytes
        (*pg).block_size = bsize as u32;
        (*pg).bump = (*pg).start;
        (*pg).end = (*pg).start.add(n * bsize);
        (*pg).bin = bin as u16;
        (*pg).in_full = false;
        (*pg).assigned = true;
        if (*pg).purged && (*seg).gave_back || (*pg).rest_purged {
            take_back((*pg).start as usize, page_end as usize);
        }
        ((*pg).purged, (*pg).rest_purged) = (false, false);
        ((*pg).seen, (*pg).settled) = (0, false);
        (*pg).next = null_mut();
        (*pg).prev = null_mut();
        pg
    }
}

/// Returns an empty page to its segment.
unsafe fn free_page(heap: *mut Heap, pg: *mut Page) {
    // SAFETY: I2: an empty page of this thread's heap goes back to its segment's free list.
    unsafe {
        let seg = segment_of(pg as *mut u8);
        (*pg).assigned = false;
        (*pg).since = now_ms();
        // its remote list (blocks of the page, now free with it) and flags: no thread holds a block
        (*pg).thread_free.store(0, Ordering::Relaxed);
        (*pg).used = 0;
        (*pg).free = null_mut();
        (*pg).bump = null_mut();
        (*pg).end = null_mut();
        (*pg).next = (*seg).free_pages;
        (*seg).free_pages = pg;
        if !(*seg).in_free_list {
            (*seg).in_free_list = true;
            (*seg).next_free_seg = (*heap).segs_with_free;
            (*heap).segs_with_free = seg;
        }
    }
}

unsafe fn queue_push_front(heap: *mut Heap, pg: *mut Page) {
    // SAFETY: I2: `heap` is this thread's and `pg` one of its pages; queue links are owner-only.
    unsafe {
        let bin = (*pg).bin as usize;
        let head = (*heap).direct[bin];
        (*pg).prev = null_mut();
        if head == empty_page() {
            (*pg).next = null_mut();
            (*heap).tail[bin] = pg;
        } else {
            (*pg).next = head;
            (*head).prev = pg;
        }
        (*heap).direct[bin] = pg;
    }
}

unsafe fn queue_push_back(heap: *mut Heap, pg: *mut Page) {
    // SAFETY: as `queue_push_front`.
    unsafe {
        let bin = (*pg).bin as usize;
        let tail = (*heap).tail[bin];
        (*pg).next = null_mut();
        (*pg).prev = tail;
        if tail.is_null() {
            (*heap).direct[bin] = pg;
        } else {
            (*tail).next = pg;
        }
        (*heap).tail[bin] = pg;
    }
}

unsafe fn queue_remove(heap: *mut Heap, pg: *mut Page) {
    // SAFETY: as `queue_push_front`; `pg` is in its bin's queue.
    unsafe {
        let bin = (*pg).bin as usize;
        if (*pg).prev.is_null() {
            (*heap).direct[bin] = if (*pg).next.is_null() {
                empty_page()
            } else {
                (*pg).next
            };
        } else {
            (*(*pg).prev).next = (*pg).next;
        }
        if (*pg).next.is_null() {
            (*heap).tail[bin] = (*pg).prev;
        } else {
            (*(*pg).next).prev = (*pg).prev;
        }
        (*pg).next = null_mut();
        (*pg).prev = null_mut();
    }
}

/// The blocks other threads freed into `pg`, made its local free list, whole (head and count, no
/// walk): called with the local list empty. The flags stay as they are. Whether there were any.
unsafe fn take_remote(pg: *mut Page) -> bool {
    // SAFETY: I2, I4: the owner takes the whole remote list with one atomic AND, keeping the flags
    // (its Acquire pairs with the freeing threads' Release compare-and-swap); every block on it is
    // a block of this page, linked by the threads that pushed it.
    unsafe {
        debug_assert!((*pg).free.is_null());
        if tf_count((*pg).thread_free.load(Ordering::Relaxed)) == 0 {
            return false;
        }
        let w = (*pg).thread_free.fetch_and(TF_FLAGS, Ordering::Acquire);
        let n = tf_count(w);
        if n == 0 {
            return false;
        }
        (*pg).free = tf_head(pg, w);
        (*pg).used -= n;
        true
    }
}

/// Carves up to a batch of never-used blocks into the free list.
#[inline(always)]
unsafe fn extend_free(pg: *mut Page) -> bool {
    // SAFETY: I2, I4: the owner carves blocks out of the page's never-used range `[bump, end)`.
    unsafe {
        if (*pg).bump >= (*pg).end {
            return false;
        }
        if (*pg).rest_purged {
            take_back((*pg).bump as usize, page_base(pg) + PAGE_SIZE);
            (*pg).rest_purged = false;
        }
        let bsize = (*pg).block_size as usize;
        let n = ((*pg).end as usize - (*pg).bump as usize) / bsize;
        let n = n.min((4096 / bsize).max(1));
        let mut list = null_mut::<Block>();
        let base = (*pg).bump;
        for i in (0..n).rev() {
            let b = base.add(i * bsize) as *mut Block;
            (*b).next = list;
            list = b;
        }
        (*pg).bump = base.add(n * bsize);
        (*pg).free = list;
        true
    }
}

/// Puts the pages that other threads freed into while full (and claimed, [`TF_CLAIMED`]) back
/// into their bin queues, their remote lists with them (taken when the queue reaches them).
unsafe fn drain_remote_pages(heap: *mut Heap) {
    // SAFETY: I2: the owner takes its heap's whole remote page stack with one swap; every page on
    // it belongs to this heap, full and claimed (in no queue), its link read before the claim ends.
    unsafe {
        let mut pg = (*heap).remote_pages.swap(null_mut(), Ordering::AcqRel);
        while !pg.is_null() {
            let next = (*pg).remote_next;
            (*pg).thread_free.fetch_and(!TF_FLAGS, Ordering::AcqRel);
            (*pg).in_full = false;
            queue_push_back(heap, pg);
            pg = next;
        }
    }
}

/// Whom a block is for: in [`persistent`], Lean's objects come from elsewhere than Rust's blocks.
#[derive(Clone, Copy)]
enum For {
    Objects,
    Rust,
}

impl For {
    /// The heap that the calling thread takes it from.
    #[inline(always)]
    fn heap(self) -> *mut Heap {
        TLS.with(|t| match self {
            For::Objects => t.objects.get(),
            For::Rust => t.heap.get(),
        })
    }
}

#[inline(never)]
unsafe fn alloc_slow(bin: usize, whose: For) -> *mut u8 {
    // SAFETY: I3: the thread's heap is a real one after `init_heap`; I2: the pages of its queues
    // are its own.
    unsafe {
        let mut heap = whose.heap();
        if (*heap).persistent {
            return next_persistent(bin);
        }
        if heap == empty_heap() {
            heap = init_heap();
        }
        if !(*heap).remote_pages.load(Ordering::Relaxed).is_null() {
            drain_remote_pages(heap);
        }
        loop {
            let pg = (*heap).direct[bin];
            if pg == empty_page() {
                break;
            }
            if !(*pg).free.is_null() {
                return pop(pg);
            }
            if !take_remote(pg) {
                extend_free(pg);
            }
            if !(*pg).free.is_null() {
                return pop(pg);
            }
            // The page is full: it leaves the queue until a block is freed into it, marked so
            // ([`TF_FULL`]) only while its remote list is empty: the next remote free claims it.
            queue_remove(heap, pg);
            let w = (*pg).thread_free.load(Ordering::Relaxed);
            if tf_count(w) == 0
                && (*pg)
                    .thread_free
                    .compare_exchange(w, w | TF_FULL, Ordering::AcqRel, Ordering::Relaxed)
                    .is_ok()
            {
                (*pg).in_full = true;
            } else {
                // A remote free raced with marking the page full.
                queue_push_front(heap, pg);
            }
        }
        let pg = alloc_page(heap, bin);
        extend_free(pg);
        queue_push_front(heap, pg);
        pop(pg)
    }
}

#[inline(always)]
unsafe fn pop(pg: *mut Page) -> *mut u8 {
    // SAFETY: I2, I4: `pg` is this thread's, with a non-empty free list (the caller checked).
    unsafe {
        let b = (*pg).free;
        (*pg).free = (*b).next;
        (*pg).used += 1;
        b as *mut u8
    }
}

#[inline(always)]
unsafe fn alloc_block(sz: usize, whose: For) -> *mut u8 {
    // SAFETY: as `alloc_block_now`.
    let p = unsafe { alloc_block_now(sz, whose) };
    #[cfg(feature = "memcheck")]
    crate::memcheck::on_alloc(p);
    p
}

#[inline(always)]
unsafe fn alloc_block_now(sz: usize, whose: For) -> *mut u8 {
    let bin = bin_of(sz);
    // SAFETY: I3: the queue head of the thread's heap is one of its pages or `EMPTY_PAGE`, whose
    // null free list sends the allocation to `alloc_slow`; I2, I4: the owner pops a free block.
    unsafe {
        let pg = (*whose.heap()).direct[bin];
        let b = (*pg).free;
        if !b.is_null() {
            (*pg).free = (*b).next;
            (*pg).used += 1;
            return b as *mut u8;
        }
        alloc_slow(bin, whose)
    }
}

/// Frees the block `p`; with `memcheck`, poisons and quarantines it instead (it is freed later).
#[inline(always)]
unsafe fn free_block(p: *mut u8) {
    // SAFETY: I5: `p` is a block of this allocator, so (I1) its page header gives its size.
    unsafe {
        #[cfg(feature = "memcheck")]
        {
            let size = (*page_of(segment_of(p), p)).block_size as usize;
            if crate::memcheck::on_free(p, size, crate::memcheck::Kind::Block, free_now) {
                return;
            }
        }
        free_block_now(p)
    }
}

/// Gives a block leaving `memcheck`'s quarantine back.
#[cfg(feature = "memcheck")]
unsafe fn free_now(p: *mut u8, kind: crate::memcheck::Kind) {
    // SAFETY: a block leaving the quarantine goes back to the allocator `on_free` recorded.
    unsafe {
        match kind {
            crate::memcheck::Kind::Block => free_block_now(p),
            crate::memcheck::Kind::Malloc => libc::free(p as *mut libc::c_void),
        }
    }
}

/// The blocks of more than [`MEDIUM_MAX`] bytes that aren't the C library's.
static SHARED: shared::Shared = shared::Shared::new();

/// spec 010 FR131: whether a block of `size` bytes aligned to `align` is one of [`SHARED`]'s. (With `memcheck` none is: its quarantine keeps blocks of the C library's.)
#[inline(always)]
const fn is_shared(size: usize, align: usize) -> bool {
    size > MEDIUM_MAX
        && size <= shared::MOST
        && align <= shared::LINE
        && cfg!(not(feature = "memcheck"))
}

/// A block of `size` bytes of [`SHARED`]'s, and zeros if it's to be `zeros`. (Its segments get no large pages: a block rarely fills its units, and what's behind it has no memory then, unless an earlier one has written there.)
fn take_shared(size: usize, zeros: bool) -> *mut u8 {
    SHARED.take(size, zeros, || {
        // SAFETY: a fresh segment for the blocks that all threads share.
        let seg = unsafe { os_alloc_segment(false) as usize };
        note_segment(seg);
        seg
    })
}

/// Frees a block of `size` bytes from the C library's allocator; with `memcheck`, poisons and
/// quarantines it instead.
#[inline(always)]
unsafe fn free_of_c(p: *mut u8, size: usize) {
    // SAFETY: I5: `p` is a block of `size` bytes from the C library's allocator.
    unsafe {
        #[cfg(feature = "memcheck")]
        if size >= 8 && crate::memcheck::on_free(p, size, crate::memcheck::Kind::Malloc, free_now) {
            return;
        }
        large_blocks::goes(p, size);
        libc::free(p as *mut libc::c_void)
    }
}

#[inline(always)]
unsafe fn free_block_now(p: *mut u8) {
    // SAFETY: I1, I5: `p`'s segment and page headers; I2: the owner pushes the block onto the
    // page's local list, any other thread onto its atomic list.
    unsafe {
        let seg = segment_of(p);
        let pg = page_of(seg, p);
        let b = p as *mut Block;
        if (*seg).owner.load(Ordering::Relaxed) == thread_id() {
            (*b).next = (*pg).free;
            (*pg).free = b;
            (*pg).used -= 1;
            if (*pg).used == 0 || (*pg).in_full {
                free_local_slow(seg, pg);
            }
        } else {
            free_remote(seg, pg, b);
        }
    }
}

#[inline(never)]
unsafe fn free_local_slow(seg: *mut Segment, pg: *mut Page) {
    // SAFETY: I2: this thread owns the segment (the caller checked), so its heap's queues and the
    // page's owner fields are its own.
    unsafe {
        let heap = (*seg).heap;
        if (*pg).in_full {
            // back to its queue, unless a remote free claimed it meanwhile: the stack's drain then
            // puts it back
            let old = (*pg).thread_free.fetch_and(!TF_FULL, Ordering::AcqRel);
            if old & TF_CLAIMED == 0 {
                (*pg).in_full = false;
                queue_push_back(heap, pg);
            }
        }
        // every block back here (a block on the remote list still counts as used): the page is
        // no thread's to touch, unless one claimed it
        if (*pg).used == 0
            && !(*pg).in_full
            && (*heap).direct[(*pg).bin as usize] != pg
            && (*pg).thread_free.load(Ordering::Acquire) & TF_CLAIMED == 0
        {
            queue_remove(heap, pg);
            free_page(heap, pg);
        }
    }
}

#[inline(never)]
unsafe fn free_remote(seg: *mut Segment, pg: *mut Page, b: *mut Block) {
    // SAFETY: I2: a thread other than the owner pushes its block onto the page's remote list with
    // one compare-and-swap (Release: the block's link before the push), and touches the page after
    // it only when that compare-and-swap claimed the full page (`TF_CLAIMED`): its owner then frees
    // it, marks it full or queues it no more until it took it off the heap's remote page stack.
    // I3: the segment's heap stays live (and is the page's: a segment with an assigned page stays
    // its heap's). A segment of persistent objects is no thread's, and has no pages; and one of everybody's is no heap's, either.
    unsafe {
        if (*seg).heap.is_null() {
            return SHARED.free(b.cast());
        }
        if (*seg).heap == persistent_heap() {
            // (what died in `persistent`: nothing uses its memory again, and it counts as persistent for whoever closes it)
            (b as *mut i32).write(0);
            return;
        }
        let off = (b as usize - page_base(pg)) >> 3;
        let mut w = (*pg).thread_free.load(Ordering::Relaxed);
        let claim = loop {
            (*b).next = tf_head(pg, w);
            let claim = w & TF_FLAGS == TF_FULL;
            let new = (off << TF_OFF_SHIFT)
                | (((tf_count(w) + 1) as usize) << TF_COUNT_SHIFT)
                | (w & TF_FLAGS)
                | if claim { TF_CLAIMED } else { 0 };
            match (*pg).thread_free.compare_exchange_weak(
                w,
                new,
                Ordering::AcqRel,
                Ordering::Relaxed,
            ) {
                Ok(_) => break claim,
                Err(x) => w = x,
            }
        };
        if claim {
            let heap = (*seg).heap;
            let mut h = (*heap).remote_pages.load(Ordering::Relaxed);
            loop {
                (*pg).remote_next = h;
                match (*heap).remote_pages.compare_exchange_weak(
                    h,
                    pg,
                    Ordering::AcqRel,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => break,
                    Err(x) => h = x,
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Heaps

/// A lock around one word that never allocates. std's `Mutex` boxes a pthread mutex when first
/// locked on Darwin, and from this allocator (Rust's global allocator in slean's binaries) that
/// allocation came back here and locked the same `Mutex` again, until the stack overflowed before
/// `main` (spec 035 FR7). The critical sections are a few loads and stores, or one segment walk.
pub(crate) struct WordLock {
    locked: AtomicBool,
    word: AtomicUsize,
}

impl WordLock {
    pub(crate) const fn new(word: usize) -> WordLock {
        WordLock {
            locked: AtomicBool::new(false),
            word: AtomicUsize::new(word),
        }
    }

    pub(crate) fn lock(&self) -> WordGuard<'_> {
        LOCKS_HERE.with(|n| n.set(n.get() + 1));
        let mut spinning = slean_base::sync::Spinning::new();
        // spec 010 FR69: the swap is tried only when the lock reads free
        while self.locked.load(Ordering::Relaxed)
            || self
                .locked
                .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
                .is_err()
        {
            spinning.pause();
        }
        WordGuard(self)
    }
}

pub(crate) struct WordGuard<'a>(&'a WordLock);

impl WordGuard<'_> {
    fn get(&self) -> usize {
        self.0.word.load(Ordering::Relaxed)
    }

    fn set(&mut self, word: usize) {
        self.0.word.store(word, Ordering::Relaxed);
    }
}

impl Drop for WordGuard<'_> {
    fn drop(&mut self) {
        self.0.locked.store(false, Ordering::Release);
        LOCKS_HERE.with(|n| n.set(n.get() - 1));
    }
}

thread_local! {
    /// How many [`WordLock`]s this thread holds, or is about to.
    static LOCKS_HERE: Cell<u32> = const { Cell::new(0) };
    /// [`BIG`]'s lock, while this thread forks the process. (It's there as long as the thread, which may fork as it ends.)
    static HAS_BIG: Cell<Option<ManuallyDrop<Big>>> = const { Cell::new(None) };
}

/// The heap's locks around one word, in the order that [`before_a_fork`] says.
fn word_locks() -> impl Iterator<Item = &'static WordLock> {
    let its_own = [&REGIONS, &SEGMENTS, &POOL.newest];
    crate::heap_sites::locks().chain(&ABANDONED).chain(its_own)
}

/// spec 010 FR126: the heap stays as it is until [`after_a_fork`], but for each thread's own, for which there's no lock.
///
/// Who has [`BIG`]'s lock may take memory and give some back, and so may who has one of the memory checker's: these come first, and he may ask for each of the others then. Of the others nobody has two at once but
/// [`heap_stats`], [`SEGMENTS`]' and then [`POOL`]'s.
pub(crate) fn before_a_fork() {
    HAS_BIG.set(Some(ManuallyDrop::new(big())));
    #[cfg(feature = "memcheck")]
    crate::memcheck::before_a_fork();
    word_locks().for_each(|its| core::mem::forget(its.lock()));
}

/// In both processes, by the thread that forked.
pub(crate) fn after_a_fork() {
    word_locks().for_each(|its| drop(WordGuard(its)));
    #[cfg(feature = "memcheck")]
    crate::memcheck::after_a_fork();
    drop(HAS_BIG.take().map(ManuallyDrop::into_inner));
}

/// spec 044 FR10: whether this thread may hold one of the allocator's locks, which every thread comes
/// for: one that stops for good then ([`crate::stop`]) would stop them all. For a signal handler
/// too.
pub fn locked_here() -> bool {
    LOCKS_HERE.try_with(Cell::get).unwrap_or(0) != 0
}

/// Runs `f`, which takes a lock that every thread that allocates comes for, as [`locked_here`] says.
#[cfg(feature = "memcheck")]
pub(crate) fn locking<R>(f: impl FnOnce() -> R) -> R {
    let count = |by: fn(u32) -> u32| LOCKS_HERE.try_with(|n| n.set(by(n.get())));
    let _ = count(|n| n + 1);
    let r = f();
    let _ = count(|n| n - 1);
    r
}

/// The heaps of threads that have ended: the first ones, and those for what stays as long as the process.
static ABANDONED: [WordLock; 2] = [const { WordLock::new(0) }; 2];

/// A heap for the calling thread: an abandoned one of the same kind adopted, its segments retagged with this thread's id and what other
/// threads freed into it since collected, else a fresh one from the C library.
///
/// # Safety
/// The caller installs the heap as this thread's before anything else does.
unsafe fn new_heap() -> *mut Heap {
    // SAFETY: I3: a heap adopted under its list's lock (no other thread can take it), or a fresh
    // heap fully written before it is returned.
    unsafe {
        let tid = thread_id();
        let is_the_second = TLS.with(|t| t.is_for_the_process.get());
        let adopted = {
            let mut head = ABANDONED[usize::from(is_the_second)].lock();
            let h = head.get() as *mut Heap;
            if !h.is_null() {
                head.set((*h).abandoned_next as usize);
            }
            h
        };
        if adopted.is_null() {
            // from the C library: this allocator can be Rust's global allocator
            let h = libc::malloc(core::mem::size_of::<Heap>()) as *mut Heap;
            if h.is_null() {
                out_of_memory(core::mem::size_of::<Heap>(), last_error());
            }
            h.write(Heap {
                is_the_second,
                ..heap_without_pages(tid, now_ms())
            });
            return h;
        }
        (*adopted).tid = tid;
        (*adopted).before = null_mut();
        for_each_segment(adopted, |seg| (*seg).owner.store(tid, Ordering::SeqCst));
        // what other threads freed into it since it was abandoned (its free pages' memory stays:
        // this thread is about to allocate)
        sweep_heap(adopted, Purge::No);
        adopted
    }
}

/// spec 010 FR64: runs `f` with the Lean objects that the calling thread makes lying one behind the other in memory that has
/// nothing else, for the objects that are never freed (an import's, which `pack_read` builds persistent): so they do not
/// stay behind on the pages of objects that die (the object allocator's free blocks in pages that also hold live ones grew
/// 7 MiB a module over an in-process build of FLT, perf-snapshot's census), and once they are persistent nothing writes
/// there, so that [`close`] can make it read-only. Rust's own blocks, which are freed, come from the thread's heap as ever.
/// An object that dies in `f` leaves its memory unused. A call inside another just runs `f`.
///
/// All that `f` made and that's left is persistent by its end: it's read-only from then on, or a little later ([`crate::making`]).
///
/// They are made of `of`, and refer to nothing else but what's made of that.
///
/// In a `memcheck` build they are objects as any other, which it checks.
pub fn persistent<R>(of: crate::making::Of, f: impl FnOnce() -> R) -> R {
    crate::making::makes(of, || objects_from(!cfg!(feature = "memcheck"), f))
}

/// Whether the objects that the calling thread makes now are [`persistent`]'s: closed once that's over. (In a `memcheck` build nobody closes any, and it says so of all.)
#[inline(always)]
pub fn is_persistent_here() -> bool {
    // SAFETY: I3: the thread's heap, its region's or a static one.
    cfg!(feature = "memcheck") || unsafe { (*For::Objects.heap()).persistent }
}

/// Runs `f`, in [`persistent`] too, with the calling thread's objects coming from its own heap: for one that's written later.
pub fn not_persistent<R>(f: impl FnOnce() -> R) -> R {
    objects_from(false, f)
}

/// The calling thread's blocks come from now on from where what stays as long as the process lies (`is`), or from its heap for all else; and whether they did
/// until now ([`slean_base::mem::ForTheProcess`]).
#[cfg(feature = "runtime")]
pub(crate) fn for_the_process(is: Option<bool>) -> bool {
    // (a thread that ends may ask still)
    let of = |t: &Tls| {
        let was = t.is_for_the_process.get();
        if let Some(is) = is.filter(|is| *is != was) {
            t.is_for_the_process.set(is);
            let heap = t.heap.get();
            t.heap.set(t.other.replace(heap));
            // (else its objects go to a region just now: [`persistent`])
            if t.objects.get() == heap {
                t.objects.set(t.heap.get());
            }
        }
        was
    };
    TLS.try_with(of).unwrap_or(false)
}

/// The calling thread's heap, made if it has none yet.
fn own_heap() -> *mut Heap {
    match TLS.with(|t| t.heap.get()) {
        // SAFETY: the thread has no heap yet.
        h if h == empty_heap() => unsafe { init_heap() },
        h => h,
    }
}

/// Runs `f` with the calling thread's objects coming from where `persistent` says, and from where they came before once `f`
/// returns or unwinds.
fn objects_from<R>(persistent: bool, f: impl FnOnce() -> R) -> R {
    /// (which of the two: the region may be another by then)
    struct Back(bool);
    impl Drop for Back {
        fn drop(&mut self) {
            let _ = TLS.try_with(|t| t.objects.set(t.objects_in(self.0)));
        }
    }
    own_heap();
    let _back = TLS.with(|t| {
        // SAFETY: I3: the thread's heap, its region's or a static one.
        let was = unsafe { (*t.objects.get()).persistent };
        t.objects.set(t.objects_in(persistent));
        Back(was)
    });
    f()
}

impl Tls {
    /// What the thread takes its objects from, in [`persistent`] or not.
    fn objects_in(&self, persistent: bool) -> *mut Heap {
        let region = self.region.get();
        match persistent {
            false => self.heap.get(),
            true if region.is_null() => persistent_heap(),
            // SAFETY: a live region (nothing is read of it).
            true => unsafe { &raw mut (*region).heap },
        }
    }
}

/// A block of `bin` for one of the calling thread's persistent objects: the next of its region. Behind it come more of that
/// size, for [`alloc_small`] to take as it takes any heap's: as many as there were of them since the region was closed last
/// (so what's left of them at the end isn't more than what was used), and at most [`AHEAD`] bytes.
#[inline(never)]
fn next_persistent(bin: usize) -> *mut u8 {
    let size = bin_size(bin);
    let r = with_room(size);
    // SAFETY: the thread's own region, which has room for the block; its blocks lie before the segment's end.
    unsafe {
        let at = (*r).seg.at;
        let mut n = 1;
        if slean_base::env::rechecking() {
            // (then every one comes here)
            MADE.with_borrow_mut(|made| made.push((at, size)));
        } else if bin < PAGES_PER_SEG {
            let pg = &raw mut (*r).seg.pages[bin];
            let room = (r as usize + SEG_SIZE - at) / size;
            n = ((*pg).used as usize).clamp(1, AHEAD / size).min(room);
            let mut list = null_mut::<Block>();
            for i in (1..n).rev() {
                let b = (at + i * size) as *mut Block;
                (*b).next = list;
                list = b;
            }
            (*pg).free = list;
            (*pg).used += 1;
        }
        (*r).seg.at = at + n * size;
        at as *mut u8
    }
}

/// How many bytes of free blocks of one size a thread has at a time for its persistent objects. (What's left of them when it
/// closes its region is lost: an import that builds one module has a dozen sizes.)
const AHEAD: usize = 1024;
const _: () = assert!(bin_size(PAGES_PER_SEG - 1) <= AHEAD);

/// The regions that have room for more, linked by `Segment::next_free_seg`: no thread's.
static REGIONS: WordLock = WordLock::new(0);

/// How many regions there are, the full ones too.
static REGIONS_MADE: AtomicUsize = AtomicUsize::new(0);
/// How many get no huge pages ([`huge_pages_for`]). It's the process's number, not a thread's: a thread ends with what it
/// builds of an import, and the next one goes on in its region.
const HUGE_AFTER_REGIONS: usize = 16;

/// The calling thread's region, or its next one where that has no room for `size` bytes, or it has none.
fn with_room(size: usize) -> *mut Region {
    TLS.with(|t| {
        let mut r = t.region.get();
        // SAFETY: I1: live segments; the thread's own, those that it filled, and one that it takes off the list, which no
        // other thread has. Their headers are writable until they're closed whole.
        unsafe {
            while r.is_null() || size > r as usize + SEG_SIZE - (*r).seg.at {
                if !r.is_null() {
                    (*r).seg.heap_next = t.filled.replace(r as *mut Segment);
                }
                r = {
                    let mut head = REGIONS.lock();
                    let r = head.get() as *mut Region;
                    if !r.is_null() {
                        head.set((*r).seg.next_free_seg as usize);
                    }
                    r
                };
                if r.is_null() {
                    r = new_region();
                }
                t.region.set(r);
                t.objects.set(t.objects_in(true));
            }
        }
        r
    })
}

/// A region without an object yet.
///
/// # Safety
/// The caller takes it as the calling thread's own.
unsafe fn new_region() -> *mut Region {
    // SAFETY: I1: an empty segment of the pool, or a fresh one; its header is written before the registry has it.
    unsafe {
        let pooled = POOL.take();
        let huge = REGIONS_MADE.fetch_add(1, Ordering::Relaxed) >= HUGE_AFTER_REGIONS;
        let seg = match pooled.is_null() {
            true => os_alloc_segment(huge),
            false => {
                huge_pages_for(huge, pooled, 1);
                pooled
            }
        };
        if (*seg).gave_back {
            take_back(seg as usize + SEG_HEADER, seg as usize + SEG_SIZE);
            (*seg).gave_back = false;
        }
        let r = seg as *mut Region;
        let mut heap = heap_without_pages(0, 0);
        heap.persistent = true;
        for (i, pg) in heap.direct.iter_mut().take(PAGES_PER_SEG).enumerate() {
            *pg = &raw mut (*seg).pages[i];
        }
        (&raw mut (*r).heap).write(heap);
        let header = core::mem::size_of::<Region>();
        (*seg).at = (seg as usize + header).next_multiple_of(slean_os::page_size());
        (*seg).open = (*seg).at;
        without_lists(r);
        if pooled.is_null() {
            (*seg).heap = persistent_heap();
            register_segment(seg as usize);
        } else {
            // under the registry's lock, which the census reads `heap` under
            let _registry = SEGMENTS.lock();
            (*seg).heap = persistent_heap();
        }
        r
    }
}

/// Has the lists of free blocks of a region start over: what was on them is never used.
///
/// # Safety
/// The calling thread's own region.
unsafe fn without_lists(r: *mut Region) {
    for i in 0..PAGES_PER_SEG {
        // SAFETY: the caller's contract.
        unsafe {
            let pg = &raw mut (*r).seg.pages[i];
            ((*pg).free, (*pg).used) = (null_mut(), 0);
        }
    }
}

thread_local! {
    /// `SLEAN_DEBUG=recheck`: the persistent objects that the thread made since it last closed them, and their sizes.
    static MADE: core::cell::RefCell<Vec<(usize, usize)>> = const { core::cell::RefCell::new(Vec::new()) };
}

/// spec 003 FR33: makes the objects that the calling thread made in [`persistent`] read-only, for good. Each is persistent by
/// now: nothing writes its count, and nobody frees it. The next ones lie on other pages, so a call costs what's left of
/// one, and nothing where there was none.
///
/// A segment that's full is closed whole, with its header, which nobody writes any more. (Its huge pages stay whole, and
/// it's one mapping with its neighbours.) Where the system refuses, as the process has as many mappings as it may, the
/// memory stays as it is.
pub fn close() {
    #[cfg(feature = "runtime")]
    crate::given::close();
    close_big();
    if slean_base::env::rechecking() {
        for (p, size) in MADE.take() {
            // SAFETY: an object that this thread made and hasn't closed yet, or the memory of one that died.
            let (count, tag) = unsafe { (*(p as *const i32), *((p + 7) as *const u8)) };
            assert!(
                count == 0,
                "an object of {size} bytes that isn't persistent (count {count}, tag {tag}) is about to be closed"
            );
            assert!(
                !matches!(
                    tag,
                    layout::LeanRef | layout::LeanPromise | layout::LeanExternal
                ),
                "an object whose contents change (tag {tag}) is about to be made read-only (spec 003 FR33)"
            );
        }
    }
    TLS.with(|t| {
        // SAFETY: I1: the thread's own segments. The objects are persistent (above), and those that died are nobody's: nothing
        // writes there. The header of the one that isn't full is on pages of its own.
        unsafe {
            let mut filled = t.filled.replace(null_mut());
            while !filled.is_null() {
                let next = (*filled).heap_next;
                slean_os::read_only(filled as *mut u8, SEG_SIZE);
                filled = next;
            }
            let r = t.region.get();
            if !r.is_null() {
                let to = (*r).seg.at.next_multiple_of(slean_os::page_size());
                if to != (*r).seg.open {
                    slean_os::read_only((*r).seg.open as *mut u8, to - (*r).seg.open);
                }
            }
        }
        leave_region(t);
    });
    crate::making::is_done();
}

/// The calling thread's region goes back to the others, whose next objects will lie on other pages than its last. (The
/// segments that it filled stay as they are.)
fn leave_region(t: &Tls) {
    t.filled.set(null_mut());
    let r = t.region.replace(null_mut());
    if r.is_null() {
        return;
    }
    // SAFETY: the thread's own region, whose header is writable; it's nobody's from here on until a thread takes it. (I3:
    // `objects` is a heap.)
    unsafe {
        t.objects.set(t.objects_in((*t.objects.get()).persistent));
        without_lists(r);
        let to = (*r).seg.at.next_multiple_of(slean_os::page_size());
        ((*r).seg.at, (*r).seg.open) = (to, to);
        let mut head = REGIONS.lock();
        (*r).seg.next_free_seg = head.get() as *mut Segment;
        head.set(r as usize);
    }
}

/// Whole pages of their own for objects that are never freed, closed when they're right. Those that nobody closes stay
/// writable.
pub struct Pages {
    start: usize,
    at: usize,
    end: usize,
}

impl Pages {
    /// Pages for objects of `bytes` bytes in all, none for 0.
    pub fn new(bytes: usize) -> Pages {
        let size = slean_os::page_size();
        let len = bytes.next_multiple_of(size);
        let start = match len {
            0 => 0,
            _ => os_pages(len),
        };
        Pages {
            start,
            at: start,
            end: start + len,
        }
    }

    /// The next `sz` bytes, zeroed and aligned to 8, for whichever thread fills them.
    pub fn take(&mut self, sz: usize) -> *mut u8 {
        let at = self.at;
        assert!(sz <= self.end - at, "more objects than there are pages for");
        self.at = (at + sz).next_multiple_of(8).min(self.end);
        at as *mut u8
    }

    /// spec 003 FR33: nothing writes into them from now on ([`close`]).
    pub fn close(self) {
        if self.start != self.end {
            // SAFETY: whole pages of our own; the caller is done with them.
            unsafe { slean_os::read_only(self.start as *mut u8, self.end - self.start) };
        }
    }
}

/// `len` bytes of zeroed pages from the system, a multiple of a page's size and more than 0.
pub(crate) fn os_pages(len: usize) -> usize {
    #[cfg(unix)]
    // SAFETY: a fresh private anonymous mapping.
    unsafe {
        let access = libc::PROT_READ | libc::PROT_WRITE;
        let flags = libc::MAP_PRIVATE | libc::MAP_ANONYMOUS;
        let p = libc::mmap(null_mut(), len, access, flags, -1, 0);
        if p == libc::MAP_FAILED {
            out_of_memory(len, last_error());
        }
        #[cfg(target_os = "linux")]
        if len >= SEG_SIZE {
            libc::madvise(p, len, libc::MADV_HUGEPAGE);
        }
        p as usize
    }
    #[cfg(windows)]
    // SAFETY: fresh private memory.
    unsafe {
        use windows_sys::Win32::System::Memory::{
            MEM_COMMIT, MEM_RESERVE, PAGE_READWRITE, VirtualAlloc,
        };
        let p = VirtualAlloc(null_mut(), len, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
        if p.is_null() {
            out_of_memory(len, last_error());
        }
        p as usize
    }
}

/// Gives the `len` bytes at `p` back, which [`os_pages`] gave.
///
/// # Safety
/// Nobody has an address there any more.
unsafe fn os_free(p: usize, len: usize) {
    #[cfg(unix)]
    // SAFETY: the function's contract: a mapping of our own.
    unsafe {
        libc::munmap(p as *mut libc::c_void, len);
    }
    #[cfg(windows)]
    // SAFETY: as above.
    unsafe {
        use windows_sys::Win32::System::Memory::{MEM_RELEASE, VirtualFree};
        let _ = len;
        VirtualFree(p as *mut core::ffi::c_void, 0, MEM_RELEASE);
    }
}

/// The objects larger than [`MEDIUM_MAX`] that were made in [`persistent`] and aren't closed: each has [`Pages`] of its own.
/// By its address, how many bytes they are and the thread that made it.
static BIG: slean_base::sync::Mutex<std::collections::BTreeMap<usize, (usize, usize)>> =
    slean_base::sync::Mutex::new(std::collections::BTreeMap::new());
/// How many they are.
static BIGS: AtomicUsize = AtomicUsize::new(0);

type Big = slean_base::sync::MutexGuard<'static, std::collections::BTreeMap<usize, (usize, usize)>>;

fn big() -> Big {
    BIG.lock().unwrap_or_else(|e| e.into_inner())
}

/// A large object of `sz` bytes made in [`persistent`].
#[cfg(feature = "runtime")]
fn big_persistent(sz: usize) -> *mut lean_object {
    let pages = Pages::new(sz);
    let its = (pages.end - pages.start, thread_id());
    let mut big = big();
    big.insert(pages.start, its);
    BIGS.store(big.len(), Ordering::Relaxed);
    pages.start as *mut lean_object
}

/// Whether the object at `p` is one of [`BIG`].
#[cfg(feature = "runtime")]
fn is_big(p: usize) -> bool {
    BIGS.load(Ordering::Relaxed) != 0 && big().contains_key(&p)
}

/// Gives the pages of the object at `p` back, if it's one of [`BIG`]: whether it was. (An import that failed.)
#[cfg(feature = "runtime")]
fn free_big(p: usize) -> bool {
    if BIGS.load(Ordering::Relaxed) == 0 {
        return false;
    }
    let mut big = big();
    let Some((len, _)) = big.remove(&p) else {
        return false;
    };
    BIGS.store(big.len(), Ordering::Relaxed);
    drop(big);
    // SAFETY: the object's own pages, which nobody has any more.
    unsafe { os_free(p, len) };
    true
}

/// [`close`] for the calling thread's objects of [`BIG`].
fn close_big() {
    if BIGS.load(Ordering::Relaxed) == 0 {
        return;
    }
    let me = thread_id();
    let mut big = big();
    let mine: Vec<(usize, (usize, usize))> = big.extract_if(.., |_, its| its.1 == me).collect();
    BIGS.store(big.len(), Ordering::Relaxed);
    drop(big);
    // (without the lock: each of these calls waits for others that change the process's memory, and all threads that make or close a large object would wait
    // for this one. Nobody else comes for these objects: they are persistent, so nobody frees them, and this thread alone closes them.)
    for (p, (len, _)) in mine {
        // SAFETY: the object's own pages; it's persistent (`close`'s contract).
        unsafe {
            let count = *(p as *const i32);
            assert!(
                count == 0,
                "an object of {len} bytes with the count {count} is about to be closed"
            );
            slean_os::read_only(p as *mut u8, len);
        }
    }
}

#[cold]
unsafe fn init_heap() -> *mut Heap {
    // SAFETY: I3: a heap adopted under `ABANDONED`'s lock (no other thread can take it), whose
    // segments are retagged with this thread's id, or a fresh heap from the C library, fully
    // written before it is installed in `TLS`.
    unsafe {
        // (before there's any memory of the heap's that somebody could have, and so before anybody has one of its locks)
        crate::forks::are_known();
        let heap = new_heap();
        TLS.with(|t| {
            t.heap.set(heap);
            // (not where they go to a region just now: [`persistent`])
            if t.objects.get() == empty_heap() {
                t.objects.set(heap);
            }
        });
        // The heap is abandoned when the thread exits, after its thread-local destructors.
        #[cfg(unix)]
        {
            let key = heap_key();
            (*heap).before = libc::pthread_getspecific(key) as *mut Heap;
            if libc::pthread_setspecific(key, heap as *const libc::c_void) != 0 {
                internal_panic(b"pthread_setspecific failed");
            }
        }
        #[cfg(windows)]
        if windows_sys::Win32::System::Threading::FlsSetValue(
            heap_key(),
            heap as *const core::ffi::c_void,
        ) == 0
        {
            internal_panic(b"FlsSetValue failed");
        }
        heap
    }
}

/// Every segment mapped, with its heap: a list through the segments themselves (the allocator
/// allocates nothing for its own bookkeeping, as it can be Rust's global allocator), which the
/// census walks ([`heap_stats`]); a heap's own segments are its list (`Heap::segments`).
static SEGMENTS: WordLock = WordLock::new(0);

/// Calls `f` on each segment of `heap`, by the heap's own list (`Heap::segments`: every segment
/// whose `heap` is this one, as `new_segment` and `sweep_heap` keep it), on the thread that owns
/// the heap or is taking it over (abandoning it at its exit, adopting it): no other thread's lock,
/// and only the heap's segments, where the registry holds every heap's.
unsafe fn for_each_segment(heap: *mut Heap, mut f: impl FnMut(*mut Segment)) {
    // SAFETY: I2: the heap's segment list is its owner's, read by the thread that owns it or that
    // alone holds it (off the abandoned list); I1: it links live segments.
    unsafe {
        let mut seg = (*heap).segments;
        while !seg.is_null() {
            let next = (*seg).heap_next;
            f(seg);
            seg = next;
        }
    }
}

/// spec 010 FR16: gives back what the calling thread's heap holds and no longer uses: the blocks
/// other threads freed into it (which only its thread collects, as it allocates), its empty pages,
/// and its empty segments, which any thread's heap takes before mapping new ones. For threads that
/// stay (a worker pool) between bursts of work whose results other threads free: without it, each
/// such thread kept the memory of the heaviest work it had ever done. The memory of its wholly free
/// 2 MiB ranges, of its other free pages and of the pool's segments, free or empty for at least the
/// purge delay ([`purge_delay_ms`]), goes back to the system (spec 010 FR18): a thread calls it when
/// it goes idle. Returns whether free memory younger
/// than that stays, for a later call (an idle worker collects again after the delay). Does nothing
/// on a thread that has not allocated.
pub fn collect() -> bool {
    sweep_own(Purge::Old)
}

/// The calling thread's heaps, those that it has.
fn own_heaps() -> impl Iterator<Item = *mut Heap> {
    let both = TLS.with(|t| [t.heap.get(), t.other.get()]);
    both.into_iter().filter(|&heap| heap != empty_heap())
}

/// Sweeps the calling thread's heaps, if it has any: whether free memory younger than the delay stays.
fn sweep_own(purge: Purge) -> bool {
    own_heaps().fold(false, |pending, heap| {
        // SAFETY: I3: the calling thread's own live heap, which only it sweeps (I2).
        pending | unsafe { sweep_heap(heap, purge) }
    })
}

/// spec 010 FR18: [`collect`], every free page's and empty segment's memory given back now, and what's free of the others (FR129), not
/// only what stayed free past the purge delay: `task::collect_all`'s, between a long-lived
/// process's requests (a language server's file worker between document versions), where what
/// was just freed is not about to be used again. With the delay, a file worker kept 46 MiB of
/// free pages resident across 16 edits of a Mathlib file (frontend's `heap_stats` census).
pub fn collect_all_free() -> bool {
    sweep_own(Purge::All)
}

/// spec 010 FR129: [`collect_all_free`], for a worker of the task manager that hears of a run's end and may be at another one's tasks in a moment: it takes its blocks from the pages that it has
/// just worked on then. So of a page in use it gives back what's free only where the last sweep saw the page as it is now. Returns whether something is left for a later call.
pub fn collect_at_a_runs_end() -> bool {
    sweep_own(Purge::ButWhatIsNew)
}

/// spec 010 FR18: the least time between two sweeps of [`collect_if_due`]. What a busy thread freed goes
/// back, once the purge delay is over, at the first end of a declaration or a task that comes this long
/// after its last sweep: a thread at work on one proof for a minute keeps it for that minute.
const SWEEP_EVERY_MS: u32 = 500;

/// spec 010 FR18: [`collect`], when the calling thread's heap was last swept [`SWEEP_EVERY_MS`]
/// ago or more: for a thread that never goes idle as a worker does. One that waits in a loop
/// (Lake's build monitor, which wakes every update period for a whole build) calls it there; a busy
/// one between two pieces of its work: the frontend after each declaration ([`after_declaration`]),
/// a task manager's worker after each task. Whoever calls it has no allocation and no free of its own
/// half done: that's what the sweep's proof rests on (proofs/AllocPackedProtocol.lean). Without it, such a thread's heap kept what it had freed
/// until it went idle, if ever: Lake's main thread the free pages loading the lakefile left (140 MiB,
/// resident for the whole build of Mathlib's modules), and the threads that elaborate and check a
/// build's modules their peaks' free pages (Mathlib cold, 16 threads: 19.1 GiB on average, 16.1 GiB
/// with it and the single free pages of [`Purge::Old`]).
pub fn collect_if_due(now: Instant) {
    if collect_is_due(now) {
        sweep_own(Purge::Old);
    }
}

/// Whether [`collect_if_due`] would sweep now.
fn collect_is_due(now: Instant) -> bool {
    // SAFETY: I3: the calling thread's own live heaps, which only it sweeps (I2).
    own_heaps().any(|heap| age(unsafe { (*heap).swept_at }, ms_at(now)) >= SWEEP_EVERY_MS)
}

/// spec 010 FR19: gives the free memory of what all threads share back to the system: that of [`SHARED`]'s blocks, and that of the C library's heap, by glibc's
/// `malloc_trim(0)`, which returns every arena's free pages, those between live blocks included,
/// macOS's `malloc_zone_pressure_relief`, and what Windows' heaps have ready for later (`HeapOptimizeResources`).
/// This allocator holds Lean's small objects; Rust's own allocations (vectors, strings, maps) and
/// large blocks come from glibc, whose per-thread arenas keep what is freed into them. A warm Lake
/// daemon on 166 CPUs held 870 MiB for 7 MiB live, in 191 arenas (perf-sat's census), after this
/// heap had stayed flat. Called once per `task::collect_all` (a long-lived process between
/// requests). Not while a session of the process is alive (spec 010 FR19,
/// spec 044): a trim walks every arena under its lock and gives the pages back with `madvise`,
/// which interrupts every processor running another of the process's threads, and the next
/// sessions fault the same pages in again (a worker running 48 sessions trimmed after each one's
/// import: 19.2M minor faults and 47.7 s for 124 Mathlib modules; untrimmed, 9.1M and 35.9 s, and
/// a lower peak).
pub fn trim_system_heap() {
    // (a heap-only build runs no session)
    #[cfg(feature = "runtime")]
    if crate::session::running() {
        return;
    }
    SHARED.give_back(now_ms(), 0, || 0);
    slean_os::trim_heap();
}

/// spec 010 FR38: the C library's heap tuned for slean's own processes (the driver calls this first,
/// before anything allocates much): Rust's blocks and Lean's objects of more than 2 MiB are glibc's.
///
/// **Its mmap threshold is fixed at 2 MiB:** a larger block gets pages of its own, which go back to the system as soon as it's freed (FR125). An arena keeps what's freed for whoever asks next, and gives back only its
/// end. With 32 MiB, the most that glibc's own threshold grows to, a build of lean-web (2,391 modules, 176 processors, many `decide`s) kept some 5 GiB of the tables that its last heavy modules had left: it holds 9.1
/// GiB at its end now for 14.2, and 12.0 for 14.5 on average, in the same time. (Mathlib, 24 threads: 1% less, in the same time.)
///
/// Each such block costs an unmapping, which interrupts every processor that runs another thread of the process, and new pages, one page fault each. So few blocks get their own (one in 37 of those above 32 KiB, in
/// lean-web), and as whole huge pages ([`asked_of_glibc`]). With a threshold of 256 KiB rattle's X86User/Proofs/Load.lean spent 17.5% of its cycles in such interrupts, on 12 threads.
///
/// **Two arenas** bound what the threads' arenas keep, and an arena's top goes back once more of it is free than the largest block that it serves ([`trim_threshold_kib`]). Each setting is `SLEAN_TUNE`'s
/// (`glibc-arena-max`, `glibc-mmap-threshold-kib`, `glibc-trim-threshold-kib`; 0 keeps glibc's
/// default), and glibc's own environment settings (`MALLOC_ARENA_MAX`, `MALLOC_MMAP_THRESHOLD_`,
/// `MALLOC_TRIM_THRESHOLD_`, `GLIBC_TUNABLES`' malloc ones) win when set. Compiled Lean programs
/// keep glibc's defaults: only slean's driver calls this.
///
/// On macOS nothing is set, but the system is told of large blocks' pages from here on ([`large_blocks::goes`]), unless `mmap_threshold_kib` is 0.
///
/// `mmap_threshold_kib` is the mmap threshold's default: [`MMAP_THRESHOLD_KIB`],
/// or 0 for the kernel checker's runs (`leanchecker --from-export`, `slean-kcheck`): glibc's growing thresholds
/// kept (setting either the mmap or the trim threshold fixes both), the arenas still two. Its
/// workers free and grow their session tables as their declarations come; with glibc's per-thread
/// arenas each worker's arena kept the largest it had freed (the arena Mathlib export at -j 64:
/// 4.47 GB at peak, 3.96 GB with two arenas, the CPU time the same; a fixed threshold of 32 MiB
/// 4.23 GB; a fixed trim threshold 3.73 GB, for 10% more CPU in unmappings).
pub fn tune_system_heap(mmap_threshold_kib: u32) {
    // other C libraries' heaps keep their own settings (and of a smaller block of macOS' a part may go to who tells the system nothing: it wouldn't count as in use)
    #[cfg(not(all(target_os = "linux", target_env = "gnu")))]
    if mmap_threshold_kib != 0 {
        large_blocks::go_back_above(HUGE_PAGE);
    }
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    {
        use slean_base::env::{
            GLIBC_TUNABLES, MALLOC_ARENA_MAX, MALLOC_MMAP_THRESHOLD_, MALLOC_TRIM_THRESHOLD_, Var,
        };
        if GLIBC_TUNABLES
            .text()
            .is_some_and(|t| t.contains("glibc.malloc."))
        {
            return;
        }
        let knob = |key: &str, default: u32, env: Var| {
            (!env.is_set())
                .then(|| slean_base::tune::<u32>(key).unwrap_or(default))
                .filter(|v| *v > 0)
        };
        // (each: a number, how much one of it is, and what's added to that)
        let settings = [
            (
                libc::M_ARENA_MAX,
                knob("glibc-arena-max", 2, MALLOC_ARENA_MAX),
                (1, 0),
            ),
            (
                libc::M_MMAP_THRESHOLD,
                knob(
                    "glibc-mmap-threshold-kib",
                    mmap_threshold_kib,
                    MALLOC_MMAP_THRESHOLD_,
                ),
                // (glibc counts its own words in: a block of just that size, a table's say, is an arena's still)
                (1024, 4096),
            ),
            (
                libc::M_TRIM_THRESHOLD,
                knob(
                    "glibc-trim-threshold-kib",
                    trim_threshold_kib(mmap_threshold_kib),
                    MALLOC_TRIM_THRESHOLD_,
                ),
                (1024, 0),
            ),
        ];
        if let Some(kib) = settings[1].1 {
            large_blocks::go_back_above((kib as usize) << 10);
        }
        for (param, value, (unit, more)) in settings {
            if let Some(v) = value {
                let v = (v as i64 * unit + more).min(i32::MAX as i64);
                // SAFETY: `mallopt` sets one of the C library allocator's parameters under its lock; any
                // thread may call it at any time.
                unsafe { libc::mallopt(param, v as i32) };
            }
        }
    }
}

/// spec 010 FR38: the trim threshold for an mmap threshold, both in KiB: twice as much, glibc's own
/// ratio, and 4 MiB at least (128 KiB trimmed an arena's top at nearly every large free, an unmapping
/// each time); 0, glibc's default, for 0. Never below the mmap threshold: where the heap cannot grow
/// in place (an `.olean` is mapped right above it), glibc fetches a block's space elsewhere, then
/// frees what is left of the old top, and that free trims the new top, the space it has just
/// fetched, if more than the trim threshold of it is free. The block then has no room and `malloc`
/// says that memory is out.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
const fn trim_threshold_kib(mmap_threshold_kib: u32) -> u32 {
    match mmap_threshold_kib {
        0 => 0,
        1..=2048 => 4 << 10,
        _ => 2 * mmap_threshold_kib,
    }
}

/// spec 010 FR38: above how many KiB a block gets pages of its own from the C library in slean's processes ([`tune_system_heap`]): a huge page's.
pub const MMAP_THRESHOLD_KIB: u32 = (HUGE_PAGE >> 10) as u32;

/// spec 010 FR38: the kernel checker's runs keep glibc's growing thresholds, with two arenas
/// ([`tune_system_heap`]).
pub const CHECKER_MMAP_THRESHOLD_KIB: u32 = 0;

/// What a sweep gives back to the system (spec 010 FR18).
#[derive(Clone, Copy, PartialEq)]
enum Purge {
    /// Nothing: a heap that grows, or a thread that adopts a heap, is about to use its pages.
    No,
    /// Free pages, and the pool's segments, free or empty for at least the purge delay
    /// ([`purge_delay_ms`]).
    Old,
    /// Every free page, and what's free of those in use that the last sweep saw as they are ([`settles`]): a worker that hears of a run's end.
    ButWhatIsNew,
    /// Every free page, and what's free of any other: a thread that exits, or one that lies down for want of work.
    All,
}

/// Empty segments, every page free, that no heap holds (`sweep_heap` puts them here): `new_segment`
/// takes them before mapping new ones.
///
/// spec 010 FR85: those that may still have their memory are in one list, in the order in which they came, and those that
/// gave it back in another, so that a thread that looks for memory to give back finds the oldest at once and looks at none
/// that has given it. There was one list, and each thread that went idle or ended went through all of it, page by page and
/// under the lock: a `lake build` whose 8,500 threads ended with as many segments in the pool took 25 s for that.
static POOL: Pool = Pool {
    newest: WordLock::new(0),
    oldest: AtomicUsize::new(0),
    warm: AtomicUsize::new(0),
    given_back: AtomicUsize::new(0),
};

/// [`POOL`]. All of it is read and written under the lock of `newest`.
struct Pool {
    /// The segment that came last, of those with their memory: linked by `Segment::next_free_seg` to the one before it,
    /// and that one back by `Segment::pooled_next`.
    newest: WordLock,
    /// The segment that came first, of those.
    oldest: AtomicUsize,
    /// How many they are.
    warm: AtomicUsize,
    /// A segment that gave its memory back, linked by `Segment::next_free_seg` to the others.
    given_back: AtomicUsize,
}

impl Pool {
    /// The segment that came last, taken out: one with its memory if there is any. Null when the pool is empty.
    fn take(&self) -> *mut Segment {
        let mut newest = self.newest.lock();
        let seg = newest.get() as *mut Segment;
        // SAFETY: I1: the pool's segments are live, empty and no heap's; their links are touched only under its lock (held).
        unsafe {
            if seg.is_null() {
                let seg = self.given_back.load(Ordering::Relaxed) as *mut Segment;
                if !seg.is_null() {
                    let next = (*seg).next_free_seg as usize;
                    self.given_back.store(next, Ordering::Relaxed);
                }
                return seg;
            }
            let before = (*seg).next_free_seg;
            newest.set(before as usize);
            match before.is_null() {
                true => self.oldest.store(0, Ordering::Relaxed),
                false => (*before).pooled_next = null_mut(),
            }
            self.warm.fetch_sub(1, Ordering::Relaxed);
            seg
        }
    }

    /// `seg` goes to the pool, at `now`.
    ///
    /// # Safety
    /// `seg` is a live, empty segment (I1) that its caller holds and no list has.
    unsafe fn put(&self, seg: *mut Segment, now: u32) {
        // SAFETY: the caller's contract; the pool's own segments' links are touched only under its lock (held).
        unsafe {
            let given_back = (0..PAGES_PER_SEG).all(|i| (*seg).pages[i].purged);
            let mut newest = self.newest.lock();
            if given_back {
                (*seg).next_free_seg = self.given_back.load(Ordering::Relaxed) as *mut Segment;
                self.given_back.store(seg as usize, Ordering::Relaxed);
                return;
            }
            let before = newest.get() as *mut Segment;
            (*seg).pooled_since = now;
            (*seg).pooled_next = null_mut();
            (*seg).next_free_seg = before;
            match before.is_null() {
                true => self.oldest.store(seg as usize, Ordering::Relaxed),
                false => (*before).pooled_next = seg,
            }
            newest.set(seg as usize);
            self.warm.fetch_add(1, Ordering::Relaxed);
        }
    }

    /// The memory of all but the `keep` segments that came last back to the system, if they came so long ago that `old`
    /// says so: the oldest first, each without the lock. Whether any has its memory still.
    fn give_back(&self, keep: usize, old: impl Fn(u32) -> bool) -> bool {
        loop {
            let seg = {
                let mut newest = self.newest.lock();
                let seg = self.oldest.load(Ordering::Relaxed) as *mut Segment;
                if seg.is_null() {
                    return false;
                }
                // SAFETY: as in `take`.
                unsafe {
                    if self.warm.load(Ordering::Relaxed) <= keep || !old((*seg).pooled_since) {
                        return true;
                    }
                    let after = (*seg).pooled_next;
                    self.oldest.store(after as usize, Ordering::Relaxed);
                    match after.is_null() {
                        true => newest.set(0),
                        false => (*after).next_free_seg = null_mut(),
                    }
                }
                self.warm.fetch_sub(1, Ordering::Relaxed);
                seg
            };
            // SAFETY: I1: an empty segment, which no list has any more: this thread's alone until `put`.
            unsafe {
                purge_segment(seg);
                self.put(seg, 0);
            }
        }
    }
}

/// The part of `[start, end)` that whole pages of the system's make up, pages of `page` bytes. The system takes no part of
/// a page back: Linux refuses a call that begins inside one, and another system may take all of it, with what lies there
/// beside the range (a segment's header).
fn whole_pages(start: usize, end: usize, page: usize) -> (usize, usize) {
    (start.next_multiple_of(page), end / page * page)
}

/// The memory of `[start, end)` back to the system, as far as it's whole pages ([`whole_pages`]), until it's asked for again ([`take_back`]). What it held may still be there
/// or zeros ([`slean_os::give_back`]), and nothing here reads it: a reassigned page is rebuilt, and zeroed allocations clear their blocks.
///
/// spec 010 FR130: a large page of which only a part goes back is split before that, once. It may be a large one again once all of it has gone back by one call.
///
/// # Safety
/// `[start, end)` lies in a segment (I1) that's the calling thread's own, or that it has taken out of the pool, and holds no block handed out.
unsafe fn give_back(start: usize, end: usize) {
    const LARGE: usize = RANGE_PAGES * PAGE_SIZE;
    let (start, end) = whole_pages(start, end, slean_os::page_size());
    // SAFETY: an address in a segment.
    let seg = unsafe { segment_of(start as *mut u8) };
    let mut at = start;
    while at < end {
        let (from, next) = (at / LARGE * LARGE, end.min((at / LARGE + 1) * LARGE));
        let is_whole = at == from && next == from + LARGE;
        // SAFETY: the caller's contract: nobody else writes to the segment's fields, and nobody reads what's in the range until it's asked for again and written.
        unsafe {
            let split = &mut (*seg).split[(from - seg as usize) / LARGE];
            if !is_whole && !*split {
                slean_os::pages::split_large_page(at);
            }
            *split = !is_whole;
        }
        at = next;
    }
    if start < end {
        // SAFETY: the same.
        unsafe { slean_os::give_back(start, end - start) };
    }
}

/// The memory of `[start, end)` from the system again, before anybody touches it: what [`give_back`] took of it. (Windows may have none left.)
///
/// # Safety
/// `[start, end)` lies in a segment (I1) and holds no block handed out.
unsafe fn take_back(start: usize, end: usize) {
    let (start, end) = whole_pages(start, end, slean_os::page_size());
    // SAFETY: the caller's contract: memory of a live mapping. What was never given back stays as it is.
    if !unsafe { slean_os::take_back(start, end - start) } {
        out_of_memory(end - start, last_error());
    }
}

/// An empty segment's memory past its header back to the system, every page marked purged.
///
/// # Safety
/// `seg` is an empty segment (I1) its caller holds: its heap's, or one taken out of the pool.
unsafe fn purge_segment(seg: *mut Segment) {
    // SAFETY: the caller's contract: past the header (which holds the page headers) the segment
    // holds no block handed out.
    unsafe {
        let base = seg as usize;
        give_back(base + SEG_HEADER, base + SEG_SIZE);
        (*seg).gave_back = true;
        for i in 0..PAGES_PER_SEG {
            (*seg).pages[i].purged = true;
        }
    }
}

/// spec 010 FR31: how much of the pool's empty segments stays warm for the next growth:
/// `SLEAN_TUNE=pool-reserve-mib` (MiB), else 64 MiB; read once.
pub fn pool_reserve_segments() -> usize {
    static RESERVE: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *RESERVE.get_or_init(|| {
        let mib = slean_base::tune::<usize>("pool-reserve-mib").unwrap_or(64);
        (mib << 20).div_ceil(SEG_SIZE)
    })
}

/// spec 010 FR31: the pool's empty segments past the first `keep`, the most recently pooled ones
/// (the next growth takes those first), give their memory back now, whatever their age: a burst's
/// segments go back as soon as it ends, while steady work keeps reusing the reserve without
/// faulting it back in.
fn trim_pool(keep: usize) {
    POOL.give_back(keep, |_| true);
}

/// spec 010 FR31: how much a declaration must grow its thread's heap to count as a burst:
/// `SLEAN_TUNE=burst-mib` (MiB), else 16 MiB; read once.
pub fn burst_segments() -> usize {
    static BURST: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *BURST.get_or_init(|| {
        let mib = slean_base::tune::<usize>("burst-mib").unwrap_or(16);
        (mib << 20).div_ceil(SEG_SIZE).max(1)
    })
}

/// spec 010 FR31: called after each declaration (by the frontend). When the declaration grew the
/// calling thread's heap by a burst ([`burst_segments`] segments or more), the heap's empty pages
/// and segments go to the pool and every pooled segment past the reserve
/// ([`pool_reserve_segments`]) gives its memory back to the system at once, so a long-lived
/// process (an LSP worker, a REPL, a big build) does not keep a peak's memory until it goes idle.
/// After any other declaration the heap is swept when it's due ([`collect_if_due`]).
pub fn after_declaration() {
    let heap = TLS.with(|t| t.heap.get());
    if heap == empty_heap() {
        return;
    }
    // SAFETY: I3: the calling thread's own live heap.
    unsafe {
        let grown = core::mem::take(&mut (*heap).grown_since_declaration);
        if grown < burst_segments() {
            collect_if_due(Instant::now());
            return;
        }
        sweep_heap(heap, Purge::Old);
    }
    trim_pool(pool_reserve_segments());
}

/// spec 010 FR16: gives back what a heap's earlier threads left in it, on the thread that owns it
/// (as it adopts the heap, and as it abandons it at exit): the blocks other threads freed into its
/// pages are collected, its empty pages go back to their segments, and its empty segments to
/// `SEGMENT_POOL`, for any heap's use. An adopted heap kept every page its earlier threads used and
/// the blocks freed into it after they exited, on pages its new thread might never visit, so each
/// heap grew to the heaviest work it had ever served (daemon builds on 166 CPUs, one thread per CPU
/// per build, grew 7 MB per request).
///
/// spec 010 FR18: with `purge` (a thread going idle: `collect`, a thread's exit), the memory of
/// the heap's free pages and of the pool's empty segments also goes back to the system
/// (`MADV_DONTNEED`; it faults back in, zeroed, when a page is assigned again): with
/// `Purge::Old`, only what stayed unused long enough (`Purge::Old`). Without it the process kept the
/// sum of its threads' peaks: an LSP file worker whose edits each ran on other threads held 142 MiB
/// of free pages over a flat 170 MiB live heap. A growing heap never purges: it is about to use
/// those pages, and a purge splits a segment's transparent huge pages. Returns whether free memory
/// stays unpurged only because it is younger than the delay.
unsafe fn sweep_heap(heap: *mut Heap, purge: Purge) -> bool {
    // SAFETY: I2: this thread owns `heap` (it adopted it, is abandoning it, or is growing it), so
    // its queues, segment list, segments' free page lists and pages' owner fields are its own (I1:
    // live segments). A page with no block handed out gets no remote free, so freeing it races
    // with no other thread; a page on the remote page stack stays assigned (`drain_remote_pages`
    // reads it later). A segment leaves its heap under the registry's lock. A purged range holds
    // no block handed out (a free page's blocks, or an empty segment past its header, where the
    // page headers live); the pool's segments are no heap's, touched only under the pool's lock.
    unsafe {
        // Read before the heap's lists are touched and the pool is locked: the first time, it reads the environment, which
        // allocates. (A thread waited for its own lock for good.)
        let delay = match purge {
            Purge::Old => purge_delay_ms(),
            Purge::No | Purge::ButWhatIsNew | Purge::All => 0,
        };
        let now = now_ms();
        if purge != Purge::No {
            (*heap).swept_at = now;
        }
        // whether memory free since `since` may go back: after the purge delay
        let old = |since: u32| match purge {
            Purge::No => false,
            Purge::Old => age(since, now) >= delay,
            Purge::ButWhatIsNew | Purge::All => true,
        };
        // (and what's free of a page in use, which a sweep saw as it is at `since` for the first time: this one, where it's `new`)
        let settled = |since: u32, new: bool| match purge {
            Purge::ButWhatIsNew => !new,
            _ => old(since),
        };
        let mut pending = false;
        drain_remote_pages(heap);
        let segs = (*heap).segments;
        let mut seg = segs;
        while !seg.is_null() {
            for i in 0..PAGES_PER_SEG {
                let pg = &raw mut (*seg).pages[i];
                if !(*pg).assigned {
                    continue;
                }
                let w = (*pg).thread_free.load(Ordering::Acquire);
                if w & TF_CLAIMED != 0 {
                    // on (or about to be on) the remote page stack: its drain puts it back
                    continue;
                }
                if (*pg).used == tf_count(w) {
                    // every block handed out is back (a block on the remote list counts as used):
                    // no thread touches the page; its remote list goes with it, unwalked
                    if (*pg).in_full {
                        // a full page is in no queue
                        (*pg).in_full = false;
                    } else {
                        queue_remove(heap, pg);
                    }
                    free_page(heap, pg);
                    continue;
                }
                if (*pg).in_full && (tf_count(w) > 0 || !(*pg).free.is_null()) {
                    // a full page that received frees goes back to its queue (its remote list
                    // taken when the queue reaches it), unless a remote free claimed it meanwhile
                    let old = (*pg).thread_free.fetch_and(!TF_FULL, Ordering::AcqRel);
                    if old & TF_CLAIMED == 0 {
                        (*pg).in_full = false;
                        queue_push_back(heap, pg);
                    }
                }
                if purge != Purge::No && !(*pg).in_full {
                    pending |= settles(seg, pg, now, settled);
                }
            }
            seg = (*seg).heap_next;
        }
        // The heap's segment lists, rebuilt without its empty segments.
        (*heap).segs_with_free = null_mut();
        (*heap).segments = null_mut();
        (*heap).seg_count = 0;
        (*heap).grown_since_sweep = 0;
        let mut seg = segs;
        while !seg.is_null() {
            let next = (*seg).heap_next;
            let pages = (&raw const (*seg).pages) as *const Page;
            let empty = (0..PAGES_PER_SEG).all(|i| !(*pages.add(i)).assigned);
            if empty {
                (*seg).owner.store(0, Ordering::SeqCst);
                (*seg).in_free_list = false;
                {
                    let _registry = SEGMENTS.lock();
                    (*seg).heap = null_mut();
                }
                if purge == Purge::All {
                    purge_segment(seg);
                }
                POOL.put(seg, now);
                seg = next;
                continue;
            }
            (*seg).heap_next = (*heap).segments;
            (*heap).segments = seg;
            (*heap).seg_count += 1;
            if purge != Purge::No {
                // each wholly free 2 MiB range after the purge delay, as one call: its huge page goes
                // whole and faults back whole (range 0, which holds the segment's header, never is)
                for r in 1..PAGES_PER_SEG / RANGE_PAGES {
                    let range = r * RANGE_PAGES..(r + 1) * RANGE_PAGES;
                    let page = |i: usize| &raw const (*seg).pages[i];
                    if range.clone().any(|i| (*page(i)).assigned)
                        || range.clone().all(|i| (*page(i)).purged)
                    {
                        continue;
                    }
                    if range
                        .clone()
                        .all(|i| (*page(i)).purged || old((*page(i)).since))
                    {
                        give_back(
                            seg as usize + range.start * PAGE_SIZE,
                            seg as usize + range.end * PAGE_SIZE,
                        );
                        (*seg).gave_back = true;
                        for i in range {
                            (*seg).pages[i].purged = true;
                        }
                    } else {
                        pending = true;
                    }
                }
                // the other free pages (page 0's blocks start after the segment header), one call per
                // run of adjacent ones: a range's huge page splits, and its pages fault back 4 KiB at a
                // time (Mathlib cold, busy threads' sweeps included: 0.2% of its processor time more in
                // the system)
                let mut run: Option<usize> = None;
                for i in 0..=PAGES_PER_SEG {
                    let mut take = false;
                    if i < PAGES_PER_SEG {
                        let pg = &raw mut (*seg).pages[i];
                        if !(*pg).assigned && !(*pg).purged {
                            take = old((*pg).since);
                            pending |= !take;
                        }
                    }
                    if take {
                        (*seg).pages[i].purged = true;
                        run.get_or_insert((*seg).pages[i].start as usize);
                    } else if let Some(start) = run.take() {
                        give_back(start, seg as usize + i * PAGE_SIZE);
                        (*seg).gave_back = true;
                    }
                }
            }
            if !(*seg).free_pages.is_null() {
                (*seg).in_free_list = true;
                (*seg).next_free_seg = (*heap).segs_with_free;
                (*heap).segs_with_free = seg;
            } else {
                (*seg).in_free_list = false;
            }
            seg = next;
        }
        if purge != Purge::No {
            // the pool's segments empty long enough (or put there by a sweep that purged nothing)
            pending |= POOL.give_back(0, old);
            // (what all threads share stays for the delay, whoever lies down or ends)
            pending |= SHARED.give_back(now, SWEEP_EVERY_MS, purge_delay_ms);
        }
        pending
    }
}

/// What a page is like, for [`settles`], by its list, how many of its blocks are in use and its remote list ([`Page::thread_free`]): most likely another number once a block of it was taken or
/// given back.
fn looks(free: *mut Block, used: u32, thread_free: usize) -> u32 {
    let all = free as u64 ^ (thread_free as u64).rotate_left(13) ^ u64::from(used).rotate_left(40);
    // fits: the upper half
    (all.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as u32
}

/// spec 010 FR129: what lies behind the last block in use of the page `pg` goes back to the system, once the page has been as it is for long enough, which `old` says by the time at which a
/// sweep saw it so for the first time, and by whether that's this one: then it's as if the blocks there had never been used. Most of the pages that a build's threads keep have a few blocks at their front that somebody needs for long, and a free
/// rest. Whether a later sweep has to look at it again.
///
/// # Safety
/// `pg` is a page of `seg`, of a heap that the calling thread owns (I2). It's in its bin's queue and has blocks in use.
unsafe fn settles(
    seg: *mut Segment,
    pg: *mut Page,
    now: u32,
    old: impl Fn(u32, bool) -> bool,
) -> bool {
    // SAFETY: I2, I4: the page's fields and the blocks on its list are this thread's, and so is its remote list once it's taken (as in `take_remote`).
    unsafe {
        // (each block that it counts begins as a free one from here on)
        let mut w = (*pg).thread_free.load(Ordering::Acquire);
        let is = looks((*pg).free, (*pg).used, w);
        let is_new = (*pg).seen != is;
        if is_new {
            ((*pg).seen, (*pg).since, (*pg).settled) = (is, now, false);
        }
        let (start, size) = ((*pg).start as usize, (*pg).block_size as usize);
        let used_up_to = (*pg).bump as usize;
        let n = (used_up_to - start) / size;
        let in_use = ((*pg).used - tf_count(w)) as usize;
        // (most pages: nothing to win here)
        let page = slean_os::page_size();
        if (*pg).settled || (n - in_use) * size < page {
            return false;
        }
        if !old((*pg).since, is_new) {
            return true;
        }
        // A free block begins with null or the address of another one of the page ([`Block`]), so one that begins with anything else is in use. Most pages have such a one on the last of the
        // system's whole pages below `bump`: then there's nothing to give back.
        let begins_as_free = |i: &usize| {
            let word = slean_os::word_at(start + i * size);
            word == 0 || (start..used_up_to).contains(&word)
        };
        let end = used_up_to / page * page;
        let has_free_end = || {
            let first = (end - page - start) / size;
            (first..n).rev().all(|i| begins_as_free(&i))
        };
        if end < start + page || !has_free_end() {
            (*pg).settled = true;
            return false;
        }
        // What other threads gave back is the page's from here on.
        let mut others = null_mut();
        if tf_count(w) > 0 {
            w = (*pg).thread_free.fetch_and(TF_FLAGS, Ordering::Acquire);
            others = tf_head(pg, w);
            (*pg).used -= tf_count(w);
            w &= TF_FLAGS;
        }
        // Which blocks are free: those that begin so, if it's as many as are free. Else one in use does, too, or a thread is just about to give one back; then the two lists say it.
        let (mut is_free, mut how_many) = ([0u64; PAGE_SIZE / 8 / 64], 0);
        for i in (0..n).filter(begins_as_free) {
            is_free[i / 64] |= 1 << (i % 64);
            how_many += 1;
        }
        if how_many != n - (*pg).used as usize {
            is_free.fill(0);
            for mut b in [(*pg).free, others] {
                while !b.is_null() {
                    let i = (b as usize - start) / size;
                    is_free[i / 64] |= 1 << (i % 64);
                    b = (*b).next;
                }
            }
        }
        let is_free = |i: &usize| is_free[i / 64] >> (i % 64) & 1 != 0;
        let behind_last = (0..n).rev().find(|i| !is_free(i)).map_or(0, |i| i + 1);
        let rest = start + behind_last * size;
        let (from, to) = whole_pages(rest, used_up_to, page);
        let n = if from < to { behind_last } else { n };
        // (the free ones that stay are on its list as they lie)
        let mut list = null_mut::<Block>();
        for i in (0..n).rev().filter(is_free) {
            let b = (start + i * size) as *mut Block;
            (*b).next = list;
            list = b;
        }
        (*pg).free = list;
        if from < to {
            (*pg).bump = rest as *mut u8;
            // (to the page's end: a huge page has memory behind what was ever used, too)
            give_back(rest, page_base(pg) + PAGE_SIZE);
            (*pg).rest_purged = true;
            (*seg).gave_back = true;
        }
        // (by what it is now: what another thread has given back since is a change)
        ((*pg).seen, (*pg).settled) = (looks(list, (*pg).used, w), true);
        false
    }
}

unsafe fn abandon_heap(heap: *mut Heap) {
    // SAFETY: I3: the exiting thread's own heap: swept while it still owns it (its free pages'
    // memory given back: nothing allocates from it until a later thread adopts it), then its
    // segments lose their owner and the heap goes on the abandoned list under that list's lock.
    unsafe {
        sweep_heap(heap, Purge::All);
        for_each_segment(heap, |seg| (*seg).owner.store(0, Ordering::SeqCst));
        (*heap).tid = 0;
        let mut head = ABANDONED[usize::from((*heap).is_the_second)].lock();
        (*heap).abandoned_next = head.get() as *mut Heap;
        head.set(heap as usize);
    }
}

// ---------------------------------------------------------------------------------------------
// Fatal errors

/// Writes `b` straight to file descriptor 2 (no allocation, no lock).
fn write_stderr(b: &[u8]) {
    // SAFETY: writes `b.len()` bytes of a live buffer to file descriptor 2.
    unsafe {
        #[cfg(unix)]
        libc::write(2, b.as_ptr() as *const libc::c_void, b.len());
        #[cfg(windows)]
        // fits: a message of a few lines
        libc::write(2, b.as_ptr() as *const libc::c_void, b.len() as u32);
    }
}

/// The error of the system call that failed last on this thread (`errno`).
fn last_error() -> i32 {
    std::io::Error::last_os_error().raw_os_error().unwrap_or(0)
}

/// A block of this many bytes (1 GiB) or more that the system refuses says nothing of the smaller ones
/// other sessions ask for: it is one program's own request.
#[cfg(feature = "runtime")]
const OWN_REQUEST: usize = 1 << 30;

/// The system refused a block of `size` bytes with the error `error` (spec 010 FR14):
/// [`end_out_of_memory`], the log of a process that runs sessions saying so, since the message
/// alone fits a machine out of memory, a limit and a garbage size alike.
#[cold]
#[inline(never)]
fn out_of_memory(size: usize, error: i32) -> ! {
    #[cfg(feature = "runtime")]
    let alone = size >= OWN_REQUEST;
    #[cfg(not(feature = "runtime"))]
    let alone = false;
    end_out_of_memory(alone, || {
        write_stderr(b"slean: the system refused ");
        write_number(size);
        write_stderr(b" bytes (system error ");
        write_number(error.unsigned_abs() as usize);
        write_stderr(match error {
            #[cfg(target_os = "linux")]
            libc::ENOMEM => b": no memory, or as many mappings of it as a process may have, `vm.max_map_count`)\n",
            _ => b")\n",
        });
    })
}

/// `lean_internal_panic_out_of_memory`, which `lean.h` and the runtime call for a `Nat` too big to
/// be a size: as [`out_of_memory`].
#[cfg(feature = "runtime")]
#[cold]
#[inline(never)]
pub fn size_too_big() -> ! {
    end_out_of_memory(true, || {
        write_stderr(b"slean: a number that is no size (2^63 or more)\n")
    })
}

/// The input of a function that slean has in place of Lean's compiled one takes more memory than it can
/// hold (`what`): as [`out_of_memory`], since a proof could use any value it returned
/// (`native_decide`).
#[cfg(feature = "runtime")]
#[cold]
#[inline(never)]
pub fn too_big(what: &'static str) -> ! {
    end_out_of_memory(true, || {
        write_stderr(b"slean: ");
        write_stderr(what.as_bytes());
        write_stderr(b"\n");
    })
}

/// Writes `n` in decimal straight to file descriptor 2 (no allocation, no lock).
fn write_number(mut n: usize) {
    let mut buf = [0u8; 20];
    let mut i = buf.len();
    loop {
        i -= 1;
        // fits: a digit
        buf[i] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    write_stderr(&buf[i..]);
}

/// Out of memory (spec 010 FR14): Lean's message (`lean_internal_panic_out_of_memory`), written
/// straight to file descriptor 2, then the process ends at once: with status 1 (or what its program says that this is: [`crate::ending::gives_up_with`]) after what `stdout`
/// buffers is written, as the `exit` of Lean's runtime writes it (what the program had printed was
/// lost), or by an abort under `LEAN_ABORT_ON_PANIC`. Nothing on this path allocates, waits for a
/// lock or unwinds: an allocation that fails while a lock is held (the task manager's; std's
/// backtrace lock while a panic symbolizes its backtrace, which allocates) would otherwise wait
/// forever for that same lock, and so would every thread after it. `why` writes to the log of a
/// process that runs sessions, and nowhere else: a program's standard error is Lean's. The request
/// of one program `alone` ends only its session (spec 044 FR10).
fn end_out_of_memory(alone: bool, why: impl FnOnce()) -> ! {
    const MESSAGE: &[u8] = b"INTERNAL PANIC: out of memory\n";
    slean_base::crash::note("INTERNAL PANIC", b"out of memory");
    #[cfg(feature = "runtime")]
    {
        if crate::session::enabled() {
            why();
        }
        if alone {
            crate::stop::stop(crate::object::internal_panic_end(), MESSAGE);
        }
    }
    #[cfg(not(feature = "runtime"))]
    let _ = (alone, why);
    if crate::ending::first_to_say() {
        write_stderr(MESSAGE);
    }
    // spec 044 FR40: a build ends by name
    #[cfg(feature = "runtime")]
    crate::runs::fatal(slean_os::fault::ABORT, false);
    #[cfg(feature = "runtime")]
    {
        if crate::object::should_abort_on_panic() {
            slean_os::abort();
        }
        crate::io::flush_stdout_without_waiting();
    }
    crate::ending::force_exit(crate::ending::gives_up())
}

/// Lean's internal panic: the runtime's (`crate::object::internal_panic`, which also flushes
/// the standard streams), or, for the heap alone (spec 010 FR51), its message and status 1.
fn internal_panic(msg: &[u8]) -> ! {
    #[cfg(feature = "runtime")]
    {
        // spec 044 FR10: this thread's heap is not whole
        crate::stop::fatal();
        crate::object::internal_panic(msg)
    }
    #[cfg(not(feature = "runtime"))]
    {
        write_stderr(b"INTERNAL PANIC: ");
        write_stderr(msg);
        write_stderr(b"\n");
        crate::ending::after_streams(crate::ending::gives_up())
    }
}

// ---------------------------------------------------------------------------------------------
// Entry points

/// A fresh block of at least `sz` bytes (any size: this allocator's up to `MEDIUM_MAX`, the C
/// library's above), uninitialized; never null.
#[cfg(feature = "runtime")]
#[inline(always)]
fn raw_alloc(sz: usize) -> *mut lean_object {
    // SAFETY: a block of at least `sz` bytes from this allocator or the C library (null checked).
    unsafe {
        if sz <= MEDIUM_MAX {
            alloc_block(sz, For::Objects) as *mut lean_object
        } else if is_shared(sz, 1) {
            take_shared(sz, false) as *mut lean_object
        } else {
            let p = libc::malloc(asked_of_c(sz)) as *mut lean_object;
            if p.is_null() {
                out_of_memory(sz, last_error());
            }
            large_blocks::comes(p.cast(), asked_of_c(sz), sz);
            #[cfg(feature = "memcheck")]
            crate::memcheck::on_alloc(p as *mut u8);
            p
        }
    }
}

/// Allocates a small object of `sz` bytes (a multiple of 8, at most 4096), counts a heartbeat
/// and stores `sz` in `m_cs_sz`.
#[cfg(feature = "runtime")]
#[inline(always)]
pub unsafe fn alloc_small(sz: usize) -> *mut lean_object {
    // SAFETY: as `alloc_block_now`; `sz / 8` is a slot of `SMALL_BINS` (`sz` is at most
    // `LEAN_MAX_SMALL_OBJECT_SIZE`, the caller's contract), whose bins are below `NBINS`; the
    // header's size field is written into the fresh block of at least 8 bytes.
    unsafe {
        TLS.with(|t| {
            t.heartbeat.set(t.heartbeat.get().wrapping_add(1));
            let bin = *SMALL_BINS.get_unchecked(sz >> 3) as usize;
            let pg = *(*t.objects.get()).direct.get_unchecked(bin);
            let b = (*pg).free;
            if b.is_null() {
                return alloc_small_slow(bin, sz);
            }
            (*pg).free = (*b).next;
            (*pg).used += 1;
            small_object(b as *mut lean_object, sz)
        })
    }
}

/// [`alloc_small`] when its bin's page has no free block: out of line, so that the inlined fast
/// path keeps nothing across a call.
#[cfg(feature = "runtime")]
#[cold]
#[inline(never)]
unsafe fn alloc_small_slow(bin: usize, sz: usize) -> *mut lean_object {
    // SAFETY: as `alloc_small`.
    unsafe { small_object(alloc_slow(bin, For::Objects) as *mut lean_object, sz) }
}

/// The fresh block `o` as a small object of `sz` bytes: its header's size field written.
///
/// # Safety
/// `o` is a block of at least 8 bytes this allocator just handed out.
#[cfg(feature = "runtime")]
#[inline(always)]
unsafe fn small_object(o: *mut lean_object, sz: usize) -> *mut lean_object {
    #[cfg(feature = "memcheck")]
    crate::memcheck::on_alloc(o as *mut u8);
    // SAFETY: the header of a block of at least 8 bytes (the caller's contract).
    // fits: at most `LEAN_MAX_SMALL_OBJECT_SIZE` bytes
    unsafe { (*o).m_cs_sz = sz as u16 };
    o
}

/// Frees an object allocated by `alloc_small`. Does not read `m_cs_sz`.
#[cfg(feature = "runtime")]
#[inline(always)]
pub unsafe fn free_small(o: *mut lean_object) {
    // SAFETY: I5: `o` came from `alloc_small` (the caller's contract).
    unsafe { free_block(o as *mut u8) }
}

/// Frees an object that `lean_alloc_object` or [`mi_malloc`] gave, which says of itself that it has `sz` bytes.
///
/// spec 010 FR92: where it lies says whose its block is, and not that size: C code can have written a smaller capacity into an array or a text, which Lean's own allocator never asks for.
#[cfg(feature = "runtime")]
#[inline(always)]
pub unsafe fn dealloc(o: *mut lean_object, sz: usize) {
    // SAFETY: I5: a block of this heap's, or of those that all threads share ([`free_remote`]); or else one that [`raw_alloc`] has from one of the other two.
    unsafe {
        if in_a_segment(o.addr()) {
            free_block(o.cast())
        } else if !free_big(o.addr()) {
            free_of_c(o.cast(), sz)
        }
    }
}

/// Whether an object of `sz` bytes may have a block that [`grown`] makes longer. (Most that grow are smaller, and nobody has to ask for more.)
#[inline(always)]
pub fn may_grow(sz: usize) -> bool {
    sz > MEDIUM_MAX
}

/// The object `o` of `sz` bytes with room for `more`, and all that it holds: it may lie elsewhere then. None where its block doesn't get longer, or not by `realloc`
/// ([`large_blocks::may_get_another_size`]): `o` stays, and the caller copies it.
///
/// spec 010 FR119: an array that grows and is nobody else's takes its pages along. One of [`SHARED`]'s blocks gets longer where it lies if what's behind it is free, and a longer one of the C library's, which the system gave pages
/// of its own for, moves with them (`mremap`, by glibc). So nothing is copied, and nothing is there twice meanwhile.
///
/// # Safety
/// The caller has the only reference to `o`, whose bytes [`lean_alloc_object`] was asked for as `sz`.
#[cfg(feature = "runtime")]
#[inline(never)]
pub unsafe fn grown(o: *mut lean_object, sz: usize, more: usize) -> Option<*mut lean_object> {
    // SAFETY: I3: the thread's heap, its region's or a static one.
    let persistent = unsafe { (*For::Objects.heap()).persistent };
    // (`memcheck` has to see the old block go)
    if sz <= MEDIUM_MAX
        || more <= sz
        || persistent
        || is_big(o as usize)
        || cfg!(feature = "memcheck")
    {
        return None;
    }
    if in_a_segment(o.addr()) {
        // SAFETY: I5: a block that only the caller has, of one of these segments or (that C code has written too large a capacity into) of a heap's.
        let has = unsafe {
            (*segment_of(o.cast())).heap.is_null()
                && is_shared(more, 1)
                && SHARED.has(o.cast(), more)
        };
        return has.then_some(o);
    }
    if !large_blocks::may_get_another_size(sz) {
        return None;
    }
    // SAFETY: I5: a block of the C library's ([`raw_alloc`]), which only the caller has.
    let p = unsafe {
        large_blocks::gets_another_size(o.cast(), asked_of_c(sz), sz);
        libc::realloc(o as *mut libc::c_void, asked_of_c(more))
    };
    if p.is_null() {
        out_of_memory(more, last_error());
    }
    // SAFETY: the block that has just come.
    unsafe { large_blocks::comes(p.cast(), asked_of_c(more), more) };
    Some(p as *mut lean_object)
}

#[cfg(feature = "runtime")]
#[abi]
pub unsafe extern "C-unwind" fn lean_alloc_small_object_core(sz: u32) -> *mut lean_object {
    // SAFETY: `alloc_small` has no precondition beyond its size range, which `lean.h` keeps.
    unsafe { alloc_small(sz as usize) }
}

#[cfg(feature = "runtime")]
#[abi]
pub unsafe extern "C-unwind" fn lean_free_small_object_core(o: *mut lean_object) {
    // SAFETY: I5: `lean.h` frees here only objects of `lean_alloc_small_object_core`.
    unsafe { free_small(o) }
}

/// An object of `sz` bytes, at least a header (`lean.h`'s callers: arrays, strings, scalar arrays,
/// big numbers), not marked small (`m_cs_sz` 0). A size of a small object finds its bin in
/// [`SMALL_BINS`] by its 8-byte slot, as [`alloc_small`] does, and the slow paths are tail calls,
/// so the fast path saves no register.
#[cfg(feature = "runtime")]
#[abi]
pub unsafe extern "C-unwind" fn lean_alloc_object(sz: usize) -> *mut lean_object {
    if sz > LEAN_MAX_SMALL_OBJECT_SIZE {
        // SAFETY: as below.
        return unsafe { large_object(sz) };
    }
    // SAFETY: as `alloc_block_now`; `(sz + 7) / 8` is a slot of `SMALL_BINS` (`sz` is at most
    // `LEAN_MAX_SMALL_OBJECT_SIZE`), whose bins are below `NBINS`; the header's size field is
    // written into the fresh block of at least 8 bytes.
    unsafe {
        let bin = *SMALL_BINS.get_unchecked((sz + 7) >> 3) as usize;
        TLS.with(|t| {
            let pg = *(*t.objects.get()).direct.get_unchecked(bin);
            let b = (*pg).free;
            if b.is_null() {
                return object_slow(bin);
            }
            (*pg).free = (*b).next;
            (*pg).used += 1;
            big_object(b as *mut lean_object)
        })
    }
}

/// [`lean_alloc_object`] when its bin's page has no free block.
#[cfg(feature = "runtime")]
#[cold]
#[inline(never)]
unsafe fn object_slow(bin: usize) -> *mut lean_object {
    // SAFETY: a fresh block of the bin, of at least 8 bytes.
    unsafe { big_object(alloc_slow(bin, For::Objects) as *mut lean_object) }
}

/// [`lean_alloc_object`] past the small objects' sizes: a medium block or the C library's.
#[cfg(feature = "runtime")]
#[cold]
#[inline(never)]
unsafe fn large_object(sz: usize) -> *mut lean_object {
    // SAFETY: I3: the thread's heap, its region's or a static one.
    let o = match sz > MEDIUM_MAX && unsafe { (*For::Objects.heap()).persistent } {
        true => big_persistent(sz),
        false => raw_alloc(sz),
    };
    // SAFETY: a fresh block of `sz` bytes, at least a header (memcheck noted it in `raw_alloc`).
    unsafe { (*o).m_cs_sz = 0 };
    o
}

/// The fresh block `o` as an object that is not marked small (`m_cs_sz` 0).
///
/// # Safety
/// `o` is a block of at least 8 bytes this allocator just handed out.
#[cfg(feature = "runtime")]
#[inline(always)]
unsafe fn big_object(o: *mut lean_object) -> *mut lean_object {
    #[cfg(feature = "memcheck")]
    crate::memcheck::on_alloc(o as *mut u8);
    // SAFETY: the header of a block of at least 8 bytes (the caller's contract).
    unsafe { (*o).m_cs_sz = 0 };
    o
}

/// The allocation entry points that Lean's own `lean.h` (built with mimalloc) inlines into compiled
/// code, so objects compiled against it also link with slean-rt. Lean's header only uses them for
/// small objects; but it includes mimalloc's, so C code compiled against it may take a block of any size (spec 010 FR92).
#[cfg(feature = "runtime")]
#[abi]
pub unsafe extern "C-unwind" fn mi_malloc(sz: usize) -> *mut libc::c_void {
    raw_alloc(sz) as *mut libc::c_void
}

/// `mi_malloc` for at most `MI_SMALL_SIZE_MAX` bytes: what the `lean.h` of Lean v4.33 and v4.34
/// calls for small objects (v4.35 on calls `mi_malloc`), so that plugins and other objects
/// compiled against those headers load on slean (spec 010 FR1, spec 036).
#[cfg(feature = "runtime")]
#[abi]
pub unsafe extern "C-unwind" fn mi_malloc_small(sz: usize) -> *mut libc::c_void {
    raw_alloc(sz) as *mut libc::c_void
}

/// Gives back a block that [`mi_malloc`] gave, or an object of Lean's, whatever its size (spec 010 FR92).
#[cfg(feature = "runtime")]
#[abi]
pub unsafe extern "C-unwind" fn mi_free(p: *mut libc::c_void) {
    // SAFETY: I5: as [`dealloc`]; or null, or a block that `mi_malloc` took from the C library.
    unsafe {
        if in_a_segment(p.addr()) {
            free_block(p.cast())
        } else if !free_big(p.addr()) {
            libc::free(p)
        }
    }
}

/// The segments mapped so far (they are never unmapped): the heap memory the process holds.
static SEGMENT_COUNT: AtomicUsize = AtomicUsize::new(0);

/// The number of segments the allocator has mapped (4 MiB each), for tests and statistics.
pub fn segment_count() -> usize {
    SEGMENT_COUNT.load(Ordering::Relaxed)
}

/// Every address that a system gives lies below 2 to this power.
const ADDRESS_BITS: usize = 48;

/// Where the segments are: a bit for each place of the address space that one may have. (8 MiB, of which a page is touched
/// for each 128 GiB that hold one.)
static SEGMENT_AT: [AtomicU64; 1 << (ADDRESS_BITS - SEG_SHIFT - 6)] =
    [const { AtomicU64::new(0) }; 1 << (ADDRESS_BITS - SEG_SHIFT - 6)];

/// Whether the address lies in one of the heaps' segments, or of those that all threads share. (Whoever has a block of one got it after the segment was noted.)
#[inline(always)]
fn in_a_segment(p: usize) -> bool {
    let at = p >> SEG_SHIFT;
    let noted = SEGMENT_AT.get(at / 64);
    noted.is_some_and(|bits| bits.load(Ordering::Relaxed) >> (at % 64) & 1 != 0)
}

/// spec 010 FR34: one heap's memory (or the segment pool's), in bytes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HeapUse {
    /// Blocks handed out: live Lean objects and the Rust allocations this heap serves (a block
    /// another thread freed onto its page's remote list is free, though its thread has not taken
    /// the list back yet).
    pub live: usize,
    /// Free blocks of the pages that hold blocks (freed, on a remote list included, or carved and
    /// not handed out yet): touched memory, resident.
    pub free_in_pages: usize,
    /// The rest of those pages: never carved into blocks yet (a page is carved 4 KiB at a time),
    /// and the bytes past a page's last block. Resident only if the page was used before and not
    /// given back.
    pub untouched: usize,
    /// Wholly free pages whose memory is resident (used, not given back yet).
    pub free_pages: usize,
    /// Wholly free pages whose memory is not resident (given back, or never touched).
    pub purged: usize,
    /// Segments (4 MiB each, page headers included).
    pub segments: usize,
}

impl HeapUse {
    fn add(&mut self, o: &HeapUse) {
        self.live += o.live;
        self.free_in_pages += o.free_in_pages;
        self.untouched += o.untouched;
        self.free_pages += o.free_pages;
        self.purged += o.purged;
        self.segments += o.segments;
    }

    /// The memory these segments may hold resident: everything but the purged pages and the
    /// untouched parts of pages.
    pub fn resident(&self) -> usize {
        self.live + self.free_in_pages + self.free_pages + self.segments * SEG_HEADER
    }
}

/// spec 010 FR34: one heap of [`HeapStats`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HeapLine {
    /// The id of the thread that owns it; 0 for a heap an exited thread abandoned (until another
    /// thread adopts it).
    pub tid: usize,
    /// Whether it is the calling thread's.
    pub mine: bool,
    pub usage: HeapUse,
}

/// spec 010 FR34: the C library's heap (glibc's `mallinfo2`): the runtime's blocks above
/// `MEDIUM_MAX`, the Rust allocations it does not serve, and the C library's own.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MallocUse {
    /// Bytes the arenas took from the system (`arena`).
    pub arena: usize,
    /// Bytes of the blocks mapped one by one (`hblkhd`).
    pub mmapped: usize,
    /// Bytes of the arenas in use (`uordblks`) and free (`fordblks`).
    pub in_use: usize,
    pub free: usize,
}

/// spec 010 FR34: a census of the memory of the small-object allocator, per heap, and of the C
/// library's heap.
#[derive(Clone, Debug, Default)]
pub struct HeapStats {
    pub heaps: Vec<HeapLine>,
    /// The empty segments no heap holds (`sweep_heap` pools them for any heap's next growth).
    pub pool: HeapUse,
    /// The segments of the objects made in [`persistent`] (spec 010 FR64), which no thread has for good.
    pub persistent: HeapUse,
    /// The bytes of those that somebody asked for by itself, which lie in no segment (spec 003 FR33, `for_good`).
    pub for_good: usize,
    /// The segments of the blocks above `MEDIUM_MAX` that no thread has for itself (spec 010 FR131).
    pub shared: HeapUse,
    /// Every heap's, the pool's and those.
    pub total: HeapUse,
    /// glibc's `mallinfo2`, where the C library has it.
    pub malloc: Option<MallocUse>,
    /// With `SLEAN_LOG=heap-survivors`, the live blocks of each other thread's heap whose live
    /// blocks are under a quarter of its resident memory ([`Survivors`]).
    pub survivors: Vec<Survivors>,
}

/// spec 010 FR34: the live blocks of a mostly free heap (`SLEAN_LOG=heap-survivors`): what keeps
/// its pages resident once most of their blocks are free, by object kind (a Lean object's tag,
/// field count and reference count class: `st`, `mt` or persistent `p`; a Rust allocation this
/// heap serves reads as some kind too) and block size, with the free bytes each kind keeps
/// resident in the sparse pages it is found in (pages under an eighth live: each of their free
/// bytes shared among their live blocks), the most of those first.
#[derive(Clone, Debug, Default)]
pub struct Survivors {
    pub tid: usize,
    pub live: usize,
    pub resident: usize,
    /// (kind, block size, blocks, bytes, free bytes kept in sparse pages), at most
    /// [`SURVIVOR_KINDS`].
    pub kinds: Vec<(String, u32, usize, usize, usize)>,
    /// The first strings among them (at most 40 bytes each, at most [`SURVIVOR_STRINGS`]).
    pub strings: Vec<String>,
}

const SURVIVOR_KINDS: usize = 12;
const SURVIVOR_STRINGS: usize = 8;

/// [`Survivors`] of the segments `segs` (one heap's): every assigned page's carved blocks that are
/// on neither of its free lists. The lists are read as they are (a census: a busy heap reads as a
/// mix of before and after), each link checked to be a block of the page before it is followed,
/// so a list changing under the walk can only miscount; segments are never unmapped (I1).
fn survivors_of(segs: &[usize], s: &mut Survivors) {
    let mut kinds: std::collections::HashMap<(String, u32), (usize, usize, usize)> =
        std::collections::HashMap::new();
    let mut free: Vec<bool> = Vec::new();
    // (a page's blocks as they were: its thread may take them, give them back and give their memory to the system meanwhile)
    let mut blocks = vec![0u64; PAGE_SIZE / 8];
    for &seg in segs {
        let seg = seg as *mut Segment;
        for i in 0..PAGES_PER_SEG {
            // SAFETY: I1: a live segment's page header, read volatile as in `heap_stats`; the
            // blocks copied lie in the page's carved range, this heap's memory, whatever they hold.
            unsafe {
                let pg = &raw mut (*seg).pages[i];
                if !(&raw const (*pg).assigned).read_volatile() {
                    continue;
                }
                let bsize = (&raw const (*pg).block_size).read_volatile() as usize;
                let start = (&raw const (*pg).start).read_volatile() as usize;
                let bump = (&raw const (*pg).bump).read_volatile() as usize;
                let page_end = (start & !(PAGE_SIZE - 1)) + PAGE_SIZE;
                if bsize < 8 || bump < start || bump > page_end {
                    continue;
                }
                let n = (bump - start) / bsize;
                let blocks = &mut blocks[..n * bsize / 8];
                if !slean_os::copies_if_there(start, blocks) {
                    continue;
                }
                let word = |at: usize| blocks[(at - start) / 8];
                free.clear();
                free.resize(n, false);
                let mut mark = |mut b: usize, max: usize| {
                    for _ in 0..max {
                        if b < start || b >= start + n * bsize || (b - start) % bsize != 0 {
                            break;
                        }
                        let k = (b - start) / bsize;
                        if free[k] {
                            break;
                        }
                        free[k] = true;
                        b = word(b) as usize;
                    }
                };
                mark((&raw const (*pg).free).read_volatile() as usize, n);
                let w = (*pg).thread_free.load(Ordering::Relaxed);
                mark(tf_head(pg, w) as usize, tf_count(w) as usize);
                let live = free.iter().filter(|f| !**f).count();
                // a sparse page's free bytes, shared among its live blocks
                let kept = if live > 0 && live * 8 < n {
                    (n - live) * bsize / live
                } else {
                    0
                };
                for (k, _) in free.iter().enumerate().filter(|(_, f)| !**f) {
                    let o = start + k * bsize;
                    let h = word(o);
                    let (rc, other, tag) = (h as u32 as i32, (h >> 48) as u8, (h >> 56) as u8);
                    let class = match rc {
                        0 => "p",
                        r if r > 0 => "st",
                        _ => "mt",
                    };
                    let kind = match tag {
                        0..=244 => format!("ctor {tag}/{other} {class}"),
                        245 => format!("closure {class}"),
                        246 => format!("array {class}"),
                        247 => format!("struct array {class}"),
                        248 => format!("scalar array {class}"),
                        249 => format!("string {class}"),
                        250 => format!("mpz {class}"),
                        251 => format!("thunk {class}"),
                        252 => format!("task {class}"),
                        253 => format!("ref {class}"),
                        254 => format!("external {class}"),
                        _ => "other".to_string(),
                    };
                    if tag == 249 && s.strings.len() < SURVIVOR_STRINGS && bsize > 32 {
                        // `lean_string_object`: its header, then size (with the NUL), capacity
                        // and length, then the bytes
                        let size = word(o + 8) as usize;
                        let len = size.saturating_sub(1).min(40).min(bsize - 32);
                        let bytes =
                            (0..len.div_ceil(8)).flat_map(|i| word(o + 32 + i * 8).to_ne_bytes());
                        let bytes: Vec<u8> = bytes.take(len).collect();
                        s.strings.push(String::from_utf8_lossy(&bytes).into_owned());
                    }
                    // fits: a block of at most `MEDIUM_MAX` bytes
                    let e = kinds.entry((kind, bsize as u32)).or_insert((0, 0, 0));
                    e.0 += 1;
                    e.1 += bsize;
                    e.2 += kept;
                }
            }
        }
    }
    let mut kinds: Vec<_> = kinds
        .into_iter()
        .map(|((k, z), (n, b, kept))| (k, z, n, b, kept))
        .collect();
    kinds.sort_by(|a, b| (b.4, b.3).cmp(&(a.4, a.3)).then_with(|| a.0.cmp(&b.0)));
    kinds.truncate(SURVIVOR_KINDS);
    s.kinds = kinds;
}

impl core::fmt::Display for HeapStats {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let mib = |b: usize| b as f64 / (1 << 20) as f64;
        let line = |f: &mut core::fmt::Formatter<'_>, what: &str, u: &HeapUse| {
            writeln!(
                f,
                "{what}: live {:.1} MiB, free in pages {:.1} MiB, untouched {:.1} MiB, free pages {:.1} MiB, purged {:.1} MiB, {} segments",
                mib(u.live),
                mib(u.free_in_pages),
                mib(u.untouched),
                mib(u.free_pages),
                mib(u.purged),
                u.segments
            )
        };
        line(f, "heaps", &self.total)?;
        for h in &self.heaps {
            let who = match (h.tid, h.mine) {
                (0, _) => "  heap (abandoned)".to_string(),
                (t, true) => format!("  heap {t:#x} (this thread)"),
                (t, false) => format!("  heap {t:#x}"),
            };
            line(f, &who, &h.usage)?;
        }
        line(f, "  pool", &self.pool)?;
        line(f, "  persistent", &self.persistent)?;
        line(f, "  blocks that all share", &self.shared)?;
        writeln!(
            f,
            "  persistent, asked for by itself: {:.1} MiB",
            mib(self.for_good)
        )?;
        for s in &self.survivors {
            writeln!(
                f,
                "  survivors of heap {:#x} (live {:.1} MiB of {:.1} MiB resident):",
                s.tid,
                mib(s.live),
                mib(s.resident)
            )?;
            for (kind, size, n, bytes, kept) in &s.kinds {
                writeln!(
                    f,
                    "    {kind}, {size} B: {n} blocks, {:.1} MiB, keeping {:.1} MiB free in sparse pages",
                    mib(*bytes),
                    mib(*kept)
                )?;
            }
            if !s.strings.is_empty() {
                writeln!(f, "    strings: {:?}", s.strings)?;
            }
        }
        if let Some(m) = &self.malloc {
            writeln!(
                f,
                "malloc: arenas {:.1} MiB ({:.1} MiB in use, {:.1} MiB free), mapped blocks {:.1} MiB",
                mib(m.arena),
                mib(m.in_use),
                mib(m.free),
                mib(m.mmapped)
            )?;
        }
        Ok(())
    }
}

/// spec 010 FR34: a census of this allocator's memory: per heap (its thread's, and the heaps exited
/// threads abandoned), the segment pool and their total; with glibc, `mallinfo2`'s. For
/// diagnostics: the segments are walked under the registry's lock (the pool's held too), but the
/// counts of the pages other threads own are read as they are (a busy heap reads as a mix of
/// before and after). It allocates nothing while it holds the locks.
pub fn heap_stats() -> HeapStats {
    let mine = TLS.with(|t| [t.heap.get(), t.other.get()].map(|heap| heap as usize));
    // One entry per segment, gathered under the locks into storage reserved before them (an
    // allocation could need a new segment, whose registration takes the registry's lock).
    let mut per_seg: Vec<(usize, usize, HeapUse, usize)> = Vec::new();
    loop {
        per_seg.reserve(segment_count() + 16);
        let head = SEGMENTS.lock();
        let _pool = POOL.newest.lock();
        if segment_count() > per_seg.capacity() {
            continue;
        }
        let mut seg = head.get() as *mut Segment;
        while !seg.is_null() {
            // SAFETY: I1: the registry, walked under its lock, links live segments whose page
            // headers stay mapped; a segment's heap changes under the registry's lock (held) and a
            // heap is never freed (I3). The pages' counts are plain fields their owners write:
            // read volatile, as a census.
            unsafe {
                let heap = (*seg).heap as usize;
                let tid = if heap == 0 {
                    0
                } else {
                    (&raw const (*(heap as *const Heap)).tid).read_volatile()
                };
                let mut u = HeapUse {
                    segments: 1,
                    ..HeapUse::default()
                };
                let persistent = heap == persistent_heap() as usize;
                if persistent {
                    u.live = (&raw const (*seg).at).read_volatile() - (seg as usize + SEG_HEADER);
                    u.purged = SEG_SIZE - SEG_HEADER - u.live;
                }
                for i in 0..if persistent { 0 } else { PAGES_PER_SEG } {
                    let pg = &raw const (*seg).pages[i];
                    let span = if i == 0 {
                        PAGE_SIZE - SEG_HEADER
                    } else {
                        PAGE_SIZE
                    };
                    if (&raw const (*pg).assigned).read_volatile() {
                        // the blocks other threads freed onto its remote list are free, though
                        // `used` counts them until its owner takes the list
                        let remote = tf_count((*pg).thread_free.load(Ordering::Relaxed)) as usize;
                        let used = ((&raw const (*pg).used).read_volatile() as usize)
                            .saturating_sub(remote);
                        let bsize = (&raw const (*pg).block_size).read_volatile() as usize;
                        let start = (&raw const (*pg).start).read_volatile() as usize;
                        let bump = (&raw const (*pg).bump).read_volatile() as usize;
                        // the blocks carved so far (a page is carved 4 KiB at a time)
                        let carved = bump.saturating_sub(start).min(span);
                        let live = used.saturating_mul(bsize).min(carved);
                        u.live += live;
                        u.free_in_pages += carved - live;
                        u.untouched += span - carved;
                    } else if (&raw const (*pg).purged).read_volatile() {
                        u.purged += span;
                    } else {
                        u.free_pages += span;
                    }
                }
                if per_seg.len() < per_seg.capacity() {
                    per_seg.push((heap, tid, u, seg as usize));
                }
                seg = (*seg).registered_next;
            }
        }
        break;
    }
    let mut stats = HeapStats::default();
    let mut index: std::collections::BTreeMap<usize, usize> = std::collections::BTreeMap::new();
    for (heap, tid, u, _) in &per_seg {
        stats.total.add(u);
        if *heap == 0 {
            stats.pool.add(u);
            continue;
        }
        if *heap == persistent_heap() as usize {
            stats.persistent.add(u);
            continue;
        }
        let i = *index.entry(*heap).or_insert_with(|| {
            stats.heaps.push(HeapLine {
                tid: *tid,
                mine: mine.contains(heap),
                usage: HeapUse::default(),
            });
            stats.heaps.len() - 1
        });
        stats.heaps[i].usage.add(u);
    }
    #[cfg(feature = "runtime")]
    {
        stats.for_good = crate::for_good::bytes();
    }
    stats.shared = SHARED.holds();
    stats.total.add(&stats.shared);
    stats.malloc = malloc_use();
    if slean_base::log("heap-survivors").is_some() {
        for (&heap, &i) in &index {
            let line = stats.heaps[i];
            if line.mine || line.usage.live * 4 >= line.usage.resident() {
                continue;
            }
            let segs: Vec<usize> = per_seg
                .iter()
                .filter(|p| p.0 == heap)
                .map(|p| p.3)
                .collect();
            let mut s = Survivors {
                tid: line.tid,
                live: line.usage.live,
                resident: line.usage.resident(),
                ..Survivors::default()
            };
            survivors_of(&segs, &mut s);
            stats.survivors.push(s);
        }
    }
    stats
}

/// glibc's `mallinfo2` (looked up at run time: glibc 2.33 and later), `None` elsewhere.
fn malloc_use() -> Option<MallocUse> {
    #[cfg(all(target_os = "linux", target_env = "gnu", feature = "runtime"))]
    {
        let f = slean_os::objects::symbol(c"mallinfo2");
        if f.is_null() {
            return None;
        }
        // SAFETY: glibc's `mallinfo2`, found by its name: no argument, the struct returned by value,
        // each arena read under its lock.
        let m = unsafe {
            std::mem::transmute::<*mut core::ffi::c_void, unsafe extern "C" fn() -> libc::mallinfo2>(
                f,
            )()
        };
        Some(MallocUse {
            arena: m.arena,
            mmapped: m.hblkhd,
            in_use: m.uordblks,
            free: m.fordblks,
        })
    }
    #[cfg(not(all(target_os = "linux", target_env = "gnu", feature = "runtime")))]
    None
}

/// `lean_alloc_memory` (Lean v4.37's object.cpp, `mi_malloc` there): `sz` bytes for C code, aligned as the C library's
/// `malloc` aligns them, to 16 bytes from 16 bytes up: a block of the thread's heap up to `MEDIUM_MAX`, one of [`raw_alloc`]'s past
/// it, so that `lean_dealloc` frees either. Never a block of a persistent region, inside [`persistent`] too: C code writes
/// into it and frees it, which a closed region refuses (spec 003 FR33). Out of memory aborts.
///
/// # Safety
/// None beyond allocator initialization.
#[abi]
pub unsafe extern "C-unwind" fn lean_alloc_memory(sz: usize) -> *mut libc::c_void {
    // (asked before the size is rounded, which would wrap for the last 15 sizes)
    if sz > MEDIUM_MAX {
        return raw_alloc(sz) as *mut libc::c_void;
    }
    let size = heap_size(sz.max(1), if sz >= 16 { 16 } else { 8 });
    // SAFETY: as `alloc_block_now`, for a size of this heap's (`MEDIUM_MAX` is a multiple of 16).
    unsafe { alloc_block(size, For::Rust) as *mut libc::c_void }
}

/// `lean_dealloc` (Lean v4.37): frees `sz` bytes from `lean_alloc_memory` or `lean_alloc_object`.
///
/// # Safety
/// `o` came from `lean_alloc_memory` or `lean_alloc_object` with `sz` bytes.
#[abi]
pub unsafe extern "C-unwind" fn lean_dealloc(o: *mut libc::c_void, sz: usize) {
    // SAFETY: I5: `o` came from one of them with `sz` bytes (the caller's contract).
    unsafe { dealloc(o as *mut lean_object, sz) }
}

/// The process holds the new segment at `seg`, and [`in_a_segment`] knows of it from here on.
fn note_segment(seg: usize) {
    SEGMENT_COUNT.fetch_add(1, Ordering::Relaxed);
    let at = seg >> SEG_SHIFT;
    SEGMENT_AT[at / 64].fetch_or(1 << (at % 64), Ordering::Relaxed);
}

pub(crate) fn register_segment(seg: usize) {
    note_segment(seg);
    let mut head = SEGMENTS.lock();
    // SAFETY: `seg` is a new segment, not yet in the list.
    unsafe { (*(seg as *mut Segment)).registered_next = head.get() as *mut Segment };
    head.set(seg);
}

/// slean-rt's heap as Rust's global allocator, for binaries whose runtime is slean-rt: blocks of
/// up to `MEDIUM_MAX` bytes aligned to at most [`MOST_ALIGNED`] come from the runtime's heap, without counting
/// heartbeats (Lean counts only its own objects); larger or more aligned ones from the C library.
pub struct RustAlloc;

/// spec 010 FR52: whether a block of `size` bytes aligned to `align` comes from the heap: up to
/// `MEDIUM_MAX` bytes aligned to at most [`MOST_ALIGNED`]. Hash tables are 16-aligned (hashbrown's 16-byte
/// control groups), as are 128-bit integers, and what shall have a line of the processor's cache to itself to 64 or 128: sent to the C library, whose arenas are few
/// (`glibc-arena-max`, spec 010 FR38), every thread's tables serialized on their locks.
#[inline(always)]
fn from_heap(size: usize, align: usize) -> bool {
    align <= MOST_ALIGNED && size <= MEDIUM_MAX
}

/// How far a block of the heap can be aligned: each size class above 1 KiB is a multiple of this.
const MOST_ALIGNED: usize = 128;

/// The size class a heap block of `size` bytes aligned to `align` is taken from: that of the next multiple of `align`, whose blocks are all aligned so (a page's
/// blocks start at its start, 256-aligned, and lie a class size apart: the sizes of 8 to 1024
/// bytes in steps of 8, then multiples of 128).
#[inline(always)]
fn heap_size(size: usize, align: usize) -> usize {
    (size + align - 1) & !(align - 1)
}

#[cfg(windows)]
unsafe extern "C" {
    fn _aligned_malloc(size: usize, alignment: usize) -> *mut libc::c_void;
    fn _aligned_free(memblock: *mut libc::c_void);
}

/// [`RustAlloc`]'s allocation of anything but a small block taken without the census: a medium
/// block, a block of the C library, or any block with the census on (`SLEAN_LOG=heap-sites`) or
/// in a `memcheck` build.
///
/// # Safety
/// `l` has a nonzero size (`GlobalAlloc::alloc`'s contract).
#[cold]
#[inline(never)]
unsafe fn rust_alloc_other(l: core::alloc::Layout) -> *mut u8 {
    // SAFETY: as `RustAlloc`'s `GlobalAlloc` impl states (the block routed by `from_heap`).
    unsafe {
        if from_heap(l.size(), l.align()) {
            let p = alloc_block(heap_size(l.size(), l.align()), For::Rust);
            if crate::heap_sites::on() {
                sites_alloc(p, l.size());
            }
            p
        } else if is_shared(l.size(), l.align()) {
            let p = take_shared(l.size(), false);
            if crate::heap_sites::on() {
                sites_alloc(p, l.size());
            }
            p
        } else {
            #[cfg(unix)]
            let p = {
                let mut p = null_mut();
                // spec 010 FR14: out of memory ends the process here, never through Rust's
                // allocation error handler (whose report takes std's backtrace lock)
                let error = libc::posix_memalign(&mut p, l.align().max(8), asked_of_c(l.size()));
                if error != 0 {
                    out_of_memory(l.size(), error);
                }
                large_blocks::comes(p.cast(), asked_of_c(l.size()), l.size());
                p as *mut u8
            };
            #[cfg(windows)]
            let p = {
                // UCRT `malloc` is 16-byte aligned on x86_64; only over-aligned blocks need
                // `_aligned_malloc` (paired with `_aligned_free` in `dealloc`).
                let p = if l.align() <= 16 {
                    libc::malloc(l.size().max(1))
                } else {
                    _aligned_malloc(l.size().max(1), l.align())
                };
                if p.is_null() {
                    out_of_memory(l.size(), last_error());
                }
                p as *mut u8
            };
            #[cfg(feature = "memcheck")]
            crate::memcheck::on_alloc(p);
            if crate::heap_sites::on() {
                sites_alloc(p, l.size());
            }
            p
        }
    }
}

/// [`RustAlloc`]'s release of a block of the C library, or of any block with the census on.
///
/// # Safety
/// `p` was allocated by [`RustAlloc`] with layout `l`.
#[cold]
#[inline(never)]
unsafe fn rust_dealloc_other(p: *mut u8, l: core::alloc::Layout) {
    if crate::heap_sites::on() {
        crate::heap_sites::forget(p);
    }
    // SAFETY: `p` was allocated by `alloc` with layout `l` (the caller's contract).
    unsafe {
        if from_heap(l.size(), l.align()) {
            free_block(p)
        } else if is_shared(l.size(), l.align()) {
            SHARED.free(p)
        } else {
            #[cfg(windows)]
            if l.align() > 16 {
                _aligned_free(p as *mut libc::c_void);
                return;
            }
            free_of_c(p, l.size())
        }
    }
}

// SAFETY: `alloc` returns null or a block of at least `l.size()` bytes aligned to `l.align()`
// (this heap's blocks are 8-aligned, others come from `posix_memalign` on Unix or
// `malloc`/`_aligned_malloc` on Windows), and `dealloc` and `realloc` route each block back by the
// same `from_heap(size, align)` and alignment tests, from the layout the block was allocated with.
unsafe impl core::alloc::GlobalAlloc for RustAlloc {
    // The methods that reach the heap's thread-local (`alloc_block`) are not inlined into the
    // allocator shim rustc generates in the binary's crate (`__rust_alloc`, `__rust_realloc`,
    // `__rust_alloc_zeroed`), which is compiled as an executable's code and so reaches a
    // thread-local of another crate with the initial-exec model: linked into `libleanshared.so`
    // from the same objects (spec 035 FR10), that one access made the library need static TLS
    // (`DF_STATIC_TLS`) for its whole 9 KB block, and `dlopen` refused it ("cannot allocate memory
    // in static TLS block"). Compiled here, the access is general-dynamic, which the linker relaxes
    // in an executable (spec 035 FR12).
    #[inline(never)]
    unsafe fn alloc(&self, l: core::alloc::Layout) -> *mut u8 {
        // spec 010 FR4: a small block (most of Rust's: 5.5 M of 5.6 M compiling
        // `Mathlib.Algebra.Group.Basic`) is popped from its bin's page with no register saved, its
        // bin looked up by its slot; anything else is a call of its own
        let (size, align) = (l.size(), l.align());
        if cfg!(feature = "memcheck")
            || crate::heap_sites::on()
            || align > MOST_ALIGNED
            || size > SMALL_MAX
        {
            // SAFETY: as the impl states.
            return unsafe { rust_alloc_other(l) };
        }
        // SAFETY: as `alloc_block_now`; the block's size (`size` rounded up to a multiple of `align`, which divides `SMALL_MAX`)
        // is at most `SMALL_MAX`, so its slot is one of `SMALL_BINS`, whose bins are
        // below `NBINS`.
        unsafe {
            let bin = *SMALL_BINS.get_unchecked((heap_size(size, align) + 7) >> 3) as usize;
            TLS.with(|t| {
                let pg = *(*t.heap.get()).direct.get_unchecked(bin);
                let b = (*pg).free;
                if b.is_null() {
                    return alloc_slow(bin, For::Rust);
                }
                (*pg).free = (*b).next;
                (*pg).used += 1;
                b as *mut u8
            })
        }
    }

    #[inline(never)]
    unsafe fn alloc_zeroed(&self, l: core::alloc::Layout) -> *mut u8 {
        // SAFETY: as the impl states; a block of this heap is cleared here, and `calloc`'s comes
        // cleared (16-aligned, as the C library's blocks are).
        unsafe {
            if is_shared(l.size(), l.align()) {
                let p = take_shared(l.size(), true);
                if crate::heap_sites::on() {
                    sites_alloc(p, l.size());
                }
                return p;
            }
            if !from_heap(l.size(), l.align()) && l.align() <= 16 && cfg!(not(feature = "memcheck"))
            {
                // spec 010 FR23: the C library skips clearing fresh mmapped memory, so a large
                // zeroed block's untouched pages stay out of the resident set (the default
                // `alloc` plus a memset made every page resident at once)
                let p = libc::calloc(1, asked_of_c(l.size().max(1))) as *mut u8;
                if p.is_null() {
                    out_of_memory(l.size(), last_error());
                }
                large_blocks::comes(p, asked_of_c(l.size()), l.size());
                if crate::heap_sites::on() {
                    sites_alloc(p, l.size());
                }
                return p;
            }
            let p = self.alloc(l);
            if !p.is_null() {
                core::ptr::write_bytes(p, 0, l.size());
            }
            p
        }
    }

    #[inline]
    unsafe fn dealloc(&self, p: *mut u8, l: core::alloc::Layout) {
        // spec 010 FR4: a block of this heap goes back with no register saved (the page's slow
        // paths are tail calls); the census's note and the C library's blocks are a call of their
        // own
        if crate::heap_sites::on() || !from_heap(l.size(), l.align()) {
            // SAFETY: as below.
            return unsafe { rust_dealloc_other(p, l) };
        }
        // SAFETY: `p` was allocated by `alloc` with layout `l` (`GlobalAlloc`'s contract): a block
        // of this heap (`from_heap`).
        unsafe { free_block(p) }
    }

    #[inline(never)]
    unsafe fn realloc(&self, p: *mut u8, l: core::alloc::Layout, new_size: usize) -> *mut u8 {
        // SAFETY: `p` was allocated with layout `l` and `new_size` is a valid size for its
        // alignment (`GlobalAlloc`'s contract); a block that stays with the C library is resized
        // in place, any other is copied into a new one before the old one is freed.
        unsafe {
            let shared = [l.size(), new_size].map(|size| is_shared(size, l.align()));
            if shared == [true; 2] && SHARED.has(p, new_size) {
                if crate::heap_sites::on() {
                    crate::heap_sites::forget(p);
                    sites_alloc(p, new_size);
                }
                return p;
            }
            // the C library's blocks are 16-aligned (with `memcheck`, the old block is quarantined)
            if cfg!(not(feature = "memcheck"))
                && shared == [false; 2]
                && !from_heap(l.size(), l.align())
                && !from_heap(new_size, l.align())
                && l.align() <= 16
                && large_blocks::may_get_another_size(l.size())
            {
                large_blocks::gets_another_size(p, asked_of_c(l.size()), l.size());
                let q = libc::realloc(p as *mut libc::c_void, asked_of_c(new_size)) as *mut u8;
                if q.is_null() {
                    out_of_memory(new_size, last_error());
                }
                large_blocks::comes(q, asked_of_c(new_size), new_size);
                if crate::heap_sites::on() {
                    crate::heap_sites::forget(p);
                    sites_alloc(q, new_size);
                }
                return q;
            }
            let n = core::alloc::Layout::from_size_align_unchecked(new_size, l.align());
            let q = self.alloc(n);
            if !q.is_null() {
                core::ptr::copy_nonoverlapping(p, q, l.size().min(new_size));
                self.dealloc(p, l);
            }
            q
        }
    }
}

/// The allocator the blocks come from.
const HUGE_INNER: RustAlloc = RustAlloc;

/// Blocks at least this large ask for huge pages.
const HUGE_MIN: usize = 4 << 20;

/// spec 014 FR51: the global allocator of the plain `slean` build and of `slean-kcheck` (no Lean
/// runtime linked): [`RustAlloc`] (slean-rt's heap for small blocks, the system allocator for
/// large ones), with `MADV_HUGEPAGE` on the whole huge pages inside every block of at least 4 MB
/// (on Linux). Checking a large export reads gigabytes at
/// random (terms, values, the kernel workers' tables), and with 4 KB pages most of those reads
/// also miss the TLB; on systems whose transparent huge pages are left to `madvise` (as on many
/// Linux distributions), only memory that asks for them gets them. With them, LTS checked in
/// 18.5 s instead of 23.5 s.
pub struct HugePageAlloc;

/// Asks for huge pages on the whole huge pages of `size` bytes at `p`.
#[inline]
fn huge_hint(p: *mut u8, size: usize) {
    if !p.is_null() && size >= HUGE_MIN {
        let from = p.addr().next_multiple_of(HUGE_PAGE);
        let to = (p.addr() + size) & !(HUGE_PAGE - 1);
        slean_os::pages::on_huge_pages(from, to - from);
    }
}

// SAFETY: every method passes its arguments on to `HUGE_INNER` unchanged, so the `GlobalAlloc`
// contract holds as it does for `HUGE_INNER` (which routes each block back by its layout); `huge_hint`
// reads and writes no memory.
unsafe impl core::alloc::GlobalAlloc for HugePageAlloc {
    #[inline]
    unsafe fn alloc(&self, l: core::alloc::Layout) -> *mut u8 {
        // SAFETY: the caller's guarantees for `alloc`, passed on.
        let p = unsafe { HUGE_INNER.alloc(l) };
        huge_hint(p, l.size());
        p
    }

    #[inline]
    unsafe fn alloc_zeroed(&self, l: core::alloc::Layout) -> *mut u8 {
        // SAFETY: the caller's guarantees for `alloc_zeroed`, passed on.
        let p = unsafe { HUGE_INNER.alloc_zeroed(l) };
        huge_hint(p, l.size());
        p
    }

    #[inline]
    unsafe fn realloc(&self, p: *mut u8, l: core::alloc::Layout, new_size: usize) -> *mut u8 {
        // SAFETY: the caller's guarantees for `realloc` (`p` came from this allocator, which is
        // `HUGE_INNER`'s), passed on.
        let q = unsafe { HUGE_INNER.realloc(p, l, new_size) };
        huge_hint(q, new_size);
        q
    }

    #[inline]
    unsafe fn dealloc(&self, p: *mut u8, l: core::alloc::Layout) {
        // SAFETY: the caller's guarantees for `dealloc` (`p` came from `HUGE_INNER`), passed on.
        unsafe { HUGE_INNER.dealloc(p, l) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR126: whichever lock of the heap's another thread has as the process forks, the new process finds all of them free, and goes on with the heap.
    #[cfg(all(unix, feature = "runtime"))]
    #[test]
    fn a_new_process_finds_each_lock_of_the_heap_free() {
        const NAME: &str = "a_new_process_finds_each_lock_of_the_heap_free";
        use crate::task::tests::{alone_in, forks_beside};
        /// Forks as its thread ends, when what else is the thread's is gone.
        struct AtItsEnd(fn());
        impl Drop for AtItsEnd {
            fn drop(&mut self) {
                forks_beside(|| SEGMENTS.lock(), self.0);
            }
        }
        thread_local! {
            static AT_ITS_END: Cell<Option<AtItsEnd>> = const { Cell::new(None) };
        }
        let goes_on = || {
            word_locks().for_each(|its| drop(its.lock()));
            drop(big());
            // (some segments of the heap's, and of those that all threads share)
            use core::alloc::GlobalAlloc as _;
            for (size, many) in [(4 << 10, 3 << 10), (100 << 10, 100)] {
                let l = core::alloc::Layout::from_size_align(size, 8).unwrap();
                // SAFETY: blocks of that size, each freed once.
                unsafe {
                    let all: Vec<_> = (0..many).map(|_| RustAlloc.alloc(l)).collect();
                    all.into_iter().for_each(|p| RustAlloc.dealloc(p, l));
                }
            }
        };
        alone_in("alloc", NAME, || {
            // (the C library is told as the first heap begins)
            goes_on();
            for at in 0..word_locks().count() {
                forks_beside(|| word_locks().nth(at).map(WordLock::lock), goes_on);
            }
            forks_beside(big, goes_on);
            // (one that this thread has itself, as a signal's handler may find it)
            let mut its = Some(SEGMENTS.lock());
            forks_beside(
                || (),
                || {
                    its.take();
                    goes_on();
                },
            );
            drop(its);
            let ends = slean_base::thread::spawn(move || {
                AT_ITS_END.set(Some(AtItsEnd(goes_on)));
                forks_beside(|| SEGMENTS.lock(), goes_on);
            });
            ends.join().expect("a thread that forks as it ends");
        });
    }

    /// spec 010 FR13, FR120: a thread leaves each of its heaps to later threads of the same kind though none of its thread-local variables is as it was by then: on macOS their memory has been given back before the C
    /// library calls [`abandon_at_exit`], and whoever asks for one gets it as in a new thread. Here the thread itself puts them to that, and in the second round takes a block once more behind it, as a thread's other
    /// ends do, which is a third heap. (Red first, on every system: 1.29.0 looked for the heaps in these variables.)
    #[cfg(all(unix, feature = "runtime", not(feature = "memcheck")))]
    #[test]
    fn a_thread_leaves_its_heaps_without_its_variables() {
        const NAME: &str = "a_thread_leaves_its_heaps_without_its_variables";
        // What the lists have, the last that came first, and the threads that these heaps say.
        let left = || {
            ABANDONED.each_ref().map(|list| {
                let mut its = Vec::new();
                let mut heap = list.lock().get() as *mut Heap;
                while !heap.is_null() {
                    // SAFETY: I3: a live heap, which nobody takes meanwhile: there's no other thread.
                    unsafe {
                        assert_eq!((*heap).tid, 0);
                        its.push(heap as usize);
                        heap = (*heap).abandoned_next;
                    }
                }
                its
            })
        };
        crate::task::tests::alone_in("alloc", NAME, || {
            for takes_one_more in [false, true] {
                let ends = move || {
                    let block = || {
                        let its = raw_alloc(64) as usize;
                        (TLS.with(|t| t.heap.get() as usize), its)
                    };
                    let own = block();
                    for_the_process(Some(true));
                    let stays = block();
                    for_the_process(Some(false));
                    TLS.with(|t| {
                        for its in [&t.heap, &t.other, &t.objects] {
                            its.set(empty_heap());
                        }
                    });
                    (own, stays, takes_one_more.then(block))
                };
                let (own, stays, more) = slean_base::thread::spawn(ends).join().unwrap();
                assert!(own.0 != stays.0 && more.is_none_or(|more| more.0 != own.0));
                let [of_own, of_what_stays] = left();
                let its = [Some(own), more].map(|its| its.map(|its| its.0));
                assert!(its.iter().flatten().all(|heap| of_own.contains(heap)));
                assert_eq!(of_what_stays, [stays.0]);
                // (whoever has the blocks frees them, whose heaps are nobody's)
                for (_, block) in [Some(own), Some(stays), more].into_iter().flatten() {
                    // SAFETY: a block that the thread took, freed once.
                    unsafe { dealloc(block as *mut lean_object, 64) };
                }
            }
            // (each heap was taken again in the second round, and is on its list once)
            assert_eq!(left().map(|its| its.len()), [2, 1]);
        });
    }

    /// Whether `p` lies in one of the heaps' segments.
    fn in_segment(p: *mut u8) -> bool {
        // SAFETY: a segment, which begins with its heap.
        in_a_segment(p.addr()) && unsafe { !(*segment_of(p)).heap.is_null() }
    }

    /// spec 010 FR38: of all sizes that an arena of glibc's may be asked for, each gives one that's no smaller and at most an eighth
    /// larger, and together they give eight for each doubling. (All of them are asked, so nothing is left to prove.) One that gets pages of its own gives whole huge pages, with glibc's own words, and the fewest
    /// that hold it.
    #[test]
    fn glibc_is_asked_for_few_sizes() {
        let sizes_up_to = |own_pages: usize| {
            let (mut sizes, mut last) = (0, 0);
            for size in MEDIUM_MAX + 1..=own_pages {
                let asked = asked_of_glibc(size, own_pages);
                assert!(
                    size <= asked && asked - size <= size / 8 && asked <= own_pages,
                    "{size}: {asked}"
                );
                if asked != last {
                    assert!(asked > last, "{size}: {asked} after {last}");
                    (sizes, last) = (sizes + 1, asked);
                }
            }
            sizes
        };
        assert_eq!(sizes_up_to(HUGE_PAGE), 48, "from 32 KiB to 2 MiB");
        assert_eq!(sizes_up_to(32 << 20), 80, "from 32 KiB to 32 MiB");
        for own_pages in [256 << 10, HUGE_PAGE, 32 << 20] {
            // (it's the same from 2 MiB to 2 MiB: so all of the first 2 MiB, and some of those behind them)
            let first = own_pages.max(HUGE_PAGE) + 1;
            let some =
                (first..first + HUGE_PAGE).chain((first..first + 9 * HUGE_PAGE).step_by(1009));
            let edges = (17..20).flat_map(|n| {
                let whole = n * HUGE_PAGE - GLIBCS_WORDS;
                [whole - 1, whole, whole + 1]
            });
            for size in some.chain(edges) {
                let whole = asked_of_glibc(size, own_pages) + GLIBCS_WORDS;
                assert_eq!(whole % HUGE_PAGE, 0, "{size}");
                let needed = size + GLIBCS_WORDS;
                assert!((needed..needed + HUGE_PAGE).contains(&whole), "{size}");
            }
            for size in [usize::MAX - HUGE_PAGE, usize::MAX - 1, usize::MAX] {
                assert_eq!(asked_of_glibc(size, own_pages), size);
            }
        }
        for size in [0, 1, MEDIUM_MAX] {
            assert_eq!(asked_of_c(size), size);
        }
    }

    /// spec 010 FR38: whoever asks, the C library gets it by classes: Rust's blocks, cleared ones, those that grow or shrink, and
    /// Lean's large objects.
    #[cfg(all(target_os = "linux", target_env = "gnu", not(feature = "memcheck")))]
    #[test]
    fn blocks_of_one_class_have_its_room() {
        use core::alloc::GlobalAlloc as _;
        const _: () = assert!(shared::MOST == 2 << 20);
        // SAFETY: each block is of the C library, asked for its room and freed once.
        unsafe {
            let layout = |size| core::alloc::Layout::from_size_align(size, 8).unwrap();
            let room = |p: *mut u8, size: usize| {
                let room = libc::malloc_usable_size(p.cast());
                RustAlloc.dealloc(p, layout(size));
                room
            };
            for size in [2_900_000, 3_100_000] {
                let least = 3 << 20;
                assert!(room(RustAlloc.alloc(layout(size)), size) >= least);
                assert!(room(RustAlloc.alloc_zeroed(layout(size)), size) >= least);
                for from in [2_200_000, 7_000_000] {
                    let p = RustAlloc.alloc(layout(from));
                    let p = RustAlloc.realloc(p, layout(from), size);
                    assert!(room(p, size) >= least);
                }
                #[cfg(feature = "runtime")]
                {
                    let o = raw_alloc(size);
                    assert!(libc::malloc_usable_size(o.cast()) >= least);
                    libc::free(o.cast());
                }
            }
        }
    }

    /// spec 010 FR52: Rust's aligned blocks (hash tables' and 128-bit integers' to 16, what has a cache line to itself to 64 or 128) of up to
    /// `MEDIUM_MAX` bytes come from the heap, aligned so, in each size class; larger ones, aligned so, from what all threads share (but where the memory checker has those, spec 010 FR131), and more aligned
    /// ones from the C library; a block that grows past `MEDIUM_MAX` and shrinks back keeps its bytes.
    #[test]
    fn aligned_blocks_come_from_the_heap() {
        use core::alloc::{GlobalAlloc, Layout};
        let classes = (0..NBINS).flat_map(|bin| [bin_size(bin) - 7, bin_size(bin)]);
        let sizes = (1..=64).chain([100, 1000, 1025, 1100, 4000, 20000]);
        let sizes: Vec<usize> = sizes.chain(classes).collect();
        let all = [16, 32, 64, MOST_ALIGNED];
        for (size, align) in all.iter().flat_map(|a| sizes.iter().map(|s| (*s, *a))) {
            let l = Layout::from_size_align(size, align).unwrap();
            // SAFETY: blocks of `l`, written within their size and freed with `l`.
            unsafe {
                let ps: Vec<*mut u8> = (0..40).map(|_| RustAlloc.alloc(l)).collect();
                for &p in &ps {
                    assert_eq!(p as usize % align, 0, "{l:?}");
                    assert!(in_segment(p), "{l:?} from the heap");
                    core::ptr::write_bytes(p, 0xab, size);
                }
                for p in ps {
                    RustAlloc.dealloc(p, l);
                }
            }
        }
        let all_s = cfg!(not(feature = "memcheck"));
        for (size, align, is_all_s) in [
            (64, 2 * MOST_ALIGNED, false),
            (MEDIUM_MAX + 1, 16, all_s),
            (MEDIUM_MAX + 1, 64, all_s),
            (shared::MOST, 64, all_s),
            (shared::MOST, 128, false),
            (shared::MOST + 1, 16, false),
        ] {
            let l = Layout::from_size_align(size, align).unwrap();
            // SAFETY: blocks of `l`, each freed with `l`.
            unsafe {
                let ps: Vec<*mut u8> = (0..40).map(|_| RustAlloc.alloc(l)).collect();
                for p in ps {
                    assert_eq!(p as usize % align, 0, "{l:?}");
                    assert!(
                        !in_segment(p) && in_a_segment(p.addr()) == is_all_s,
                        "{l:?}"
                    );
                    RustAlloc.dealloc(p, l);
                }
            }
        }
        // SAFETY: a 16-aligned block resized past `MEDIUM_MAX` and back, read within its size.
        unsafe {
            let l = Layout::from_size_align(48, 16).unwrap();
            let p = RustAlloc.alloc(l);
            core::ptr::write_bytes(p, 7, 48);
            let q = RustAlloc.realloc(p, l, MEDIUM_MAX + 64);
            assert!(!in_segment(q) && *q.add(47) == 7);
            let big = Layout::from_size_align(MEDIUM_MAX + 64, 16).unwrap();
            let r = RustAlloc.realloc(q, big, 32);
            assert!(in_segment(r) && r as usize % 16 == 0 && *r.add(31) == 7);
            RustAlloc.dealloc(r, Layout::from_size_align(32, 16).unwrap());
        }
    }

    /// spec 010 FR4: `lean_alloc_object` serves each size from a block of at least that size (a
    /// page's block, its bin looked up by slot up to the small objects' bound, then a medium block,
    /// then the C library's), unmarked as small (`m_cs_sz` 0), and the block takes `sz` bytes.
    #[cfg(feature = "abi")]
    #[test]
    fn objects_get_blocks_of_their_size() {
        for sz in [
            8,
            9,
            24,
            1023,
            1024,
            1025,
            4095,
            4096,
            4097,
            MEDIUM_MAX,
            MEDIUM_MAX + 1,
        ] {
            // SAFETY: a fresh object of `sz` bytes, written within them and freed once with its
            // size.
            unsafe {
                let o = lean_alloc_object(sz);
                assert_eq!((*o).m_cs_sz, 0, "size {sz}");
                if sz <= MEDIUM_MAX {
                    let pg = page_of(segment_of(o as *mut u8), o as *mut u8);
                    assert!((*pg).block_size as usize >= sz, "size {sz}");
                }
                core::ptr::write_bytes((o as *mut u8).add(8), 0xa5, sz - 8);
                dealloc(o, sz);
            }
        }
    }

    /// spec 010 FR4: `RustAlloc` serves a layout of up to the small objects' bound from a block of
    /// the bin of its size (rounded up to a multiple of its alignment), aligned as asked, and a larger or more
    /// aligned one from a medium block or the C library.
    #[test]
    fn rust_blocks_take_their_sizes_bin() {
        use core::alloc::{GlobalAlloc, Layout};
        for align in [1, 2, 4, 8, 16, 32, 64, 128, 256] {
            let sizes = (1..=SMALL_MAX + 200).chain([MEDIUM_MAX, MEDIUM_MAX + 1]);
            for size in sizes {
                let l = Layout::from_size_align(size, align).unwrap();
                // SAFETY: a block of `l`, written within its size and freed with `l`.
                unsafe {
                    let p = RustAlloc.alloc(l);
                    assert_eq!(p as usize % align, 0, "size {size} align {align}");
                    if from_heap(size, align) {
                        let pg = page_of(segment_of(p), p);
                        if size <= SMALL_MAX {
                            let bin = bin_of(heap_size(size, align));
                            assert_eq!((*pg).bin as usize, bin, "size {size} align {align}");
                        }
                        assert!(
                            (*pg).block_size as usize >= size,
                            "size {size} align {align}"
                        );
                    }
                    core::ptr::write_bytes(p, 0x5a, size);
                    RustAlloc.dealloc(p, l);
                }
            }
        }
    }

    /// spec 010 FR4: the allocator's size classes, cross-thread frees and segment reuse; a small
    /// object's bin looked up by its 8-byte slot is its size's.
    #[test]
    fn bins_cover_sizes() {
        for sz in 1..=SMALL_MAX {
            assert_eq!(SMALL_BINS[sz.div_ceil(8)] as usize, bin_of(sz), "size {sz}");
        }
        for sz in 1..=MEDIUM_MAX {
            let b = bin_of(sz);
            assert!(b < NBINS, "size {sz}");
            assert!(bin_size(b) >= sz, "size {sz} bin {b} holds {}", bin_size(b));
            if b > 0 {
                assert!(bin_size(b - 1) < sz, "size {sz} bin {b}: smaller bin fits");
            }
        }
        assert_eq!(bin_size(NBINS - 1), MEDIUM_MAX);
    }

    /// spec 010 FR4: a thread whose remote free claimed a full page (`TF_CLAIMED`, set by the
    /// compare-and-swap that put its block on the page's list) still links the page on its heap's
    /// remote page stack after that: the page's owner frees it, emptied or not, only once it took
    /// it off that stack. Freed while that thread linked it, the page could be reassigned, even to
    /// another heap: two threads then carved one page (blocks handed out twice, corrupt remote
    /// lists: segmentation faults in `sweep_heap` with 192 sessions in one process). The claiming
    /// free is staged here at that point, on this thread; another thread's ordinary free of the
    /// page's other block touches the page no more after its push.
    #[test]
    fn a_claimed_page_outlives_the_remote_free_that_claimed_it() {
        // SAFETY: blocks of this thread's heap, each freed once (the first two through the remote
        // list, as `free_remote` puts them there, the rest by `free_small`); the page header and
        // the heap's remote page stack are written as `free_remote` writes them.
        unsafe {
            // the largest blocks pages serve (`alloc_block`'s, past small objects' sizes)
            let size = MEDIUM_MAX;
            let blocks: Vec<*mut u8> = (0..8).map(|_| alloc_block(size, For::Rust)).collect();
            // two blocks of one page that is full: the allocations moved on to another page
            let page = |p: *mut u8| page_of(segment_of(p), p);
            let k = (0..blocks.len() - 2)
                .find(|&i| page(blocks[i]) == page(blocks[i + 1]) && (*page(blocks[i])).in_full)
                .expect("a full page of two blocks");
            let (a, b) = (blocks[k], blocks[k + 1]);
            let pg = page(a);
            assert_eq!((*pg).used, 2);
            assert_eq!(
                (*pg).thread_free.load(Ordering::SeqCst) & TF_FLAGS,
                TF_FULL,
                "marked full, its remote list empty"
            );
            // a thread's `free_remote` of `a`, at the point of having claimed the page with its
            // push, before linking the page on the heap's stack
            let off = (a as usize - page_base(pg)) >> 3;
            (*(a as *mut Block)).next = null_mut();
            (*pg).thread_free.store(
                (off << TF_OFF_SHIFT) | (1 << TF_COUNT_SHIFT) | TF_FULL | TF_CLAIMED,
                Ordering::SeqCst,
            );
            // another thread's free of `b`: an ordinary push, the page not touched after it
            free_remote(segment_of(b), pg, b as *mut Block);
            assert_eq!(tf_count((*pg).thread_free.load(Ordering::SeqCst)), 2);
            collect();
            assert!(
                (*pg).assigned,
                "a claimed page freed while its claimer may still link it"
            );
            // the claimer links the page: the next collect takes it off the stack, and frees it
            // with its remote list, unwalked
            let heap = (*segment_of(a)).heap;
            (*pg).remote_next = (*heap).remote_pages.load(Ordering::SeqCst);
            (*heap).remote_pages.store(pg, Ordering::SeqCst);
            collect();
            assert!(
                !(*pg).assigned,
                "an emptied page no thread touches is freed"
            );
            for (i, p) in blocks.into_iter().enumerate() {
                if i != k && i != k + 1 {
                    free_small(p as *mut lean_object);
                }
            }
        }
    }

    /// spec 010 FR4: blocks other threads freed come back to the owner whole, the remote list's
    /// head and count taken with one atomic operation: a full page whose blocks were all freed by
    /// another thread (the first free claiming it) hands them all out again.
    #[test]
    fn remote_frees_come_back_whole() {
        // SAFETY: blocks of this thread's heap, freed once each through the remote list (as
        // another thread's `free_remote` would), handed out again, and freed locally at the end.
        unsafe {
            let size = 2048;
            let page = |p: *mut u8| page_of(segment_of(p), p);
            let first = alloc_small(size) as *mut u8;
            let pg = page(first);
            let mut mine = vec![first];
            let mut others = Vec::new();
            loop {
                let p = alloc_small(size) as *mut u8;
                if page(p) != pg {
                    others.push(p);
                    break;
                }
                mine.push(p);
            }
            assert!((*pg).in_full, "the allocations moved on: the page is full");
            let n = mine.len();
            for &p in &mine {
                free_remote(segment_of(p), pg, p as *mut Block);
            }
            let w = (*pg).thread_free.load(Ordering::SeqCst);
            assert_eq!(tf_count(w), n as u32);
            assert_eq!(
                w & TF_FLAGS,
                TF_FULL | TF_CLAIMED,
                "the first free claimed the page"
            );
            let mut again = 0;
            for _ in 0..n + 64 {
                let p = alloc_small(size) as *mut u8;
                again += usize::from(page(p) == pg);
                others.push(p);
                if again == n {
                    break;
                }
            }
            assert_eq!(again, n, "every block freed remotely is handed out again");
            assert_eq!(tf_count((*pg).thread_free.load(Ordering::SeqCst)), 0);
            for p in others {
                free_small(p as *mut lean_object);
            }
        }
    }

    /// spec 010 FR29: a thread's identity (the thread pointer on Linux) is never 0, the same
    /// throughout the thread, and different for threads alive together, so a segment's owner
    /// check tells its thread from any other (the cross-thread frees themselves: the heap_* tests).
    #[test]
    fn thread_ids_tell_live_threads_apart() {
        let me = thread_id();
        assert_ne!(me, 0);
        assert_eq!(me, thread_id());
        // every thread reads its identity, then waits until all five have: they are alive together
        let all = std::sync::Arc::new(std::sync::Barrier::new(5));
        let others: Vec<_> = (0..4)
            .map(|_| {
                let all = all.clone();
                slean_base::thread::spawn(move || {
                    let id = thread_id();
                    all.wait();
                    id
                })
            })
            .collect();
        all.wait();
        let mut ids: Vec<usize> = others.into_iter().map(|t| t.join().unwrap()).collect();
        ids.push(me);
        let n = ids.len();
        ids.sort_unstable();
        ids.dedup();
        assert_eq!(ids.len(), n, "five live threads, five identities");
    }
}

#[cfg(all(test, feature = "abi"))]
mod mimalloc_abi {
    /// spec 010 FR1 (and spec 036): the allocation functions of each supported Lean's `lean.h`
    /// (built with mimalloc) are defined: v4.33 and v4.34 allocate small objects with
    /// `mi_malloc_small` (a plugin compiled against them failed to load: "undefined symbol:
    /// mi_malloc_small"), later versions with `mi_malloc`, and all free them with `mi_free`.
    #[test]
    fn every_supported_lean_h_allocator_entry_is_defined() {
        // SAFETY: blocks of the sizes asked, written within them, each freed once by `mi_free`.
        unsafe {
            for sz in [8usize, 24, 512, 1024] {
                let small = super::mi_malloc_small(sz) as *mut u8;
                let any = super::mi_malloc(sz) as *mut u8;
                assert!(!small.is_null() && !any.is_null());
                core::ptr::write_bytes(small, 0xa5, sz);
                core::ptr::write_bytes(any, 0x5a, sz);
                assert_eq!(*small.add(sz - 1), 0xa5);
                super::mi_free(small as *mut libc::c_void);
                super::mi_free(any as *mut libc::c_void);
            }
        }
    }

    /// spec 010 FR92: C code may take blocks of any size with `mi_malloc`, and give back none at all, as `free` does. (Red
    /// first: a block past 32 KiB, which came from the C library, was written into the heap of whatever segment lay below
    /// it, and `mi_free(NULL)` was a segmentation fault.)
    #[test]
    fn mi_free_takes_whatever_mi_malloc_gave() {
        // SAFETY: blocks of the sizes asked, written within them, each freed once by `mi_free`.
        unsafe {
            super::mi_free(core::ptr::null_mut());
            for _ in 0..3 {
                let sizes = [
                    0usize,
                    1,
                    32 << 10,
                    (32 << 10) + 1,
                    70_000,
                    5_000_000,
                    1 << 26,
                ];
                let blocks = sizes.map(|sz| {
                    let p = super::mi_malloc(sz) as *mut u8;
                    core::ptr::write_bytes(p, 0xa5, sz);
                    p
                });
                for (sz, p) in sizes.into_iter().zip(blocks) {
                    assert!(sz == 0 || *p == 0xa5 && *p.add(sz - 1) == 0xa5, "{sz}");
                    super::mi_free(p as *mut libc::c_void);
                }
            }
        }
    }
}

#[cfg(test)]
mod stress {
    use super::*;
    use slean_base::random::Random;

    unsafe fn fill(p: *mut u8, sz: usize, tag: u8) {
        // SAFETY: `p` is a fresh block of at least `sz` bytes (the callers' allocation).
        unsafe { core::ptr::write_bytes(p, tag, sz) }
    }

    unsafe fn check(p: *mut u8, sz: usize, tag: u8) {
        // SAFETY: `p` is a live block of at least `sz` bytes (the callers' allocation).
        let block = unsafe { core::slice::from_raw_parts(p, sz) };
        assert!(block.iter().all(|&b| b == tag), "block corrupted");
    }

    /// A fresh block of `sz` bytes filled with `tag`.
    fn filled(sz: usize, tag: u8) -> *mut u8 {
        // SAFETY: a block of `sz` bytes from `raw_alloc`, filled within its size.
        unsafe {
            let p = raw_alloc(sz) as *mut u8;
            fill(p, sz, tag);
            p
        }
    }

    /// Checks then frees a block of `filled`.
    fn release(p: usize, sz: usize, tag: u8) {
        // SAFETY: `p` is a live block of `sz` bytes from `filled`, freed once.
        unsafe {
            check(p as *mut u8, sz, tag);
            dealloc(p as *mut lean_object, sz);
        }
    }

    /// Random sizes, random frees, pages emptied and reused for other size classes.
    /// spec 010 FR4: the allocator's size classes, cross-thread frees and segment reuse.
    #[test]
    fn churn_single_thread() {
        let mut s = Random::new(0);
        let mut live: Vec<(usize, usize, u8)> = Vec::new();
        for round in 0..200_000 {
            if live.len() < 5000 || !s.chance(1, 3) {
                let most = if round % 7 == 0 { MEDIUM_MAX } else { 512 };
                let sz = 8 + s.below(most) / 8 * 8;
                let tag = s.bits() as u8;
                live.push((filled(sz, tag) as usize, sz, tag));
            } else {
                let i = s.below(live.len());
                let (p, sz, tag) = live.swap_remove(i);
                release(p, sz, tag);
            }
            // Periodically free almost everything so whole pages become empty.
            if round % 50_000 == 49_999 {
                for (p, sz, tag) in live.drain(..) {
                    release(p, sz, tag);
                }
            }
        }
        for (p, sz, tag) in live {
            release(p, sz, tag);
        }
    }

    /// spec 010 FR4, FR69, spec 035 FR7: the allocator's own locks (the abandoned heaps, the segment
    /// registry) exclude each other without allocating, as std's `Mutex` does on Darwin, and every
    /// one of 64 threads that want one at once gets its turns.
    #[test]
    fn word_locks_exclude_each_other() {
        static LOCK: super::WordLock = super::WordLock::new(0);
        let threads: Vec<_> = (0..64)
            .map(|_| {
                slean_base::thread::spawn(|| {
                    for _ in 0..2_000 {
                        let mut g = LOCK.lock();
                        let v = g.get();
                        std::hint::black_box(v);
                        g.set(v + 1);
                    }
                })
            })
            .collect();
        for t in threads {
            t.join().unwrap();
        }
        assert_eq!(LOCK.lock().get(), 128_000);
    }

    /// Blocks allocated on one thread and freed on others, while the owner keeps allocating.
    /// spec 010 FR4: the allocator's size classes, cross-thread frees and segment reuse.
    #[test]
    fn cross_thread_frees() {
        let (tx, rx) = std::sync::mpsc::sync_channel::<Vec<(usize, usize)>>(16);
        let consumers: Vec<_> = (0..3)
            .map(|_| std::sync::Arc::new(std::sync::Mutex::new(())))
            .collect();
        drop(consumers);
        let consumer = slean_base::thread::spawn(move || {
            while let Ok(batch) = rx.recv() {
                for (p, sz) in batch {
                    release(p, sz, 0x5a);
                }
            }
        });
        let mut s = Random::new(12345);
        for _ in 0..200 {
            let mut batch = Vec::new();
            for _ in 0..2000 {
                let sz = 8 + s.below(256) / 8 * 8;
                batch.push((filled(sz, 0x5a) as usize, sz));
            }
            tx.send(batch).unwrap();
        }
        drop(tx);
        consumer.join().unwrap();
        // The owner can still allocate after the remote frees (pages recycled).
        for _ in 0..100_000 {
            release(filled(64, 0) as usize, 64, 0);
        }
    }

    /// spec 010 FR85: the pool's segments give their memory back in the order in which they came, `keep` of them stay
    /// warm, those go to the next heap first, and one that gave its memory back is looked at no more.
    #[test]
    fn the_pool_gives_the_oldest_segment_s_memory_back_and_hands_out_the_newest() {
        let pool = Pool {
            newest: WordLock::new(0),
            oldest: AtomicUsize::new(0),
            warm: AtomicUsize::new(0),
            given_back: AtomicUsize::new(0),
        };
        assert!(pool.take().is_null() && !pool.give_back(0, |_| true));
        // SAFETY: fresh segments, which no list and no heap has; each is in this pool or in `seg` alone.
        unsafe {
            let seg: Vec<*mut Segment> = (0..5).map(|_| os_alloc_segment(false)).collect();
            let gave_back = |s: *mut Segment| (0..PAGES_PER_SEG).all(|i| (*s).pages[i].purged);
            for (i, &s) in seg.iter().enumerate() {
                // (one that gave its memory back before it came is no older than those that didn't)
                if i == 2 {
                    purge_segment(s);
                }
                pool.put(s, 10 * i as u32);
            }
            let warm = || pool.warm.load(Ordering::Relaxed);
            assert_eq!(warm(), 4);
            // those that came at 0 and 10: 30 and 40 have theirs still
            assert!(pool.give_back(0, |since| since <= 20));
            assert_eq!(warm(), 2);
            assert_eq!(
                seg.iter().map(|&s| gave_back(s)).collect::<Vec<_>>(),
                [true, true, true, false, false]
            );
            // all but the one that came last
            assert!(pool.give_back(1, |_| true));
            assert_eq!(
                (warm(), gave_back(seg[3]), gave_back(seg[4])),
                (1, true, false)
            );
            // that one goes first, and then the others, each once
            assert_eq!(pool.take(), seg[4]);
            assert_eq!((warm(), pool.oldest.load(Ordering::Relaxed)), (0, 0));
            pool.put(seg[4], 50);
            assert_eq!(pool.take(), seg[4]);
            let mut others: Vec<_> =
                std::iter::from_fn(|| Some(pool.take()).filter(|s| !s.is_null())).collect();
            others.sort();
            let mut four = seg[..4].to_vec();
            four.sort();
            assert_eq!(others, four);
            assert!(!pool.give_back(0, |_| true));
        }
    }

    /// spec 010 FR18: what came after a sweep looked at the clock has no age yet, also where the clock wraps around.
    #[test]
    fn what_came_later_has_no_age() {
        assert_eq!(
            [age(7, 7), age(7, 12), age(8, 7), age(1007, 7)],
            [0, 5, 0, 0]
        );
        assert_eq!([age(u32::MAX, 4), age(4, u32::MAX)], [5, 0]);
    }

    /// spec 010 FR18: a sweep keeps the pages that came free after it looked at the clock, as those that it frees itself
    /// do. (They were given back at once: 1 GiB that another thread had just freed, up to 990 MiB of it in one sweep.)
    #[test]
    #[cfg(not(feature = "memcheck"))]
    fn a_sweep_keeps_what_came_free_after_it_began() {
        slean_base::thread::spawn(|| {
            // SAFETY: blocks of this thread, each freed once; the pages of its own heap, which nobody else touches.
            unsafe {
                let mut blocks: Vec<*mut u8> = (0..4 * PAGE_SIZE / 64)
                    .map(|_| alloc_small(64) as *mut u8)
                    .collect();
                let kept = blocks.swap_remove(0);
                blocks
                    .drain(..)
                    .for_each(|p| free_small(p as *mut lean_object));
                let seg = segment_of(kept);
                let free = |i: &usize| !(*seg).pages[*i].assigned && !(*seg).pages[*i].purged;
                let pages: Vec<usize> = (0..PAGES_PER_SEG).filter(free).collect();
                assert!(pages.len() >= 2, "{pages:?}");
                let later = now_ms() + 1000;
                pages.iter().for_each(|&i| (*seg).pages[i].since = later);
                assert!(collect(), "they stay for a later sweep");
                assert_eq!(
                    pages.into_iter().filter(|i| !free(i)).collect::<Vec<_>>(),
                    []
                );
                free_small(kept as *mut lean_object);
            }
        })
        .join()
        .unwrap();
    }

    /// The blocks of this thread's page `pg` that are on its own list, in their order there, and those on its remote one.
    #[cfg(not(feature = "memcheck"))]
    unsafe fn lists(pg: *mut Page) -> [Vec<usize>; 2] {
        // SAFETY: the caller's page, and its free blocks.
        unsafe {
            let all = |mut b: *mut Block| {
                let mut its = Vec::new();
                while !b.is_null() {
                    its.push((b as usize - (*pg).start as usize) / (*pg).block_size as usize);
                    b = (*b).next;
                }
                its
            };
            let w = (*pg).thread_free.load(Ordering::Relaxed);
            [all((*pg).free), all(tf_head(pg, w))]
        }
    }

    /// spec 010 FR129: what a page is after a sweep has gone through it, for pages of blocks of 8 bytes to 32 KiB: whichever blocks are in use, freed by this thread or by another one,
    /// each one that's free behind the last one in use has never been used as far as the page goes, and each other free one is on its list, once, as they lie. Where less than a page of
    /// the system's would go back, all stay. So it is whatever the blocks in use begin with: a number, or null or the address of a block, as a free one does. Nothing of this happens before
    /// the delay is over, nor again until something changes.
    #[cfg(not(feature = "memcheck"))]
    #[test]
    fn a_settled_page_is_as_if_its_rest_had_never_been_used() {
        slean_base::thread::spawn(|| {
            let mut r = slean_base::random::Random::new(129);
            let (mut goes_back, mut at_a_look) = (0, 0);
            for round in 0..1200usize {
                let size = [8, 24, 64, 200, 1024, 4096, 9000, MEDIUM_MAX][round % 8];
                let layout = core::alloc::Layout::from_size_align(size, 8).unwrap();
                // SAFETY: blocks of this thread's or freed once by another one; the page of its own heap, which nobody else touches then.
                unsafe {
                    use core::alloc::GlobalAlloc as _;
                    let first = RustAlloc.alloc(layout) as usize;
                    let seg = segment_of(first as *mut u8);
                    let pg = page_of(seg, first as *mut u8);
                    let of_it = |p: &usize| page_of(segment_of(*p as *mut u8), *p as *mut u8) == pg;
                    let many = 1 + r.below(
                        ((*pg).end as usize - (*pg).start as usize) / bin_size((*pg).bin as usize),
                    );
                    let mut all = vec![first];
                    all.extend((1..many).map(|_| RustAlloc.alloc(layout) as usize));
                    // (one in `n` stays, or one alone, at the front or anywhere)
                    let n = 1 + r.below(100);
                    let among = [1, many][r.below(2)];
                    let one = r.below(among);
                    let stays = |i: usize, r: &mut slean_base::random::Random| {
                        i == one || n > 1 && round % 3 > 0 && r.below(n * 4) == 0
                    };
                    let (stay, mut go): (Vec<_>, Vec<_>) = all
                        .iter()
                        .copied()
                        .enumerate()
                        .partition(|&(i, _)| stays(i, &mut r));
                    // (in any order)
                    (1..go.len()).rev().for_each(|i| go.swap(i, r.below(i + 1)));
                    let (here, there) = go.split_at(r.below(go.len() + 1));
                    let free = |these: &[(usize, usize)]| {
                        these
                            .iter()
                            .for_each(|(_, p)| RustAlloc.dealloc(*p as *mut u8, layout))
                    };
                    free(here);
                    std::thread::scope(|s| _ = s.spawn(|| free(there)));
                    let in_use: std::collections::BTreeSet<usize> = stay
                        .iter()
                        .filter(|(_, p)| of_it(p))
                        .map(|(_, p)| (p - (*pg).start as usize) / (*pg).block_size as usize)
                        .collect();
                    if (*pg).in_full || in_use.is_empty() {
                        stay.into_iter()
                            .for_each(|(_, p)| RustAlloc.dealloc(p as *mut u8, layout));
                        continue;
                    }
                    let (start, bsize) = ((*pg).start as usize, (*pg).block_size as usize);
                    let n = ((*pg).bump as usize - start) / bsize;
                    for i in &in_use {
                        let begins = [usize::MAX / 3, 0, start + r.below(n) * bsize];
                        let begins = begins[round / 8 % 3];
                        ((start + i * bsize) as *mut usize).write(begins);
                    }
                    let (before, was_purged) =
                        ((lists(pg), (*pg).bump, (*pg).used), (*pg).rest_purged);
                    let is = |pg: *mut Page| {
                        let w = (*pg).thread_free.load(Ordering::Relaxed);
                        looks((*pg).free, (*pg).used, w)
                    };
                    (*pg).seen = is(pg);
                    ((*pg).since, (*pg).settled) = (5, false);
                    let free_now = n - in_use.len();
                    assert_eq!(
                        settles(seg, pg, 9, |_, _| false),
                        free_now * bsize >= slean_os::page_size()
                    );
                    assert_eq!(
                        (lists(pg), (*pg).bump, (*pg).used),
                        before,
                        "not before the delay is over"
                    );
                    assert!(!settles(seg, pg, 9, |since, new| since == 5 && !new));
                    let last = in_use.last().unwrap() + 1;
                    let (from, to) = whole_pages(
                        start + last * bsize,
                        start + n * bsize,
                        slean_os::page_size(),
                    );
                    let used_up_to = if from < to { last } else { n };
                    if free_now * bsize >= slean_os::page_size() {
                        goes_back += usize::from(from < to);
                        assert_eq!(
                            (*pg).bump as usize,
                            start + used_up_to * bsize,
                            "{size}: {n}, {in_use:?}"
                        );
                        // (or it went back before, and nobody has taken blocks from there since)
                        assert_eq!((*pg).rest_purged, was_purged || from < to);
                        // (where nothing went back the page can be as it was: one look at its last blocks says it)
                        let is_as_it_was = from >= to && lists(pg) == before.0;
                        at_a_look += usize::from(is_as_it_was);
                        if !is_as_it_was {
                            let free = (0..used_up_to).filter(|i| !in_use.contains(i));
                            assert_eq!(lists(pg), [free.collect(), vec![]]);
                            assert_eq!((*pg).used as usize, in_use.len());
                        }
                        assert!((*pg).settled && (*pg).seen == is(pg));
                    }
                    // (new ones come from where the others were, and no block twice)
                    let again: Vec<usize> = (0..many)
                        .map(|_| RustAlloc.alloc(layout) as usize)
                        .collect();
                    let mut each: Vec<usize> = again
                        .iter()
                        .copied()
                        .chain(stay.iter().map(|(_, p)| *p))
                        .collect();
                    each.iter()
                        .for_each(|p| (*p as *mut u8).write_bytes(0xa5, size));
                    each.sort_unstable();
                    assert!(each.windows(2).all(|two| two[0] + size <= two[1]));
                    each.into_iter()
                        .for_each(|p| RustAlloc.dealloc(p as *mut u8, layout));
                }
            }
            assert!(
                goes_back > 150 && at_a_look > 50,
                "{goes_back} pages' rests went back, and {at_a_look} were as they were"
            );
        })
        .join()
        .unwrap();
    }

    /// spec 010 FR18: only whole pages of the system's go back, and nothing beside the range, whatever their size. (Rounded
    /// to 4 KiB on a system with pages of 16 KiB, an empty segment's range began in the page of its header.)
    #[test]
    fn only_whole_pages_go_back() {
        let segment = |page| whole_pages(SEG_HEADER, SEG_SIZE, page);
        assert_eq!(
            segment(4 << 10),
            (SEG_HEADER.next_multiple_of(4096), SEG_SIZE)
        );
        assert_eq!(segment(16 << 10), (16 << 10, SEG_SIZE));
        assert_eq!(segment(64 << 10), (64 << 10, SEG_SIZE));
        // (a run of slean's pages that ends inside one of the system's)
        assert_eq!(
            whole_pages(3 * PAGE_SIZE, 7 * PAGE_SIZE, 2 * PAGE_SIZE),
            (4 * PAGE_SIZE, 6 * PAGE_SIZE)
        );
    }

    /// spec 010 FR64, FR120: a thread that has ended takes nothing any more from what it left, though what it did last was one of its persistent objects: another thread may have it by then.
    /// (Red first: its objects went on coming from the heap that it had left.)
    #[cfg(not(feature = "memcheck"))]
    #[test]
    fn a_thread_takes_nothing_from_what_it_left() {
        let ends = || {
            let own = raw_alloc(64);
            let its_last = objects_from(true, || raw_alloc(64));
            TLS.with(|t| {
                assert!(!t.region.get().is_null() && t.objects.get() == t.heap.get());
                // SAFETY: as the C library calls it once the thread is over: it's in the middle of nothing. (It gets no heap here: that's the C library's to say, once the thread has ended.)
                unsafe { abandon_at_exit(null_mut()) };
                let left =
                    [t.heap.get(), t.other.get(), t.objects.get()].map(|h| h == empty_heap());
                assert!(t.region.get().is_null() && !its_last.is_null());
                // SAFETY: the block that this thread took first, freed once.
                unsafe { dealloc(own, 64) };
                left
            })
        };
        assert_eq!(
            slean_base::thread::spawn(ends).join().unwrap(),
            [true; 3],
            "its heap, its second one, and where its objects come from"
        );
    }

    /// Threads that exit leave abandoned heaps that later threads adopt.
    /// spec 010 FR4: the allocator's size classes, cross-thread frees and segment reuse.
    #[test]
    fn thread_exit_and_adoption() {
        let mut keep = Vec::new();
        for t in 0..8 {
            let h = slean_base::thread::spawn(move || {
                let mut v = Vec::new();
                for i in 0..10_000 {
                    let sz = 16 + (i % 64) * 8;
                    v.push((filled(sz, t as u8) as usize, sz, t as u8));
                }
                v
            });
            keep.extend(h.join().unwrap());
        }
        // Free blocks of exited threads from this thread (remote frees into abandoned heaps).
        for (p, sz, tag) in keep {
            release(p, sz, tag);
        }
    }
}

#[cfg(test)]
mod segment_reuse {
    use super::*;

    /// Exhausts whole segments, frees everything, and refills them with other size classes:
    /// segments go full → have free pages → full again (a segment re-entering the heap's list of
    /// segments with free pages twice once made that list cyclic).
    /// spec 010 FR4: the allocator's size classes, cross-thread frees and segment reuse.
    #[test]
    fn segments_full_free_full() {
        for round in 0..6 {
            let sz = [48, 112, 24, 1024, 200, 4096][round];
            let n = 3 * SEG_SIZE / sz;
            let mut v = Vec::with_capacity(n);
            for _ in 0..n {
                v.push(raw_alloc(sz) as usize);
            }
            for p in v {
                // SAFETY: each block of `sz` bytes from `raw_alloc` is freed once.
                unsafe { dealloc(p as *mut lean_object, sz) };
            }
        }
    }
}
