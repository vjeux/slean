//! The small-object allocator and heartbeats.
//!
//! Design (after mimalloc and Lean's earlier small-object allocator): every thread owns a heap of
//! 4 MiB-aligned segments split into 64 KiB pages; a page serves one size class, keeps a free list
//! for its owner thread and an atomic list for frees from other threads. The page of a block is
//! found from its address (segment alignment), so `free` needs no size. Allocations above
//! `MEDIUM_MAX` go to the system allocator; they are only big objects (arrays, strings, ...)
//! whose size is known when they are freed.
//!
//! Heartbeats (`lean_inc_heartbeat`, one per small-object allocation) live next to the heap pointer
//! so the allocation fast path reaches both with one thread-local access. Ported from
//! `src/runtime/alloc.cpp` and `src/runtime/mimalloc.cpp` (Lean 4, Apache 2.0).

use crate::abi;
use crate::lean::*;
use core::cell::Cell;
use core::ptr::null_mut;
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicUsize, Ordering};

const SEG_SHIFT: usize = 22;
const SEG_SIZE: usize = 1 << SEG_SHIFT;
const PAGE_SHIFT: usize = 16;
const PAGE_SIZE: usize = 1 << PAGE_SHIFT;
const PAGES_PER_SEG: usize = SEG_SIZE / PAGE_SIZE;
/// Largest size served from pages; larger allocations use the system allocator.
pub const MEDIUM_MAX: usize = 32 * 1024;
/// Size classes: multiples of 8 up to 1024, then 8 classes per power of two up to `MEDIUM_MAX`.
const NBINS: usize = 128 + 8 * 5;

#[inline(always)]
fn bin_of(sz: usize) -> usize {
    if sz <= 1024 {
        (sz.max(1) - 1) >> 3
    } else {
        // sz in (2^k, 2^(k+1)] with k >= 10: 8 classes of 2^(k-3) bytes
        let k = (usize::BITS - 1 - (sz - 1).leading_zeros()) as usize;
        128 + (k - 10) * 8 + (((sz - 1) >> (k - 3)) & 7)
    }
}

const fn bin_size(bin: usize) -> usize {
    if bin < 128 {
        (bin + 1) * 8
    } else {
        let k = (bin - 128) / 8 + 10;
        let j = (bin - 128) % 8;
        (1 << k) + (j + 1) * (1 << (k - 3))
    }
}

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
    /// Blocks in `[bump, end)` were never used.
    bump: *mut u8,
    end: *mut u8,
    /// Blocks freed by other threads.
    thread_free: AtomicPtr<Block>,
    /// Bin queue links (owner thread only).
    next: *mut Page,
    prev: *mut Page,
    bin: u16,
    /// The page had no free blocks and left its bin queue.
    in_full: AtomicBool,
    /// The page is on its heap's `remote_pages` list.
    in_remote: AtomicBool,
    assigned: bool,
    /// The page's memory was given back to the system (`MADV_DONTNEED`) while it was free; it
    /// faults back in, zeroed, when the page is assigned again (owner thread only).
    purged: bool,
    /// When the page last became free ([`now_ms`]), for the purge delay (owner thread only).
    free_since: u32,
    remote_next: *mut Page,
    start: *mut u8,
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
    /// When the segment went to `SEGMENT_POOL` ([`now_ms`]; under the pool's lock).
    pooled_since: u32,
    free_pages: *mut Page,
    pages: [Page; PAGES_PER_SEG],
}

const SEG_HEADER: usize = (core::mem::size_of::<Segment>() + 255) & !255;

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
}

// The invariants the `unsafe` blocks of this file rely on, cited as I1-I5:
// I1. Segments: a `*mut Segment` is the start of a live `SEG_SIZE`-aligned mapping made by
//     `os_alloc_segment` and registered in `SEGMENTS`. Segments are never unmapped, so a pointer
//     into one finds its header with `segment_of` and its page header with `page_of`.
// I2. Ownership: a heap's bin queues, its segments' free page lists and its pages' owner fields
//     (`free`, `used`, `bump`, `end`, `next`, `prev`, `assigned`) are touched only by the thread
//     owning the heap (whose id is in `Segment::owner`, and the heap in its `TLS`). Other threads
//     touch a page only through its atomics (`thread_free`, `in_full`, `in_remote`) and its
//     `remote_next` link, which the `remote_pages` CAS publishes.
// I3. Heaps: `TLS`'s heap is `empty_heap()` or a heap from `init_heap`, live for the rest of the
//     process (an exiting thread abandons its heap, a later thread adopts it; none is freed).
//     `EMPTY_HEAP`'s queues hold only `EMPTY_PAGE`, which is never written: its null free list
//     sends every allocation to `alloc_slow`, which installs a real heap first.
// I4. Blocks: a page's free lists and its unused range `[bump, end)` hold blocks of
//     `block_size` bytes inside the page; a free block's first word is its `next` link; a block
//     handed out is on no list.
// I5. The entry points' callers pass blocks this allocator handed out, with the size they asked
//     for where the entry point takes one.

struct SyncCell<T>(T);
// SAFETY: the only statics wrapped are `EMPTY_PAGE`/`EMPTY_HEAP`, never written (I3).
unsafe impl<T> Sync for SyncCell<T> {}

static EMPTY_PAGE: SyncCell<Page> = SyncCell(Page {
    free: null_mut(),
    used: 0,
    block_size: 0,
    bump: null_mut(),
    end: null_mut(),
    thread_free: AtomicPtr::new(null_mut()),
    next: null_mut(),
    prev: null_mut(),
    bin: 0,
    in_full: AtomicBool::new(false),
    in_remote: AtomicBool::new(false),
    assigned: false,
    purged: false,
    free_since: 0,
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

/// spec 010 FR18: free pages in a 2 MiB range that also holds live ones (or segment headers) go back
/// only after this many purge delays: giving them back splits the range's transparent huge page,
/// which then faults back 4 KiB at a time, so only memory that stays unused much longer is worth it
/// (an LSP file worker's free pages, spread over partly used segments).
pub const FRAGMENT_DELAYS: u32 = 6;

/// The pages of a 2 MiB range, the transparent huge page a segment's memory is made of.
const RANGE_PAGES: usize = (2 << 20) / PAGE_SIZE;

/// The purge delay in effect: `SLEAN_TUNE=purge-delay-ms` (milliseconds), else [`PURGE_DELAY_MS`];
/// read once.
pub fn purge_delay_ms() -> u32 {
    static DELAY: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
    *DELAY.get_or_init(|| slean_config::tune::<u32>("purge-delay-ms").unwrap_or(PURGE_DELAY_MS))
}

/// Milliseconds of a monotonic clock since the first call (wrapping), for the purge delay.
fn now_ms() -> u32 {
    static BASE: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
    BASE.get_or_init(std::time::Instant::now)
        .elapsed()
        .as_millis() as u32
}

static EMPTY_HEAP: SyncCell<Heap> = SyncCell(Heap {
    direct: [empty_page(); NBINS],
    tail: [null_mut(); NBINS],
    segs_with_free: null_mut(),
    remote_pages: AtomicPtr::new(null_mut()),
    tid: 0,
    abandoned_next: null_mut(),
    segments: null_mut(),
    seg_count: 0,
    grown_since_sweep: 0,
    grown_since_declaration: 0,
});

const fn empty_heap() -> *mut Heap {
    &EMPTY_HEAP.0 as *const Heap as *mut Heap
}

/// The allocator's hot thread-local state.
struct Tls {
    heartbeat: Cell<u64>,
    heap: Cell<*mut Heap>,
}

thread_local! {
    static TLS: Tls = const { Tls { heartbeat: Cell::new(0), heap: Cell::new(empty_heap()) } };
}

// An exiting thread abandons its heap from a POSIX thread-specific data destructor (spec 010
// FR13): those run after the thread's thread-local destructors (C++'s and Rust's `thread_local!`,
// glibc's `__call_tls_dtors`; dyld's terminators, themselves such a destructor, on macOS), which
// may allocate: a heap abandoned by one of them was adopted again by a later one's allocation and
// then never abandoned, and its segments leaked at every thread exit (daemon builds lost several
// MB per request). A destructor that allocates after this one sets the key again, and the C
// library runs the destructors again (up to `PTHREAD_DESTRUCTOR_ITERATIONS` rounds).

/// The key whose value is the thread's heap, plus one (0: not created yet).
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
            crate::object::internal_panic(b"pthread_key_create failed");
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
        return (k - 1) as u32;
    }
    // SAFETY: `FlsAlloc` allocates a fiber-local slot whose destructor runs when a thread exits;
    // a slot that lost the race is freed before anything used it.
    unsafe {
        let key = FlsAlloc(Some(abandon_at_exit_win));
        if key == FLS_OUT_OF_INDEXES {
            crate::object::internal_panic(b"FlsAlloc failed");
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
        // SAFETY: `h` is the exiting thread's live `Heap` stored by `init_heap`.
        unsafe { abandon_at_exit(h as *mut libc::c_void) };
    }
}

/// The thread-specific data destructor of `HEAP_KEY`: abandons the exiting thread's heap.
unsafe extern "C" fn abandon_at_exit(h: *mut libc::c_void) {
    // `TLS` has no destructor, so it is readable until the thread's thread-local block goes.
    let _ = TLS.try_with(|t| t.heap.replace(empty_heap()));
    // SAFETY: I3: the exiting thread's own live heap (the value `init_heap` set), out of its `TLS`
    // so nothing allocates from it again; a later allocation installs a heap and sets the key anew.
    unsafe { abandon_heap(h as *mut Heap) };
}

/// A unique id of the current thread, never 0. spec 010 FR29: on Linux (x86-64, AArch64) it is
/// the thread pointer, read with one instruction; a thread-local access would be a
/// `__tls_get_addr` call in the static runtime archive (position-independent code), which made the
/// free path save four registers around it even where the linker relaxes the call away.
#[inline(always)]
fn thread_id() -> usize {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let tp: usize;
        // SAFETY: reads the thread control block's self pointer at `%fs:0` (the x86-64 TLS ABI),
        // set up before the thread runs: it writes nothing.
        unsafe {
            core::arch::asm!("mov {}, qword ptr fs:[0]", out(reg) tp,
                options(nostack, readonly, preserves_flags, pure))
        };
        tp
    }
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        let tp: usize;
        // SAFETY: reads the thread pointer register, which the C library sets before the thread
        // runs: it touches no memory.
        unsafe {
            core::arch::asm!("mrs {}, tpidr_el0", out(reg) tp,
                options(nostack, nomem, preserves_flags, pure))
        };
        tp
    }
    #[cfg(not(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64")
    )))]
    {
        TLS.with(|t| t as *const Tls as usize)
    }
}

// ---------------------------------------------------------------------------------------------
// Heartbeats

pub fn get_num_heartbeats() -> u64 {
    TLS.with(|t| t.heartbeat.get())
}

pub fn set_heartbeats(count: u64) {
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

#[abi]
pub extern "C-unwind" fn lean_inc_heartbeat() {
    add_heartbeats(1);
}

/// Adds `n` heartbeats at once (for code that charges the heartbeats of allocations it elides).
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

#[cfg(unix)]
unsafe fn os_alloc_segment() -> *mut Segment {
    // SAFETY: a fresh private anonymous mapping of twice the segment size, trimmed to its aligned
    // segment: the `munmap`s release only the unaligned head and tail of that mapping.
    unsafe {
        let size = 2 * SEG_SIZE;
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
            crate::object::out_of_memory();
        }
        let start = p as usize;
        let aligned = (start + SEG_SIZE - 1) & !(SEG_SIZE - 1);
        if aligned > start {
            libc::munmap(p, aligned - start);
        }
        let tail = start + size - (aligned + SEG_SIZE);
        if tail > 0 {
            libc::munmap((aligned + SEG_SIZE) as *mut libc::c_void, tail);
        }
        // Transparent huge pages where the system leaves them to madvise (as mimalloc gets
        // them): one fault per 2 MiB instead of per 4 KiB.
        #[cfg(target_os = "linux")]
        libc::madvise(aligned as *mut libc::c_void, SEG_SIZE, libc::MADV_HUGEPAGE);
        aligned as *mut Segment
    }
}

#[cfg(windows)]
unsafe fn os_alloc_segment() -> *mut Segment {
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
            crate::object::out_of_memory();
        }
        if (p as usize) & (SEG_SIZE - 1) == 0 {
            return p as *mut Segment;
        }
        VirtualFree(p, 0, MEM_RELEASE);
        for _ in 0..64 {
            let probe = VirtualAlloc(null_mut(), 2 * SEG_SIZE, MEM_RESERVE, PAGE_READWRITE);
            if probe.is_null() {
                crate::object::out_of_memory();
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
        crate::object::out_of_memory()
    }
}

unsafe fn new_segment(heap: *mut Heap) -> *mut Segment {
    // SAFETY: I1, I2: an empty segment of the pool (every page free, on its free page list, no
    // heap's: `sweep_heap` put it there under the pool's lock) or a fresh zeroed one, for `heap`,
    // this thread's: its header and page headers are set before the segment goes on the heap's
    // list.
    unsafe {
        let pooled = {
            let mut head = SEGMENT_POOL.lock();
            let seg = head.get() as *mut Segment;
            if !seg.is_null() {
                head.set((*seg).next_free_seg as usize);
            }
            seg
        };
        if !pooled.is_null() {
            (*pooled).owner.store((*heap).tid, Ordering::SeqCst);
            // under the registry's lock, which `for_each_segment` reads `heap` under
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
        let seg = os_alloc_segment();
        register_segment(seg as usize);
        // mmap'd memory is zeroed: all page fields start null/0/false.
        (*seg).owner = AtomicUsize::new((*heap).tid);
        (*seg).heap = heap;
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
        (*pg).block_size = bsize as u32;
        (*pg).bump = (*pg).start;
        (*pg).end = (*pg).start.add(n * bsize);
        (*pg).bin = bin as u16;
        (*pg).in_full.store(false, Ordering::Relaxed);
        (*pg).assigned = true;
        (*pg).purged = false;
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
        (*pg).free_since = now_ms();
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

/// Moves the blocks freed by other threads to the page's local free list.
unsafe fn collect_thread_free(pg: *mut Page) {
    // SAFETY: I2, I4: the owner takes the whole remote list with one swap (its Acquire pairs with
    // the freeing threads' CAS); every block on it is a block of this page.
    unsafe {
        let mut b = (*pg).thread_free.swap(null_mut(), Ordering::Acquire);
        while !b.is_null() {
            let next = (*b).next;
            (*b).next = (*pg).free;
            (*pg).free = b;
            (*pg).used -= 1;
            b = next;
        }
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

/// Puts the pages that other threads freed into while full back into their bin queues.
unsafe fn drain_remote_pages(heap: *mut Heap) {
    // SAFETY: I2: the owner takes its heap's whole remote page stack with one swap; every page on
    // it belongs to this heap.
    unsafe {
        let mut pg = (*heap).remote_pages.swap(null_mut(), Ordering::AcqRel);
        while !pg.is_null() {
            let next = (*pg).remote_next;
            (*pg).in_remote.store(false, Ordering::SeqCst);
            collect_thread_free(pg);
            if (*pg).in_full.load(Ordering::Relaxed) && !(*pg).free.is_null() {
                (*pg).in_full.store(false, Ordering::Relaxed);
                queue_push_back(heap, pg);
            }
            pg = next;
        }
    }
}

#[inline(never)]
unsafe fn alloc_slow(bin: usize) -> *mut u8 {
    // SAFETY: I3: the thread's heap is a real one after `init_heap`; I2: the pages of its queues
    // are its own.
    unsafe {
        let mut heap = TLS.with(|t| t.heap.get());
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
            collect_thread_free(pg);
            if (*pg).free.is_null() {
                extend_free(pg);
            }
            if !(*pg).free.is_null() {
                return pop(pg);
            }
            // The page is full: it leaves the queue until a block is freed into it.
            queue_remove(heap, pg);
            (*pg).in_full.store(true, Ordering::SeqCst);
            if !(*pg).thread_free.load(Ordering::SeqCst).is_null() {
                // A remote free raced with marking the page full.
                (*pg).in_full.store(false, Ordering::Relaxed);
                queue_push_front(heap, pg);
            }
            // EXPERIMENT: the fullest of the next few pages with free blocks goes first, so that
            // sparse pages drain empty instead of taking new objects (mimalloc's candidate search).
            static CANDIDATES: core::sync::atomic::AtomicU8 = core::sync::atomic::AtomicU8::new(0);
            let mut c = CANDIDATES.load(Ordering::Relaxed);
            if c == 0 {
                // getenv allocates nothing (this is the allocator)
                c = if libc::getenv(c"SLEAN_ALLOC_CANDIDATES".as_ptr()).is_null() {
                    1
                } else {
                    2
                };
                CANDIDATES.store(c, Ordering::Relaxed);
            }
            if c == 2 {
                let mut best: *mut Page = null_mut();
                let mut q = (*heap).direct[bin];
                let mut seen = 0;
                while q != empty_page() && !q.is_null() && seen < 8 {
                    collect_thread_free(q);
                    let has_free = !(*q).free.is_null() || (*q).bump < (*q).end;
                    if has_free && (best.is_null() || (*q).used > (*best).used) {
                        best = q;
                    }
                    seen += 1;
                    q = (*q).next;
                }
                if !best.is_null() && best != (*heap).direct[bin] {
                    queue_remove(heap, best);
                    queue_push_front(heap, best);
                }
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
unsafe fn alloc_block(sz: usize) -> *mut u8 {
    // SAFETY: as `alloc_block_now`.
    let p = unsafe { alloc_block_now(sz) };
    #[cfg(feature = "memcheck")]
    crate::memcheck::on_alloc(p);
    p
}

#[inline(always)]
unsafe fn alloc_block_now(sz: usize) -> *mut u8 {
    let bin = bin_of(sz);
    // SAFETY: I3: the queue head of the thread's heap is one of its pages or `EMPTY_PAGE`, whose
    // null free list sends the allocation to `alloc_slow`; I2, I4: the owner pops a free block.
    unsafe {
        let heap = TLS.with(|t| t.heap.get());
        let pg = (*heap).direct[bin];
        let b = (*pg).free;
        if !b.is_null() {
            (*pg).free = (*b).next;
            (*pg).used += 1;
            return b as *mut u8;
        }
        alloc_slow(bin)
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

/// Frees a block of `size` bytes from the C library's allocator; with `memcheck`, poisons and
/// quarantines it instead.
#[inline(always)]
unsafe fn free_malloc(p: *mut u8, size: usize) {
    // SAFETY: I5: `p` is a block of `size` bytes from the C library's allocator.
    unsafe {
        #[cfg(feature = "memcheck")]
        if size >= 8 && crate::memcheck::on_free(p, size, crate::memcheck::Kind::Malloc, free_now) {
            return;
        }
        let _ = size;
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
            if (*pg).used == 0 || (*pg).in_full.load(Ordering::Relaxed) {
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
        if (*pg).in_full.load(Ordering::Relaxed) {
            (*pg).in_full.store(false, Ordering::Relaxed);
            queue_push_back(heap, pg);
        }
        if (*pg).used == 0
            && (*heap).direct[(*pg).bin as usize] != pg
            && !(*pg).in_remote.load(Ordering::SeqCst)
        {
            collect_thread_free(pg);
            if (*pg).used == 0 {
                queue_remove(heap, pg);
                free_page(heap, pg);
            }
        }
    }
}

#[inline(never)]
unsafe fn free_remote(seg: *mut Segment, pg: *mut Page, b: *mut Block) {
    // SAFETY: I2: a thread other than the owner touches the page's atomic list and, once (the
    // `in_remote` swap admits one thread), its `remote_next` link, published by the
    // `remote_pages` CAS; I3: the segment's heap stays live.
    unsafe {
        let mut head = (*pg).thread_free.load(Ordering::Relaxed);
        loop {
            (*b).next = head;
            match (*pg).thread_free.compare_exchange_weak(
                head,
                b,
                Ordering::SeqCst,
                Ordering::Relaxed,
            ) {
                Ok(_) => break,
                Err(h) => head = h,
            }
        }
        if (*pg).in_full.load(Ordering::SeqCst) && !(*pg).in_remote.swap(true, Ordering::SeqCst) {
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
struct WordLock {
    locked: AtomicBool,
    word: AtomicUsize,
}

impl WordLock {
    const fn new(word: usize) -> WordLock {
        WordLock {
            locked: AtomicBool::new(false),
            word: AtomicUsize::new(word),
        }
    }

    fn lock(&self) -> WordGuard<'_> {
        let mut spins = 0u32;
        while self
            .locked
            .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            spins += 1;
            if spins < 64 {
                core::hint::spin_loop();
            } else {
                std::thread::yield_now();
            }
        }
        WordGuard(self)
    }
}

struct WordGuard<'a>(&'a WordLock);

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
    }
}

static ABANDONED: WordLock = WordLock::new(0);

#[cold]
unsafe fn init_heap() -> *mut Heap {
    // SAFETY: I3: a heap adopted under `ABANDONED`'s lock (no other thread can take it), whose
    // segments are retagged with this thread's id, or a fresh heap from the C library, fully
    // written before it is installed in `TLS`.
    unsafe {
        let tid = thread_id();
        // Adopt an abandoned heap if there is one.
        let adopted = {
            let mut head = ABANDONED.lock();
            let h = head.get() as *mut Heap;
            if !h.is_null() {
                head.set((*h).abandoned_next as usize);
            }
            h
        };
        let heap = if adopted.is_null() {
            // from the C library: this allocator can be Rust's global allocator
            let h = libc::malloc(core::mem::size_of::<Heap>()) as *mut Heap;
            if h.is_null() {
                crate::object::out_of_memory();
            }
            h.write(Heap {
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
            });
            h
        } else {
            (*adopted).tid = tid;
            for_each_segment(adopted, |seg| (*seg).owner.store(tid, Ordering::SeqCst));
            // what other threads freed into it since it was abandoned (its free pages' memory
            // stays: this thread is about to allocate)
            sweep_heap(adopted, Purge::No);
            adopted
        };
        TLS.with(|t| t.heap.set(heap));
        // The heap is abandoned when the thread exits, after its thread-local destructors.
        #[cfg(unix)]
        if libc::pthread_setspecific(heap_key(), heap as *const libc::c_void) != 0 {
            crate::object::internal_panic(b"pthread_setspecific failed");
        }
        #[cfg(windows)]
        if windows_sys::Win32::System::Threading::FlsSetValue(
            heap_key(),
            heap as *const core::ffi::c_void,
        ) == 0
        {
            crate::object::internal_panic(b"FlsSetValue failed");
        }
        heap
    }
}

/// Segments of a heap: we track them through their pages' queues is not enough, so we keep a
/// global registry of all segments with their heap: a list through the segments themselves (the
/// allocator allocates nothing for its own bookkeeping, as it can be Rust's global allocator).
static SEGMENTS: WordLock = WordLock::new(0);

unsafe fn for_each_segment(heap: *mut Heap, mut f: impl FnMut(*mut Segment)) {
    let head = SEGMENTS.lock();
    let mut seg = head.get() as *mut Segment;
    while !seg.is_null() {
        // SAFETY: I1: the registry, walked under its lock, links live segments only.
        unsafe {
            if (*seg).heap == heap {
                f(seg);
            }
            seg = (*seg).registered_next;
        }
    }
}

/// spec 011 FR15: `fork(2)` with this allocator's process-wide locks held across it, so that the
/// child, in which only the calling thread lives on, finds none of them held forever by a thread
/// that is gone. The child allocates from the calling thread's heap (its own copy); blocks of other
/// threads' heaps it frees are only ever pushed onto their pages' remote lists.
///
/// # Safety
/// As `fork` in a multi-threaded process: until it exits, the child must not wait for anything
/// another thread of the parent may have held at the fork (a lock of another library, a task).
#[cfg(unix)]
pub unsafe fn fork_with_allocator() -> libc::pid_t {
    let abandoned = ABANDONED.lock();
    let segments = SEGMENTS.lock();
    let pool = SEGMENT_POOL.lock();
    // SAFETY: the caller's contract; the locks this allocator takes are held, and released on both
    // sides below (the child's copies are its own).
    let pid = unsafe { libc::fork() };
    drop(pool);
    drop(segments);
    drop(abandoned);
    pid
}

/// spec 010 FR16: gives back what the calling thread's heap holds and no longer uses: the blocks
/// other threads freed into it (which only its thread collects, as it allocates), its empty pages,
/// and its empty segments, which any thread's heap takes before mapping new ones. For threads that
/// stay (a worker pool) between bursts of work whose results other threads free: without it, each
/// such thread kept the memory of the heaviest work it had ever done. The memory of its wholly free
/// 2 MiB ranges and of the pool's segments, empty for at least the purge delay
/// ([`purge_delay_ms`]), and of its other free pages, free for [`FRAGMENT_DELAYS`] of them, goes
/// back to the system (spec 010 FR18): a thread calls it when it goes idle. Returns whether free memory younger
/// than that stays, for a later call (an idle worker collects again after the delay). Does nothing
/// on a thread that has not allocated.
pub fn collect() -> bool {
    let heap = TLS.with(|t| t.heap.get());
    if heap == empty_heap() {
        return false;
    }
    // SAFETY: I3: the calling thread's own live heap.
    let pending = unsafe { sweep_heap(heap, Purge::Old) };
    static CLIMBED: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);
    if let (Some(path), Some(t), Some(mark)) = (
        std::env::var_os("SLEAN_HEAP_CENSUS"),
        std::env::var_os("SLEAN_HEAP_CLIMB"),
        std::env::var_os("SLEAN_HEAP_CLIMB_MARK"),
    ) && std::path::Path::new(&mark).exists()
        && !CLIMBED.swap(true, Ordering::Relaxed)
    {
        let text = if t.as_encoded_bytes().starts_with(b"@chain:") {
            climb_chains(t.as_encoded_bytes())
        } else {
            climb(t.as_encoded_bytes())
        };
        let _ = std::fs::write(
            format!("{}.climb.{}", path.to_string_lossy(), std::process::id()),
            text,
        );
    }
    if let Some(path) = std::env::var_os("SLEAN_HEAP_CENSUS") {
        let text = census();
        use std::io::Write as _;
        if let Ok(mut f) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(format!("{}.{}", path.to_string_lossy(), std::process::id()))
        {
            let t = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |d| d.as_millis());
            let heaps: Vec<&str> = text
                .lines()
                .skip_while(|l| !l.starts_with("heap owner"))
                .skip(1)
                .collect();
            let _ = writeln!(f, "=== {t} {}", text.lines().next().unwrap_or(""));
            // (local) the C library's heap and the process's resident memory, for comparison
            #[cfg(all(target_os = "linux", target_env = "gnu"))]
            {
                // SAFETY: mallinfo2 only reads the allocator's statistics.
                let mi = unsafe { libc::mallinfo2() };
                let rss = std::fs::read_to_string("/proc/self/status")
                    .ok()
                    .and_then(|s| {
                        s.lines()
                            .find(|l| l.starts_with("VmRSS:"))
                            .map(|l| l.split_whitespace().nth(1).unwrap_or("0").to_string())
                    })
                    .unwrap_or_default();
                let _ = writeln!(
                    f,
                    "G arena {} mmap {} used {} free {} rss_kb {rss}",
                    mi.arena >> 20,
                    mi.hblkhd >> 20,
                    mi.uordblks >> 20,
                    mi.fordblks >> 20
                );
            }
            for h in heaps {
                let _ = writeln!(f, "H {h}");
            }
            for s in text.lines().filter(|l| l.starts_with("S ")) {
                let _ = writeln!(f, "{s}");
            }
            for b in text
                .lines()
                .filter(|l| l.contains(" | [") && l.starts_with(|c: char| c.is_ascii_digit()))
            {
                let _ = writeln!(f, "B {b}");
            }
        }
    }
    pending
}

/// A census of every segment's pages, for `SLEAN_HEAP_CENSUS=<file>` (written, as `<file>.<pid>`,
/// by each idle sweep): per size class, the pages, blocks handed out (remote frees not yet
/// collected included), blocks pending on remote lists, capacity and a fill histogram; per heap,
/// its pages and sparse pages. Page fields are read without their owners' synchronization: a
/// statistic for a quiet process.
pub fn census() -> String {
    use std::fmt::Write as _;
    #[derive(Default, Clone)]
    struct Bin {
        pages: usize,
        used: usize,
        pending: usize,
        cap: usize,
        hist: [usize; 10],
        full: usize,
    }
    let mut bins = vec![Bin::default(); NBINS];
    let mut heaps: Vec<(usize, usize, usize, usize, usize)> = Vec::with_capacity(1024); // heap, owner, pages, used bytes, sparse
    // live Lean objects by shape (tag, m_other, m_cs_sz): an open-addressing table, preallocated (no
    // allocation under the registry lock)
    const SHAPES: usize = 1 << 14;
    let mut shapes: Vec<(u32, usize)> = vec![(u32::MAX, 0); SHAPES];
    let mut freebits: Vec<u64> = vec![0; PAGE_SIZE / 8 / 64 + 1];
    let want_shapes = std::env::var_os("SLEAN_HEAP_SHAPES").is_some();
    let (mut segs, mut free_pages, mut purged_pages, mut pooled) = (0usize, 0usize, 0usize, 0usize);
    let head = SEGMENTS.lock();
    let mut seg = head.get() as *mut Segment;
    // SAFETY: I1: the registry, walked under its lock, links live segments only; page fields are
    // read racily (owner-only fields of other threads' pages): plain loads of initialized integers
    // and pointers inside the segment, for statistics; a remote list is walked only to count, a
    // bounded number of steps, its blocks inside the page (I4).
    unsafe {
        while !seg.is_null() {
            segs += 1;
            let heap = (*seg).heap as usize;
            if heap == 0 {
                pooled += 1;
            }
            let owner = (*seg).owner.load(Ordering::Relaxed);
            let hi = match heaps.iter().position(|h| h.0 == heap) {
                Some(i) => i,
                None => {
                    heaps.push((heap, owner, 0, 0, 0));
                    heaps.len() - 1
                }
            };
            for i in 0..PAGES_PER_SEG {
                let pg = (&raw const (*seg).pages[i]) as *const Page;
                if !(*pg).assigned {
                    free_pages += 1;
                    if (*pg).purged {
                        purged_pages += 1;
                    }
                    continue;
                }
                let bsize = (*pg).block_size as usize;
                if bsize == 0 || (*pg).bin as usize >= NBINS {
                    continue;
                }
                let cap = ((*pg).end as usize).saturating_sub((*pg).start as usize) / bsize;
                let mut pending = 0usize;
                let mut b = (*pg).thread_free.load(Ordering::Acquire);
                while !b.is_null() && pending < cap {
                    pending += 1;
                    b = (*b).next;
                }
                let used = ((*pg).used as usize).saturating_sub(pending);
                if want_shapes && cap > 0 {
                    for w in freebits.iter_mut() {
                        *w = 0;
                    }
                    let start = (*pg).start as usize;
                    let mut mark = |p: usize| {
                        if p >= start && p < (*pg).end as usize {
                            let i = (p - start) / bsize;
                            freebits[i / 64] |= 1 << (i % 64);
                        }
                    };
                    let mut steps = 0;
                    let mut b = (*pg).free;
                    while !b.is_null() && steps <= cap {
                        mark(b as usize);
                        b = (*b).next;
                        steps += 1;
                    }
                    let mut b = (*pg).thread_free.load(Ordering::Acquire);
                    while !b.is_null() && steps <= 2 * cap {
                        mark(b as usize);
                        b = (*b).next;
                        steps += 1;
                    }
                    let carved = (((*pg).bump as usize).saturating_sub(start) / bsize).min(cap);
                    for i in 0..carved {
                        if freebits[i / 64] & (1 << (i % 64)) != 0 {
                            continue;
                        }
                        let o = (start + i * bsize) as *const lean_object;
                        let sz = (*o).m_cs_sz as usize;
                        if (*o).m_rc == 0
                            || sz == 0
                            || sz % 8 != 0
                            || sz > MEDIUM_MAX
                            || bin_of(sz) != (*pg).bin as usize
                        {
                            continue;
                        }
                        let key =
                            ((*o).m_tag as u32) << 24 | ((*o).m_other as u32) << 16 | sz as u32;
                        let mut h = (key as usize).wrapping_mul(0x9e37_79b9) % SHAPES;
                        for _ in 0..SHAPES {
                            if shapes[h].0 == key {
                                shapes[h].1 += 1;
                                break;
                            }
                            if shapes[h].0 == u32::MAX {
                                shapes[h] = (key, 1);
                                break;
                            }
                            h = (h + 1) % SHAPES;
                        }
                    }
                }
                let e = &mut bins[(*pg).bin as usize];
                e.pages += 1;
                e.used += used;
                e.pending += pending;
                e.cap += cap.max(1);
                let decile = (used * 10 / cap.max(1)).min(9);
                e.hist[decile] += 1;
                if (*pg).in_full.load(Ordering::Relaxed) {
                    e.full += 1;
                }
                heaps[hi].2 += 1;
                heaps[hi].3 += used * bsize;
                if decile == 0 {
                    heaps[hi].4 += 1;
                }
            }
            seg = (*seg).registered_next;
        }
    }
    // holders of Expr.app nodes that are not Exprs themselves (SLEAN_HEAP_SHAPES): which
    // containers keep term graphs alive
    let mut holders: Vec<(u32, usize)> = vec![(u32::MAX, 0); 4096];
    if want_shapes {
        // SAFETY: as the walk above (a racy statistic of a quiet process, under the registry
        // lock): a pointer is classified only after its segment is found in the registry, its page
        // assigned and the pointer a block start of that page.
        unsafe {
            let mut segs_list: Vec<usize> = Vec::with_capacity(8192);
            let mut s = head.get() as *mut Segment;
            while !s.is_null() && segs_list.len() < segs_list.capacity() {
                segs_list.push(s as usize);
                s = (*s).registered_next;
            }
            segs_list.sort_unstable();
            // the target shape (`SLEAN_HEAP_TARGET=tag/other/size`, Expr.app by default)
            let (t_tag, t_other, t_sz) = {
                let mut v = [5usize, 2, 32];
                let p = libc::getenv(c"SLEAN_HEAP_TARGET".as_ptr());
                if !p.is_null() {
                    let s = std::ffi::CStr::from_ptr(p).to_bytes();
                    let mut i = 0;
                    let mut cur = 0usize;
                    let mut any = false;
                    for &ch in s {
                        if ch == b'/' {
                            if any && i < 3 {
                                v[i] = cur;
                            }
                            i += 1;
                            cur = 0;
                            any = false;
                        } else if ch.is_ascii_digit() {
                            cur = cur * 10 + (ch - b'0') as usize;
                            any = true;
                        }
                    }
                    if any && i < 3 {
                        v[i] = cur;
                    }
                }
                (v[0] as u8, v[1] as u8, v[2] as u16)
            };
            let t_bin = bin_of((t_sz as usize).max(8));
            let is_app = |q: usize| -> bool {
                if q & 7 != 0 || q == 0 {
                    return false;
                }
                let sg = q & !(SEG_SIZE - 1);
                if segs_list.binary_search(&sg).is_err() || q < sg + SEG_HEADER {
                    return false;
                }
                let pg = page_of(sg as *mut Segment, q as *mut u8);
                if !(*pg).assigned || (*pg).bin as usize != t_bin || (*pg).block_size == 0 {
                    return false;
                }
                let off = q - (*pg).start as usize;
                if off % (*pg).block_size as usize != 0 || q >= (*pg).bump as usize {
                    return false;
                }
                let o = q as *const lean_object;
                (*o).m_tag == t_tag
                    && (*o).m_other == t_other
                    && (*o).m_cs_sz == t_sz
                    && (*o).m_rc != 0
            };
            let expr_shape = |tag: u8, other: u8, sz: u16| {
                matches!(
                    (tag, other, sz),
                    (5, 2, 32) | (6, 3, 48) | (7, 3, 48) | (8, 4, 56) | (10, 2, 32) | (11, 3, 40)
                )
            };
            for &sg in &segs_list {
                let seg = sg as *mut Segment;
                for i in 0..PAGES_PER_SEG {
                    let pg = (&raw const (*seg).pages[i]) as *const Page;
                    if !(*pg).assigned || (*pg).block_size == 0 {
                        continue;
                    }
                    let bsize = (*pg).block_size as usize;
                    let start = (*pg).start as usize;
                    let carved = ((*pg).bump as usize).saturating_sub(start) / bsize;
                    for k in 0..carved {
                        let o = (start + k * bsize) as *const lean_object;
                        if (*o).m_rc == 0 {
                            continue;
                        }
                        let (tag, other, sz) = ((*o).m_tag, (*o).m_other, (*o).m_cs_sz);
                        let (first, count, key) = if tag <= 244
                            && sz as usize == bsize.min(sz as usize).max(1)
                            && sz != 0
                            && bin_of(sz as usize) == (*pg).bin as usize
                        {
                            if (t_tag, t_other, t_sz) == (5, 2, 32) && expr_shape(tag, other, sz) {
                                continue;
                            }
                            (
                                8usize,
                                other as usize,
                                (tag as u32) << 24 | (other as u32) << 16 | sz as u32,
                            )
                        } else if tag == 246 && sz == 0 {
                            let n = *((o as usize + 8) as *const usize);
                            (24usize, n.min((bsize.saturating_sub(24)) / 8), 246u32 << 24)
                        } else if tag == 245 && sz != 0 && bin_of(sz as usize) == (*pg).bin as usize
                        {
                            let fixed = *((o as usize + 18) as *const u16) as usize;
                            (
                                24usize,
                                fixed.min((bsize.saturating_sub(24)) / 8),
                                245u32 << 24 | (fixed as u32 & 0xff) << 16,
                            )
                        } else if (251..=253).contains(&tag)
                            && sz != 0
                            && bin_of(sz as usize) == (*pg).bin as usize
                        {
                            // thunk (value, closure), task (value), ref (value)
                            let n = if tag == 251 { 2 } else { 1 };
                            (8usize, n, (tag as u32) << 24 | sz as u32)
                        } else {
                            continue;
                        };
                        let mut n_apps = 0usize;
                        for j in 0..count {
                            let q = *((o as usize + first + 8 * j) as *const usize);
                            if is_app(q) {
                                n_apps += 1;
                            }
                        }
                        if n_apps == 0 {
                            continue;
                        }
                        let mut h = (key as usize).wrapping_mul(0x9e37_79b9) % holders.len();
                        for _ in 0..holders.len() {
                            if holders[h].0 == key {
                                holders[h].1 += 1;
                                break;
                            }
                            if holders[h].0 == u32::MAX {
                                holders[h] = (key, 1);
                                break;
                            }
                            h = (h + 1) % holders.len();
                        }
                    }
                }
            }
        }
    }
    drop(head);
    let assigned: usize = bins.iter().map(|b| b.pages).sum();
    let used_bytes: usize = (0..NBINS).map(|i| bins[i].used * bin_size(i)).sum();
    let mut out = String::new();
    let _ = writeln!(
        out,
        "segments {segs} ({pooled} pooled), heaps {}, assigned pages {assigned} ({} MiB), live {} MiB, free pages {free_pages} ({purged_pages} purged)",
        heaps.iter().filter(|h| h.0 != 0).count(),
        assigned * PAGE_SIZE >> 20,
        used_bytes >> 20
    );
    let _ = writeln!(
        out,
        "bin size pages full used pending cap fill% | pages by fill decile 0-10%..90-100%"
    );
    for (i, b) in bins.iter().enumerate() {
        if b.pages == 0 {
            continue;
        }
        let _ = writeln!(
            out,
            "{i} {} {} {} {} {} {} {:.0} | {:?}",
            bin_size(i),
            b.pages,
            b.full,
            b.used,
            b.pending,
            b.cap,
            b.used as f64 * 100.0 / b.cap as f64,
            b.hist
        );
    }
    heaps.sort_by_key(|h| std::cmp::Reverse(h.2));
    if want_shapes {
        let mut v: Vec<(u32, usize)> = shapes.into_iter().filter(|s| s.0 != u32::MAX).collect();
        v.sort_by_key(|s| std::cmp::Reverse(s.1 * (s.0 & 0xffff) as usize));
        let mut hv: Vec<(u32, usize)> = holders
            .iter()
            .copied()
            .filter(|s| s.0 != u32::MAX)
            .collect();
        hv.sort_by_key(|s| std::cmp::Reverse(s.1));
        for (k, n) in hv.iter().take(30) {
            let _ = writeln!(
                out,
                "S H {} {} {} {} 0",
                k >> 24,
                (k >> 16) & 0xff,
                k & 0xffff,
                n
            );
        }
        let _ = writeln!(out, "shape tag other size count KiB");
        for (k, n) in v.iter().take(40) {
            let _ = writeln!(
                out,
                "S {} {} {} {} {}",
                k >> 24,
                (k >> 16) & 0xff,
                k & 0xffff,
                n,
                n * (k & 0xffff) as usize / 1024
            );
        }
    }
    let _ = writeln!(out, "heap owner pages live_KiB sparse_pages");
    for h in heaps.iter().filter(|h| h.0 != 0) {
        let _ = writeln!(out, "{:#x} {} {} {} {}", h.0, h.1, h.2, h.3 >> 10, h.4);
    }
    out
}

/// spec 010 FR19: gives the free memory of the C library's heap back to the system: glibc's
/// `malloc_trim(0)`, which returns every arena's free pages, those between live blocks included.
/// This allocator holds Lean's small objects; Rust's own allocations (vectors, strings, maps) and
/// large blocks come from glibc, whose per-thread arenas keep what is freed into them. A warm Lake
/// daemon on 166 CPUs held 870 MiB for 7 MiB live, in 191 arenas (perf-sat's census), after this
/// heap had stayed flat. Called once per `task::collect_all` (a long-lived process between
/// requests); a no-op without glibc.
pub fn trim_system_heap() {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    // SAFETY: `malloc_trim` takes each arena's lock itself and gives back only free memory: any
    // thread may call it at any time, as glibc documents.
    unsafe {
        libc::malloc_trim(0);
    }
}

/// What a sweep gives back to the system (spec 010 FR18).
#[derive(Clone, Copy, PartialEq)]
enum Purge {
    /// Nothing: a heap that grows, or a thread that adopts a heap, is about to use its pages.
    No,
    /// Wholly free 2 MiB ranges (and the pool's segments) empty for at least the purge delay
    /// ([`purge_delay_ms`]), other free pages for [`FRAGMENT_DELAYS`] of them.
    Old,
    /// Every free page: a thread that exits.
    All,
}

/// Empty segments, every page free, that no heap holds (`sweep_heap` puts them here): `new_segment`
/// takes them before mapping new ones. Linked through `next_free_seg`.
static SEGMENT_POOL: WordLock = WordLock::new(0);

/// The memory of `[start, end)` back to the system, from its first whole system page: Linux's
/// `MADV_DONTNEED` (the pages fault back in, zeroed), macOS's `MADV_FREE` (spec 010 FR31: the
/// kernel takes them back when it needs memory; their contents may stay until then, which nothing
/// here reads: a reassigned page is rebuilt, and zeroed allocations clear their blocks).
///
/// # Safety
/// `[start, end)` lies in a segment (I1) and holds no block handed out.
unsafe fn give_back(start: usize, end: usize) {
    let start = (start + 4095) & !4095;
    #[cfg(target_os = "linux")]
    if start < end {
        // SAFETY: the caller's contract: memory of a live mapping that nothing reads until it is
        // written again.
        unsafe { libc::madvise(start as *mut libc::c_void, end - start, libc::MADV_DONTNEED) };
    }
    #[cfg(target_os = "macos")]
    if start < end {
        // SAFETY: as above.
        unsafe { libc::madvise(start as *mut libc::c_void, end - start, libc::MADV_FREE) };
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    let _ = (start, end);
}

/// An empty segment's memory past its header back to the system, every page marked purged.
///
/// # Safety
/// `seg` is an empty segment (I1) its caller holds: its heap's, or the pool's under its lock.
unsafe fn purge_segment(seg: *mut Segment) {
    // SAFETY: the caller's contract: past the header (which holds the page headers) the segment
    // holds no block handed out.
    unsafe {
        let base = seg as usize;
        give_back(base + SEG_HEADER, base + SEG_SIZE);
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
        let mib = slean_config::tune::<usize>("pool-reserve-mib").unwrap_or(64);
        (mib << 20).div_ceil(SEG_SIZE)
    })
}

/// spec 010 FR31: the pool's empty segments past the first `keep`, the most recently pooled ones
/// (the next growth takes those first), give their memory back now, whatever their age: a burst's
/// segments go back as soon as it ends, while steady work keeps reusing the reserve without
/// faulting it back in.
fn trim_pool(keep: usize) {
    let head = SEGMENT_POOL.lock();
    let mut seg = head.get() as *mut Segment;
    let mut n = 0;
    // SAFETY: I1: the pool's segments are empty and no heap's, touched only under its lock (held).
    unsafe {
        while !seg.is_null() {
            n += 1;
            if n > keep && (0..PAGES_PER_SEG).any(|i| !(*seg).pages[i].purged) {
                purge_segment(seg);
            }
            seg = (*seg).next_free_seg;
        }
    }
}

/// spec 010 FR31: how much a declaration must grow its thread's heap to count as a burst:
/// `SLEAN_TUNE=burst-mib` (MiB), else 16 MiB; read once.
pub fn burst_segments() -> usize {
    static BURST: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *BURST.get_or_init(|| {
        let mib = slean_config::tune::<usize>("burst-mib").unwrap_or(16);
        (mib << 20).div_ceil(SEG_SIZE).max(1)
    })
}

/// spec 010 FR31: called after each declaration (by the frontend). When the declaration grew the
/// calling thread's heap by a burst ([`burst_segments`] segments or more), the heap's empty pages
/// and segments go to the pool and every pooled segment past the reserve
/// ([`pool_reserve_segments`]) gives its memory back to the system at once, so a long-lived
/// process (an LSP worker, a REPL, a big build) does not keep a peak's memory until it goes idle.
/// Any other declaration costs a thread-local read and a comparison.
pub fn after_declaration() {
    let heap = TLS.with(|t| t.heap.get());
    if heap == empty_heap() {
        return;
    }
    // SAFETY: I3: the calling thread's own live heap.
    unsafe {
        let grown = core::mem::take(&mut (*heap).grown_since_declaration);
        if grown < burst_segments() {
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
        let now = now_ms();
        // whether memory free since `since` may go back: a wholly free 2 MiB range or a pooled
        // segment after the purge delay (`old`), other free pages after `FRAGMENT_DELAYS` of them
        let old_by = |since: u32, delays: u32| match purge {
            Purge::No => false,
            Purge::Old => now.wrapping_sub(since) >= purge_delay_ms().saturating_mul(delays),
            Purge::All => true,
        };
        let old = |since: u32| old_by(since, 1);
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
                collect_thread_free(pg);
                if (*pg).used == 0 && !(*pg).in_remote.load(Ordering::SeqCst) {
                    if (*pg).in_full.load(Ordering::Relaxed) {
                        // a full page is in no queue
                        (*pg).in_full.store(false, Ordering::Relaxed);
                    } else {
                        queue_remove(heap, pg);
                    }
                    free_page(heap, pg);
                } else if (*pg).in_full.load(Ordering::Relaxed)
                    && !(*pg).free.is_null()
                    && !(*pg).in_remote.load(Ordering::SeqCst)
                {
                    // a full page that received frees goes back to its queue
                    (*pg).in_full.store(false, Ordering::Relaxed);
                    queue_push_back(heap, pg);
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
                let mut head = SEGMENT_POOL.lock();
                (*seg).pooled_since = now;
                (*seg).next_free_seg = head.get() as *mut Segment;
                head.set(seg as usize);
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
                        .all(|i| (*page(i)).purged || old((*page(i)).free_since))
                    {
                        give_back(
                            seg as usize + range.start * PAGE_SIZE,
                            seg as usize + range.end * PAGE_SIZE,
                        );
                        for i in range {
                            (*seg).pages[i].purged = true;
                        }
                    } else {
                        pending = true;
                    }
                }
                // the other free pages (page 0's blocks start after the segment header) after
                // `FRAGMENT_DELAYS` purge delays, one call per run of adjacent ones
                let mut run: Option<usize> = None;
                for i in 0..=PAGES_PER_SEG {
                    let mut take = false;
                    if i < PAGES_PER_SEG {
                        let pg = &raw mut (*seg).pages[i];
                        if !(*pg).assigned && !(*pg).purged {
                            take = old_by((*pg).free_since, FRAGMENT_DELAYS);
                            pending |= !take;
                        }
                    }
                    if take {
                        (*seg).pages[i].purged = true;
                        run.get_or_insert((*seg).pages[i].start as usize);
                    } else if let Some(start) = run.take() {
                        give_back(start, seg as usize + i * PAGE_SIZE);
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
            let head = SEGMENT_POOL.lock();
            let mut seg = head.get() as *mut Segment;
            while !seg.is_null() {
                if (0..PAGES_PER_SEG).any(|i| !(*seg).pages[i].purged) {
                    if old((*seg).pooled_since) {
                        purge_segment(seg);
                    } else {
                        pending = true;
                    }
                }
                seg = (*seg).next_free_seg;
            }
        }
        pending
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
        let mut head = ABANDONED.lock();
        (*heap).abandoned_next = head.get() as *mut Heap;
        head.set(heap as usize);
    }
}

// ---------------------------------------------------------------------------------------------
// Entry points

/// A fresh block of at least `sz` bytes (any size: this allocator's up to `MEDIUM_MAX`, the C
/// library's above), uninitialized; never null.
#[inline(always)]
fn raw_alloc(sz: usize) -> *mut lean_object {
    // SAFETY: a block of at least `sz` bytes from this allocator or the C library (null checked).
    unsafe {
        if sz <= MEDIUM_MAX {
            alloc_block(sz) as *mut lean_object
        } else {
            let p = libc::malloc(sz) as *mut lean_object;
            if p.is_null() {
                crate::object::out_of_memory();
            }
            #[cfg(feature = "memcheck")]
            crate::memcheck::on_alloc(p as *mut u8);
            p
        }
    }
}

/// Allocates a small object of `sz` bytes (a multiple of 8, at most 4096), counts a heartbeat
/// and stores `sz` in `m_cs_sz`.
#[inline(always)]
pub unsafe fn alloc_small(sz: usize) -> *mut lean_object {
    // SAFETY: as `alloc_block_now`; the header's size field is written into the fresh block of at
    // least 8 bytes.
    unsafe {
        let o = TLS.with(|t| {
            t.heartbeat.set(t.heartbeat.get().wrapping_add(1));
            let bin = bin_of(sz);
            let pg = (*t.heap.get()).direct[bin];
            let b = (*pg).free;
            if !b.is_null() {
                (*pg).free = (*b).next;
                (*pg).used += 1;
                b as *mut lean_object
            } else {
                alloc_slow(bin) as *mut lean_object
            }
        });
        #[cfg(feature = "memcheck")]
        crate::memcheck::on_alloc(o as *mut u8);
        (*o).m_cs_sz = sz as u16;
        o
    }
}

/// Frees an object allocated by `alloc_small`. Does not read `m_cs_sz`.
#[inline(always)]
pub unsafe fn free_small(o: *mut lean_object) {
    // SAFETY: I5: `o` came from `alloc_small` (the caller's contract).
    unsafe { free_block(o as *mut u8) }
}

/// Frees an object of `sz` bytes allocated by `lean_alloc_object`.
#[inline(always)]
pub unsafe fn dealloc(o: *mut lean_object, sz: usize) {
    // SAFETY: I5: `sz` is the size `o` was allocated with, which names the allocator that served
    // it (`raw_alloc`'s split at `MEDIUM_MAX`).
    unsafe {
        if sz <= MEDIUM_MAX {
            free_block(o as *mut u8)
        } else {
            free_malloc(o as *mut u8, sz)
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_alloc_small_object_core(sz: u32) -> *mut lean_object {
    // SAFETY: `alloc_small` has no precondition beyond its size range, which `lean.h` keeps.
    unsafe { alloc_small(sz as usize) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_free_small_object_core(o: *mut lean_object) {
    // SAFETY: I5: `lean.h` frees here only objects of `lean_alloc_small_object_core`.
    unsafe { free_small(o) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_alloc_object(sz: usize) -> *mut lean_object {
    // SAFETY: a fresh block of `sz` bytes, at least an object header (`lean.h`'s callers).
    unsafe {
        let o = raw_alloc(sz);
        // not a small object
        (*o).m_cs_sz = 0;
        o
    }
}

/// The allocation entry points that Lean's own `lean.h` (built with mimalloc) inlines into compiled
/// code, so objects compiled against it also link with slean-rt. Lean's header only uses them for
/// small objects.
#[abi]
pub unsafe extern "C-unwind" fn mi_malloc(sz: usize) -> *mut libc::c_void {
    raw_alloc(sz) as *mut libc::c_void
}

/// `mi_malloc` for at most `MI_SMALL_SIZE_MAX` bytes: what the `lean.h` of Lean v4.33 and v4.34
/// calls for small objects (v4.35 on calls `mi_malloc`), so that plugins and other objects
/// compiled against those headers load on slean (spec 010 FR1, spec 036).
#[abi]
pub unsafe extern "C-unwind" fn mi_malloc_small(sz: usize) -> *mut libc::c_void {
    raw_alloc(sz) as *mut libc::c_void
}

#[abi]
pub unsafe extern "C-unwind" fn mi_free(p: *mut libc::c_void) {
    // SAFETY: I5: Lean's `lean.h` frees here only the small objects it got from `mi_malloc`.
    unsafe { free_block(p as *mut u8) }
}

/// The segments mapped so far (they are never unmapped): the heap memory the process holds.
static SEGMENT_COUNT: AtomicUsize = AtomicUsize::new(0);

/// The number of segments the allocator has mapped (4 MiB each), for tests and statistics.
pub fn segment_count() -> usize {
    SEGMENT_COUNT.load(Ordering::Relaxed)
}

slean_version::if_ge_4_37! {
    /// `lean_alloc_memory` (Lean v4.37's object.cpp): `sz` bytes as `lean_alloc_object` takes them (this
    /// heap up to `MEDIUM_MAX`, the C library past it; 8-byte aligned), so `lean_dealloc` frees
    /// either; out of memory aborts.
    ///
    /// # Safety
    /// None beyond allocator initialization.
    #[abi]
    pub unsafe extern "C-unwind" fn lean_alloc_memory(sz: usize) -> *mut libc::c_void {
        // SAFETY: a fresh block of at least `sz` bytes.
        unsafe { raw_alloc(sz) as *mut libc::c_void }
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
}

pub(crate) fn register_segment(seg: usize) {
    SEGMENT_COUNT.fetch_add(1, Ordering::Relaxed);
    let mut head = SEGMENTS.lock();
    // SAFETY: `seg` is a new segment, not yet in the list.
    unsafe { (*(seg as *mut Segment)).registered_next = head.get() as *mut Segment };
    head.set(seg);
}

/// slean-rt's heap as Rust's global allocator, for binaries whose runtime is slean-rt: blocks of
/// up to `MEDIUM_MAX` bytes aligned to at most 8 come from the runtime's heap, without counting
/// heartbeats (Lean counts only its own objects); larger or more aligned ones from the C library.
pub struct RustAlloc;

#[inline(always)]
fn from_heap(size: usize, align: usize) -> bool {
    align <= 8 && size <= MEDIUM_MAX
}

#[cfg(windows)]
unsafe extern "C" {
    fn _aligned_malloc(size: usize, alignment: usize) -> *mut libc::c_void;
    fn _aligned_free(memblock: *mut libc::c_void);
}

// SAFETY: `alloc` returns null or a block of at least `l.size()` bytes aligned to `l.align()`
// (this heap's blocks are 8-aligned, others come from `posix_memalign` on Unix or
// `malloc`/`_aligned_malloc` on Windows), and `dealloc` and `realloc` route each block back by the
// same `from_heap(size, align)` and alignment tests, from the layout the block was allocated with.
unsafe impl core::alloc::GlobalAlloc for RustAlloc {
    #[inline]
    unsafe fn alloc(&self, l: core::alloc::Layout) -> *mut u8 {
        // SAFETY: as the impl states.
        unsafe {
            if from_heap(l.size(), l.align()) {
                alloc_block(l.size())
            } else {
                #[cfg(unix)]
                let p = {
                    let mut p = null_mut();
                    // spec 010 FR14: out of memory ends the process here, never through Rust's
                    // allocation error handler (whose report takes std's backtrace lock)
                    if libc::posix_memalign(&mut p, l.align().max(8), l.size()) != 0 {
                        crate::object::out_of_memory();
                    }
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
                        crate::object::out_of_memory();
                    }
                    p as *mut u8
                };
                #[cfg(feature = "memcheck")]
                crate::memcheck::on_alloc(p);
                p
            }
        }
    }

    #[inline]
    unsafe fn alloc_zeroed(&self, l: core::alloc::Layout) -> *mut u8 {
        // SAFETY: as the impl states; a block of this heap is cleared here, and `calloc`'s comes
        // cleared (16-aligned, as the C library's blocks are).
        unsafe {
            if !from_heap(l.size(), l.align()) && l.align() <= 16 && cfg!(not(feature = "memcheck"))
            {
                // spec 010 FR23: the C library skips clearing fresh mmapped memory, so a large
                // zeroed block's untouched pages stay out of the resident set (the default
                // `alloc` plus a memset made every page resident at once)
                let p = libc::calloc(1, l.size().max(1)) as *mut u8;
                if p.is_null() {
                    crate::object::out_of_memory();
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
        // SAFETY: `p` was allocated by `alloc` with layout `l` (`GlobalAlloc`'s contract).
        unsafe {
            if from_heap(l.size(), l.align()) {
                free_block(p)
            } else {
                #[cfg(windows)]
                if l.align() > 16 {
                    _aligned_free(p as *mut libc::c_void);
                    return;
                }
                free_malloc(p, l.size())
            }
        }
    }

    #[inline]
    unsafe fn realloc(&self, p: *mut u8, l: core::alloc::Layout, new_size: usize) -> *mut u8 {
        // SAFETY: `p` was allocated with layout `l` and `new_size` is a valid size for its
        // alignment (`GlobalAlloc`'s contract); a block that stays with the C library is resized
        // in place, any other is copied into a new one before the old one is freed.
        unsafe {
            // the C library's blocks are 16-aligned (with `memcheck`, the old block is quarantined)
            if cfg!(not(feature = "memcheck"))
                && !from_heap(l.size(), l.align())
                && !from_heap(new_size, l.align())
                && l.align() <= 16
            {
                let q = libc::realloc(p as *mut libc::c_void, new_size) as *mut u8;
                if q.is_null() {
                    crate::object::out_of_memory();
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

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR4: the allocator's size classes, cross-thread frees and segment reuse.
    #[test]
    fn bins_cover_sizes() {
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
                std::thread::spawn(move || {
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
}

#[cfg(test)]
mod stress {
    use super::*;

    /// Deterministic xorshift.
    fn rng(s: &mut u64) -> u64 {
        *s ^= *s << 13;
        *s ^= *s >> 7;
        *s ^= *s << 17;
        *s
    }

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
        let mut s = 0x9e3779b97f4a7c15u64;
        let mut live: Vec<(usize, usize, u8)> = Vec::new();
        for round in 0..200_000 {
            if live.len() < 5000 || !rng(&mut s).is_multiple_of(3) {
                let sz = 8
                    + (rng(&mut s) as usize % (if round % 7 == 0 { MEDIUM_MAX } else { 512 })) / 8
                        * 8;
                let tag = (rng(&mut s) & 0xff) as u8;
                live.push((filled(sz, tag) as usize, sz, tag));
            } else {
                let i = rng(&mut s) as usize % live.len();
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

    /// spec 010 FR4, spec 035 FR7: the allocator's own locks (the abandoned heaps, the segment
    /// registry) exclude each other without allocating, as std's `Mutex` does on Darwin.
    #[test]
    fn word_locks_exclude_each_other() {
        static LOCK: super::WordLock = super::WordLock::new(0);
        let threads: Vec<_> = (0..4)
            .map(|_| {
                std::thread::spawn(|| {
                    for _ in 0..10_000 {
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
        assert_eq!(LOCK.lock().get(), 40_000);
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
        let consumer = std::thread::spawn(move || {
            while let Ok(batch) = rx.recv() {
                for (p, sz) in batch {
                    release(p, sz, 0x5a);
                }
            }
        });
        let mut s = 12345u64;
        for _ in 0..200 {
            let mut batch = Vec::new();
            for _ in 0..2000 {
                let sz = 8 + (rng(&mut s) as usize % 256) / 8 * 8;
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

    /// Threads that exit leave abandoned heaps that later threads adopt.
    /// spec 010 FR4: the allocator's size classes, cross-thread frees and segment reuse.
    #[test]
    fn thread_exit_and_adoption() {
        let mut keep = Vec::new();
        for t in 0..8 {
            let h = std::thread::spawn(move || {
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

/// EXPERIMENT (`SLEAN_HEAP_CLIMB=<string>`): the holder chains of the small Lean strings equal to
/// `target`, level by level up to the objects no heap object points to.
pub fn climb(target: &[u8]) -> String {
    use std::fmt::Write as _;
    const CAP: usize = 1 << 20;
    let mut segs_list: Vec<usize> = Vec::with_capacity(16384);
    let mut frontier: Vec<usize> = Vec::with_capacity(CAP);
    let mut next: Vec<(usize, u32)> = Vec::with_capacity(CAP);
    let mut levels: Vec<(usize, Vec<(u32, usize)>, [usize; 4])> = Vec::with_capacity(64);
    for _ in 0..40 {
        levels.push((0, Vec::with_capacity(4096), [0; 4]));
    }
    // `@big:<n>`: start from the objects that point to a string of at least n bytes (read only
    // through pointers inside a readable mapping of this process)
    let big: Option<usize> = std::str::from_utf8(target)
        .ok()
        .and_then(|t| t.strip_prefix("@big:"))
        .and_then(|n| n.parse().ok());
    let mut readable: Vec<(usize, usize)> = Vec::with_capacity(65536);
    if big.is_some() {
        for l in std::fs::read_to_string("/proc/self/maps")
            .unwrap_or_default()
            .lines()
        {
            let mut it = l.split_whitespace();
            let (Some(range), Some(perms)) = (it.next(), it.next()) else {
                continue;
            };
            if !perms.starts_with('r') {
                continue;
            }
            if let Some((a, b)) = range.split_once('-') {
                if let (Ok(a), Ok(b)) = (usize::from_str_radix(a, 16), usize::from_str_radix(b, 16))
                {
                    if readable.len() < readable.capacity() {
                        readable.push((a, b));
                    }
                }
            }
        }
        readable.sort_unstable();
    }
    let is_readable = |q: usize, n: usize| -> bool {
        let i = readable.partition_point(|r| r.0 <= q);
        i > 0 && q + n <= readable[i - 1].1
    };
    let mut nlevels = 0;
    let head = SEGMENTS.lock();
    // SAFETY: as `census`: a racy read of a quiet process under the registry lock; a pointer is
    // read as an object only after its segment, page and block start are checked.
    unsafe {
        let mut s = head.get() as *mut Segment;
        while !s.is_null() && segs_list.len() < segs_list.capacity() {
            segs_list.push(s as usize);
            s = (*s).registered_next;
        }
        segs_list.sort_unstable();
        // every live block: (object, first field offset, field count, shape key)
        let each = |f: &mut dyn FnMut(usize, usize, usize, u32)| {
            for &sg in &segs_list {
                let seg = sg as *mut Segment;
                for i in 0..PAGES_PER_SEG {
                    let pg = &raw const (*seg).pages[i];
                    if !(*pg).assigned || (*pg).block_size == 0 {
                        continue;
                    }
                    let bsize = (*pg).block_size as usize;
                    let start = (*pg).start as usize;
                    let carved = ((*pg).bump as usize).saturating_sub(start) / bsize;
                    for k in 0..carved {
                        let o = (start + k * bsize) as *const lean_object;
                        if (*o).m_rc == 0 {
                            continue;
                        }
                        let (tag, other, sz) = ((*o).m_tag, (*o).m_other, (*o).m_cs_sz);
                        if sz == 0 && tag != 246 {
                            continue;
                        }
                        let (first, count) = if tag <= 244 {
                            (8usize, (other as usize).min(bsize.saturating_sub(8) / 8))
                        } else if tag == 246 {
                            let n = *((o as usize + 8) as *const usize);
                            (24usize, n.min(bsize.saturating_sub(24) / 8))
                        } else if tag == 245 {
                            let fixed = *((o as usize + 18) as *const u16) as usize;
                            (24usize, fixed.min(bsize.saturating_sub(24) / 8))
                        } else if (251..=253).contains(&tag) {
                            (8usize, if tag == 251 { 2 } else { 1 })
                        } else {
                            (0, 0)
                        };
                        let key = (tag as u32) << 24 | (other as u32) << 16 | sz as u32;
                        f(o as usize, first, count, key);
                    }
                }
            }
        };
        each(&mut |o, first, count, key| {
            if let Some(min) = big {
                if key >> 24 <= 244 && frontier.len() < CAP {
                    for j in 0..count {
                        let q = *((o + first + 8 * j) as *const usize);
                        if q & 7 == 0
                            && q != 0
                            && is_readable(q, 16)
                            && *((q + 7) as *const u8) == 249
                            && *((q + 8) as *const usize) >= min
                        {
                            frontier.push(o);
                            break;
                        }
                    }
                }
                return;
            }
            if key >> 24 == 249 && frontier.len() < CAP {
                let size = *((o + 8) as *const usize);
                if size == target.len() + 1 {
                    let data = std::slice::from_raw_parts((o + 32) as *const u8, target.len());
                    if data == target {
                        frontier.push(o);
                    }
                }
            }
        });
        frontier.sort_unstable();
        frontier.dedup();
        levels[0].0 = frontier.len();
        for &o in frontier.iter() {
            let key = ((*(o as *const lean_object)).m_tag as u32) << 24
                | ((*(o as *const lean_object)).m_other as u32) << 16
                | (*(o as *const lean_object)).m_cs_sz as u32;
            if let Some(e) = levels[0].1.iter_mut().find(|e| e.0 == key) {
                e.1 += 1;
            } else if levels[0].1.len() < levels[0].1.capacity() {
                levels[0].1.push((key, 1));
            }
            if let Some(slot) = levels[0].2.iter_mut().find(|s| **s == 0) {
                *slot = o;
            }
        }
        nlevels = 1;
        while !frontier.is_empty() && nlevels < levels.len() {
            next.clear();
            each(&mut |o, first, count, key| {
                for j in 0..count {
                    let q = *((o + first + 8 * j) as *const usize);
                    if q & 7 == 0 && frontier.binary_search(&q).is_ok() && next.len() < CAP {
                        next.push((o, key));
                        break;
                    }
                }
            });
            next.sort_unstable();
            next.dedup();
            // drop holders already seen (cycles through shared structure)
            let lv = &mut levels[nlevels];
            lv.0 = next.len();
            for &(o, key) in next.iter() {
                if let Some(e) = lv.1.iter_mut().find(|e| e.0 == key) {
                    e.1 += 1;
                } else if lv.1.len() < lv.1.capacity() {
                    lv.1.push((key, 1));
                }
                if let Some(slot) = lv.2.iter_mut().find(|s| **s == 0) {
                    *slot = o;
                }
            }
            frontier.clear();
            frontier.extend(next.iter().map(|&(o, _)| o));
            nlevels += 1;
        }
    }
    drop(head);
    let mut out = String::new();
    let _ = writeln!(
        out,
        "climb {:?}: {} objects at level 0",
        String::from_utf8_lossy(target),
        levels[0].0
    );
    for (k, lv) in levels.iter_mut().enumerate().take(nlevels) {
        lv.1.sort_by(|a, b| b.1.cmp(&a.1));
        let shapes: Vec<String> = lv
            .1
            .iter()
            .take(8)
            .map(|&(key, n)| format!("{}/{}/{}x{n}", key >> 24, (key >> 16) & 0xff, key & 0xffff))
            .collect();
        let _ = writeln!(
            out,
            "L{k} {} holders: {} | e.g. {:x?}",
            lv.0,
            shapes.join(" "),
            lv.2
        );
    }
    out
}

/// EXPERIMENT (`SLEAN_HEAP_CLIMB=@chain:<n>`): the big strings (at least n bytes) heap objects
/// point to, then, from the objects other than substrings that point to them (input contexts,
/// file maps), a breadth-first climb over objects not seen before, recording one parent per
/// object, and each level-0 object's chain of first parents up to an object nothing points to.
pub fn climb_chains(target: &[u8]) -> String {
    use std::fmt::Write as _;
    const CAP: usize = 1 << 21;
    let min: usize = std::str::from_utf8(target)
        .ok()
        .and_then(|t| t.strip_prefix("@chain:"))
        .and_then(|n| n.parse().ok())
        .unwrap_or(30000);
    let mut readable: Vec<(usize, usize)> = Vec::with_capacity(65536);
    for l in std::fs::read_to_string("/proc/self/maps")
        .unwrap_or_default()
        .lines()
    {
        let mut it = l.split_whitespace();
        let (Some(range), Some(perms)) = (it.next(), it.next()) else {
            continue;
        };
        if !perms.starts_with('r') {
            continue;
        }
        if let Some((a, b)) = range.split_once('-') {
            if let (Ok(a), Ok(b)) = (usize::from_str_radix(a, 16), usize::from_str_radix(b, 16)) {
                if readable.len() < readable.capacity() {
                    readable.push((a, b));
                }
            }
        }
    }
    readable.sort_unstable();
    let is_readable = |q: usize, n: usize| -> bool {
        let i = readable.partition_point(|r| r.0 <= q);
        i > 0 && q + n <= readable[i - 1].1
    };
    let mut segs_list: Vec<usize> = Vec::with_capacity(16384);
    let mut bigs: Vec<(usize, usize, bool, bool)> = Vec::with_capacity(64); // string, size, "unfold", "h13"
    let mut frontier: Vec<usize> = Vec::with_capacity(CAP);
    let mut next: Vec<(usize, usize)> = Vec::with_capacity(CAP); // (holder, child)
    let mut seen: Vec<usize> = Vec::with_capacity(4 * CAP);
    let mut parent: Vec<(usize, usize)> = Vec::with_capacity(4 * CAP); // (child, holder), first found
    let mut merged: Vec<usize> = Vec::with_capacity(4 * CAP);
    let mut level0: Vec<(usize, u32, usize)> = Vec::with_capacity(4096); // object, shape, big string
    let mut counts: Vec<usize> = Vec::with_capacity(256);
    let head = SEGMENTS.lock();
    // SAFETY: as `census`: a racy read of a quiet process under the registry lock; fields are read
    // inside the block's page, and a field is dereferenced only inside a readable mapping.
    unsafe {
        let mut s = head.get() as *mut Segment;
        while !s.is_null() && segs_list.len() < segs_list.capacity() {
            segs_list.push(s as usize);
            s = (*s).registered_next;
        }
        segs_list.sort_unstable();
        let each = |f: &mut dyn FnMut(usize, usize, usize, u32)| {
            for &sg in &segs_list {
                let seg = sg as *mut Segment;
                for i in 0..PAGES_PER_SEG {
                    let pg = &raw const (*seg).pages[i];
                    if !(*pg).assigned || (*pg).block_size == 0 {
                        continue;
                    }
                    let bsize = (*pg).block_size as usize;
                    let start = (*pg).start as usize;
                    let carved = ((*pg).bump as usize).saturating_sub(start) / bsize;
                    for k in 0..carved {
                        let o = (start + k * bsize) as *const lean_object;
                        if (*o).m_rc == 0 {
                            continue;
                        }
                        let (tag, other, sz) = ((*o).m_tag, (*o).m_other, (*o).m_cs_sz);
                        if sz == 0 && !matches!(tag, 244 | 246 | 252 | 253) {
                            continue;
                        }
                        let (first, count) = if tag <= 243 {
                            (8usize, (other as usize).min(bsize.saturating_sub(8) / 8))
                        } else if tag == 244 {
                            // a promise: its result task
                            (8usize, 1)
                        } else if tag == 246 {
                            let n = *((o as usize + 8) as *const usize);
                            (24usize, n.min(bsize.saturating_sub(24) / 8))
                        } else if tag == 245 {
                            let fixed = *((o as usize + 18) as *const u16) as usize;
                            (24usize, fixed.min(bsize.saturating_sub(24) / 8))
                        } else if tag == 252 {
                            // a task: its value, and a pending one's closure and dependents
                            // (`m_imp`: closure, head and next dependent)
                            let imp = *((o as usize + 16) as *const usize);
                            let key = (tag as u32) << 24 | (other as u32) << 16 | sz as u32;
                            if imp != 0 && imp & 7 == 0 && is_readable(imp, 24) {
                                f(o as usize, imp.wrapping_sub(o as usize), 3, key);
                            }
                            (8usize, 1)
                        } else if (251..=253).contains(&tag) {
                            (8usize, if tag == 251 { 2 } else { 1 })
                        } else {
                            (0, 0)
                        };
                        let key = (tag as u32) << 24 | (other as u32) << 16 | sz as u32;
                        f(o as usize, first, count, key);
                    }
                }
            }
        };
        let contains = |s: usize, n: usize, pat: &[u8]| -> bool {
            let hay = std::slice::from_raw_parts((s + 32) as *const u8, n);
            hay.windows(pat.len()).any(|w| w == pat)
        };
        // level 0: the non-substring objects that point to a big string
        each(&mut |o, first, count, key| {
            if key >> 24 > 244 || key == (3 << 16 | 32) {
                return;
            }
            for j in 0..count {
                let q = *((o + first + 8 * j) as *const usize);
                if q & 7 != 0 || q == 0 || !is_readable(q, 32) || *((q + 7) as *const u8) != 249 {
                    continue;
                }
                let size = *((q + 8) as *const usize);
                if size < min || !is_readable(q, 32 + size) {
                    continue;
                }
                let bi = match bigs.iter().position(|b| b.0 == q) {
                    Some(i) => i,
                    None if bigs.len() < bigs.capacity() => {
                        bigs.push((
                            q,
                            size,
                            contains(q, size, b"unfold"),
                            contains(q, size, b"have h13"),
                        ));
                        bigs.len() - 1
                    }
                    None => continue,
                };
                if level0.len() < level0.capacity() {
                    level0.push((o, key, bi));
                }
                break;
            }
        });
        for bi in 0..bigs.len().min(2) {
            frontier.clear();
            seen.clear();
            frontier.extend(level0.iter().filter(|l| l.2 == bi).map(|l| l.0));
            frontier.sort_unstable();
            frontier.dedup();
            seen.extend(frontier.iter().copied());
            let mut levels_n = 0usize;
            while !frontier.is_empty() && levels_n < 200 {
                levels_n += 1;
                next.clear();
                each(&mut |o, first, count, _| {
                    for j in 0..count {
                        let q = *((o + first + 8 * j) as *const usize);
                        if q & 7 == 0 && frontier.binary_search(&q).is_ok() && next.len() < CAP {
                            next.push((o, q));
                        }
                    }
                });
                // the frontier's objects nothing in the heap points to
                next.sort_unstable_by_key(|&(_, c)| c);
                for &c in frontier.iter() {
                    let i = next.partition_point(|p| p.1 < c);
                    if !(i < next.len() && next[i].1 == c) && parent.len() < parent.capacity() {
                        parent.push((bi, c));
                    }
                }
                next.sort_unstable_by_key(|&(h, _)| h);
                frontier.clear();
                for &(h, _) in next.iter() {
                    if seen.binary_search(&h).is_err()
                        && frontier.last() != Some(&h)
                        && frontier.len() < CAP
                    {
                        frontier.push(h);
                    }
                }
                frontier.dedup();
                merged.clear();
                let (mut a, mut b) = (0, 0);
                while a < seen.len() || b < frontier.len() {
                    if b >= frontier.len() || (a < seen.len() && seen[a] < frontier[b]) {
                        merged.push(seen[a]);
                        a += 1;
                    } else {
                        merged.push(frontier[b]);
                        b += 1;
                    }
                    if merged.len() == merged.capacity() {
                        break;
                    }
                }
                std::mem::swap(&mut seen, &mut merged);
            }
            counts.push(seen.len());
        }
    }
    drop(head);
    let mut out = String::new();
    for (i, b) in bigs.iter().enumerate() {
        let _ = writeln!(
            out,
            "big {i}: {:#x} {} bytes, unfold {} h13 {}",
            b.0, b.1, b.2, b.3
        );
    }
    let _ = writeln!(out, "objects reached from each big string: {counts:?}");
    let shape = |o: usize| -> String {
        if o & 1 == 1 {
            return "box".into();
        }
        if o == 0 || o & 7 != 0 || !is_readable(o, 8) {
            return format!("?{o:#x}");
        }
        // SAFETY: a readable object address; its header only.
        let h = unsafe { &*(o as *const lean_object) };
        format!("{}/{}/{}", h.m_tag, h.m_other, h.m_cs_sz)
    };
    // the roots (tops) by big string and shape, with sample field shapes
    let mut tops = std::mem::take(&mut parent);
    tops.sort_unstable_by_key(|&(bi, o)| (bi, shape(o), o));
    let mut i = 0;
    while i < tops.len() {
        let (bi, o) = tops[i];
        let s = shape(o);
        let mut j = i;
        while j < tops.len() && tops[j].0 == bi && shape(tops[j].1) == s {
            j += 1;
        }
        let mut samples = Vec::new();
        for &(_, t) in tops[i..j].iter().take(3) {
            // SAFETY: a readable object (checked by `shape`), its first fields read as words.
            let fields: Vec<String> = (0..6)
                .map(|k| shape(unsafe { *((t + 8 + 8 * k) as *const usize) }))
                .collect();
            samples.push(format!("{t:#x}[{}]", fields.join(",")));
        }
        let _ = writeln!(out, "big {bi} top {s} x{}: {}", j - i, samples.join(" "));
        i = j;
    }
    // conservative scan of resident writable memory for what holds big 0's 0/4/48 roots, then for
    // what holds the blocks found, a few rounds up
    let tops1: Vec<usize> = tops
        .iter()
        .filter(|&&(bi, _)| bi == 1)
        .map(|&(_, o)| o)
        .collect();
    let mut targets: Vec<usize> = tops
        .iter()
        .filter(|&&(bi, o)| bi == 0 && !tops1.contains(&o))
        .map(|&(_, o)| o)
        .collect();
    let _ = writeln!(out, "roots of big 0 only: {}", targets.len());
    targets.sort_unstable();
    let own: Vec<(usize, usize)> = [
        (tops.as_ptr() as usize, tops.capacity() * 16),
        (frontier.as_ptr() as usize, frontier.capacity() * 8),
        (next.as_ptr() as usize, next.capacity() * 16),
        (seen.as_ptr() as usize, seen.capacity() * 8),
        (merged.as_ptr() as usize, merged.capacity() * 8),
        (level0.as_ptr() as usize, level0.capacity() * 24),
    ]
    .to_vec();
    let maps = std::fs::read_to_string("/proc/self/maps").unwrap_or_default();
    let mut ranges: Vec<(usize, usize, String)> = Vec::new();
    for l in maps.lines() {
        let mut it = l.split_whitespace();
        let (Some(range), Some(perms)) = (it.next(), it.next()) else {
            continue;
        };
        if !perms.starts_with("rw") {
            continue;
        }
        let name = l.split_whitespace().nth(5).unwrap_or("[anon]").to_string();
        let Some((a, b)) = range.split_once('-') else {
            continue;
        };
        let (Ok(a), Ok(b)) = (usize::from_str_radix(a, 16), usize::from_str_radix(b, 16)) else {
            continue;
        };
        ranges.push((a, b, name));
    }
    for round in 0..6 {
        if targets.is_empty() {
            break;
        }
        let mut hits: Vec<(String, usize, usize, usize, usize)> = Vec::new(); // name, addr, block, bsize, target
        for (a, b, name) in &ranges {
            let pages = (b - a) / 4096;
            let mut vec = vec![0u8; pages];
            // SAFETY: a page-aligned range of this process's mappings, `vec` one byte per page.
            if unsafe { libc::mincore(*a as *mut libc::c_void, b - a, vec.as_mut_ptr()) } != 0 {
                continue;
            }
            let my = (vec.as_ptr() as usize, vec.len());
            let targets_buf = (targets.as_ptr() as usize, targets.capacity() * 8);
            for (p, &r) in vec.iter().enumerate() {
                if r & 1 == 0 {
                    continue;
                }
                let base = a + p * 4096;
                for w in 0..512 {
                    let addr = base + w * 8;
                    if own
                        .iter()
                        .chain([&my, &targets_buf])
                        .any(|&(s, n)| addr >= s && addr < s + n)
                    {
                        continue;
                    }
                    // SAFETY: a word of a resident page of a writable mapping (read racily).
                    let v = unsafe { core::ptr::read_volatile(addr as *const usize) };
                    if targets.binary_search(&v).is_err() || hits.len() >= 100_000 {
                        continue;
                    }
                    // the heap block containing the word, if it is in a segment
                    let sg = addr & !(SEG_SIZE - 1);
                    let (mut block, mut bsize) = (0usize, 0usize);
                    if segs_list.binary_search(&sg).is_ok() && addr >= sg + SEG_HEADER {
                        // SAFETY: a registered segment's page metadata, read racily.
                        unsafe {
                            let pg = page_of(sg as *mut Segment, addr as *mut u8);
                            if (*pg).assigned
                                && (*pg).block_size != 0
                                && addr >= (*pg).start as usize
                            {
                                bsize = (*pg).block_size as usize;
                                let start = (*pg).start as usize;
                                block = start + (addr - start) / bsize * bsize;
                            }
                        }
                    }
                    hits.push((
                        if block != 0 {
                            "heap".into()
                        } else {
                            name.clone()
                        },
                        addr,
                        block,
                        bsize,
                        v,
                    ));
                }
            }
        }
        let _ = writeln!(
            out,
            "round {round}: {} targets, {} words point to them",
            targets.len(),
            hits.len()
        );
        let mut by: Vec<(String, usize)> = Vec::new();
        for h in &hits {
            let k = if h.0 == "heap" {
                format!("heap bsize {}", h.3)
            } else {
                h.0.clone()
            };
            if let Some(e) = by.iter_mut().find(|e| e.0 == k) {
                e.1 += 1;
            } else {
                by.push((k, 1));
            }
        }
        by.sort_by(|a, b| b.1.cmp(&a.1));
        for (k, n) in by.iter().take(12) {
            let _ = writeln!(out, "  {n} in {k}");
        }
        for h in hits.iter().take(10) {
            let words: Vec<String> = if h.2 != 0 {
                // SAFETY: the first words of a heap block found above (read racily).
                (0..4)
                    .map(|k| format!("{:#x}", unsafe { *((h.2 + 8 * k) as *const usize) }))
                    .collect()
            } else {
                Vec::new()
            };
            let _ = writeln!(
                out,
                "  e.g. word {:#x} in {} block {:#x} (+{}) -> {:#x} [{}]",
                h.1,
                h.0,
                h.2,
                h.1.wrapping_sub(h.2),
                h.4,
                words.join(",")
            );
        }
        // the next round: the heap blocks that are not Lean objects of the scanned kinds
        let mut nt: Vec<usize> = hits.iter().filter(|h| h.2 != 0).map(|h| h.2).collect();
        nt.sort_unstable();
        nt.dedup();
        targets = nt;
    }
    out
}
