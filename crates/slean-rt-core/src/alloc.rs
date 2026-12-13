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
    /// The segment is on its heap's `segs_with_free` list.
    in_free_list: bool,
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
}

struct SyncCell<T>(T);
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
    remote_next: null_mut(),
    start: null_mut(),
});

const fn empty_page() -> *mut Page {
    &EMPTY_PAGE.0 as *const Page as *mut Page
}

static EMPTY_HEAP: SyncCell<Heap> = SyncCell(Heap {
    direct: [empty_page(); NBINS],
    tail: [null_mut(); NBINS],
    segs_with_free: null_mut(),
    remote_pages: AtomicPtr::new(null_mut()),
    tid: 0,
    abandoned_next: null_mut(),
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
    /// Abandons the thread's heap when the thread exits.
    static HEAP_OWNER: HeapOwner = const { HeapOwner };
}

struct HeapOwner;

impl Drop for HeapOwner {
    fn drop(&mut self) {
        let _ = TLS.try_with(|t| {
            let h = t.heap.replace(empty_heap());
            if h != empty_heap() {
                unsafe { abandon_heap(h) };
            }
        });
    }
}

/// A unique id of the current thread (the address of its thread-local block, never 0).
#[inline(always)]
fn thread_id() -> usize {
    TLS.with(|t| t as *const Tls as usize)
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
#[unsafe(export_name = "_ZN4lean14set_heartbeatsEm")]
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
    unsafe { (&raw mut (*seg).pages[(p as usize - seg as usize) >> PAGE_SHIFT]) as *mut Page }
}

unsafe fn os_alloc_segment() -> *mut Segment {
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
            crate::object::internal_panic(b"out of memory");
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

unsafe fn new_segment(heap: *mut Heap) -> *mut Segment {
    unsafe {
        let seg = os_alloc_segment();
        register_segment(seg as usize);
        // mmap'd memory is zeroed: all page fields start null/0/false.
        (*seg).owner = AtomicUsize::new((*heap).tid);
        (*seg).heap = heap;
        let mut free = null_mut();
        for i in (0..PAGES_PER_SEG).rev() {
            let pg = (&raw mut (*seg).pages[i]) as *mut Page;
            (*pg).start = if i == 0 {
                (seg as *mut u8).add(SEG_HEADER)
            } else {
                (seg as *mut u8).add(i * PAGE_SIZE)
            };
            (*pg).next = free;
            free = pg;
        }
        (*seg).free_pages = free;
        (*seg).in_free_list = true;
        (*seg).next_free_seg = (*heap).segs_with_free;
        (*heap).segs_with_free = seg;
        seg
    }
}

/// Takes an unassigned page from the heap and prepares it for `bin`.
unsafe fn alloc_page(heap: *mut Heap, bin: usize) -> *mut Page {
    unsafe {
        let mut seg = (*heap).segs_with_free;
        while !seg.is_null() && (*seg).free_pages.is_null() {
            (*seg).in_free_list = false;
            seg = (*seg).next_free_seg;
            (*heap).segs_with_free = seg;
        }
        if seg.is_null() {
            seg = new_segment(heap);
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
        (*pg).next = null_mut();
        (*pg).prev = null_mut();
        pg
    }
}

/// Returns an empty page to its segment.
unsafe fn free_page(heap: *mut Heap, pg: *mut Page) {
    unsafe {
        let seg = segment_of(pg as *mut u8);
        (*pg).assigned = false;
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
        }
        let pg = alloc_page(heap, bin);
        extend_free(pg);
        queue_push_front(heap, pg);
        pop(pg)
    }
}

#[inline(always)]
unsafe fn pop(pg: *mut Page) -> *mut u8 {
    unsafe {
        let b = (*pg).free;
        (*pg).free = (*b).next;
        (*pg).used += 1;
        b as *mut u8
    }
}

#[inline(always)]
unsafe fn alloc_block(sz: usize) -> *mut u8 {
    let p = unsafe { alloc_block_now(sz) };
    #[cfg(feature = "memcheck")]
    crate::memcheck::on_alloc(p);
    p
}

#[inline(always)]
unsafe fn alloc_block_now(sz: usize) -> *mut u8 {
    let bin = bin_of(sz);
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
    #[cfg(feature = "memcheck")]
    unsafe {
        let size = (*page_of(segment_of(p), p)).block_size as usize;
        if crate::memcheck::on_free(p, size, crate::memcheck::Kind::Block, free_now) {
            return;
        }
    }
    unsafe { free_block_now(p) }
}

/// Gives a block leaving `memcheck`'s quarantine back.
#[cfg(feature = "memcheck")]
unsafe fn free_now(p: *mut u8, kind: crate::memcheck::Kind) {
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
    #[cfg(feature = "memcheck")]
    unsafe {
        if size >= 8 && crate::memcheck::on_free(p, size, crate::memcheck::Kind::Malloc, free_now) {
            return;
        }
    }
    let _ = size;
    unsafe { libc::free(p as *mut libc::c_void) }
}

#[inline(always)]
unsafe fn free_block_now(p: *mut u8) {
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

static ABANDONED: SyncCell<std::sync::Mutex<usize>> = SyncCell(std::sync::Mutex::new(0));

#[cold]
unsafe fn init_heap() -> *mut Heap {
    unsafe {
        let tid = thread_id();
        // Adopt an abandoned heap if there is one.
        let adopted = {
            let mut head = ABANDONED.0.lock().unwrap();
            let h = *head as *mut Heap;
            if !h.is_null() {
                *head = (*h).abandoned_next as usize;
            }
            h
        };
        let heap = if adopted.is_null() {
            // from the C library: this allocator can be Rust's global allocator
            let h = libc::malloc(core::mem::size_of::<Heap>()) as *mut Heap;
            if h.is_null() {
                crate::object::internal_panic(b"out of memory");
            }
            h.write(Heap {
                direct: [empty_page(); NBINS],
                tail: [null_mut(); NBINS],
                segs_with_free: null_mut(),
                remote_pages: AtomicPtr::new(null_mut()),
                tid,
                abandoned_next: null_mut(),
            });
            h
        } else {
            (*adopted).tid = tid;
            for_each_segment(adopted, |seg| (*seg).owner.store(tid, Ordering::SeqCst));
            adopted
        };
        TLS.with(|t| t.heap.set(heap));
        // Registers the heap's abandonment at thread exit; a heap made while the thread's
        // destructors run (Rust's global allocator) is not registered, and is abandoned by nobody.
        let _ = HEAP_OWNER.try_with(|_| {});
        heap
    }
}

/// Segments of a heap: we track them through their pages' queues is not enough, so we keep a
/// global registry of all segments with their heap: a list through the segments themselves (the
/// allocator allocates nothing for its own bookkeeping, as it can be Rust's global allocator).
static SEGMENTS: SyncCell<std::sync::Mutex<usize>> = SyncCell(std::sync::Mutex::new(0));

unsafe fn for_each_segment(heap: *mut Heap, mut f: impl FnMut(*mut Segment)) {
    let head = SEGMENTS.0.lock().unwrap();
    let mut seg = *head as *mut Segment;
    while !seg.is_null() {
        unsafe {
            if (*seg).heap == heap {
                f(seg);
            }
            seg = (*seg).registered_next;
        }
    }
}

unsafe fn abandon_heap(heap: *mut Heap) {
    unsafe {
        for_each_segment(heap, |seg| (*seg).owner.store(0, Ordering::SeqCst));
        (*heap).tid = 0;
        let mut head = ABANDONED.0.lock().unwrap();
        (*heap).abandoned_next = *head as *mut Heap;
        *head = heap as usize;
    }
}

// ---------------------------------------------------------------------------------------------
// Entry points

#[inline(always)]
unsafe fn raw_alloc(sz: usize) -> *mut lean_object {
    unsafe {
        if sz <= MEDIUM_MAX {
            alloc_block(sz) as *mut lean_object
        } else {
            let p = libc::malloc(sz) as *mut lean_object;
            if p.is_null() {
                crate::object::internal_panic(b"out of memory");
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
    unsafe { free_block(o as *mut u8) }
}

/// Frees an object of `sz` bytes allocated by `lean_alloc_object`.
#[inline(always)]
pub unsafe fn dealloc(o: *mut lean_object, sz: usize) {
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
    unsafe { alloc_small(sz as usize) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_free_small_object_core(o: *mut lean_object) {
    unsafe { free_small(o) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_alloc_object(sz: usize) -> *mut lean_object {
    unsafe {
        let o = raw_alloc(sz);
        // not a small object
        (*o).m_cs_sz = 0;
        o
    }
}

/// The allocation entry points that Lean v4.36.0's own `lean.h` (built with mimalloc) inlines into
/// compiled code, so objects compiled against it also link with slean-rt. Lean's header only uses
/// them for small objects.
#[abi]
pub unsafe extern "C-unwind" fn mi_malloc(sz: usize) -> *mut libc::c_void {
    unsafe { raw_alloc(sz) as *mut libc::c_void }
}

#[abi]
pub unsafe extern "C-unwind" fn mi_free(p: *mut libc::c_void) {
    unsafe { free_block(p as *mut u8) }
}

slean_version::if_ge_4_37! {
    /// `lean_alloc_memory` (Lean v4.37's object.cpp): `sz` bytes as `lean_alloc_object` takes them (this
    /// heap up to `MEDIUM_MAX`, the C library past it; 8-byte aligned), so `lean_dealloc` frees
    /// either; out of memory aborts.
    #[abi]
    pub unsafe extern "C-unwind" fn lean_alloc_memory(sz: usize) -> *mut libc::c_void {
        // SAFETY: a fresh block of at least `sz` bytes.
        unsafe { raw_alloc(sz) as *mut libc::c_void }
    }

    /// `lean_dealloc` (Lean v4.37): frees `sz` bytes from `lean_alloc_memory` or `lean_alloc_object`.
    #[abi]
    pub unsafe extern "C-unwind" fn lean_dealloc(o: *mut libc::c_void, sz: usize) {
        // SAFETY: I5: `o` came from one of them with `sz` bytes (the caller's contract).
        unsafe { dealloc(o as *mut lean_object, sz) }
    }
}

pub(crate) fn register_segment(seg: usize) {
    let mut head = SEGMENTS.0.lock().unwrap();
    // SAFETY: `seg` is a new segment, not yet in the list.
    unsafe { (*(seg as *mut Segment)).registered_next = *head as *mut Segment };
    *head = seg;
}

/// slean-rt's heap as Rust's global allocator, for binaries whose runtime is slean-rt: blocks of
/// up to `MEDIUM_MAX` bytes aligned to at most 8 come from the runtime's heap, without counting
/// heartbeats (Lean counts only its own objects); larger or more aligned ones from the C library.
pub struct RustAlloc;

#[inline(always)]
fn from_heap(size: usize, align: usize) -> bool {
    align <= 8 && size <= MEDIUM_MAX
}

unsafe impl core::alloc::GlobalAlloc for RustAlloc {
    #[inline]
    unsafe fn alloc(&self, l: core::alloc::Layout) -> *mut u8 {
        unsafe {
            if from_heap(l.size(), l.align()) {
                alloc_block(l.size())
            } else {
                let mut p = null_mut();
                if libc::posix_memalign(&mut p, l.align().max(8), l.size()) != 0 {
                    return null_mut();
                }
                #[cfg(feature = "memcheck")]
                crate::memcheck::on_alloc(p as *mut u8);
                p as *mut u8
            }
        }
    }

    #[inline]
    unsafe fn dealloc(&self, p: *mut u8, l: core::alloc::Layout) {
        unsafe {
            if from_heap(l.size(), l.align()) {
                free_block(p)
            } else {
                free_malloc(p, l.size())
            }
        }
    }

    #[inline]
    unsafe fn realloc(&self, p: *mut u8, l: core::alloc::Layout, new_size: usize) -> *mut u8 {
        unsafe {
            // the C library's blocks are 16-aligned (with `memcheck`, the old block is quarantined)
            if cfg!(not(feature = "memcheck"))
                && !from_heap(l.size(), l.align())
                && !from_heap(new_size, l.align())
                && l.align() <= 16
            {
                return libc::realloc(p as *mut libc::c_void, new_size) as *mut u8;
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
        unsafe { core::ptr::write_bytes(p, tag, sz) }
    }

    unsafe fn check(p: *mut u8, sz: usize, tag: u8) {
        for i in 0..sz {
            assert_eq!(unsafe { *p.add(i) }, tag, "block corrupted");
        }
    }

    /// Random sizes, random frees, pages emptied and reused for other size classes.
    /// spec 010 FR4: the allocator's size classes, cross-thread frees and segment reuse.
    #[test]
    fn churn_single_thread() {
        let mut s = 0x9e3779b97f4a7c15u64;
        let mut live: Vec<(usize, usize, u8)> = Vec::new();
        for round in 0..200_000 {
            if live.len() < 5000 || rng(&mut s) % 3 != 0 {
                let sz = 8
                    + (rng(&mut s) as usize % (if round % 7 == 0 { MEDIUM_MAX } else { 512 })) / 8
                        * 8;
                let p = unsafe { raw_alloc(sz) } as *mut u8;
                let tag = (rng(&mut s) & 0xff) as u8;
                unsafe { fill(p, sz, tag) };
                live.push((p as usize, sz, tag));
            } else {
                let i = rng(&mut s) as usize % live.len();
                let (p, sz, tag) = live.swap_remove(i);
                unsafe {
                    check(p as *mut u8, sz, tag);
                    dealloc(p as *mut lean_object, sz);
                }
            }
            // Periodically free almost everything so whole pages become empty.
            if round % 50_000 == 49_999 {
                for (p, sz, tag) in live.drain(..) {
                    unsafe {
                        check(p as *mut u8, sz, tag);
                        dealloc(p as *mut lean_object, sz);
                    }
                }
            }
        }
        for (p, sz, tag) in live {
            unsafe {
                check(p as *mut u8, sz, tag);
                dealloc(p as *mut lean_object, sz);
            }
        }
    }

    /// Blocks allocated on one thread and freed on others, while the owner keeps allocating.
    /// spec 010 FR4: the allocator's size classes, cross-thread frees and segment reuse.
    #[test]
    fn cross_thread_frees() {
        let (tx, rx) = std::sync::mpsc::sync_channel::<Vec<(usize, usize)>>(16);
        let consumers: Vec<_> = (0..3)
            .map(|_| {
                let rx = std::sync::Arc::new(std::sync::Mutex::new(()));
                rx
            })
            .collect();
        drop(consumers);
        let consumer = std::thread::spawn(move || {
            while let Ok(batch) = rx.recv() {
                for (p, sz) in batch {
                    unsafe {
                        check(p as *mut u8, sz, 0x5a);
                        dealloc(p as *mut lean_object, sz);
                    }
                }
            }
        });
        let mut s = 12345u64;
        for _ in 0..200 {
            let mut batch = Vec::new();
            for _ in 0..2000 {
                let sz = 8 + (rng(&mut s) as usize % 256) / 8 * 8;
                let p = unsafe { raw_alloc(sz) } as *mut u8;
                unsafe { fill(p, sz, 0x5a) };
                batch.push((p as usize, sz));
            }
            tx.send(batch).unwrap();
        }
        drop(tx);
        consumer.join().unwrap();
        // The owner can still allocate after the remote frees (pages recycled).
        for _ in 0..100_000 {
            let p = unsafe { raw_alloc(64) };
            unsafe { dealloc(p, 64) };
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
                    let p = unsafe { raw_alloc(sz) } as *mut u8;
                    unsafe { fill(p, sz, t as u8) };
                    v.push((p as usize, sz, t as u8));
                }
                v
            });
            keep.extend(h.join().unwrap());
        }
        // Free blocks of exited threads from this thread (remote frees into abandoned heaps).
        for (p, sz, tag) in keep {
            unsafe {
                check(p as *mut u8, sz, tag);
                dealloc(p as *mut lean_object, sz);
            }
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
                v.push(unsafe { raw_alloc(sz) } as usize);
            }
            for p in v {
                unsafe { dealloc(p as *mut lean_object, sz) };
            }
        }
    }
}
