# The allocator: segments, thread-local heaps and giving memory back

*Chapter 1, deep dive 1. Status: on in every binary built with slean's runtime.*

When `twoFrom` builds its first cell, it asks the runtime for 24 bytes. When the cell's last owner releases it, the runtime gets the block back with nothing but its address: the header's size field may already hold the deletion worklist's link. This article follows those 24 bytes: where they come from, how a free finds their size, and what becomes of them in a process that runs for days.

slean's allocator, in `crates/slean-rt-core/src/alloc.rs`, follows the design of mimalloc and of Lean's earlier small-object allocator, and replaced the C library's `malloc` on Dec 8, 2026. That day, 17 programs from Lean's compiled-code benchmarks were built from the same C against both runtimes and run interleaved on one machine (median of three runs). The geometric mean of slean's time divided by Lean's was 2.039 with `malloc` and 1.284 with the new allocator.

## Requirements

Three requirements shape the design besides speed. A free receives only an address, so the block's size must be found from the address alone. A block can be freed by a thread other than the one that allocated it, because values cross threads through tasks. And in slean's binaries this allocator is also Rust's global allocator for blocks of at most 32 KiB with an alignment of at most 8 bytes, so it must never allocate through itself. Its bookkeeping lives inside its own segments, a new heap's record comes from the C library, and even its locks are spin flags (`WordLock`) that never allocate.

## From a block to a segment

A *block* is the memory of one object. An *allocator page* is 64 KiB of blocks that all have the same size, the page's *size class*. A *segment* is 4 MiB of memory whose address is a multiple of 4 MiB, divided into 64 allocator pages. A *heap* is the set of segments that one thread allocates from. (The operating system has pages too, of 4 KiB, and 2 MiB *huge pages*; this article says "allocator page" or "system page" where the difference matters.) Requests above 32 KiB skip all of this and go to the C library.

A 24-byte list cell falls into size class 2, whose blocks are 24 bytes. The classes come from two small functions:

```rust
// crates/slean-rt-core/src/alloc.rs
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
```

Up to 1,024 bytes, every multiple of 8 has a class of its own, so rounding wastes at most 7 bytes. Above that, each range from 2ᵏ to 2ᵏ⁺¹ bytes is cut into eight equal steps, so rounding wastes less than an eighth of the request. A few classes, with the number of blocks in a full 64 KiB page:

| Request (bytes) | Class | Block (bytes) | Blocks per page |
|---|---|---|---|
| 24 (a list cell) | 2 | 24 | 2,730 |
| 32 (an `Expr.app`) | 3 | 32 | 2,048 |
| 1,024 | 127 | 1,024 | 64 |
| 1,025 | 128 | 1,152 | 56 |
| 4,096 | 143 | 4,096 | 16 |
| 32,768 | 167 | 32,768 | 2 |

Each allocator page's bookkeeping lives at the start of its segment, in a table with one record per page. Abridged to the fields this article uses:

```rust
// crates/slean-rt-core/src/alloc.rs, abridged
struct Page {
    free: *mut Block,              // free blocks, for the owner thread
    used: u32,                     // blocks handed out and not back on `free`
    block_size: u32,
    bump: *mut u8,                 // [bump, end) was never used
    end: *mut u8,
    thread_free: AtomicPtr<Block>, // blocks freed by other threads
    in_full: AtomicBool,           // the page has left its size class's queue
    free_since: u32,               // when the page became free
    …
}

struct Segment {
    owner: AtomicUsize,            // the owner thread; 0 while abandoned
    …
    pages: [Page; PAGES_PER_SEG],
}
```

On a 64-bit build the full `Page` record is 88 bytes, so the segment's header, the 64 records plus the segment's own fields, comes to 5,688 bytes, which the code rounds up to 5,888 (`SEG_HEADER`). Page 0 begins after that header and holds 2,485 list cells instead of 2,730.

This makes the most frequent lookup cheap: given a block, find its page. The low 22 bits of an address are its offset inside its segment:

```rust
// crates/slean-rt-core/src/alloc.rs, abridged
unsafe fn segment_of(p: *mut u8) -> *mut Segment {
    (p as usize & !(SEG_SIZE - 1)) as *mut Segment
}

unsafe fn page_of(seg: *mut Segment, p: *mut u8) -> *mut Page {
    unsafe { (&raw mut (*seg).pages[(p as usize - seg as usize) >> PAGE_SHIFT]) as *mut Page }
}
```

Clearing the low 22 bits gives the segment, and bits 16 to 21 of the offset give the page's index. Every page but page 0 starts at a multiple of 64 KiB, so the fifth 24-byte block of page 3 starts at the segment's base plus 3 × 65,536 + 4 × 24, the offset `0x30060`, whose bits 16 to 21 read 3. The page record gives the block's size, which is why a free needs no size argument.

> **Figure 1.4 — From an address to its page** *(interactive)*
>
> - **Concept:** alignment turns "which page owns this block?" into a mask and a shift.
> - **Initial state:** one 4 MiB segment drawn as a strip of 64 allocator pages, page 0 shortened by the 5,888-byte header. Page 3 serves the 24-byte class with five blocks handed out (`used = 5`), and the fifth block from the page's start, at offset `0x30060`, is selected.
> - **Reader controls:** selecting any handed-out block of page 3; a control that moves the segment's base among multiples of 4 MiB; `Reset`, which restores the base and the page's state.
> - **Readouts:** the block's address; that address with the low 22 bits cleared; bits 16 to 21 of the offset; the page record's `block_size` and `used`.
> - **Caption:** Whatever the segment's base, the masked address lands on the segment's header, and bits 16 to 21 name the page. The block never says how big it is.
> - **By hand:** 3 × 65,536 + 4 × 24 = 196,704 = `0x30060`, and `0x30060 >> 16` = 3.

## Allocating and freeing

A *thread-local* variable has one copy per thread. The allocator keeps two in one thread-local block, the thread's heartbeat counter and a pointer to its heap, so one thread-local access reaches both:

```rust
// crates/slean-rt-core/src/alloc.rs, abridged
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
        (*o).m_cs_sz = sz as u16;
        o
    }
}
```

The heap's `direct` table names, for each size class, the page that allocations of that class come from. A free block's first word links to the next free block, so popping one takes a few plain loads and stores and no atomic instruction. A thread that has never allocated needs no special case: its heap pointer starts at a static, empty heap whose entries all point at a static page with an empty list, so its first allocation falls into `alloc_slow`, which installs a real heap.

`alloc_slow` works through the class's queue of pages. It first moves the blocks other threads freed into a page onto the page's own list, then carves never-used blocks out of `[bump, end)`, `max(1, 4096 / block size)` at a time (one block for the 32 KiB class). A page with nothing to offer leaves the queue and is marked full. Only when no queued page has room does the heap take a free page or a new segment.

Freeing is just as short when the owner frees:

```rust
// crates/slean-rt-core/src/alloc.rs, abridged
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
```

The owner pushes the block onto the front of the page's list. Any other thread pushes it onto the page's atomic `thread_free` list with a compare-and-swap, and if the page was marked full, also publishes the page on its heap's `remote_pages` stack, so the owner learns that the page has room again: the owner's next slow-path allocation, in any size class, drains that stack and puts those pages back in their queues. Other threads write only the freed block's link word, those atomic lists and flags, and the page's link in the stack; everything else belongs to the owner. Only the owner moves blocks from `thread_free` to `free`, so until it does, `used` still counts them as handed out. That rule keeps the owner's paths free of atomic writes, and it is the root of one of the problems below.

## Where segments come from

A segment is a private anonymous mapping, aligned by mapping twice its size and trimming:

```rust
// crates/slean-rt-core/src/alloc.rs, abridged
let p = libc::mmap(null_mut(), 2 * SEG_SIZE, libc::PROT_READ | libc::PROT_WRITE,
                   libc::MAP_PRIVATE | libc::MAP_ANONYMOUS, -1, 0);
let start = p as usize;
let aligned = (start + SEG_SIZE - 1) & !(SEG_SIZE - 1);
// unmap [start, aligned) and whatever follows aligned + SEG_SIZE …
libc::madvise(aligned as *mut libc::c_void, SEG_SIZE, libc::MADV_HUGEPAGE);
```

An 8 MiB mapping always contains a 4 MiB-aligned range. `MADV_HUGEPAGE` is advice: it asks Linux for 2 MiB huge pages, if the system has them to spare. With no address hint, Linux places segments near the top of the address space, above the window where `.olean` files ask to be mapped (Chapter 8), by its default placement rather than by any reservation. Segments are never unmapped, so a pointer into one always finds a valid header.

## A heap outlives its thread

Threads come and go: a build daemon, for example, starts workers for each request. When a thread exits, its heap is *abandoned*: its segments lose their owner, and the heap goes on a global list. The next thread that needs a heap *adopts* an abandoned one before it maps anything new, so a process whose threads come and go should stop mapping new segments once its heaps have settled.

The first version abandoned the heap from the destructor of a Rust thread-local value. Rust runs a thread's thread-local destructors in the reverse order of their registration, so the destructor of a thread-local first touched before the thread's first allocation ran after the heap had been abandoned. On one exiting thread, the sequence was:

1. The allocator's destructor abandons the heap and pushes it on the abandoned list.
2. A later destructor allocates.
3. The allocation finds no heap and adopts the most recently abandoned one, which is this thread's own.
4. The thread exits. Nothing abandons the heap again, so its segments stay owned by a dead thread and are never used again.

A warm Lake daemon serving whole-Mathlib builds, each with one worker thread per CPU, grew by 4.4 MB per request on 8 CPUs, 7.5 MB on 166 CPUs, and not at all on 1 CPU.

The fix abandons the heap from the destructor of a POSIX thread-specific data key, created with `pthread_key_create`:

```rust
// crates/slean-rt-core/src/alloc.rs, abridged
unsafe extern "C" fn abandon_at_exit(h: *mut libc::c_void) {
    // `TLS` has no destructor, so it is readable until the thread's thread-local block goes.
    let _ = TLS.try_with(|t| t.heap.replace(empty_heap()));
    unsafe { abandon_heap(h as *mut Heap) };
}
```

When a thread installs a heap, it stores the heap in the key. On glibc, key destructors run after the thread-local destructors of C++ and Rust; on macOS, the dynamic loader's terminators are themselves key destructors. Another key's destructor can still allocate, but that sets the key again, and the C library then runs the key destructors once more, for a bounded number of rounds (`PTHREAD_DESTRUCTOR_ITERATIONS`).

The regression test reproduces the churn. After ten warm-up rounds, it runs forty rounds of eight threads that each allocate 20,000 blocks, free half of them, and exit, leaving the other half for the main thread to free; in every round, half or all of the threads also allocate from a thread-local destructor touched before their first allocation. It requires fewer than 40 new segments over the forty rounds. It measured 7 with the fix, and 482 with the old abandonment, the positive control that shows the test can fail.

> **Figure 1.5 — A thread's last moments** *(interactive)*
>
> - **Concept:** abandonment must come after the destructors that may still allocate, or a heap is orphaned.
> - **Initial state:** one exiting thread with a heap of one segment, an empty abandoned list, and a timeline with three steps: a thread-local destructor that allocates one block, the allocator's abandonment, and thread exit. A toggle chooses where abandonment runs: as a thread-local destructor, which then runs before the allocating one, or as a key destructor, which runs after it.
> - **Reader controls:** `Step` runs the next destructor; `Exit` finishes the thread; `Reset`. In key-destructor mode, an option makes a second key destructor allocate, which sets the key again and adds one more round.
> - **Readouts:** the heap each allocation lands in; whether the thread's heap ends abandoned or orphaned; the abandoned list.
> - **Caption:** With thread-local abandonment, the late allocation adopts the heap that was just abandoned, and nothing abandons it again. With the key destructor, abandonment follows the allocation, and a late allocation only causes another round. (The test's 7 against 482 segments is a measured annotation, not output of this model.)
> - **By hand:** in thread-local mode the thread exits with an empty abandoned list and one orphaned segment; in key-destructor mode the list holds the heap and nothing is orphaned.

## Frees that nobody collects

That fix stopped the leak but not the growth. The daemon on 166 CPUs still grew by about 7 MB per request, and by 9 MB per request when its builds ran on a persistent pool of worker threads. On 8 CPUs it was flat.

The cause is the owner-only rule. Suppose worker W builds a result of about 15 MiB of small blocks, and the main thread uses it and frees it. Those frees are remote, so the blocks land on the `thread_free` lists of W's pages, and only W can reuse them. A slow allocation by W in any size class drains the pages that were full and so were published on W's notification stack; other remotely freed blocks can wait until W next visits their page or sweeps. Either way they stay in W's heap, for W's own allocations of the same sizes. If W's next jobs are small, most of those pages stay free but assigned to W, and the next large job, on worker V, maps segments of its own. Each heap ends up holding the memory of the heaviest job its thread ever ran: with 166 workers whose heavy jobs moved around each round, the process grew from 214 to 830 segments by round 15 and stayed there.

The remedy is a *sweep*, `sweep_heap`. It collects the remote frees of every page of a heap, returns empty pages to their segments, and moves entirely free segments to a global pool, `SEGMENT_POOL`, from which every heap takes before mapping a new segment. A heap is swept when a thread adopts it, when its thread exits, after a task-manager worker has been idle for 100 ms, when a thread calls `alloc::collect`, and before the heap maps a new segment, at most once per eighth of its size:

```rust
// crates/slean-rt-core/src/alloc.rs
if seg.is_null() && (*heap).grown_since_sweep >= ((*heap).seg_count / 8).max(1) {
    sweep_heap(heap, Purge::No);
    seg = (*heap).segs_with_free;
}
```

A sweep visits every page of the heap, and this rule keeps that cost proportional to the growth it accompanies. With each worker calling `collect`, the 166-worker experiment plateaued at 262 segments. The regression test keeps 64 workers; each round, four of them allocate 60,000 blocks of 16 to 520 bytes, about 16 MB, the main thread frees them, and the heavy work moves on. With every worker calling `collect` as a round starts, the process maps fewer than 32 segments in the 28 rounds after the first four; without it, 192.

Two more steps reached the daemon. After each reply, it called `alloc::collect` on every thread of its own worker pool, and over the last 20 of 120 requests its resident memory grew by about 3 MB per request (2,585 → 2,640 MB) instead of 9 (3,757 → 3,938 MB). It still grew, because the build's jobs also ran on Lean's task manager, whose workers sweep only after 100 ms without tasks. `task::collect_all` closes that gap: it sweeps the calling thread's heap, increments a global epoch and wakes the idle workers, and each worker that sees a new epoch sweeps its own heap, an idle one at once and a busy one between two tasks. The call does not wait for them. A test of 16 back-to-back rounds of 32 tasks maps 5 segments in its last 12 rounds with `collect_all`, and 69 without it.

> **Figure 1.6 — Heavy work that moves between threads** *(interactive)*
>
> - **Concept:** blocks freed by another thread go back to their owner's heap, where only the owner can reuse them, until a sweep returns whole pages and segments.
> - **Initial state:** eight worker heaps, each a row of segments holding one segment of the worker's own live data, and a main thread. The schedule is stipulated, not measured: each round one worker allocates a result that fills 4 segments of 64-byte blocks, the main thread frees it, and the worker then goes idle; the heavy job moves to the next worker each round, and no worker allocates between its heavy rounds.
> - **Reader controls:** `Next round`; a toggle that turns sweeps on or off (when on, a worker sweeps as it goes idle); `Reset`.
> - **Readouts:** live blocks; freed blocks still in their owner's heap, drawn hatched; segments in the shared pool; segments the allocator has mapped so far, a high-water mark of its own mappings rather than the process's whole address space.
> - **Caption:** Without sweeps, each worker keeps its hatched segments after its heavy round, and the mapped count rises until all eight workers have had one, then stops. With sweeps, the fully freed segments return to the pool, the next heavy worker takes them, and the count stays flat after the first round.
> - **By hand:** without sweeps, 8 × (1 + 4) = 40 segments; with them, 8 + 4 = 12.

## Giving memory back to the system

So far, memory has only moved between the allocator's own lists: a remotely freed block collected for its owner, an empty segment pooled for other heaps. Neither changes how much memory the process holds. Returning a free range's physical memory to the operating system does; that is a *purge*, done on Linux with `madvise(MADV_DONTNEED)`, after which the range stays mapped and faults back in, zero-filled, when next touched. A process's *resident set size* (RSS) is the physical memory it holds at a given moment. This chapter keeps five quantities apart:

| Quantity | What it counts |
|---|---|
| live objects | objects that still have an owner |
| slots moved or copied | array words that an update moved or copied |
| allocation traffic | allocations made; each counted one is a heartbeat |
| mapped bytes | address space the process has mapped: segments, arenas |
| resident set size | physical memory the process holds now; its peak is a high-water mark |

Without purges, a long-lived process keeps the sum of its threads' peaks. A language server's file worker had a flat live heap of 165–170 MiB while its free allocator pages grew from 70 to 142 MiB across 12 edits, and a warm Lake daemon on 166 CPUs grew from 2.07 to 2.54 GB over 100 requests. The policy went through three versions, all on Dec 13, 2026:

- **Purge at every collection.** On the daemon at 166 CPUs this halved RSS, from 2,072–2,536 MB to 986–1,344 MB over 100 requests, but each request then faulted its pages back in, and took 722 ms instead of 500 ms.
- **Purge after one second.** Pages had to stay free for a second first, like mimalloc's purge delay. At 8 CPUs the daemon went from 1,033 MB to 879 MB at the same 521 ms per request. But a process running heavy jobs one to two seconds apart now purged between them, and faulted its pages back 4 KiB at a time where they had been huge pages: 1.94 million page faults against 0.42 million without the purge, and 1.9 s more system time.
- **Whole huge-page ranges first.** The current policy treats each 4 MiB segment as two 2 MiB ranges, the size of a huge page.

```rust
// crates/slean-rt-core/src/alloc.rs, abridged
pub const PURGE_DELAY_MS: u32 = 5000;
/// … free pages in a 2 MiB range that also holds live ones (or segment headers) go back
/// only after this many purge delays: giving them back splits the range's transparent huge page …
pub const FRAGMENT_DELAYS: u32 = 6;
/// The pages of a 2 MiB range, the transparent huge page a segment's memory is made of.
const RANGE_PAGES: usize = (2 << 20) / PAGE_SIZE;
```

A segment's second range, 32 allocator pages, goes back in one `madvise` call once all its pages have been free for the purge delay, 5 seconds by default. The first range holds the segment's header and never goes back whole. Its free pages, and free pages in any range that still holds live blocks, are *fragments*: they go back after six delays, 30 seconds by default, because purging them splits a huge page. An empty pooled segment goes back after one delay, except for its header. A sweep on the growth path or at adoption purges nothing (`Purge::No`), and an exiting thread gives back all its free memory at once (`Purge::All`). An idle task-manager worker collects 100 ms after its last task, then every delay plus 50 ms (5,050 ms by default) while `collect` reports memory still too young. These are ages at which memory becomes eligible, not deadlines. (The tests shorten the delay with `SLEAN_PURGE_DELAY_MS`.)

The measurement behind the current policy ran four jobs 1.5 s apart on one thread of a 40-core machine, each allocating and freeing 256 MiB of 64-byte blocks. With the one-second delay, every job took about 72,000 page faults and 90–99 ms. With the five-second delay, jobs 2 to 4 took 8,193–8,195 faults (those of their own 32 MiB vector from the C library) and 38–41 ms, against 70,000 faults and 83 ms for the first. That machine had few huge pages to spare, so the gain came from not purging between jobs.

Two invariants make purging safe. Headers are never purged: page 0's purgeable memory starts after the segment header, rounded up to the next system page. And only allocator pages with no block handed out are purged. Such a page cannot receive a remote free, because a thread can free only a block it holds, so no other thread writes into memory while it is being discarded.

Two tests hold the policy, with a 200 ms delay. The first allocates 128 MiB of 64-byte blocks, keeps one of every 16,384 and frees the rest: after one delay more than half the memory is still resident, because almost every range still holds a live block; after six, less than a quarter; once every block is freed, less than a sixteenth. The second frees only the blocks in each segment's second range and checks that one delay returns more than a third of what they made resident; with the whole-range purge disabled, it fails.

## Trimming glibc's arenas

A census of the warm daemon across 500 requests on 166 CPUs then found slean's small-object heap flat at 40 MiB live, while 191 glibc malloc arenas held 870 MiB, 176 MiB of it dirty, for 7 MiB of live data. Those arenas serve what slean's allocator passes on, such as blocks above 32 KiB. glibc gives contending threads arenas of their own, and an arena keeps the memory freed into it even after its thread has exited.

`task::collect_all`, which the daemon calls after each reply, now ends with glibc's `malloc_trim(0)`, which returns the free pages of every arena to the system, including free pages between live blocks:

```rust
// crates/slean-rt-core/src/task.rs, abridged
pub fn collect_all() {
    crate::alloc::collect();
    COLLECT_EPOCH.fetch_add(1, Ordering::AcqRel);
    if let Some(m) = tm() {
        let _lock = Lock::new(&m.mutex);
        m.queue_cv.notify_all();
    }
    crate::alloc::trim_system_heap();
}
```

The trim runs once per call, not in each worker's sweep, so that 166 workers do not each walk every arena under its lock, and it returns free pages, not every free byte. In the test, eight threads each allocate 1,000 blocks of 48 KiB, each followed by a small block they keep, then free the big blocks and exit, leaving 375 MiB of freed payload in a process of about 397 MB. The test requires RSS to fall by more than half the freed payload; with the trim removed, RSS stayed at 397,246,464 bytes and the test failed.

## When an allocation is refused

When the system refuses memory, the runtime writes Lean's message to file descriptor 2 and calls `_exit(1)`, without allocating, taking a lock or unwinding:

```rust
// crates/slean-rt-core/src/object.rs, abridged
pub fn out_of_memory() -> ! {
    let msg = b"INTERNAL PANIC: out of memory\n";
    unsafe {
        libc::write(2, msg.as_ptr() as *const libc::c_void, msg.len());
        libc::_exit(1)
    }
}
```

Before this, a refusal went through Rust's allocation error handler, whose report takes the standard library's backtrace lock. Under a 20 GB data limit (`ulimit -d`), a thread ran out of memory while symbolizing a backtrace, already holding that lock, and waited on itself forever, while every other thread waited on a task-manager lock it held. The test runs a child limited to 1 GiB of data that asks for 4 GiB, and checks for status 1 and Lean's message. (A kernel out-of-memory kill is a different event.)

## Trade-offs

The allocator's mappings only grow, since segments are never unmapped; that is a high-water mark of its own segments, not of the process's whole address space, which also holds the C library's arenas, thread stacks and mapped files. An idle process keeps its free memory 5 to 30 seconds longer than it must, in exchange for not faulting it back in when work resumes, and a program that never goes idle and never calls `collect` keeps what its threads have used. A batch compilation of one file hardly notices any of this, because it exits; the daemon, the language server and the REPL are why these mechanisms exist.

## The incidents at a glance

| | Heaps lost at thread exit | Frees stranded in idle heaps | glibc arenas | Out-of-memory hang |
|---|---|---|---|---|
| Input | warm Lake daemon, whole-Mathlib no-op builds | the same daemon on 166 CPUs | the same daemon, 500 requests | corpus run under a 20 GB data limit |
| Symptom | +4.4 MB per request on 8 CPUs, +7.5 MB on 166 | +7 MB per request; +9 MB with a persistent pool | RSS creep after the first two fixes | builds that never finished |
| Explanations to tell apart | live objects leaking, or allocator memory lost at thread exit | live data growing, or freed blocks never reused | slean's heap growing, or the C library's | a deadlock in the program, or in the runtime's failure path |
| Distinguishing observation | the test reproduces the loss with raw blocks and no Lean objects | the segment count plateaus at each worker's heaviest round | census: 40 MiB live in slean's heap, 870 MiB in 191 arenas | the stuck thread waited for a lock it held itself |
| Fix | abandon from a key destructor | sweeps, `collect`, `collect_all` | `malloc_trim(0)` in `collect_all` | `write`, then `_exit(1)` |
| Residual cost | a late allocation causes another round of destructors | a heap that never sweeps keeps its remote frees | one walk of every arena per call | no backtrace for an out-of-memory exit |

## Sources

- slean: `crates/slean-rt-core/src/alloc.rs` (geometry, fast and slow paths, sweeps, purge policy, `RustAlloc`), `crates/slean-rt-core/src/task.rs` (`collect_all`, idle collection), `crates/slean-rt-core/src/object.rs` (`out_of_memory`); the tests `heap_reuse.rs`, `heap_collect.rs`, `heap_purge.rs`, `heap_purge_ranges.rs`, `malloc_trim.rs` and `oom.rs` in `crates/slean-rt-core/tests/`, and `crates/slean-rt-std/tests/task_heaps.rs`; the runtime specification `specs/010-runtime/spec.md`.
- Measurements as reported in the commits that made each change, all in 2026: the allocator and the compiled-code comparison (a8178fa7e, Dec 8); the circular segment list (dd478a98b, Dec 8); abandonment from a key destructor (236ad5bb2, Dec 13); sweeps (57c63eec9); collection on the daemon's pool (519c37edf); `collect_all` (003d2d164); purging at every collection and after one second (70b15eb6b); the current purge policy (ef16131e0); trimming glibc's arenas (7f69b457c); the out-of-memory path (8e9737f95).
- Lean 4 v4.36.0: `src/runtime/mimalloc.cpp`, `src/runtime/alloc.cpp`.
