//! Concurrent append-only arrays addressed by 32-bit ids.

use std::alloc::{self, Layout};
use std::ptr;
use std::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};

/// log2 of the entries per chunk.
pub(crate) const CHUNK_BITS: u32 = 16;
/// Entries per chunk.
pub(crate) const CHUNK_LEN: usize = 1 << CHUNK_BITS;
const CHUNK: usize = CHUNK_LEN;
const CHUNK_MASK: u32 = (CHUNK as u32) - 1;
/// Number of chunk slots: enough for every id below 2^31.
const MAX_CHUNKS: usize = 1 << (31 - CHUNK_BITS);

/// An array of `T` that grows in fixed-size chunks which never move, so that entries
/// can be written by one thread while other threads read other entries.
///
/// The all-zero bit pattern must be a valid `T` (an unused slot): chunks are allocated
/// zeroed.
pub(crate) struct Chunked<T: Copy> {
    chunks: Box<[AtomicPtr<T>]>,
    /// One past the last slot of `chunks` that may hold a chunk: what [`Drop`] scans. Scanning all
    /// 32,768 slots read the table's 64 pages of zeroes, a page fault each and eight tables to a
    /// store, for every store dropped (14% of a Mathlib-heavy file's page faults, perf-daemon).
    used: AtomicUsize,
    /// The chunks point into memory owned elsewhere (a pack's mapped rows): never freed here.
    mapped: bool,
    /// Null, or one zeroed block holding the first `region_chunks` chunks
    /// ([`Chunked::reserve_contiguous`]), freed as one block.
    region: AtomicPtr<T>,
    region_chunks: AtomicUsize,
    /// The leading entries whose chunks are the block's: [`Chunked::slot`] finds those in the
    /// block, without reading their chunk's pointer.
    flat: AtomicUsize,
}

// SAFETY: entries are plain data; concurrent access to distinct slots is coordinated
// by the stores (a slot is written once, before its id is published).
unsafe impl<T: Copy + Send> Send for Chunked<T> {}
unsafe impl<T: Copy + Send + Sync> Sync for Chunked<T> {}

/// A table of `n` null chunk pointers, allocated zeroed rather than written: a null `AtomicPtr` is
/// all zero bits, so with an allocator that zeroes by mapping fresh pages (`calloc`) the table's
/// pages stay out of memory until a chunk pointer in them is stored (a store with a few chunks per
/// kind holds one page of each of its eight 256 KiB tables, not all of them).
fn null_table<T>(n: usize) -> Box<[AtomicPtr<T>]> {
    let layout = Layout::array::<AtomicPtr<T>>(n).expect("table layout");
    assert!(layout.size() > 0, "a table of chunk pointers is not empty");
    // SAFETY: the layout has a nonzero size. `AtomicPtr<T>` has the size, alignment and bit
    // validity of `*mut T`, and all zero bits are the null pointer, so the zeroed allocation holds
    // `n` initialized null `AtomicPtr`s; the box owns it and frees it with the global allocator
    // and this layout (`Layout::array::<AtomicPtr<T>>(n)`, a boxed slice's).
    unsafe {
        let p = alloc::alloc_zeroed(layout).cast::<AtomicPtr<T>>();
        if p.is_null() {
            alloc::handle_alloc_error(layout);
        }
        Box::from_raw(ptr::slice_from_raw_parts_mut(p, n))
    }
}

impl<T: Copy> Chunked<T> {
    pub(crate) fn new() -> Self {
        Chunked {
            chunks: null_table(MAX_CHUNKS),
            used: AtomicUsize::new(0),
            mapped: false,
            region: AtomicPtr::new(ptr::null_mut()),
            region_chunks: AtomicUsize::new(0),
            flat: AtomicUsize::new(0),
        }
    }

    /// An array whose chunks are the consecutive `CHUNK`-entry blocks at `ptr`, which must
    /// hold `len` entries rounded up to a whole number of chunks, stay valid and never
    /// change for the life of the array.
    pub(crate) fn mapped(ptr: *const T, len: u32) -> Self {
        let mut v = null_table(MAX_CHUNKS);
        for (i, c) in v
            .iter_mut()
            .enumerate()
            .take((len as usize).div_ceil(CHUNK))
        {
            *c = AtomicPtr::new(ptr.wrapping_add(i * CHUNK) as *mut T);
        }
        Chunked {
            chunks: v,
            used: AtomicUsize::new((len as usize).div_ceil(CHUNK)),
            mapped: true,
            region: AtomicPtr::new(ptr::null_mut()),
            region_chunks: AtomicUsize::new(0),
            flat: AtomicUsize::new(0),
        }
    }

    fn layout() -> Layout {
        Layout::array::<T>(CHUNK).expect("chunk layout")
    }

    /// The base pointers of the chunks holding the first `len` entries, in order, up to the last
    /// allocated one (null where a chunk below it is missing). For readers of an array that will
    /// not change any more: they can index the copy without synchronization. Only those chunks
    /// are read: a worker made per declaration (spec 014 FR15) made a copy of all 32,768 slots.
    pub(crate) fn chunk_ptrs(&self, len: u32) -> Box<[*const T]> {
        let mut v: Vec<*const T> = self
            .chunks
            .iter()
            .take((len as usize).div_ceil(CHUNK))
            .map(|c| c.load(Ordering::Acquire).cast_const())
            .collect();
        while v.last().is_some_and(|p| p.is_null()) {
            v.pop();
        }
        v.into_boxed_slice()
    }

    /// Allocates one zeroed block for the chunks holding the first `n` entries (rounded
    /// up to whole chunks) and installs it for each of those chunks not allocated yet, so
    /// that the entries below `n` can be contiguous ([`Chunked::contiguous`]). Entries
    /// at or above `n`, and chunks allocated before, keep the usual per-chunk growth. At
    /// most once per array (later calls, and a block the allocator refuses, do
    /// nothing); not for mapped arrays. The zeroed block's pages are only touched when
    /// written, so an over-estimate of `n` costs address space, not memory.
    pub(crate) fn reserve_contiguous(&self, n: u32) {
        if self.mapped || n == 0 || !self.region.load(Ordering::Acquire).is_null() {
            return;
        }
        // A power-of-two number of entries, so that a reader can mask any id into it.
        let k = (n as usize)
            .next_power_of_two()
            .div_ceil(CHUNK)
            .min(MAX_CHUNKS);
        let Ok(layout) = Layout::array::<T>(k * CHUNK) else {
            return;
        };
        // SAFETY: the layout has a nonzero size.
        let base = unsafe { alloc::alloc_zeroed(layout) } as *mut T;
        if base.is_null() {
            return;
        }
        if self
            .region
            .compare_exchange(ptr::null_mut(), base, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            // SAFETY: allocated above with this layout.
            unsafe { alloc::dealloc(base as *mut u8, layout) };
            return;
        }
        self.region_chunks.store(k, Ordering::Release);
        self.used.fetch_max(k, Ordering::AcqRel);
        for (i, cell) in self.chunks.iter().take(k).enumerate() {
            // A chunk allocated already stays where it is (outside the block).
            let _ = cell.compare_exchange(
                ptr::null_mut(),
                base.wrapping_add(i * CHUNK),
                Ordering::AcqRel,
                Ordering::Acquire,
            );
        }
        let lead = self
            .chunks
            .iter()
            .take(k)
            .enumerate()
            .take_while(|(i, c)| c.load(Ordering::Acquire) == base.wrapping_add(i * CHUNK))
            .count();
        self.flat.store(lead * CHUNK, Ordering::Release);
    }

    /// The reserved block and its number of entries (a power of two, a multiple of the
    /// chunk length), if every chunk holding an entry below `len` is the block's own
    /// chunk (the block then holds the entries below `len` first; all its entries are
    /// initialized, zeroed where never written).
    pub(crate) fn contiguous(&self, len: u32) -> Option<(*const T, usize)> {
        let base = self.region.load(Ordering::Acquire);
        let k = self.region_chunks.load(Ordering::Acquire);
        let need = (len as usize).div_ceil(CHUNK);
        if base.is_null() || need > k {
            return None;
        }
        self.chunks[..need]
            .iter()
            .enumerate()
            .all(|(i, c)| c.load(Ordering::Acquire) == base.wrapping_add(i * CHUNK))
            .then_some((base.cast_const(), k * CHUNK))
    }

    /// Whether `p` is a chunk inside the reserved block.
    fn in_region(&self, p: *const T) -> bool {
        let base = self.region.load(Ordering::Acquire).cast_const();
        let k = self.region_chunks.load(Ordering::Acquire);
        !base.is_null() && p >= base && p < base.wrapping_add(k * CHUNK)
    }

    /// The entry `i`, which must have been written.
    #[inline(always)]
    pub(crate) fn get(&self, i: u32) -> &T {
        let c = self.chunks[(i >> CHUNK_BITS) as usize].load(Ordering::Acquire);
        debug_assert!(!c.is_null(), "read of an unallocated slot {i}");
        // SAFETY: the chunk was allocated before any id inside it was handed out, and
        // the slot was written before its id was published.
        unsafe { &*c.add((i & CHUNK_MASK) as usize) }
    }

    /// The entry `i` if its chunk exists (the entry may be an unused, zeroed slot).
    #[inline]
    pub(crate) fn try_get(&self, i: u32) -> Option<&T> {
        let c = self
            .chunks
            .get((i >> CHUNK_BITS) as usize)?
            .load(Ordering::Acquire);
        if c.is_null() {
            return None;
        }
        // SAFETY: as in `get`; a zeroed slot is a valid `T`.
        Some(unsafe { &*c.add((i & CHUNK_MASK) as usize) })
    }

    /// A pointer to slot `i`, allocating its chunk if needed.
    #[inline(always)]
    pub(crate) fn slot(&self, i: u32) -> *mut T {
        // A chunk pointer never changes once stored, so an entry below `flat` stays the block's.
        if (i as usize) < self.flat.load(Ordering::Acquire) {
            return self.region.load(Ordering::Acquire).wrapping_add(i as usize);
        }
        let mut c = self.chunks[(i >> CHUNK_BITS) as usize].load(Ordering::Acquire);
        if c.is_null() {
            c = self.allocate_chunk(i >> CHUNK_BITS);
        }
        c.wrapping_add((i & CHUNK_MASK) as usize)
    }

    /// Chunk `k`, allocated (zeroed) here unless another thread allocated it first.
    #[cold]
    #[inline(never)]
    fn allocate_chunk(&self, k: u32) -> *mut T {
        let cell = &self.chunks[k as usize];
        // SAFETY: the layout has a nonzero size.
        let fresh = unsafe { alloc::alloc_zeroed(Self::layout()) } as *mut T;
        if fresh.is_null() {
            alloc::handle_alloc_error(Self::layout());
        }
        match cell.compare_exchange(ptr::null_mut(), fresh, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => {
                self.used.fetch_max(k as usize + 1, Ordering::AcqRel);
                fresh
            }
            Err(existing) => {
                // SAFETY: `fresh` was allocated above with this layout.
                unsafe { alloc::dealloc(fresh as *mut u8, Self::layout()) };
                existing
            }
        }
    }

    /// Allocates (zeroed) every missing chunk holding an entry below `len`, so that each of
    /// those entries can be read: one never written reads as the zeroed, unused slot. For an
    /// array no thread writes any more (a store being frozen).
    pub(crate) fn allocate_chunks_below(&self, len: u32) {
        for c in 0..(len as usize).div_ceil(CHUNK) {
            if self.chunks[c].load(Ordering::Acquire).is_null() {
                let _ = self.slot((c * CHUNK) as u32);
            }
        }
    }

    /// Writes slot `i`. The caller guarantees that no other thread reads or writes it
    /// until its id is published.
    #[inline(always)]
    pub(crate) fn write(&self, i: u32, v: T) {
        // SAFETY: see the caller's guarantee.
        unsafe { self.slot(i).write(v) }
    }

    /// Writes `vs` to the slots from `first` on, under [`Chunked::write`]'s guarantee for each:
    /// straight into the contiguous block, slot after slot, when the run is inside it.
    #[inline(always)]
    pub(crate) fn write_run(&self, first: u32, vs: impl ExactSizeIterator<Item = T>) {
        if first as usize + vs.len() <= self.flat.load(Ordering::Acquire) {
            let base = self.region.load(Ordering::Acquire);
            for (k, v) in vs.enumerate() {
                // SAFETY: slot `first + k` is below `flat`, inside the block (whose chunks are the
                // block's for good); the caller's guarantee holds for it.
                unsafe { base.add(first as usize + k).write(v) };
            }
        } else {
            for (k, v) in vs.enumerate() {
                self.write(first + k as u32, v);
            }
        }
    }

    /// Calls `f` on every slot of every allocated chunk below `len`.
    pub(crate) fn for_each_slot(&self, len: u32, mut f: impl FnMut(u32, &T)) {
        let mut i = 0u32;
        while i < len {
            match self.try_get(i) {
                Some(_) => {
                    let end = ((i | CHUNK_MASK) as u64 + 1).min(u64::from(len)) as u32;
                    for j in i..end {
                        f(j, self.get_unchecked_slot(j));
                    }
                    i = end;
                }
                None => i = (i | CHUNK_MASK).saturating_add(1),
            }
        }
    }

    #[inline]
    fn get_unchecked_slot(&self, i: u32) -> &T {
        let c = self.chunks[(i >> CHUNK_BITS) as usize].load(Ordering::Acquire);
        // SAFETY: only called on allocated chunks.
        unsafe { &*c.add((i & CHUNK_MASK) as usize) }
    }
}

impl<T: Copy> Drop for Chunked<T> {
    fn drop(&mut self) {
        if self.mapped {
            return;
        }
        let used = *self.used.get_mut();
        for c in self.chunks[..used].iter() {
            let p = c.load(Ordering::Acquire);
            if !p.is_null() && !self.in_region(p) {
                // SAFETY: allocated by `slot` with this layout.
                unsafe { alloc::dealloc(p as *mut u8, Self::layout()) };
            }
        }
        let base = self.region.load(Ordering::Acquire);
        if !base.is_null() {
            let k = self.region_chunks.load(Ordering::Acquire);
            let layout = Layout::array::<T>(k * CHUNK).expect("region layout");
            // SAFETY: allocated by `reserve_contiguous` with this layout.
            unsafe { alloc::dealloc(base as *mut u8, layout) };
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn region_all_inside() {
        let a: Chunked<u64> = Chunked::new();
        a.reserve_contiguous(3 * CHUNK as u32 + 5);
        for i in 0..(3 * CHUNK as u32 + 5) {
            a.write(i, u64::from(i) * 3);
        }
        let (base, cap) = a.contiguous(3 * CHUNK as u32 + 5).expect("contiguous");
        assert_eq!(cap, 4 * CHUNK);
        for i in [0u32, 1, CHUNK as u32, 3 * CHUNK as u32 + 4] {
            // SAFETY: below the reserved length.
            assert_eq!(unsafe { *base.add(i as usize) }, u64::from(i) * 3);
            assert_eq!(*a.get(i), u64::from(i) * 3);
        }
        // A second reservation does nothing.
        a.reserve_contiguous(10 * CHUNK as u32);
        assert_eq!(a.contiguous(3 * CHUNK as u32 + 5), Some((base, cap)));
        drop(a);
    }

    #[test]
    fn region_with_chunks_outside() {
        let a: Chunked<u64> = Chunked::new();
        // A chunk allocated before the reservation stays outside it.
        a.write(CHUNK as u32 + 1, 7);
        a.reserve_contiguous(2 * CHUNK as u32);
        // Beyond the reservation: the usual per-chunk growth.
        a.write(5 * CHUNK as u32, 9);
        a.write(3, 1);
        assert_eq!(*a.get(CHUNK as u32 + 1), 7);
        assert_eq!(*a.get(5 * CHUNK as u32), 9);
        assert_eq!(*a.get(3), 1);
        assert_eq!(a.contiguous(2 * CHUNK as u32), None);
        assert!(a.contiguous(CHUNK as u32).is_some());
        assert_eq!(a.contiguous(6 * CHUNK as u32), None);
        drop(a);
    }

    /// spec 014 FR8: a table of chunk pointers is allocated zeroed, not written, so it takes memory
    /// spec 014 FR8: dropping a table reads only the chunk slots it used: 400 tables with one
    /// chunk each fault fewer than 4 pages each in their drop (reading all 32,768 slots faulted
    /// the table's 64 pages, perf-daemon's Mathlib-heavy file).
    #[cfg(target_os = "linux")]
    #[test]
    fn dropping_a_table_reads_only_the_slots_it_used() {
        if std::env::var_os("SLEAN_INTERNAL_TERM_TABLE_PROBE").is_none() {
            let name = "chunked::tests::dropping_a_table_reads_only_the_slots_it_used";
            let out = std::process::Command::new(std::env::current_exe().expect("test binary"))
                .args(["--exact", name, "--test-threads=1", "--nocapture"])
                .env("SLEAN_INTERNAL_TERM_TABLE_PROBE", "1")
                .output()
                .expect("run the probe");
            assert!(
                out.status.success(),
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            return;
        }
        fn minor_faults() -> u64 {
            let stat = std::fs::read_to_string("/proc/self/stat").expect("stat");
            // The fields after the command's closing parenthesis; minflt is the 10th field.
            let rest = &stat[stat.rfind(')').expect("comm") + 2..];
            rest.split_whitespace()
                .nth(7)
                .and_then(|s| s.parse().ok())
                .expect("minflt")
        }
        let tables: Vec<Chunked<u64>> = (0..400)
            .map(|i| {
                let t = Chunked::new();
                t.write(i, 1);
                t
            })
            .collect();
        let before = minor_faults();
        drop(tables);
        let faults = minor_faults() - before;
        assert!(
            faults < 400 * 4,
            "dropping 400 tables faulted {faults} pages"
        );
    }

    /// only where a chunk pointer is stored: 1,600 tables (each kind of 200 stores; 400 MiB if
    /// written) leave the resident set within 64 MiB.
    #[cfg(target_os = "linux")]
    #[test]
    fn chunk_tables_take_memory_only_where_written() {
        // Measured alone, in a child process: the other tests' allocations would count here.
        if std::env::var_os("SLEAN_INTERNAL_TERM_TABLE_PROBE").is_none() {
            let name = "chunked::tests::chunk_tables_take_memory_only_where_written";
            let out = std::process::Command::new(std::env::current_exe().expect("test binary"))
                .args(["--exact", name, "--test-threads=1", "--nocapture"])
                .env("SLEAN_INTERNAL_TERM_TABLE_PROBE", "1")
                .output()
                .expect("run the probe");
            assert!(
                out.status.success(),
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            return;
        }
        fn resident() -> usize {
            let statm = std::fs::read_to_string("/proc/self/statm").expect("statm");
            let pages: usize = statm
                .split_whitespace()
                .nth(1)
                .and_then(|s| s.parse().ok())
                .expect("resident pages");
            pages * 4096
        }
        let before = resident();
        let tables: Vec<Chunked<u64>> = (0..1600).map(|_| Chunked::new()).collect();
        tables[7].write(3, 9);
        assert_eq!(*tables[7].get(3), 9);
        let grown = resident().saturating_sub(before);
        assert!(
            grown < 64 << 20,
            "1,600 chunk tables took {grown} resident bytes"
        );
        drop(tables);
    }

    #[test]
    fn region_short_estimate() {
        let a: Chunked<u64> = Chunked::new();
        a.reserve_contiguous(1);
        for i in 0..(2 * CHUNK as u32) {
            a.write(i, u64::from(i));
        }
        assert!(a.contiguous(CHUNK as u32).is_some());
        assert_eq!(a.contiguous(CHUNK as u32 + 1), None);
        assert_eq!(
            *a.get(2 * CHUNK as u32 - 1),
            u64::from(2 * CHUNK as u32 - 1)
        );
        drop(a);
    }
}
