//! Concurrent append-only arrays addressed by 32-bit ids.

use std::alloc::{self, Layout};
use std::ptr;
use std::sync::Arc;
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
    chunks: Table<T>,
    /// Room in the store's block for the chunk that's made first, whichever it is, until that's made; or null.
    room: AtomicPtr<T>,
    /// One past the last slot of `chunks` that may hold a chunk: what [`Drop`] scans. Scanning all
    /// 32,768 slots read the table's 64 pages of zeroes, a page fault each and eight tables to a
    /// store, for every store dropped (14% of a Mathlib-heavy file's page faults, perf-daemon).
    used: AtomicUsize,
    /// Null, or one zeroed block holding the first `region_chunks` chunks
    /// ([`Chunked::reserve_contiguous`]), freed as one block.
    region: AtomicPtr<T>,
    region_chunks: AtomicUsize,
    /// The leading entries whose chunks are the block's: [`Chunked::slot`] finds those in the
    /// block, without reading their chunk's pointer.
    flat: AtomicUsize,
    /// The chunks the system did not map ([`zeroed_block`]): the allocator's blocks, freed as such.
    unmapped: slean_base::sync::Mutex<Vec<usize>>,
    /// The store's block: `chunks` lies there, and the chunk that was made first.
    block: Arc<Block>,
    /// So many chunks, the first ones, are another array's, which frees them ([`Chunked::begins_with`]).
    others: usize,
}

// SAFETY: entries are plain data; concurrent access to distinct slots is coordinated
// by the stores (a slot is written once, before its id is published).
unsafe impl<T: Copy + Send> Send for Chunked<T> {}
unsafe impl<T: Copy + Send + Sync> Sync for Chunked<T> {}

/// `size` bytes of zeroes whose pages take no memory until they are written (spec 014 FR8): the system's own new pages, not the allocator's, whose zeroed blocks of a few MiB are memory it
/// recycles and clears (a store's tables and first chunks are ~8 MB, most of it never written: a parallel build's ~400 small stores held 830 MiB, and clearing them was 1.5% of a cold build's
/// cycles). Without `huge`, never backed by huge pages: a transparent huge page would make the first write to a mostly empty table or first chunk take 2 MiB (1.4 MiB a small store, not
/// 160 KiB). Null when the system refuses (a process at its limit of mappings). Freed by [`unmap_zeroed`].
fn map_zeroed(size: usize, huge: bool) -> *mut u8 {
    let Some(at) = slean_os::pages::new(size) else {
        return ptr::null_mut();
    };
    if !huge {
        slean_os::pages::is_sparse(at, size);
    }
    ptr::with_exposed_provenance_mut(at)
}

/// Frees `p`, `size` bytes [`map_zeroed`] mapped.
///
/// # Safety
/// `p` came from `map_zeroed(size, _)` and nothing reads or writes it any more.
unsafe fn unmap_zeroed(p: *mut u8, size: usize) {
    // SAFETY: the caller's guarantee: all that `map_zeroed` was given, no longer used.
    unsafe { slean_os::pages::free(p.addr(), size) }
}

/// The layout of a block of `size` bytes of zeroes the allocator gives where the system maps none.
fn page_layout(size: usize) -> Layout {
    Layout::from_size_align(size, 4096).expect("a zeroed block's layout")
}

/// `size` bytes of zeroes ([`map_zeroed`]), or the allocator's zeroed block where the system maps
/// none (`false`), or the allocation error. Freed by [`free_zeroed`].
fn zeroed_block(size: usize, huge: bool) -> (*mut u8, bool) {
    #[cfg(test)]
    BLOCKS.set(BLOCKS.get() + 1);
    let p = map_zeroed(size, huge);
    if !p.is_null() {
        return (p, true);
    }
    let layout = page_layout(size);
    // SAFETY: the layout has a nonzero size (whole chunks and tables).
    let p = unsafe { alloc::alloc_zeroed(layout) };
    if p.is_null() {
        alloc::handle_alloc_error(layout);
    }
    (p, false)
}

#[cfg(test)]
thread_local! {
    /// How many blocks the calling thread has asked for.
    pub(crate) static BLOCKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Frees `p`, the `size` bytes [`zeroed_block`] gave, `mapped` as it said.
///
/// # Safety
/// `p` and `mapped` came from `zeroed_block(size, _)` and nothing reads or writes `p` any more.
unsafe fn free_zeroed(p: *mut u8, size: usize, mapped: bool) {
    if mapped {
        // SAFETY: the caller's guarantee: mapped by `map_zeroed` with this size.
        unsafe { unmap_zeroed(p, size) }
    } else {
        // SAFETY: the caller's guarantee: the allocator's block of this layout.
        unsafe { alloc::dealloc(p, page_layout(size)) }
    }
}

/// The zeroes that a store's arrays begin with ([`Arrays`]). Whichever of the arrays goes last frees them.
struct Block {
    /// (exposed: [`Block::part`])
    at: usize,
    size: usize,
    /// Whether it's a mapping ([`zeroed_block`]).
    mapped: bool,
}

impl Block {
    fn part(&self, from: usize) -> *mut u8 {
        ptr::with_exposed_provenance_mut(self.at + from)
    }

    /// Whether `p` lies in it.
    fn has<T>(&self, p: *const T) -> bool {
        (self.at..self.at + self.size).contains(&p.addr())
    }
}

impl Drop for Block {
    fn drop(&mut self) {
        // SAFETY: from `Arrays::new` with this size; no array has it any more.
        unsafe { free_zeroed(self.part(0), self.size, self.mapped) };
    }
}

/// Makes the arrays of a store (spec 014 FR8). Their tables, and room for one chunk of most, lie in one block for all of them, so that a small store asks the system for memory once. For each call that makes, marks or
/// frees a mapping, all other threads of the process wait that ask for memory, and these were 15 mappings and more: `slean check` with 4,000 small files and 176 threads spent half of its time so.
pub(crate) struct Arrays {
    block: Arc<Block>,
    used: usize,
}

impl Arrays {
    /// For `n` arrays, and chunks of so many bytes in all.
    pub(crate) fn new(n: usize, chunks: usize) -> Arrays {
        let size = n * TABLE + chunks;
        let (at, mapped) = zeroed_block(size, false);
        let at = at.expose_provenance();
        Arrays {
            block: Arc::new(Block { at, size, mapped }),
            used: 0,
        }
    }

    /// The next `size` bytes: a whole number of 64 KiB, so that each part begins where a page of the system's does.
    fn part<T>(&mut self, size: usize) -> *mut T {
        let from = self.used;
        self.used += size;
        assert!(
            self.used <= self.block.size,
            "more arrays than there's room for"
        );
        self.block.part(from).cast()
    }

    /// The next array, with room for the chunk that it makes first.
    pub(crate) fn array<T: Copy>(&mut self) -> Chunked<T> {
        let array = self.rare();
        let room = self.part(Chunked::<T>::chunk_bytes());
        array.room.store(room, Ordering::Release);
        array
    }

    /// The next array, of something that few stores have any of: without that room.
    pub(crate) fn rare<T: Copy>(&mut self) -> Chunked<T> {
        Chunked {
            chunks: Table(self.part(TABLE)),
            room: AtomicPtr::new(ptr::null_mut()),
            used: AtomicUsize::new(0),
            region: AtomicPtr::new(ptr::null_mut()),
            region_chunks: AtomicUsize::new(0),
            flat: AtomicUsize::new(0),
            unmapped: slean_base::sync::Mutex::new(Vec::new()),
            block: self.block.clone(),
            others: 0,
        }
    }
}

/// The bytes of a table of chunk pointers.
const TABLE: usize = MAX_CHUNKS * std::mem::size_of::<usize>();

/// A table of [`MAX_CHUNKS`] chunk pointers, all null at first. Its pages take memory only once a chunk pointer in them is stored: a store with a few chunks per
/// kind holds one page of each.
struct Table<T>(*const AtomicPtr<T>);

impl<T> std::ops::Deref for Table<T> {
    type Target = [AtomicPtr<T>];
    #[inline(always)]
    fn deref(&self) -> &[AtomicPtr<T>] {
        // SAFETY: that many zeroed `AtomicPtr`s (all zero bits are the null pointer, and `AtomicPtr<T>`
        // has the size, alignment and bit validity of `*mut T`), in the block that its array keeps.
        unsafe { std::slice::from_raw_parts(self.0, MAX_CHUNKS) }
    }
}

impl<T: Copy> Chunked<T> {
    /// The bytes of a chunk.
    pub(crate) const fn chunk_bytes() -> usize {
        CHUNK * std::mem::size_of::<T>()
    }

    /// The first entry of the first chunk that has none of the first `len`.
    pub(crate) const fn behind(len: u32) -> u32 {
        // fits: `len` is at most 2^31, and that is a chunk's first
        (len as usize).next_multiple_of(CHUNK) as u32
    }

    /// This array, which has nothing yet, begins with the first `len` entries of `of`, which nobody writes any more: their chunks are its first ones, and `of` has to last as long. What's written
    /// here goes [`Chunked::behind`] them.
    pub(crate) fn begins_with(&mut self, of: &Chunked<T>, len: u32) {
        assert_eq!(*self.used.get_mut(), 0, "an array that has something");
        self.others = Self::behind(len) as usize / CHUNK;
        *self.used.get_mut() = self.others;
        for (to, from) in self.chunks.iter().zip(of.chunks.iter()).take(self.others) {
            to.store(from.load(Ordering::Acquire), Ordering::Release);
        }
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
    /// nothing). The zeroed block's pages are only touched when
    /// written, so an over-estimate of `n` costs address space, not memory.
    pub(crate) fn reserve_contiguous(&self, n: u32) {
        if n == 0 || !self.region.load(Ordering::Acquire).is_null() {
            return;
        }
        // A power-of-two number of entries, so that a reader can mask any id into it.
        let k = (n as usize)
            .next_power_of_two()
            .div_ceil(CHUNK)
            .min(MAX_CHUNKS);
        let Some(size) = (k * CHUNK).checked_mul(std::mem::size_of::<T>()) else {
            return;
        };
        let base = map_zeroed(size, true) as *mut T;
        if base.is_null() {
            return;
        }
        if self
            .region
            .compare_exchange(ptr::null_mut(), base, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            // SAFETY: mapped above with this size, never shared.
            unsafe { unmap_zeroed(base as *mut u8, size) };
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
        // (one thread alone gets it)
        let room = self.room.swap(ptr::null_mut(), Ordering::AcqRel);
        // The first chunk of a kind is all a small store has of it: no huge page for it.
        let (fresh, mapped) = match room.is_null() {
            true => zeroed_block(Self::chunk_bytes(), k as usize > self.others),
            false => (room.cast(), true),
        };
        let fresh = fresh as *mut T;
        match cell.compare_exchange(ptr::null_mut(), fresh, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => {
                if !mapped {
                    self.unmapped
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .push(fresh as usize);
                }
                self.used.fetch_max(k as usize + 1, Ordering::AcqRel);
                fresh
            }
            Err(existing) => {
                match room.is_null() {
                    // SAFETY: `fresh` came from `zeroed_block` above with this size, never shared.
                    true => unsafe { free_zeroed(fresh as *mut u8, Self::chunk_bytes(), mapped) },
                    // (nobody has written there: it's the next chunk's)
                    false => self.room.store(room, Ordering::Release),
                }
                existing
            }
        }
    }

    /// Allocates (zeroed) every missing chunk of its own holding an entry below `len`, so that each of
    /// those entries can be read: one never written reads as the zeroed, unused slot. For an
    /// array no thread writes any more (a store being frozen).
    pub(crate) fn allocate_chunks_below(&self, len: u32) {
        for c in self.others..(len as usize).div_ceil(CHUNK) {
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

    /// Calls `f` on every slot of every allocated chunk of its own below `len`.
    pub(crate) fn for_each_slot(&self, len: u32, mut f: impl FnMut(u32, &T)) {
        // fits: a chunk's first entry
        let mut i = (self.others * CHUNK) as u32;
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
        let used = *self.used.get_mut();
        let unmapped = std::mem::take(self.unmapped.get_mut().unwrap_or_else(|e| e.into_inner()));
        for c in self.chunks.iter().take(used).skip(self.others) {
            let p = c.load(Ordering::Acquire);
            if !p.is_null() && !self.in_region(p) && !self.block.has(p) {
                let mapped = !unmapped.contains(&(p as usize));
                // SAFETY: from `allocate_chunk` (`zeroed_block`) with this size, `mapped` as it
                // said; the array is going.
                unsafe { free_zeroed(p as *mut u8, Self::chunk_bytes(), mapped) };
            }
        }
        let base = self.region.load(Ordering::Acquire);
        if !base.is_null() {
            let k = self.region_chunks.load(Ordering::Acquire);
            // SAFETY: mapped by `reserve_contiguous` with this size; the array is going.
            unsafe { unmap_zeroed(base as *mut u8, k * CHUNK * std::mem::size_of::<T>()) };
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    impl<T: Copy> Chunked<T> {
        /// An array by itself.
        fn new() -> Chunked<T> {
            Arrays::new(1, Chunked::<T>::chunk_bytes()).array()
        }
    }

    /// spec 014 FR8: the room in the store's block goes to the chunk that an array makes first, whichever that is, and to no other. What isn't written reads as zeros there, too. An array without such room makes each
    /// chunk by itself. And with many threads that make one chunk at the same time, one of them makes it, and all write there.
    #[test]
    fn the_room_in_the_block_goes_to_the_first_chunk() {
        for first in [0u32, 5] {
            let mut arrays = Arrays::new(2, Chunked::<u64>::chunk_bytes());
            let (a, rare): (Chunked<u64>, Chunked<u32>) = (arrays.array(), arrays.rare());
            drop(arrays);
            let before = BLOCKS.get();
            a.write(first * CHUNK as u32 + 3, 7);
            assert_eq!(BLOCKS.get(), before, "chunk {first}");
            assert!(a.block.has(a.slot(first * CHUNK as u32)));
            a.write((first + 1) * CHUNK as u32, 8);
            rare.write(1, 9);
            assert_eq!(BLOCKS.get(), before + 2, "a chunk each");
            let read = [3, 4].map(|i| *a.get(first * CHUNK as u32 + i));
            assert_eq!((read, *a.get((first + 1) * CHUNK as u32)), ([7, 0], 8));
            // (the block goes with the last of the arrays)
            drop(a);
            assert_eq!([0, 1].map(|i| *rare.get(i)), [0, 9]);
        }
        for _ in 0..200 {
            let a: Chunked<u64> = Chunked::new();
            let go = std::sync::Barrier::new(4);
            slean_base::sync::scope(|s| {
                for i in 0..4 {
                    let (a, go) = (&a, &go);
                    s.spawn(move || {
                        go.wait();
                        a.write(CHUNK as u32 * (i % 2) + i, u64::from(i) + 1);
                    });
                }
            });
            let read = |i: u32| *a.get(CHUNK as u32 * (i % 2) + i);
            assert_eq!([0, 1, 2, 3].map(read), [1, 2, 3, 4]);
        }
    }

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
