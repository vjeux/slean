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
/// The system's page: what [`Chunked::move_to_file`] maps and [`Chunked::evict`] drops.
fn page_size() -> usize {
    #[cfg(unix)]
    {
        // SAFETY: a query without arguments or effects.
        let p = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        if p > 0 {
            return p as usize;
        }
    }
    4096
}

/// An array of `T` that grows in fixed-size chunks which never move, so that entries
/// can be written by one thread while other threads read other entries.
///
/// The all-zero bit pattern must be a valid `T` (an unused slot): chunks are allocated
/// zeroed.
pub(crate) struct Chunked<T: Copy> {
    chunks: Table<T>,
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
    /// The block's entries a file takes over once written ([`Chunked::attach_file`]): the first,
    /// and one past the last, whole pages (`0..0`: none).
    backed: (AtomicUsize, AtomicUsize),
    /// The entries from `backed.0` below this are the file's ([`Chunked::move_to_file`]).
    moved: AtomicUsize,
    /// The file, its lock taken by each move.
    file: slean_base::sync::Mutex<Option<std::fs::File>>,
}

// SAFETY: entries are plain data; concurrent access to distinct slots is coordinated
// by the stores (a slot is written once, before its id is published).
unsafe impl<T: Copy + Send> Send for Chunked<T> {}
unsafe impl<T: Copy + Send + Sync> Sync for Chunked<T> {}

/// `size` bytes of zeroes whose pages take no memory until they are written (spec 014 FR8): a
/// fresh anonymous mapping, not the allocator's, whose zeroed blocks of a few MiB are memory it
/// recycles and clears (a store's tables and first chunks are ~8 MB, most of it never written: a
/// parallel build's ~400 small stores held 830 MiB, and clearing them was 1.5% of a cold build's
/// cycles). Without `huge`, never backed by huge pages: a transparent huge page would make the
/// first write to a mostly empty table or first chunk take 2 MiB (1.4 MiB a small store, not
/// 160 KiB). Null when the system refuses (a process at its limit of mappings, or no mappings off
/// Unix). Freed by [`unmap_zeroed`].
fn map_zeroed(size: usize, huge: bool) -> *mut u8 {
    #[cfg(unix)]
    {
        // SAFETY: a new private anonymous mapping, readable and writable, where the system puts it.
        let p = unsafe {
            libc::mmap(
                ptr::null_mut(),
                size,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        if p == libc::MAP_FAILED {
            return ptr::null_mut();
        }
        #[cfg(target_os = "linux")]
        if !huge {
            // SAFETY: advice on the mapping just made; refused advice changes nothing.
            unsafe { libc::madvise(p, size, libc::MADV_NOHUGEPAGE) };
        }
        p.cast()
    }
    #[cfg(not(unix))]
    {
        let _ = (size, huge);
        ptr::null_mut()
    }
}

/// Frees `p`, `size` bytes [`map_zeroed`] mapped.
///
/// # Safety
/// `p` came from `map_zeroed(size, _)` and nothing reads or writes it any more.
unsafe fn unmap_zeroed(p: *mut u8, size: usize) {
    #[cfg(unix)]
    // SAFETY: the caller's guarantee: the mapping `map_zeroed` made, no longer used.
    unsafe {
        libc::munmap(p.cast(), size);
    }
    #[cfg(not(unix))]
    let _ = (p, size);
}

/// The layout of a block of `size` bytes of zeroes the allocator gives where the system maps none.
fn page_layout(size: usize) -> Layout {
    Layout::from_size_align(size, 4096).expect("a zeroed block's layout")
}

/// `size` bytes of zeroes ([`map_zeroed`]), or the allocator's zeroed block where the system maps
/// none (`false`), or the allocation error. Freed by [`free_zeroed`].
fn zeroed_block(size: usize, huge: bool) -> (*mut u8, bool) {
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

/// A table of chunk pointers, all null at first: zeroed by mapping ([`map_zeroed`]), so that its
/// pages take memory only once a chunk pointer in them is stored (a store with a few chunks per
/// kind holds one page of each of its eight 256 KiB tables).
struct Table<T> {
    ptr: *mut AtomicPtr<T>,
    len: usize,
    /// Whether `ptr` is a mapping ([`zeroed_block`]).
    mapped: bool,
}

impl<T> Table<T> {
    fn null(len: usize) -> Table<T> {
        let size = len * std::mem::size_of::<AtomicPtr<T>>();
        assert!(size > 0, "a table of chunk pointers is not empty");
        let (ptr, mapped) = zeroed_block(size, false);
        Table {
            ptr: ptr.cast(),
            len,
            mapped,
        }
    }
}

impl<T> std::ops::Deref for Table<T> {
    type Target = [AtomicPtr<T>];
    #[inline(always)]
    fn deref(&self) -> &[AtomicPtr<T>] {
        // SAFETY: `len` zeroed `AtomicPtr`s (all zero bits are the null pointer, and `AtomicPtr<T>`
        // has the size, alignment and bit validity of `*mut T`), from `null` for the table's life.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
    }
}

impl<T> Drop for Table<T> {
    fn drop(&mut self) {
        // SAFETY: from `Table::null` with this size; the table goes with its array.
        unsafe {
            free_zeroed(
                self.ptr.cast(),
                self.len * std::mem::size_of::<AtomicPtr<T>>(),
                self.mapped,
            )
        };
    }
}

impl<T: Copy> Chunked<T> {
    pub(crate) fn new() -> Self {
        Chunked {
            chunks: Table::null(MAX_CHUNKS),
            used: AtomicUsize::new(0),
            region: AtomicPtr::new(ptr::null_mut()),
            region_chunks: AtomicUsize::new(0),
            flat: AtomicUsize::new(0),
            unmapped: slean_base::sync::Mutex::new(Vec::new()),
            backed: (AtomicUsize::new(0), AtomicUsize::new(0)),
            moved: AtomicUsize::new(0),
            file: slean_base::sync::Mutex::new(None),
        }
    }

    /// spec 014 FR26: gives `file` the reserved block's entries from `from` (rounded down to a
    /// page) up to `to`, which [`Chunked::move_to_file`] hands it once written. False, the block
    /// as it was: no block holding `..to`, or no file of that length.
    pub(crate) fn attach_file(&self, from: u32, to: u32, file: std::fs::File) -> bool {
        let base = self.region.load(Ordering::Acquire);
        let k = self.region_chunks.load(Ordering::Acquire);
        let size = std::mem::size_of::<T>();
        let per_page = (page_size() / size).max(1);
        let first = (from as usize) / per_page * per_page;
        let last = (to as usize).div_ceil(per_page) * per_page;
        if base.is_null() || first >= last || last > k * CHUNK {
            return false;
        }
        if file.set_len(((last - first) * size) as u64).is_err() {
            return false;
        }
        *self.file.lock().unwrap_or_else(|p| p.into_inner()) = Some(file);
        self.moved.store(first, Ordering::Release);
        self.backed.0.store(first, Ordering::Release);
        self.backed.1.store(last, Ordering::Release);
        true
    }

    /// spec 014 FR26: hands the file ([`Chunked::attach_file`]) the whole pages of its entries
    /// below `upto` (`u32::MAX`: all) it does not hold yet, which every writer is done with
    /// (the caller's): their bytes are written into it, one copy into the system's page cache,
    /// and its pages are mapped shared in place of the memory's, which is freed. Writing a
    /// shared mapping entry by entry instead took a fault and the file system's work per page
    /// (Mathlib at -j 64: a 5 s tail). False if the system refused a write or a mapping: those
    /// entries stay in memory.
    pub(crate) fn move_to_file(&self, upto: u32) -> bool {
        let guard = self.file.lock().unwrap_or_else(|p| p.into_inner());
        let Some(file) = guard.as_ref() else {
            return true;
        };
        let (first, last) = (
            self.backed.0.load(Ordering::Acquire),
            self.backed.1.load(Ordering::Acquire),
        );
        let size = std::mem::size_of::<T>();
        let per_page = (page_size() / size).max(1);
        let lo = self.moved.load(Ordering::Acquire);
        let hi = if upto == u32::MAX {
            last
        } else {
            ((upto as usize) / per_page * per_page).min(last)
        };
        if hi <= lo {
            return true;
        }
        let base = self.region.load(Ordering::Acquire);
        let offset = ((lo - first) * size) as u64;
        // SAFETY: `lo..hi` is inside the block (`attach_file` checked `last` against its chunks),
        // its entries written and no longer written (the caller's): reading their bytes races
        // with no write.
        let bytes =
            unsafe { std::slice::from_raw_parts(base.add(lo).cast::<u8>(), (hi - lo) * size) };
        #[cfg(unix)]
        {
            if std::os::unix::fs::FileExt::write_all_at(file, bytes, offset).is_err() {
                return false;
            }
        }
        #[cfg(target_os = "linux")]
        {
            use std::os::fd::AsRawFd;
            // SAFETY: `lo..hi` is a whole number of pages of the block (`lo` and `hi` multiples of
            // a page's entries from its page-aligned base), whose bytes the file now holds at
            // `offset`: its shared mapping replaces them in place, readable and writable, and a
            // read racing the replacement finds the same bytes in either.
            let p = unsafe {
                libc::mmap(
                    base.add(lo).cast(),
                    bytes.len(),
                    libc::PROT_READ | libc::PROT_WRITE,
                    libc::MAP_SHARED | libc::MAP_FIXED,
                    file.as_raw_fd(),
                    offset as libc::off_t,
                )
            };
            if p == libc::MAP_FAILED {
                return false;
            }
            self.moved.store(hi, Ordering::Release);
            true
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = (bytes, offset);
            false
        }
    }

    /// spec 014 FR26: drops from memory the pages holding entries of `range` that the file holds
    /// ([`Chunked::move_to_file`]), the pages it shares with the entries around it included
    /// (a page left behind at each end of every checked proof kept a page per theorem); reading
    /// an entry of them later reads its page again from the file. Other entries stay.
    pub(crate) fn evict(&self, range: std::ops::Range<u32>) {
        let (first, moved) = (
            self.backed.0.load(Ordering::Acquire),
            self.moved.load(Ordering::Acquire),
        );
        let size = std::mem::size_of::<T>();
        let per_page = (page_size() / size).max(1);
        let lo = (range.start as usize).max(first) / per_page * per_page;
        // `moved` is a page boundary: so is `hi`, at most `moved`.
        let hi = ((range.end as usize).min(moved)).div_ceil(per_page) * per_page;
        if lo >= hi {
            return;
        }
        let base = self.region.load(Ordering::Acquire);
        #[cfg(target_os = "linux")]
        // SAFETY: `lo..hi` is a whole number of pages inside what the file holds, mapped shared
        // (`move_to_file`'s `first..moved`, `moved` a page boundary): dropping them loses nothing
        // (they are the file's pages, read again from it), and the advice changes no mapping.
        unsafe {
            libc::madvise(base.add(lo).cast(), (hi - lo) * size, libc::MADV_DONTNEED);
        }
        #[cfg(not(target_os = "linux"))]
        let _ = base;
    }

    /// spec 014 FR26: drops from memory the pages of the reserved block that hold only entries
    /// of `range`, which nothing reads or writes again (the caller's): they read zeroes after.
    /// Pages that hold other entries stay.
    pub(crate) fn discard(&self, range: std::ops::Range<u32>) {
        let base = self.region.load(Ordering::Acquire);
        let k = self.region_chunks.load(Ordering::Acquire);
        let size = std::mem::size_of::<T>();
        let per_page = (page_size() / size).max(1);
        let lo = (range.start as usize).div_ceil(per_page) * per_page;
        let hi = ((range.end as usize) / per_page * per_page).min(k * CHUNK);
        if base.is_null() || lo >= hi {
            return;
        }
        #[cfg(target_os = "linux")]
        // SAFETY: `lo..hi` is a whole number of pages inside the block (a private anonymous
        // mapping, or the file's shared one past `backed.0`), holding only entries nothing reads
        // or writes again: dropping them changes no mapping, and they read zeroes (or the file's
        // bytes) if read.
        unsafe {
            libc::madvise(base.add(lo).cast(), (hi - lo) * size, libc::MADV_DONTNEED);
        }
        #[cfg(not(target_os = "linux"))]
        let _ = base;
    }

    /// The bytes of a chunk.
    fn chunk_bytes() -> usize {
        CHUNK * std::mem::size_of::<T>()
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

    /// spec 014 FR26: the entries below `len` as one slice, when the reserved block holds them all
    /// ([`Chunked::contiguous`]), for a caller that writes none of them while it reads.
    pub(crate) fn as_slice(&self, len: u32) -> Option<&[T]> {
        let (base, _) = self.contiguous(len)?;
        // SAFETY: the block holds the entries below `len` (`contiguous`), all initialized (zeroed,
        // a valid `T`, where never written) and live as long as `self`; the caller writes none
        // of them while it holds the slice.
        Some(unsafe { std::slice::from_raw_parts(base, len as usize) })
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
        // The first chunk of a kind is all a small store has of it: no huge page for it.
        let (fresh, mapped) = zeroed_block(Self::chunk_bytes(), k > 0);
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
                // SAFETY: `fresh` came from `zeroed_block` above with this size, never shared.
                unsafe { free_zeroed(fresh as *mut u8, Self::chunk_bytes(), mapped) };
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
        let used = *self.used.get_mut();
        let unmapped = std::mem::take(self.unmapped.get_mut().unwrap_or_else(|e| e.into_inner()));
        for c in self.chunks[..used].iter() {
            let p = c.load(Ordering::Acquire);
            if !p.is_null() && !self.in_region(p) {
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

    /// spec 014 FR26: entries handed to a file read back what was written, also once their pages
    /// left memory (read again from the file), and an eviction leaves the entries the file does
    /// not hold yet.
    #[test]
    #[cfg(target_os = "linux")]
    fn a_file_backed_part_reads_back_its_entries_once_evicted() {
        use std::os::unix::fs::OpenOptionsExt;
        let a: Chunked<u64> = Chunked::new();
        let n = 3 * CHUNK as u32 + 5;
        a.reserve_contiguous(n);
        let file = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .custom_flags(libc::O_TMPFILE)
            .mode(0o600)
            .open(std::env::temp_dir())
            .expect("an unnamed file");
        let from = CHUNK as u32 + 7;
        assert!(a.attach_file(from, n, file));
        for i in 0..n {
            a.write(i, u64::from(i) * 3 + 1);
        }
        let check = |what: &str| {
            for i in 0..n {
                assert_eq!(*a.get(i), u64::from(i) * 3 + 1, "entry {i} {what}");
            }
        };
        // Nothing is the file's yet: the eviction drops nothing.
        a.evict(0..n);
        check("before any move");
        assert!(a.move_to_file(2 * CHUNK as u32 + 3));
        a.evict(0..n);
        check("after a move of part");
        assert!(a.move_to_file(u32::MAX));
        a.evict(0..n);
        check("after the whole move");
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
