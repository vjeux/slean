//! Concurrent append-only arrays addressed by 32-bit ids.

use std::alloc::{self, Layout};
use std::ptr;
use std::sync::atomic::{AtomicPtr, Ordering};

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
    /// The chunks point into memory owned elsewhere (a mapped file): never freed here.
    mapped: bool,
}

// SAFETY: entries are plain data; concurrent access to distinct slots is coordinated
// by the stores (a slot is written once, before its id is published).
unsafe impl<T: Copy + Send> Send for Chunked<T> {}
unsafe impl<T: Copy + Send + Sync> Sync for Chunked<T> {}

impl<T: Copy> Chunked<T> {
    pub(crate) fn new() -> Self {
        let mut v = Vec::with_capacity(MAX_CHUNKS);
        v.resize_with(MAX_CHUNKS, || AtomicPtr::new(ptr::null_mut()));
        Chunked {
            chunks: v.into_boxed_slice(),
            mapped: false,
        }
    }

    /// An array whose chunks are the consecutive `CHUNK`-entry blocks at `ptr`, which must
    /// hold `len` entries rounded up to a whole number of chunks, stay valid and never
    /// change for the life of the array.
    pub(crate) fn mapped(ptr: *const T, len: u32) -> Self {
        let mut v = Vec::with_capacity(MAX_CHUNKS);
        v.resize_with(MAX_CHUNKS, || AtomicPtr::new(ptr::null_mut()));
        for (i, c) in v
            .iter_mut()
            .enumerate()
            .take((len as usize).div_ceil(CHUNK))
        {
            *c = AtomicPtr::new(ptr.wrapping_add(i * CHUNK) as *mut T);
        }
        Chunked {
            chunks: v.into_boxed_slice(),
            mapped: true,
        }
    }

    fn layout() -> Layout {
        Layout::array::<T>(CHUNK).expect("chunk layout")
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
    pub(crate) fn slot(&self, i: u32) -> *mut T {
        let cell = &self.chunks[(i >> CHUNK_BITS) as usize];
        let mut c = cell.load(Ordering::Acquire);
        if c.is_null() {
            // SAFETY: the layout has a nonzero size.
            let fresh = unsafe { alloc::alloc_zeroed(Self::layout()) } as *mut T;
            if fresh.is_null() {
                alloc::handle_alloc_error(Self::layout());
            }
            match cell.compare_exchange(ptr::null_mut(), fresh, Ordering::AcqRel, Ordering::Acquire)
            {
                Ok(_) => c = fresh,
                Err(existing) => {
                    // SAFETY: `fresh` was allocated above with this layout.
                    unsafe { alloc::dealloc(fresh as *mut u8, Self::layout()) };
                    c = existing;
                }
            }
        }
        // SAFETY: in bounds of the chunk.
        unsafe { c.add((i & CHUNK_MASK) as usize) }
    }

    /// Writes slot `i`. The caller guarantees that no other thread reads or writes it
    /// until its id is published.
    #[inline]
    pub(crate) fn write(&self, i: u32, v: T) {
        // SAFETY: see the caller's guarantee.
        unsafe { self.slot(i).write(v) }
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
        for c in self.chunks.iter() {
            let p = c.load(Ordering::Acquire);
            if !p.is_null() {
                // SAFETY: allocated by `slot` with this layout.
                unsafe { alloc::dealloc(p as *mut u8, Self::layout()) };
            }
        }
    }
}
