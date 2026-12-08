//! Small-object allocation entry points and heartbeats.
//!
//! First version: every object comes from the system allocator; a size-class allocator with
//! thread-local pages replaces it behind the same functions. Ported from `src/runtime/alloc.cpp`
//! and `src/runtime/mimalloc.cpp` (Lean 4, Apache 2.0).

use crate::lean::*;
use core::cell::Cell;

thread_local! {
    /// Heartbeats of the current thread: incremented on every small-object allocation.
    static HEARTBEAT: Cell<u64> = const { Cell::new(0) };
}

#[inline(always)]
fn inc_heartbeat() {
    HEARTBEAT.with(|h| h.set(h.get().wrapping_add(1)));
}

pub fn get_num_heartbeats() -> u64 {
    HEARTBEAT.with(|h| h.get())
}

pub fn set_heartbeats(count: u64) {
    HEARTBEAT.with(|h| h.set(count));
}

pub fn add_heartbeats(count: u64) {
    HEARTBEAT.with(|h| h.set(h.get().wrapping_add(count)));
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_inc_heartbeat() {
    inc_heartbeat();
}

#[inline(always)]
unsafe fn raw_alloc(sz: usize) -> *mut lean_object {
    let p = unsafe { libc::malloc(sz) } as *mut lean_object;
    if p.is_null() {
        lean_internal_panic_out_of_memory();
    }
    p
}

/// Allocates a small object of `sz` bytes (a multiple of 8, at most 4096), counts a heartbeat
/// and stores `sz` in `m_cs_sz`.
#[inline(always)]
pub unsafe fn alloc_small(sz: usize) -> *mut lean_object {
    inc_heartbeat();
    unsafe {
        let o = raw_alloc(sz);
        (*o).m_cs_sz = sz as u16;
        o
    }
}

/// Frees an object allocated by `alloc_small`. Does not read `m_cs_sz`.
#[inline(always)]
pub unsafe fn free_small(o: *mut lean_object) {
    unsafe { libc::free(o as *mut libc::c_void) }
}

/// Frees an object of `sz` bytes allocated by `lean_alloc_object`.
#[inline(always)]
pub unsafe fn dealloc(o: *mut lean_object, _sz: usize) {
    unsafe { libc::free(o as *mut libc::c_void) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_alloc_small_object_core(sz: u32) -> *mut lean_object {
    unsafe { alloc_small(sz as usize) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_free_small_object_core(o: *mut lean_object) {
    unsafe { free_small(o) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_alloc_object(sz: usize) -> *mut lean_object {
    unsafe {
        let o = raw_alloc(sz);
        // not a small object
        (*o).m_cs_sz = 0;
        o
    }
}

/// The allocation entry points that Lean v4.36.0's own `lean.h` (built with mimalloc) inlines into
/// compiled code, so objects compiled against it also link with slean-rt.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn mi_malloc(sz: usize) -> *mut libc::c_void {
    unsafe { raw_alloc(sz) as *mut libc::c_void }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn mi_free(p: *mut libc::c_void) {
    unsafe { libc::free(p) }
}
