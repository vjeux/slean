//! Rust mirror of Lean v4.37.0's `lean.h`: the object layout and the `static inline` functions,
//! with the same names and semantics, plus re-exports of every runtime function `lean.h` declares.
//! Ported from `src/include/lean/lean.h` (Lean 4, Apache 2.0).

use core::ffi::{c_char, c_void};
use core::sync::atomic::{AtomicI32, AtomicPtr, Ordering};

pub use crate::alloc::*;
pub use crate::apply::*;
pub use crate::float::*;
pub use crate::hash::*;
pub use crate::init::*;
pub use crate::io::*;
pub use crate::layout::*;
pub use crate::nat::*;
pub use crate::object::*;
pub use crate::string::*;
pub use crate::task::*;

// The part that slean-ir has too.
include!("lean_inline.rs");

// ---------------------------------------------------------------------------------------------
// Boxing and reference counts

/// Frees an object allocated by `lean_alloc_small_object` (does not read `m_cs_sz`).
///
/// # Safety
/// `o` came from `lean_alloc_small_object`, is referenced no more and was not freed before.
#[inline(always)]
pub unsafe fn lean_free_small_object(o: *mut lean_object) {
    #[cfg(feature = "abi")]
    unsafe {
        crate::alloc::free_small(o)
    }
    // Lean's own runtime frees small objects with mimalloc's `mi_free`.
    // SAFETY: the function's contract (Lean's own runtime allocated `o` with mimalloc).
    #[cfg(not(feature = "abi"))]
    unsafe {
        mi_free(o as *mut c_void)
    }
}

/// # Safety
/// `o` is a live heap object (not a scalar).
#[inline(always)]
pub unsafe fn lean_is_mt(o: *mut lean_object) -> bool {
    unsafe { lean_internal_get_rc(o) < 0 }
}
/// # Safety
/// `o` is a live heap object (not a scalar).
#[inline(always)]
pub unsafe fn lean_has_rc(o: *mut lean_object) -> bool {
    unsafe { lean_internal_get_rc(o) != 0 }
}
/// # Safety
/// `o` is a live heap object (not a scalar).
#[inline(always)]
pub unsafe fn lean_is_never_freed(o: *mut lean_object) -> bool {
    unsafe { (lean_internal_get_rc(o) as u32) <= (LEAN_RC_STICKY_DROP as u32) }
}

macro_rules! tag_pred {
    ($($name:ident => $tag:expr),* $(,)?) => {$(
        /// # Safety
        /// `o` is a live heap object (not a scalar).
        #[inline(always)]
        pub unsafe fn $name(o: *const lean_object) -> bool { unsafe { lean_ptr_tag(o) == $tag } }
    )*};
}
tag_pred! {
    lean_is_closure => LeanClosure, lean_is_array => LeanArray, lean_is_sarray => LeanScalarArray,
    lean_is_string => LeanString, lean_is_mpz => LeanMPZ, lean_is_thunk => LeanThunk,
    lean_is_task => LeanTask, lean_is_promise => LeanPromise, lean_is_external => LeanExternal,
    lean_is_ref => LeanRef,
}

/// # Safety
/// `o` is a scalar or a live heap object.
#[inline(always)]
pub unsafe fn lean_obj_tag_nat(o: b_lean_obj_arg) -> lean_obj_res {
    unsafe { lean_box(lean_obj_tag(o) as usize) }
}

/// # Safety
/// None for the cast itself; the result can be dereferenced only while `o` is a live scalar array
/// object.
#[inline(always)]
pub unsafe fn lean_to_sarray(o: *mut lean_object) -> *mut lean_sarray_object {
    o as _
}
/// # Safety
/// None for the cast itself; the result can be dereferenced only while `o` is a live thunk object.
#[inline(always)]
pub unsafe fn lean_to_thunk(o: *mut lean_object) -> *mut lean_thunk_object {
    o as _
}
/// # Safety
/// None for the cast itself; the result can be dereferenced only while `o` is a live task object.
#[inline(always)]
pub unsafe fn lean_to_task(o: *mut lean_object) -> *mut lean_task_object {
    o as _
}
/// # Safety
/// None for the cast itself; the result can be dereferenced only while `o` is a live promise
/// object.
#[inline(always)]
pub unsafe fn lean_to_promise(o: *mut lean_object) -> *mut lean_promise_object {
    o as _
}
/// # Safety
/// None for the cast itself; the result can be dereferenced only while `o` is a live reference
/// object.
#[inline(always)]
pub unsafe fn lean_to_ref(o: *mut lean_object) -> *mut lean_ref_object {
    o as _
}
/// # Safety
/// None for the cast itself; the result can be dereferenced only while `o` is a live external
/// object.
#[inline(always)]
pub unsafe fn lean_to_external(o: *mut lean_object) -> *mut lean_external_object {
    o as _
}

/// `isExclusiveUnsafe`: a scalar (a small `Nat`, a constructor without fields, `()`) is exclusive
/// (lean.h, #15677).
///
/// # Safety
/// `o` is a live Lean object (a scalar or a heap object).
#[inline(always)]
pub unsafe fn lean_is_exclusive_obj(o: *mut lean_object) -> u8 {
    if lean_is_scalar(o) {
        return 1;
    }
    // SAFETY: `o` is a live heap object.
    unsafe { lean_is_exclusive(o) as u8 }
}
/// # Safety
/// `o` is a live heap object (not a scalar).
#[inline(always)]
pub unsafe fn lean_is_shared(o: *mut lean_object) -> bool {
    // SAFETY: `o` is a live heap object.
    unsafe { lean_internal_get_rc(o) > 1 }
}
#[inline(always)]
pub unsafe fn lean_is_marked_linear_core(o: b_lean_obj_arg) -> bool {
    // (another thread may take a string's other mark away meanwhile, `string_is_text`)
    let marks = unsafe { core::sync::atomic::AtomicU8::from_ptr(&raw mut (*o).m_other) };
    marks.load(Ordering::Relaxed) & LEAN_LINEAR_MARK_MASK != 0
}
/// # Safety
/// `o` is an exclusive heap object.
#[inline(always)]
pub unsafe fn lean_mark_linear_core(o: u_lean_obj_arg) {
    unsafe { (*o).m_other |= LEAN_LINEAR_MARK_MASK }
}

/// # Safety
/// `o` points to `sz` bytes of static or region memory being initialized as a persistent object,
/// which nothing else reads yet.
#[inline(always)]
pub unsafe fn lean_set_non_heap_header(o: *mut lean_object, sz: usize, tag: u32, other: u32) {
    unsafe {
        lean_internal_set_rc(o, 0);
        (*o).m_tag = tag as u8;
        (*o).m_other = other as u8;
        // fits: below 64 KiB, `lean.h`'s condition on its callers (a bigger kind passes 1)
        (*o).m_cs_sz = sz as u16;
    }
}

// ---------------------------------------------------------------------------------------------
// Constructor objects

/// # Safety
/// `o` is a live constructor object; the pointer is valid while it lives (for writes, while it is
/// exclusive or being initialized).
#[inline(always)]
pub unsafe fn lean_ctor_scalar_cptr(o: *mut lean_object) -> *mut u8 {
    unsafe { lean_ctor_obj_cptr(o).add(lean_ctor_num_objs(o) as usize) as *mut u8 }
}
/// # Safety
/// `o` is a live constructor object with `objs` object fields, whose reference the caller gives up.
#[inline(always)]
pub unsafe fn lean_dec_ref_known(o: *mut lean_object, objs: u32) {
    unsafe {
        if lean_is_exclusive(o) {
            for i in 0..objs {
                lean_dec(lean_ctor_get(o, i));
            }
            lean_free_object(o);
        } else {
            lean_dec_ref(o);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Closures

/// # Safety
/// `o` is a live closure object.
#[inline(always)]
pub unsafe fn lean_closure_fun(o: *mut lean_object) -> *mut c_void {
    unsafe { (*lean_to_closure(o)).m_fun }
}
/// # Safety
/// `o` is a live closure object.
#[inline(always)]
pub unsafe fn lean_closure_arity(o: *mut lean_object) -> u32 {
    unsafe { u32::from((*lean_to_closure(o)).m_arity) }
}
/// # Safety
/// `o` is a live closure object.
#[inline(always)]
pub unsafe fn lean_closure_num_fixed(o: *mut lean_object) -> u32 {
    unsafe { u32::from((*lean_to_closure(o)).m_num_fixed) }
}
/// # Safety
/// `o` is a live closure object.
#[inline(always)]
pub unsafe fn lean_closure_byte_size(o: *mut lean_object) -> usize {
    unsafe { 24 + 8 * lean_closure_num_fixed(o) as usize }
}
/// # Safety
/// `o` is a live closure object.
#[inline(always)]
pub unsafe fn lean_closure_data_byte_size(o: *mut lean_object) -> usize {
    unsafe { lean_closure_byte_size(o) }
}

include!("lean_data.rs");
include!("lean_scalar.rs");
