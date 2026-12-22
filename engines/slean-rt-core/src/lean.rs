//! Rust mirror of Lean v4.37.0's `lean.h`: the object layout and the `static inline` functions,
//! with the same names and semantics, plus re-exports of every runtime function `lean.h` declares.
//! Ported from `src/include/lean/lean.h` (Lean 4, Apache 2.0).

use core::ffi::c_void;
use core::sync::atomic::{AtomicI32, AtomicPtr, AtomicU8, Ordering};

#[cfg(target_endian = "big")]
compile_error!("slean-rt assumes a little-endian target (lean_object bitfield layout)");

pub use crate::alloc::*;
pub use crate::apply::*;
pub use crate::float::*;
pub use crate::hash::*;
pub use crate::init::*;
pub use crate::io::*;
pub use crate::nat::*;
pub use crate::object::*;
pub use crate::string::*;
pub use crate::task::*;

pub const LEAN_CLOSURE_MAX_ARGS: u32 = 16;
pub const LEAN_OBJECT_SIZE_DELTA: usize = 8;
pub const LEAN_MAX_SMALL_OBJECT_SIZE: usize = 4096;
pub const LEAN_SMALL_OBJECT_CORE_MAX: usize = 128 * core::mem::size_of::<*const u8>();

pub const LeanMaxCtorTag: u8 = 243;
pub const LeanPromise: u8 = 244;
pub const LeanClosure: u8 = 245;
pub const LeanArray: u8 = 246;
pub const LeanStructArray: u8 = 247;
pub const LeanScalarArray: u8 = 248;
pub const LeanString: u8 = 249;
pub const LeanMPZ: u8 = 250;
pub const LeanThunk: u8 = 251;
pub const LeanTask: u8 = 252;
pub const LeanRef: u8 = 253;
pub const LeanExternal: u8 = 254;
pub const LeanReserved: u8 = 255;

pub const LEAN_MAX_CTOR_NUM_OBJS: u32 = 255;
pub const LEAN_MAX_CTOR_SCALARS_SIZE: u32 = 1023;
pub const LEAN_LINEAR_MARK_MASK: u8 = 0x80;

pub const LEAN_RC_STICKY: i32 = i32::MIN + 0x1000_0000;
pub const LEAN_RC_STICKY_DROP: i32 = i32::MIN + 0x2000_0000;
pub const LEAN_RC_INC_MAX: usize = 0x10000;
pub const LEAN_RC_STUCK_ST: i32 = i32::MIN + LEAN_RC_INC_MAX as i32;

pub const LEAN_MAX_SMALL_NAT: usize = usize::MAX >> 1;
pub const LEAN_MAX_SMALL_INT: i64 = i32::MAX as i64;
pub const LEAN_MIN_SMALL_INT: i64 = i32::MIN as i64;

/// Object header: `int m_rc; unsigned m_cs_sz:16, m_other:8, m_tag:8`.
#[repr(C)]
pub struct lean_object {
    pub m_rc: i32,
    pub m_cs_sz: u16,
    pub m_other: u8,
    pub m_tag: u8,
}

pub type lean_obj_arg = *mut lean_object;
pub type b_lean_obj_arg = *mut lean_object;
pub type u_lean_obj_arg = *mut lean_object;
pub type lean_obj_res = *mut lean_object;
pub type b_lean_obj_res = *mut lean_object;

#[repr(C)]
pub struct lean_ctor_object {
    pub m_header: lean_object,
    pub m_objs: [*mut lean_object; 0],
}

#[repr(C)]
pub struct lean_array_object {
    pub m_header: lean_object,
    pub m_size: usize,
    pub m_capacity: usize,
    pub m_data: [*mut lean_object; 0],
}

#[repr(C)]
pub struct lean_sarray_object {
    pub m_header: lean_object,
    pub m_size: usize,
    pub m_capacity: usize,
    pub m_data: [u8; 0],
}

#[repr(C)]
pub struct lean_string_object {
    pub m_header: lean_object,
    /// byte length including the '\0' terminator
    pub m_size: usize,
    pub m_capacity: usize,
    /// UTF-8 length
    pub m_length: usize,
    pub m_data: [u8; 0],
}

#[repr(C)]
pub struct lean_closure_object {
    pub m_header: lean_object,
    pub m_fun: *mut c_void,
    pub m_arity: u16,
    pub m_num_fixed: u16,
    pub m_objs: [*mut lean_object; 0],
}

#[repr(C)]
pub struct lean_ref_object {
    pub m_header: lean_object,
    pub m_value: *mut lean_object,
}

#[repr(C)]
pub struct lean_thunk_object {
    pub m_header: lean_object,
    pub m_value: AtomicPtr<lean_object>,
    pub m_closure: AtomicPtr<lean_object>,
}

#[repr(C)]
pub struct lean_task_imp {
    pub m_closure: *mut lean_object,
    pub m_head_dep: *mut lean_task_object,
    pub m_next_dep: *mut lean_task_object,
    pub m_prio: u32,
    pub m_canceled: AtomicU8,
    pub m_keep_alive: u8,
    pub m_deleted: u8,
}

#[repr(C)]
pub struct lean_task_object {
    pub m_header: lean_object,
    pub m_value: AtomicPtr<lean_object>,
    pub m_imp: AtomicPtr<lean_task_imp>,
}

#[repr(C)]
pub struct lean_promise_object {
    pub m_header: lean_object,
    pub m_result: *mut lean_task_object,
}

pub type lean_external_finalize_proc = Option<unsafe extern "C-unwind" fn(*mut c_void)>;
pub type lean_external_foreach_proc =
    Option<unsafe extern "C-unwind" fn(*mut c_void, b_lean_obj_arg)>;

#[repr(C)]
pub struct lean_external_class {
    pub m_finalize: lean_external_finalize_proc,
    pub m_foreach: lean_external_foreach_proc,
}

#[repr(C)]
pub struct lean_external_object {
    pub m_header: lean_object,
    pub m_class: *mut lean_external_class,
    pub m_data: *mut c_void,
}

#[repr(C)]
pub struct lean_once_cell_t {
    pub state: AtomicI32,
    pub lock: AtomicI32,
}

const _: () = {
    assert!(core::mem::size_of::<lean_object>() == 8);
    assert!(core::mem::size_of::<lean_closure_object>() == 24);
    assert!(core::mem::size_of::<lean_array_object>() == 24);
    assert!(core::mem::size_of::<lean_string_object>() == 32);
    assert!(core::mem::size_of::<lean_thunk_object>() == 24);
    assert!(core::mem::size_of::<lean_task_object>() == 24);
    assert!(core::mem::size_of::<lean_task_imp>() == 32);
    assert!(core::mem::size_of::<lean_external_object>() == 24);
};

// ---------------------------------------------------------------------------------------------
// Boxing and reference counts

#[inline(always)]
pub fn lean_is_scalar(o: *const lean_object) -> bool {
    (o as usize & 1) == 1
}
#[inline(always)]
pub fn lean_box(n: usize) -> *mut lean_object {
    ((n << 1) | 1) as *mut lean_object
}
#[inline(always)]
pub fn lean_unbox(o: *const lean_object) -> usize {
    o as usize >> 1
}

/// # Safety
/// `o` is a live heap object (not a scalar) that outlives `'a`.
#[inline(always)]
pub unsafe fn lean_rc_atomic<'a>(o: *mut lean_object) -> &'a AtomicI32 {
    unsafe { AtomicI32::from_ptr(&raw mut (*o).m_rc) }
}
/// Relaxed atomic accesses compile to plain loads/stores, matching `lean.h`'s plain accesses.
///
/// # Safety
/// `o` is a live heap object (not a scalar).
#[inline(always)]
pub unsafe fn lean_internal_get_rc(o: *mut lean_object) -> i32 {
    unsafe { lean_rc_atomic(o).load(Ordering::Relaxed) }
}
/// # Safety
/// `o` is a live heap object that no other thread reads or writes meanwhile (one being initialized,
/// or a single-threaded one), as `lean.h`'s plain store assumes.
#[inline(always)]
pub unsafe fn lean_internal_set_rc(o: *mut lean_object, rc: i32) {
    unsafe { lean_rc_atomic(o).store(rc, Ordering::Relaxed) }
}
/// # Safety
/// `o` is a live heap object that no other thread reads or writes meanwhile (a single-threaded
/// one), as `lean.h`'s plain update assumes.
#[inline(always)]
pub unsafe fn lean_internal_add_rc(o: *mut lean_object, add: i32) {
    unsafe {
        lean_internal_set_rc(
            o,
            (lean_internal_get_rc(o) as u32).wrapping_add(add as u32) as i32,
        )
    }
}

#[inline(always)]
pub fn lean_align(v: usize, a: usize) -> usize {
    (v / a) * a + a * (!v.is_multiple_of(a) as usize)
}

#[inline(always)]
pub fn lean_usize_mul_checked(a: usize, b: usize) -> usize {
    match a.checked_mul(b) {
        Some(r) => r,
        None => lean_internal_panic_overflow(),
    }
}
#[inline(always)]
pub fn lean_usize_add_checked(a: usize, b: usize) -> usize {
    match a.checked_add(b) {
        Some(r) => r,
        None => lean_internal_panic_overflow(),
    }
}

/// # Safety
/// The runtime's allocator is set up and `sz` is at most `LEAN_MAX_SMALL_OBJECT_SIZE`; the caller
/// initializes the object (header and fields) before it is read or released.
#[inline(always)]
pub unsafe fn lean_alloc_small_object(sz: u32) -> *mut lean_object {
    let sz = lean_align(sz as usize, LEAN_OBJECT_SIZE_DELTA);
    #[cfg(feature = "abi")]
    unsafe {
        crate::alloc::alloc_small(sz)
    }
    // As `lean.h` does, so that it also works with Lean's own runtime.
    // SAFETY: the function's contract, for Lean's own allocator.
    #[cfg(not(feature = "abi"))]
    unsafe {
        if sz <= LEAN_SMALL_OBJECT_CORE_MAX {
            // fits: at most `LEAN_SMALL_OBJECT_CORE_MAX`
            return lean_alloc_small_object_core(sz as u32);
        }
        lean_inc_heartbeat();
        let o = lean_alloc_object(sz);
        // fits: at most `LEAN_MAX_SMALL_OBJECT_SIZE` (the function's contract)
        (*o).m_cs_sz = sz as u16;
        o
    }
}

/// # Safety
/// The runtime's allocator is set up and `sz` is at most `LEAN_MAX_SMALL_OBJECT_SIZE`; the caller
/// initializes the object (header and fields) before it is read or released.
#[inline(always)]
pub unsafe fn lean_alloc_ctor_memory(sz: u32) -> *mut lean_object {
    let sz1 = lean_align(sz as usize, LEAN_OBJECT_SIZE_DELTA);
    unsafe {
        let r = lean_alloc_small_object(sz);
        if sz1 > sz as usize {
            *((r as *mut u8).add(sz1) as *mut usize).sub(1) = 0;
        }
        r
    }
}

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
/// `o` is a scalar or a heap object referenced no more, whose fields were released.
#[inline(always)]
pub unsafe fn lean_del_object(o: *mut lean_object) {
    if !lean_is_scalar(o) {
        unsafe { lean_free_object(o) }
    }
}

/// # Safety
/// `o` is a live heap object (not a scalar).
#[inline(always)]
pub unsafe fn lean_ptr_tag(o: *const lean_object) -> u8 {
    unsafe { (*o).m_tag }
}
/// # Safety
/// `o` is a live heap object (not a scalar).
#[inline(always)]
pub unsafe fn lean_ptr_other(o: *const lean_object) -> u32 {
    unsafe { (*o).m_other as u32 }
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
pub unsafe fn lean_is_st(o: *mut lean_object) -> bool {
    unsafe { lean_internal_get_rc(o) > 0 }
}
/// # Safety
/// `o` is a live heap object (not a scalar).
#[inline(always)]
pub unsafe fn lean_is_persistent(o: *mut lean_object) -> bool {
    unsafe { lean_internal_get_rc(o) == 0 }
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
pub unsafe fn lean_is_unstuck_mt(o: *mut lean_object) -> bool {
    unsafe { (lean_internal_get_rc(o) as u32) > (LEAN_RC_STICKY as u32) }
}
/// # Safety
/// `o` is a live heap object (not a scalar).
#[inline(always)]
pub unsafe fn lean_is_never_freed(o: *mut lean_object) -> bool {
    unsafe { (lean_internal_get_rc(o) as u32) <= (LEAN_RC_STICKY_DROP as u32) }
}

/// # Safety
/// `o` is a live heap object (not a scalar).
#[inline(always)]
pub unsafe fn lean_inc_ref_n(o: *mut lean_object, n: usize) {
    unsafe {
        #[cfg(feature = "memcheck")]
        crate::memcheck::check_live(o, "inc");
        if n > LEAN_RC_INC_MAX {
            lean_inc_ref_huge_n(o, n);
            return;
        }
        if lean_is_st(o) {
            // fits: at most `LEAN_RC_INC_MAX` (checked above)
            lean_internal_add_rc(o, n as i32);
        } else if lean_is_unstuck_mt(o) {
            lean_rc_atomic(o).fetch_sub(n as i32, Ordering::Relaxed);
        }
    }
}
/// # Safety
/// `o` is a live heap object (not a scalar).
#[inline(always)]
pub unsafe fn lean_inc_ref(o: *mut lean_object) {
    unsafe { lean_inc_ref_n(o, 1) }
}
/// # Safety
/// `o` is a live heap object (not a scalar) whose reference the caller gives up.
#[inline(always)]
pub unsafe fn lean_dec_ref(o: *mut lean_object) {
    unsafe {
        #[cfg(feature = "memcheck")]
        crate::memcheck::check_live(o, "dec");
        let rc = lean_internal_get_rc(o);
        if rc > 1 {
            lean_internal_set_rc(o, rc - 1);
        } else if rc != 0 {
            lean_dec_ref_cold(o);
        }
    }
}
/// # Safety
/// `o` is a scalar or a live heap object.
#[inline(always)]
pub unsafe fn lean_inc(o: *mut lean_object) {
    if !lean_is_scalar(o) {
        unsafe { lean_inc_ref(o) }
    }
}
/// # Safety
/// `o` is a scalar or a live heap object.
#[inline(always)]
pub unsafe fn lean_inc_n(o: *mut lean_object, n: usize) {
    if !lean_is_scalar(o) {
        unsafe { lean_inc_ref_n(o, n) }
    }
}
/// # Safety
/// `o` is a scalar or a live heap object whose reference the caller gives up.
#[inline(always)]
pub unsafe fn lean_dec(o: *mut lean_object) {
    if !lean_is_scalar(o) {
        unsafe { lean_dec_ref(o) }
    }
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
pub unsafe fn lean_obj_tag(o: *const lean_object) -> u32 {
    if lean_is_scalar(o) {
        lean_unbox(o) as u32
    } else {
        unsafe { lean_ptr_tag(o) as u32 }
    }
}
/// # Safety
/// `o` is a scalar or a live heap object.
#[inline(always)]
pub unsafe fn lean_obj_tag_nat(o: b_lean_obj_arg) -> lean_obj_res {
    unsafe { lean_box(lean_obj_tag(o) as usize) }
}

/// # Safety
/// None for the cast itself; the result can be dereferenced only while `o` is a live constructor
/// object.
#[inline(always)]
pub unsafe fn lean_to_ctor(o: *mut lean_object) -> *mut lean_ctor_object {
    o as _
}
/// # Safety
/// None for the cast itself; the result can be dereferenced only while `o` is a live closure
/// object.
#[inline(always)]
pub unsafe fn lean_to_closure(o: *mut lean_object) -> *mut lean_closure_object {
    o as _
}
/// # Safety
/// None for the cast itself; the result can be dereferenced only while `o` is a live array object.
#[inline(always)]
pub unsafe fn lean_to_array(o: *mut lean_object) -> *mut lean_array_object {
    o as _
}
/// # Safety
/// None for the cast itself; the result can be dereferenced only while `o` is a live scalar array
/// object.
#[inline(always)]
pub unsafe fn lean_to_sarray(o: *mut lean_object) -> *mut lean_sarray_object {
    o as _
}
/// # Safety
/// None for the cast itself; the result can be dereferenced only while `o` is a live string object.
#[inline(always)]
pub unsafe fn lean_to_string(o: *mut lean_object) -> *mut lean_string_object {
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

/// # Safety
/// `o` is a live heap object (not a scalar).
#[inline(always)]
pub unsafe fn lean_is_exclusive(o: *mut lean_object) -> bool {
    unsafe { lean_internal_get_rc(o) == 1 }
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
    unsafe { ((*o).m_other & LEAN_LINEAR_MARK_MASK) != 0 }
}
/// # Safety
/// `o` is an exclusive heap object.
#[inline(always)]
pub unsafe fn lean_mark_linear_core(o: u_lean_obj_arg) {
    unsafe { (*o).m_other |= LEAN_LINEAR_MARK_MASK }
}

/// # Safety
/// `o` is a fresh object being initialized, which nothing else references yet.
#[inline(always)]
pub unsafe fn lean_set_st_header(o: *mut lean_object, tag: u32, other: u32) {
    unsafe {
        lean_internal_set_rc(o, 1);
        (*o).m_tag = tag as u8;
        (*o).m_other = other as u8;
    }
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
/// `o` is a live constructor object.
#[inline(always)]
pub unsafe fn lean_ctor_num_objs(o: *mut lean_object) -> u32 {
    unsafe { lean_ptr_other(o) }
}
/// # Safety
/// `o` is a live constructor object; the pointer is valid while it lives (for writes, while it is
/// exclusive or being initialized).
#[inline(always)]
pub unsafe fn lean_ctor_obj_cptr(o: *mut lean_object) -> *mut *mut lean_object {
    unsafe { (&raw mut (*lean_to_ctor(o)).m_objs) as *mut *mut lean_object }
}
/// # Safety
/// `o` is a live constructor object; the pointer is valid while it lives (for writes, while it is
/// exclusive or being initialized).
#[inline(always)]
pub unsafe fn lean_ctor_scalar_cptr(o: *mut lean_object) -> *mut u8 {
    unsafe { lean_ctor_obj_cptr(o).add(lean_ctor_num_objs(o) as usize) as *mut u8 }
}
/// # Safety
/// The runtime's allocator is set up, `tag` is at most `LeanMaxCtorTag`, `num_objs` at most
/// `LEAN_MAX_CTOR_NUM_OBJS` and the object fits a small object; the caller sets every object field
/// before the object is read or released.
#[inline(always)]
pub unsafe fn lean_alloc_ctor(tag: u32, num_objs: u32, scalar_sz: u32) -> *mut lean_object {
    unsafe {
        let o = lean_alloc_ctor_memory(8 + 8 * num_objs + scalar_sz);
        lean_set_st_header(o, tag, num_objs);
        o
    }
}
/// # Safety
/// `o` is a live constructor object with more than `i` object fields; the result is borrowed from
/// it.
#[inline(always)]
pub unsafe fn lean_ctor_get(o: b_lean_obj_arg, i: u32) -> b_lean_obj_res {
    unsafe { *lean_ctor_obj_cptr(o).add(i as usize) }
}
/// # Safety
/// `o` is a constructor object with more than `i` object fields that only the caller references
/// (being initialized, or exclusive); the field's previous object is overwritten, not released, and
/// `o` takes over `v`.
#[inline(always)]
pub unsafe fn lean_ctor_set(o: b_lean_obj_arg, i: u32, v: lean_obj_arg) {
    unsafe { *lean_ctor_obj_cptr(o).add(i as usize) = v }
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
/// # Safety
/// `o` is an exclusive constructor object and `new_tag` a constructor tag of the same layout.
#[inline(always)]
pub unsafe fn lean_ctor_set_tag(o: b_lean_obj_arg, new_tag: u8) {
    unsafe { (*o).m_tag = new_tag }
}
/// # Safety
/// `o` is an exclusive constructor object with more than `i` object fields.
#[inline(always)]
pub unsafe fn lean_ctor_release(o: b_lean_obj_arg, i: u32) {
    unsafe {
        let p = lean_ctor_obj_cptr(o).add(i as usize);
        // spec 010 FR59: the field holds its new value before the old one is released, so that
        // what the release runs (an external object's finalizer, which may read the field or
        // unwind) never finds the freed object there.
        let old = *p;
        *p = lean_box(0);
        lean_dec(old);
    }
}
/// # Safety
/// `o` is a live constructor object whose word `i` (counted from the first object field, at or past
/// its object fields) is a `usize` field.
#[inline(always)]
pub unsafe fn lean_ctor_get_usize(o: b_lean_obj_arg, i: u32) -> usize {
    unsafe { *(lean_ctor_obj_cptr(o).add(i as usize) as *const usize) }
}
/// # Safety
/// `o` is a constructor object that only the caller references (being initialized, or exclusive),
/// whose word `i` (counted from the first object field, at or past its object fields) is a `usize`
/// field.
#[inline(always)]
pub unsafe fn lean_ctor_set_usize(o: b_lean_obj_arg, i: u32, v: usize) {
    unsafe { *(lean_ctor_obj_cptr(o).add(i as usize) as *mut usize) = v }
}

macro_rules! ctor_scalar {
    ($($get:ident, $set:ident: $t:ty),* $(,)?) => {$(
        /// # Safety
        /// `o` is a live constructor object, and `offset` (in bytes from the first object field)
        /// is a field of this type in its scalar area.
        #[inline(always)]
        pub unsafe fn $get(o: b_lean_obj_arg, offset: u32) -> $t {
            unsafe { ((lean_ctor_obj_cptr(o) as *const u8).add(offset as usize) as *const $t).read_unaligned() }
        }
        /// # Safety
        /// `o` is a constructor object that only the caller references (being initialized, or
        /// exclusive), and `offset` (in bytes from the first object field) is a field of this type
        /// in its scalar area.
        #[inline(always)]
        pub unsafe fn $set(o: b_lean_obj_arg, offset: u32, v: $t) {
            unsafe { ((lean_ctor_obj_cptr(o) as *mut u8).add(offset as usize) as *mut $t).write_unaligned(v) }
        }
    )*};
}
ctor_scalar! {
    lean_ctor_get_uint8, lean_ctor_set_uint8: u8,
    lean_ctor_get_uint16, lean_ctor_set_uint16: u16,
    lean_ctor_get_uint32, lean_ctor_set_uint32: u32,
    lean_ctor_get_uint64, lean_ctor_set_uint64: u64,
    lean_ctor_get_float, lean_ctor_set_float: f64,
    lean_ctor_get_float32, lean_ctor_set_float32: f32,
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
/// `o` is a live closure object; the pointer is valid while it lives (for writes, while it is
/// exclusive or being initialized).
#[inline(always)]
pub unsafe fn lean_closure_arg_cptr(o: *mut lean_object) -> *mut *mut lean_object {
    unsafe { (&raw mut (*lean_to_closure(o)).m_objs) as *mut *mut lean_object }
}
/// # Safety
/// The runtime's allocator is set up; `fun` takes `arity` arguments in Lean's convention for
/// closures (boxed, an array past 16), `num_fixed` is below `arity`, and the caller sets the
/// `num_fixed` fixed arguments before the closure is read or released.
#[inline(always)]
pub unsafe fn lean_alloc_closure(fun: *mut c_void, arity: u32, num_fixed: u32) -> lean_obj_res {
    unsafe {
        let sz = lean_usize_add_checked(24, lean_usize_mul_checked(8, num_fixed as usize));
        let o = lean_alloc_object(sz);
        lean_set_st_header(o, LeanClosure as u32, 0);
        let c = lean_to_closure(o);
        (*c).m_fun = fun;
        // fits: a function's parameters; Lean cuts the count alike (`lean.h`)
        (*c).m_arity = arity as u16;
        (*c).m_num_fixed = num_fixed as u16;
        o
    }
}
/// # Safety
/// `o` is a live closure object with more than `i` fixed arguments; the result is borrowed from it.
#[inline(always)]
pub unsafe fn lean_closure_get(o: b_lean_obj_arg, i: u32) -> b_lean_obj_res {
    unsafe { *lean_closure_arg_cptr(o).add(i as usize) }
}
/// # Safety
/// `o` is a closure with more than `i` fixed arguments that only the caller references (being
/// initialized, or exclusive); the closure takes over `a`.
#[inline(always)]
pub unsafe fn lean_closure_set(o: u_lean_obj_arg, i: u32, a: lean_obj_arg) {
    unsafe { *lean_closure_arg_cptr(o).add(i as usize) = a }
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
