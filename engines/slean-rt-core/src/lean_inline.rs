// `lean.h`'s inline functions that both the runtime (`lean.rs`) and slean-ir (`abi.rs`) need: one text, included by each.
// The functions of the runtime that they call are in scope where it's included: the runtime's own, or those that slean-ir
// looks up in the runtime it has loaded. What `lean.h` has beyond these is in `lean.rs` alone. (`lean_string_bytes`, `mk_string`
// and `mpz_limbs` are Rust's ways to a string and a big number.)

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
pub unsafe fn lean_is_unstuck_mt(o: *mut lean_object) -> bool {
    unsafe { (lean_internal_get_rc(o) as u32) > (LEAN_RC_STICKY as u32) }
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
/// None for the cast itself; the result can be dereferenced only while `o` is a live string object.
#[inline(always)]
pub unsafe fn lean_to_string(o: *mut lean_object) -> *mut lean_string_object {
    o as _
}
/// # Safety
/// `o` is a live heap object (not a scalar).
#[inline(always)]
pub unsafe fn lean_is_exclusive(o: *mut lean_object) -> bool {
    unsafe { lean_internal_get_rc(o) == 1 }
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

// ---------------------------------------------------------------------------------------------
// Constructor objects

/// # Safety
/// The runtime's allocator is set up and `sz` is at most `LEAN_MAX_SMALL_OBJECT_SIZE`; the caller
/// initializes the object (header and fields) before it is read or released.
#[inline(always)]
pub unsafe fn lean_alloc_small_object(sz: u32) -> *mut lean_object {
    let sz = lean_align(sz as usize, LEAN_OBJECT_SIZE_DELTA);
    // (slean's own runtime, where it's in the same crate)
    #[cfg(feature = "abi")]
    unsafe {
        crate::alloc::alloc_small(sz)
    }
    // As `lean.h` does, so that it also works with Lean's own runtime, whose allocator takes no more than
    // `LEAN_SMALL_OBJECT_CORE_MAX`. (On slean's it's the same block and the same heartbeat either way.)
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
/// The runtime's allocator is set up, `tag` is at most `LeanMaxCtorTag`, `num_objs` at most
/// `LEAN_MAX_CTOR_NUM_OBJS` and the object fits a small object; the caller sets every object field
/// before the object is read or released.
#[inline(always)]
pub unsafe fn lean_alloc_ctor(tag: u32, num_objs: u32, scalar_sz: u32) -> *mut lean_object {
    debug_assert!(tag <= LeanMaxCtorTag as u32 && num_objs <= LEAN_MAX_CTOR_NUM_OBJS && scalar_sz <= LEAN_MAX_CTOR_SCALARS_SIZE);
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
    debug_assert!(num_fixed < arity);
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

// ---------------------------------------------------------------------------------------------
// Arrays and strings

/// # Safety
/// The runtime's allocator is set up. Returns a fresh array object of `capacity` slots, whose first
/// `size` slots (`size <= capacity`) the caller fills before the array is read or released.
#[inline(always)]
pub unsafe fn lean_alloc_array(size: usize, capacity: usize) -> lean_obj_res {
    unsafe {
        let o = lean_alloc_object(lean_usize_add_checked(24, lean_usize_mul_checked(8, capacity)));
        lean_set_st_header(o, LeanArray as u32, 0);
        let a = lean_to_array(o);
        (*a).m_size = size;
        (*a).m_capacity = capacity;
        o
    }
}
/// # Safety
/// `o` is a live array object.
#[inline(always)]
pub unsafe fn lean_array_size(o: b_lean_obj_arg) -> usize {
    unsafe { (*lean_to_array(o)).m_size }
}
/// # Safety
/// `o` is a live array object; the pointer is valid while it lives (for writes, while it is
/// exclusive).
#[inline(always)]
pub unsafe fn lean_array_cptr(o: *mut lean_object) -> *mut *mut lean_object {
    unsafe { (&raw mut (*lean_to_array(o)).m_data) as *mut *mut lean_object }
}
/// # Safety
/// `o` is a live string object; the pointer (`size` bytes, the last a NUL) is valid while it lives.
#[inline(always)]
pub unsafe fn lean_string_cstr(o: b_lean_obj_arg) -> *const u8 {
    unsafe { (&raw const (*lean_to_string(o)).m_data) as *const u8 }
}
/// # Safety
/// `o` is a live string object.
#[inline(always)]
pub unsafe fn lean_string_size(o: b_lean_obj_arg) -> usize {
    unsafe { (*lean_to_string(o)).m_size }
}
/// The bytes of a string, without the terminating NUL.
///
/// # Safety
/// `o` is a live string object that outlives `'a` and is not modified meanwhile.
#[inline(always)]
pub unsafe fn lean_string_bytes<'a>(o: b_lean_obj_arg) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(lean_string_cstr(o), lean_string_size(o) - 1) }
}
/// The string `s`.
pub fn mk_string(s: &str) -> lean_obj_res {
    // SAFETY: a `&str` is valid UTF-8, of `chars().count()` characters.
    unsafe { lean_mk_string_unchecked(s.as_ptr() as *const c_char, s.len(), s.chars().count()) }
}

// ---------------------------------------------------------------------------------------------
// Boxed numbers, and natural numbers of a machine word

#[inline(always)]
pub fn lean_box_uint32(v: u32) -> lean_obj_res {
    lean_box(v as usize)
}
/// # Safety
/// `o` is a boxed `UInt32`.
#[inline(always)]
pub unsafe fn lean_unbox_uint32(o: b_lean_obj_arg) -> u32 {
    lean_unbox(o) as u32
}
#[inline(always)]
pub fn lean_box_uint64(v: u64) -> lean_obj_res {
    unsafe {
        let r = lean_alloc_ctor(0, 0, 8);
        lean_ctor_set_uint64(r, 0, v);
        r
    }
}
/// # Safety
/// `o` is a live boxed `UInt64` (a constructor with 8 scalar bytes).
#[inline(always)]
pub unsafe fn lean_unbox_uint64(o: b_lean_obj_arg) -> u64 {
    unsafe { lean_ctor_get_uint64(o, 0) }
}
#[inline(always)]
pub fn lean_box_usize(v: usize) -> lean_obj_res {
    unsafe {
        let r = lean_alloc_ctor(0, 0, 8);
        lean_ctor_set_usize(r, 0, v);
        r
    }
}
/// # Safety
/// `o` is a live boxed `USize` (a constructor with one scalar word).
#[inline(always)]
pub unsafe fn lean_unbox_usize(o: b_lean_obj_arg) -> usize {
    unsafe { lean_ctor_get_usize(o, 0) }
}
#[inline(always)]
pub fn lean_box_float(v: f64) -> lean_obj_res {
    unsafe {
        let r = lean_alloc_ctor(0, 0, 8);
        lean_ctor_set_float(r, 0, v);
        r
    }
}
/// # Safety
/// `o` is a live boxed `Float` (a constructor with 8 scalar bytes).
#[inline(always)]
pub unsafe fn lean_unbox_float(o: b_lean_obj_arg) -> f64 {
    unsafe { lean_ctor_get_float(o, 0) }
}
#[inline(always)]
pub fn lean_box_float32(v: f32) -> lean_obj_res {
    unsafe {
        let r = lean_alloc_ctor(0, 0, 4);
        lean_ctor_set_float32(r, 0, v);
        r
    }
}
/// # Safety
/// `o` is a live boxed `Float32` (a constructor with 4 scalar bytes).
#[inline(always)]
pub unsafe fn lean_unbox_float32(o: b_lean_obj_arg) -> f32 {
    unsafe { lean_ctor_get_float32(o, 0) }
}
#[inline(always)]
pub fn lean_usize_to_nat(n: usize) -> lean_obj_res {
    // SAFETY: a fresh big number from a plain value (an allocation, no precondition).
    if n <= LEAN_MAX_SMALL_NAT { lean_box(n) } else { unsafe { lean_big_usize_to_nat(n) } }
}
#[inline(always)]
pub fn lean_uint64_to_nat(n: u64) -> lean_obj_res {
    // SAFETY: a fresh big number from a plain value (an allocation, no precondition).
    if n <= LEAN_MAX_SMALL_NAT as u64 { lean_box(n as usize) } else { unsafe { lean_big_uint64_to_nat(n) } }
}

/// The 64-bit words of a big number, the lowest first.
///
/// # Safety
/// `o` is a live big number that outlives `'a`.
#[inline(always)]
pub unsafe fn mpz_limbs<'a>(o: *mut lean_object) -> &'a [u64] {
    unsafe {
        let m = o as *mut mpz_object;
        core::slice::from_raw_parts((*m).m_digits, (*m).m_size.unsigned_abs() as usize)
    }
}

macro_rules! uint_of_nat {
    ($($of_nat:ident, $of_big:ident: $t:ty),* $(,)?) => {$(
        /// # Safety
        /// `a` is a live `Nat` (borrowed).
        #[inline(always)]
        pub unsafe fn $of_nat(a: b_lean_obj_arg) -> $t {
            unsafe { if lean_is_scalar(a) { lean_unbox(a) as $t } else { $of_big(a) } }
        }
    )*};
}
uint_of_nat! {
    lean_uint64_of_nat, lean_uint64_of_big_nat: u64,
    lean_usize_of_nat, lean_usize_of_big_nat: usize,
}

// ---------------------------------------------------------------------------------------------
// `IO` results

#[inline(always)]
pub fn lean_io_mk_world() -> lean_obj_res {
    lean_box(0)
}
/// # Safety
/// `r` is a live `IO` result object.
#[inline(always)]
pub unsafe fn lean_io_result_is_ok(r: b_lean_obj_arg) -> bool {
    unsafe { lean_ptr_tag(r) == 0 }
}
/// # Safety
/// `r` is a live `ok` `IO` result; the value is borrowed from it.
#[inline(always)]
pub unsafe fn lean_io_result_get_value(r: b_lean_obj_arg) -> b_lean_obj_res {
    unsafe { lean_ctor_get(r, 0) }
}
/// # Safety
/// The runtime's allocator is set up; `a` is owned, and the result takes it over.
#[inline(always)]
pub unsafe fn lean_io_result_mk_ok(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(r, 0, a);
        r
    }
}
/// # Safety
/// The runtime's allocator is set up; `e` is owned, and the result takes it over.
#[inline(always)]
pub unsafe fn lean_io_result_mk_error(e: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(r, 0, e);
        r
    }
}

// ---------------------------------------------------------------------------------------------
// Arrays

/// # Safety
/// `o` is a live array object and `i` is below its size; the result is borrowed from it.
#[inline(always)]
pub unsafe fn lean_array_get_core(o: b_lean_obj_arg, i: usize) -> b_lean_obj_res {
    unsafe { *lean_array_cptr(o).add(i) }
}
/// # Safety
/// `a` is a live array object (borrowed).
#[inline(always)]
pub unsafe fn lean_array_get_size(a: b_lean_obj_arg) -> lean_obj_res {
    unsafe { lean_box(lean_array_size(a)) }
}
/// # Safety
/// `a` is a live array object (borrowed) and `i` is below its size; returns a new reference.
#[inline(always)]
pub unsafe fn lean_array_uget(a: b_lean_obj_arg, i: usize) -> lean_obj_res {
    unsafe {
        let r = lean_array_get_core(a, i);
        lean_inc(r);
        r
    }
}
/// # Safety
/// `a` is a live array object and `i` is below its size; the result is borrowed from it.
#[inline(always)]
pub unsafe fn lean_array_uget_borrowed(a: b_lean_obj_arg, i: usize) -> b_lean_obj_res {
    unsafe { lean_array_get_core(a, i) }
}
/// # Safety
/// `a` is a live array object (borrowed) and `i` a boxed index below its size; returns a new
/// reference.
#[inline(always)]
pub unsafe fn lean_array_fget(a: b_lean_obj_arg, i: b_lean_obj_arg) -> lean_obj_res {
    unsafe { lean_array_uget(a, lean_unbox(i)) }
}
/// # Safety
/// `a` is a live array object and `i` a boxed index below its size; the result is borrowed from it.
#[inline(always)]
pub unsafe fn lean_array_fget_borrowed(a: b_lean_obj_arg, i: b_lean_obj_arg) -> b_lean_obj_res {
    unsafe { lean_array_get_core(a, lean_unbox(i)) }
}
/// # Safety
/// `def_val` and the array `a` are live objects (borrowed); `i` is any `Nat` (out of range, the
/// panic returns a new reference to `def_val`).
#[inline(always)]
pub unsafe fn lean_array_get(def_val: b_lean_obj_arg, a: b_lean_obj_arg, i: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(i) {
            let idx = lean_unbox(i);
            if idx < lean_array_size(a) {
                return lean_array_uget(a, idx);
            }
        }
        lean_inc(def_val);
        lean_array_get_panic(def_val)
    }
}
/// # Safety
/// `def_val` and the array `a` are live objects (borrowed); `i` is any `Nat` (in range, the result
/// is borrowed from `a`; out of range, the panic returns a new reference to `def_val`).
#[inline(always)]
pub unsafe fn lean_array_get_borrowed(def_val: b_lean_obj_arg, a: b_lean_obj_arg, i: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(i) {
            let idx = lean_unbox(i);
            if idx < lean_array_size(a) {
                return lean_array_get_core(a, idx);
            }
        }
        lean_inc(def_val);
        lean_array_get_panic(def_val)
    }
}
/// # Safety
/// `a` is an owned array object; returns an exclusive one (`a` itself or a copy).
#[inline(always)]
pub unsafe fn lean_ensure_exclusive_array(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_exclusive(a) {
            return a;
        }
        lean_copy_expand_array_nonlinear(a, false)
    }
}
/// # Safety
/// `a` is an owned array object, `i` is below its size and `v` is owned.
#[inline(always)]
pub unsafe fn lean_array_uset(a: lean_obj_arg, i: usize, v: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_ensure_exclusive_array(a);
        let it = lean_array_cptr(r).add(i);
        // spec 010 FR59: the slot holds `v` before its old element is released.
        let old = *it;
        *it = v;
        lean_dec(old);
        r
    }
}
/// # Safety
/// `a` is an owned array object, `i` a boxed index below its size and `v` owned.
#[inline(always)]
pub unsafe fn lean_array_fset(a: lean_obj_arg, i: b_lean_obj_arg, v: lean_obj_arg) -> lean_obj_res {
    unsafe { lean_array_uset(a, lean_unbox(i), v) }
}
/// # Safety
/// `a` is an owned array object and `v` is owned; `i` is any `Nat` (out of range panics, releasing
/// `v`).
#[inline(always)]
pub unsafe fn lean_array_set(a: lean_obj_arg, i: b_lean_obj_arg, v: lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(i) {
            let idx = lean_unbox(i);
            if idx < lean_array_size(a) {
                return lean_array_uset(a, idx, v);
            }
        }
        lean_array_set_panic(a, v)
    }
}
/// # Safety
/// `a` is an owned array object.
#[inline(always)]
pub unsafe fn lean_array_pop(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_ensure_exclusive_array(a);
        let sz = (*lean_to_array(r)).m_size;
        if sz == 0 {
            return r;
        }
        let sz = sz - 1;
        let last = lean_array_cptr(r).add(sz);
        (*lean_to_array(r)).m_size = sz;
        lean_dec(*last);
        r
    }
}
/// # Safety
/// `a` is an owned array object; `i` and `j` are below its size.
#[inline(always)]
pub unsafe fn lean_array_uswap(a: lean_obj_arg, i: usize, j: usize) -> lean_obj_res {
    unsafe {
        let r = lean_ensure_exclusive_array(a);
        let it = lean_array_cptr(r);
        core::ptr::swap(it.add(i), it.add(j));
        r
    }
}
/// # Safety
/// `a` is an owned array object; `i` and `j` are boxed indices below its size.
#[inline(always)]
pub unsafe fn lean_array_fswap(a: lean_obj_arg, i: b_lean_obj_arg, j: b_lean_obj_arg) -> lean_obj_res {
    unsafe { lean_array_uswap(a, lean_unbox(i), lean_unbox(j)) }
}
/// # Safety
/// `a` is an owned array object; `i` and `j` are any `Nat`s (out of range leaves `a` unchanged).
#[inline(always)]
pub unsafe fn lean_array_swap(a: lean_obj_arg, i: b_lean_obj_arg, j: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if !lean_is_scalar(i) || !lean_is_scalar(j) {
            return a;
        }
        let (ui, uj) = (lean_unbox(i), lean_unbox(j));
        let sz = (*lean_to_array(a)).m_size;
        if ui >= sz || uj >= sz {
            return a;
        }
        lean_array_uswap(a, ui, uj)
    }
}

// ---------------------------------------------------------------------------------------------
// Strings

/// # Safety
/// `s` is a live string object (borrowed).
#[inline(always)]
pub unsafe fn lean_string_utf8_byte_size(s: b_lean_obj_arg) -> lean_obj_res {
    unsafe { lean_box(lean_string_size(s) - 1) }
}
/// # Safety
/// `s1` and `s2` are live string objects (borrowed).
#[inline(always)]
pub unsafe fn lean_string_eq(s1: b_lean_obj_arg, s2: b_lean_obj_arg) -> bool {
    unsafe { s1 == s2 || (lean_string_size(s1) == lean_string_size(s2) && lean_string_eq_cold(s1, s2)) }
}
/// # Safety
/// `s1` and `s2` are live string objects (borrowed).
#[inline(always)]
pub unsafe fn lean_string_dec_eq(s1: b_lean_obj_arg, s2: b_lean_obj_arg) -> u8 {
    unsafe { lean_string_eq(s1, s2) as u8 }
}

// ---------------------------------------------------------------------------------------------
// Natural numbers

/// # Safety
/// `a1` and `a2` are live `Nat`s (borrowed).
#[inline(always)]
pub unsafe fn lean_nat_add(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(a1) && lean_is_scalar(a2) {
            lean_usize_to_nat(lean_unbox(a1) + lean_unbox(a2))
        } else {
            lean_nat_big_add(a1, a2)
        }
    }
}
/// # Safety
/// `a1` and `a2` are live `Nat`s (borrowed).
#[inline(always)]
pub unsafe fn lean_nat_sub(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(a1) && lean_is_scalar(a2) {
            let (n1, n2) = (lean_unbox(a1), lean_unbox(a2));
            if n1 < n2 { lean_box(0) } else { lean_box(n1 - n2) }
        } else {
            lean_nat_big_sub(a1, a2)
        }
    }
}
/// # Safety
/// `a1` and `a2` are live `Nat`s (borrowed).
#[inline(always)]
pub unsafe fn lean_nat_mul(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(a1) && lean_is_scalar(a2) {
            let n1 = lean_unbox(a1);
            if n1 == 0 {
                return a1;
            }
            let n2 = lean_unbox(a2);
            let r = n1.wrapping_mul(n2);
            if r <= LEAN_MAX_SMALL_NAT && r / n1 == n2 { lean_box(r) } else { lean_nat_overflow_mul(n1, n2) }
        } else {
            lean_nat_big_mul(a1, a2)
        }
    }
}
/// # Safety
/// `a1` and `a2` are live `Nat`s (borrowed).
#[inline(always)]
pub unsafe fn lean_nat_eq(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    unsafe { if lean_is_scalar(a1) && lean_is_scalar(a2) { a1 == a2 } else { lean_nat_big_eq(a1, a2) } }
}
/// # Safety
/// `a1` and `a2` are live `Nat`s (borrowed).
#[inline(always)]
pub unsafe fn lean_nat_dec_eq(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> u8 {
    unsafe { lean_nat_eq(a1, a2) as u8 }
}
/// # Safety
/// `a1` and `a2` are live `Nat`s (borrowed).
#[inline(always)]
pub unsafe fn lean_nat_le(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    unsafe {
        if lean_is_scalar(a1) && lean_is_scalar(a2) { (a1 as usize) <= (a2 as usize) } else { lean_nat_big_le(a1, a2) }
    }
}
/// # Safety
/// `a1` and `a2` are live `Nat`s (borrowed).
#[inline(always)]
pub unsafe fn lean_nat_dec_le(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> u8 {
    unsafe { lean_nat_le(a1, a2) as u8 }
}
/// # Safety
/// `a1` and `a2` are live `Nat`s (borrowed).
#[inline(always)]
pub unsafe fn lean_nat_lt(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    unsafe {
        if lean_is_scalar(a1) && lean_is_scalar(a2) { (a1 as usize) < (a2 as usize) } else { lean_nat_big_lt(a1, a2) }
    }
}
/// # Safety
/// `a1` and `a2` are live `Nat`s (borrowed).
#[inline(always)]
pub unsafe fn lean_nat_dec_lt(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> u8 {
    unsafe { lean_nat_lt(a1, a2) as u8 }
}

// ---------------------------------------------------------------------------------------------
// The unsigned fixed-width integers

macro_rules! uint_ops {
    ($t:ty, $bits:expr, $of_nat:ident, $of_nat_mk:ident, $to_nat:ident,
     $add:ident, $sub:ident, $mul:ident, $div:ident, $mod_:ident, $land:ident, $lor:ident, $xor:ident,
     $shl:ident, $shr:ident, $compl:ident, $neg:ident, $log2:ident, $eq:ident, $lt:ident, $le:ident) => {
        /// # Safety
        /// `a` is an owned `Nat`, released here.
        #[inline(always)]
        pub unsafe fn $of_nat_mk(a: lean_obj_arg) -> $t {
            unsafe {
                let r = $of_nat(a);
                lean_dec(a);
                r
            }
        }
        /// # Safety
        /// The runtime's allocator is set up (a big number allocates).
        #[inline(always)]
        pub unsafe fn $to_nat(a: $t) -> lean_obj_res {
            lean_usize_to_nat(a as usize)
        }
        #[inline(always)]
        pub fn $add(a1: $t, a2: $t) -> $t {
            a1.wrapping_add(a2)
        }
        #[inline(always)]
        pub fn $sub(a1: $t, a2: $t) -> $t {
            a1.wrapping_sub(a2)
        }
        #[inline(always)]
        pub fn $mul(a1: $t, a2: $t) -> $t {
            a1.wrapping_mul(a2)
        }
        #[inline(always)]
        pub fn $div(a1: $t, a2: $t) -> $t {
            if a2 == 0 { 0 } else { a1 / a2 }
        }
        #[inline(always)]
        pub fn $mod_(a1: $t, a2: $t) -> $t {
            if a2 == 0 { a1 } else { a1 % a2 }
        }
        #[inline(always)]
        pub fn $land(a: $t, b: $t) -> $t {
            a & b
        }
        #[inline(always)]
        pub fn $lor(a: $t, b: $t) -> $t {
            a | b
        }
        #[inline(always)]
        pub fn $xor(a: $t, b: $t) -> $t {
            a ^ b
        }
        #[inline(always)]
        pub fn $shl(a: $t, b: $t) -> $t {
            a << (b % $bits)
        }
        #[inline(always)]
        pub fn $shr(a: $t, b: $t) -> $t {
            a >> (b % $bits)
        }
        #[inline(always)]
        pub fn $compl(a: $t) -> $t {
            !a
        }
        #[inline(always)]
        pub fn $neg(a: $t) -> $t {
            a.wrapping_neg()
        }
        #[inline(always)]
        pub fn $log2(a: $t) -> $t {
            if a == 0 { 0 } else { (<$t>::BITS - 1 - a.leading_zeros()) as $t }
        }
        #[inline(always)]
        pub fn $eq(a1: $t, a2: $t) -> u8 {
            (a1 == a2) as u8
        }
        #[inline(always)]
        pub fn $lt(a1: $t, a2: $t) -> u8 {
            (a1 < a2) as u8
        }
        #[inline(always)]
        pub fn $le(a1: $t, a2: $t) -> u8 {
            (a1 <= a2) as u8
        }
    };
}
uint_ops!(u64, 64, lean_uint64_of_nat, lean_uint64_of_nat_mk, lean_uint64_to_nat_core,
    lean_uint64_add, lean_uint64_sub, lean_uint64_mul, lean_uint64_div, lean_uint64_mod, lean_uint64_land,
    lean_uint64_lor, lean_uint64_xor, lean_uint64_shift_left, lean_uint64_shift_right, lean_uint64_complement,
    lean_uint64_neg, lean_uint64_log2, lean_uint64_dec_eq, lean_uint64_dec_lt, lean_uint64_dec_le);
uint_ops!(usize, 64, lean_usize_of_nat, lean_usize_of_nat_mk, lean_usize_to_nat_core,
    lean_usize_add, lean_usize_sub, lean_usize_mul, lean_usize_div, lean_usize_mod, lean_usize_land,
    lean_usize_lor, lean_usize_xor, lean_usize_shift_left, lean_usize_shift_right, lean_usize_complement,
    lean_usize_neg, lean_usize_log2, lean_usize_dec_eq, lean_usize_dec_lt, lean_usize_dec_le);
#[inline(always)]
pub fn lean_uint64_to_usize(a: u64) -> usize {
    a as usize
}
#[inline(always)]
pub fn lean_usize_to_uint64(a: usize) -> u64 {
    a as u64
}
