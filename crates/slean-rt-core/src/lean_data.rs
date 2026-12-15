// Included into `lean.rs`: arrays, scalar arrays, strings, thunks, tasks, external objects,
// Nat/Int fast paths, IO results and misc helpers of `lean.h`.

// ---------------------------------------------------------------------------------------------
// Arrays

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
/// `o` is a live array object.
#[inline(always)]
pub unsafe fn lean_array_capacity(o: b_lean_obj_arg) -> usize {
    unsafe { (*lean_to_array(o)).m_capacity }
}
/// # Safety
/// `o` is a live array object.
#[inline(always)]
pub unsafe fn lean_array_byte_size(o: *mut lean_object) -> usize {
    unsafe { 24 + 8 * lean_array_capacity(o) }
}
/// # Safety
/// `o` is a live array object.
#[inline(always)]
pub unsafe fn lean_array_data_byte_size(o: *mut lean_object) -> usize {
    unsafe { 24 + 8 * lean_array_size(o) }
}
/// # Safety
/// `o` is a live array object; the pointer is valid while it lives (for writes, while it is
/// exclusive).
#[inline(always)]
pub unsafe fn lean_array_cptr(o: *mut lean_object) -> *mut *mut lean_object {
    unsafe { (&raw mut (*lean_to_array(o)).m_data) as *mut *mut lean_object }
}
/// # Safety
/// `o` is a live array object and `i` is below its size; the result is borrowed from it.
#[inline(always)]
pub unsafe fn lean_array_get_core(o: b_lean_obj_arg, i: usize) -> b_lean_obj_res {
    unsafe { *lean_array_cptr(o).add(i) }
}
/// # Safety
/// `o` is an exclusive array object and `i` is below its capacity; the slot's previous object is
/// overwritten, not released, and the array takes over `v`.
#[inline(always)]
pub unsafe fn lean_array_set_core(o: u_lean_obj_arg, i: usize, v: lean_obj_arg) {
    unsafe { *lean_array_cptr(o).add(i) = v }
}
/// # Safety
/// `o` is a live array object.
#[inline(always)]
pub unsafe fn lean_array_is_marked_linear(o: b_lean_obj_arg) -> bool {
    unsafe { lean_is_marked_linear_core(o) }
}
/// # Safety
/// `o` is an exclusive array object.
#[inline(always)]
pub unsafe fn lean_array_mark_linear_core(o: u_lean_obj_arg) {
    unsafe { lean_mark_linear_core(o) }
}
/// # Safety
/// `a` is a live array object (borrowed).
#[inline(always)]
pub unsafe fn lean_array_get_size(a: b_lean_obj_arg) -> lean_obj_res {
    unsafe { lean_box(lean_array_size(a)) }
}
/// # Safety
/// The runtime's allocator is set up.
#[inline(always)]
pub unsafe fn lean_mk_empty_array() -> lean_obj_res {
    unsafe { lean_alloc_array(0, 0) }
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
/// `a` is an owned array object.
#[inline(always)]
pub unsafe fn lean_array_mark_linear(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_ensure_exclusive_array(a);
        lean_array_mark_linear_core(r);
        r
    }
}
/// # Safety
/// `src` is a live array object (borrowed) and `dst` an owned array object.
#[inline(always)]
pub unsafe fn lean_array_propagate_mark(src: b_lean_obj_arg, dst: lean_obj_arg) -> lean_obj_res {
    unsafe { if !lean_array_is_marked_linear(src) { dst } else { lean_array_mark_linear(dst) } }
}
/// # Safety
/// `a` is an owned array object, `i` is below its size and `v` is owned.
#[inline(always)]
pub unsafe fn lean_array_uset(a: lean_obj_arg, i: usize, v: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_ensure_exclusive_array(a);
        let it = lean_array_cptr(r).add(i);
        lean_dec(*it);
        *it = v;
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
// Scalar arrays

/// # Safety
/// The runtime's allocator is set up. Returns a fresh scalar array of `capacity` elements of
/// `elem_size` bytes, whose first `size` elements (`size <= capacity`) the caller writes before
/// they are read.
#[inline(always)]
pub unsafe fn lean_alloc_sarray(elem_size: u32, size: usize, capacity: usize) -> lean_obj_res {
    unsafe {
        if elem_size >= LEAN_LINEAR_MARK_MASK as u32 {
            lean_internal_panic(c"scalar array element size is larger than 2^7".as_ptr());
        }
        let o = lean_alloc_object(lean_usize_add_checked(24, lean_usize_mul_checked(elem_size as usize, capacity)));
        lean_set_st_header(o, LeanScalarArray as u32, elem_size);
        let a = lean_to_sarray(o);
        (*a).m_size = size;
        (*a).m_capacity = capacity;
        o
    }
}
/// # Safety
/// `o` is a live scalar array object.
#[inline(always)]
pub unsafe fn lean_sarray_elem_size(o: *mut lean_object) -> u32 {
    unsafe { lean_ptr_other(o) & !(LEAN_LINEAR_MARK_MASK as u32) }
}
/// # Safety
/// `o` is a live scalar array object.
#[inline(always)]
pub unsafe fn lean_sarray_capacity(o: *mut lean_object) -> usize {
    unsafe { (*lean_to_sarray(o)).m_capacity }
}
/// # Safety
/// `o` is a live scalar array object.
#[inline(always)]
pub unsafe fn lean_sarray_byte_size(o: *mut lean_object) -> usize {
    unsafe { 24 + lean_sarray_elem_size(o) as usize * lean_sarray_capacity(o) }
}
/// # Safety
/// `o` is a live scalar array object.
#[inline(always)]
pub unsafe fn lean_sarray_size(o: b_lean_obj_arg) -> usize {
    unsafe { (*lean_to_sarray(o)).m_size }
}
/// # Safety
/// `o` is a live scalar array object.
#[inline(always)]
pub unsafe fn lean_sarray_data_byte_size(o: *mut lean_object) -> usize {
    unsafe { 24 + lean_sarray_elem_size(o) as usize * lean_sarray_size(o) }
}
/// # Safety
/// `o` is an exclusive scalar array object, `sz` is at most its capacity and its first `sz`
/// elements are initialized.
#[inline(always)]
pub unsafe fn lean_sarray_set_size(o: u_lean_obj_arg, sz: usize) {
    unsafe { (*lean_to_sarray(o)).m_size = sz }
}
/// # Safety
/// `o` is a live scalar array object; the pointer is valid while it lives (for writes, while it is
/// exclusive).
#[inline(always)]
pub unsafe fn lean_sarray_cptr(o: *mut lean_object) -> *mut u8 {
    unsafe { (&raw mut (*lean_to_sarray(o)).m_data) as *mut u8 }
}
/// # Safety
/// `o` is a live scalar array object.
#[inline(always)]
pub unsafe fn lean_sarray_is_marked_linear(o: b_lean_obj_arg) -> bool {
    unsafe { lean_is_marked_linear_core(o) }
}
/// # Safety
/// `o` is an exclusive scalar array object.
#[inline(always)]
pub unsafe fn lean_sarray_mark_linear_core(o: u_lean_obj_arg) {
    unsafe { lean_mark_linear_core(o) }
}
/// # Safety
/// `a` is an owned scalar array object; returns an exclusive one (`a` itself or a copy).
#[inline(always)]
pub unsafe fn lean_sarray_ensure_exclusive(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_exclusive(a) {
            return a;
        }
        lean_copy_sarray_nonlinear(a, lean_sarray_capacity(a))
    }
}
/// # Safety
/// `a` is an owned scalar array object.
#[inline(always)]
pub unsafe fn lean_sarray_mark_linear(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_sarray_ensure_exclusive(a);
        lean_sarray_mark_linear_core(r);
        r
    }
}
/// # Safety
/// `a1` and `a2` are live scalar arrays of one element size (borrowed).
#[inline(always)]
pub unsafe fn lean_sarray_eq(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    unsafe { a1 == a2 || (lean_sarray_size(a1) == lean_sarray_size(a2) && lean_sarray_eq_cold(a1, a2)) }
}

/// # Safety
/// `capacity` is a live `Nat` (borrowed; a big one panics: out of memory).
#[inline(always)]
pub unsafe fn lean_mk_empty_byte_array(capacity: b_lean_obj_arg) -> lean_obj_res {
    if !lean_is_scalar(capacity) {
        lean_internal_panic_out_of_memory();
    }
    unsafe { lean_alloc_sarray(1, 0, lean_unbox(capacity)) }
}
/// # Safety
/// `a` is a live `ByteArray` and `i` is below its size.
#[inline(always)]
pub unsafe fn lean_byte_array_uget(a: b_lean_obj_arg, i: usize) -> u8 {
    unsafe { *lean_sarray_cptr(a).add(i) }
}
/// # Safety
/// `a` is an owned `ByteArray` and `i` is below its size.
#[inline(always)]
pub unsafe fn lean_byte_array_uset(a: lean_obj_arg, i: usize, v: u8) -> lean_obj_res {
    unsafe {
        let r = lean_sarray_ensure_exclusive(a);
        *lean_sarray_cptr(r).add(i) = v;
        r
    }
}

/// # Safety
/// `a` is a live `FloatArray` (8-byte elements); the pointer is valid while it lives (for writes,
/// while it is exclusive).
#[inline(always)]
pub unsafe fn lean_float_array_cptr(a: b_lean_obj_arg) -> *mut f64 {
    unsafe { lean_sarray_cptr(a) as *mut f64 }
}
/// # Safety
/// `a` is a live `FloatArray` and `i` is below its size.
#[inline(always)]
pub unsafe fn lean_float_array_uget(a: b_lean_obj_arg, i: usize) -> f64 {
    unsafe { *lean_float_array_cptr(a).add(i) }
}
/// # Safety
/// `a` is an owned `FloatArray` and `i` is below its size.
#[inline(always)]
pub unsafe fn lean_float_array_uset(a: lean_obj_arg, i: usize, d: f64) -> lean_obj_res {
    unsafe {
        let r = lean_sarray_ensure_exclusive(a);
        *lean_float_array_cptr(r).add(i) = d;
        r
    }
}

// ---------------------------------------------------------------------------------------------
// Strings

/// # Safety
/// The runtime's allocator is set up. Returns a fresh string object of `capacity` bytes, whose
/// `size` bytes (UTF-8 text of `len` characters, then a NUL; `size <= capacity`) the caller writes
/// before it is read.
#[inline(always)]
pub unsafe fn lean_alloc_string(size: usize, capacity: usize, len: usize) -> lean_obj_res {
    unsafe {
        let o = lean_alloc_object(lean_usize_add_checked(32, capacity));
        lean_set_st_header(o, LeanString as u32, 0);
        let s = lean_to_string(o);
        (*s).m_size = size;
        (*s).m_capacity = capacity;
        (*s).m_length = len;
        o
    }
}
/// # Safety
/// `o` is a live string object.
#[inline(always)]
pub unsafe fn lean_string_capacity(o: *mut lean_object) -> usize {
    unsafe { (*lean_to_string(o)).m_capacity }
}
/// # Safety
/// `o` is a live string object.
#[inline(always)]
pub unsafe fn lean_string_byte_size(o: *mut lean_object) -> usize {
    unsafe { 32 + lean_string_capacity(o) }
}
#[inline(always)]
pub fn lean_char_default_value() -> u32 {
    'A' as u32
}
/// # Safety
/// `o` is a live string object; the pointer (`size` bytes, the last a NUL) is valid while it lives.
#[inline(always)]
pub unsafe fn lean_string_cstr(o: b_lean_obj_arg) -> *const u8 {
    unsafe { (&raw const (*lean_to_string(o)).m_data) as *const u8 }
}
/// # Safety
/// `o` is a live string object; writes need it exclusive and stay within its capacity.
#[inline(always)]
pub unsafe fn lean_string_wcstr(o: b_lean_obj_arg) -> *mut u8 {
    unsafe { (&raw mut (*lean_to_string(o)).m_data) as *mut u8 }
}
/// # Safety
/// `o` is a live string object.
#[inline(always)]
pub unsafe fn lean_string_size(o: b_lean_obj_arg) -> usize {
    unsafe { (*lean_to_string(o)).m_size }
}
/// # Safety
/// `o` is a live string object.
#[inline(always)]
pub unsafe fn lean_string_len(o: b_lean_obj_arg) -> usize {
    unsafe { (*lean_to_string(o)).m_length }
}
/// # Safety
/// `o` is a live string object.
#[inline(always)]
pub unsafe fn lean_string_data_byte_size(o: *mut lean_object) -> usize {
    unsafe { 32 + lean_string_size(o) }
}
/// The bytes of a string, without the terminating NUL.
///
/// # Safety
/// `o` is a live string object that outlives `'a` and is not modified meanwhile.
#[inline(always)]
pub unsafe fn lean_string_bytes<'a>(o: b_lean_obj_arg) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(lean_string_cstr(o), lean_string_size(o) - 1) }
}
/// # Safety
/// `o` is a live string object.
#[inline(always)]
pub unsafe fn lean_string_is_marked_linear(o: b_lean_obj_arg) -> bool {
    unsafe { lean_is_marked_linear_core(o) }
}
/// # Safety
/// `o` is an exclusive string object.
#[inline(always)]
pub unsafe fn lean_string_mark_linear_core(o: u_lean_obj_arg) {
    unsafe { lean_mark_linear_core(o) }
}
/// # Safety
/// `s` is an owned string object; returns an exclusive one (`s` itself or a copy).
#[inline(always)]
pub unsafe fn lean_string_ensure_exclusive(s: lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_exclusive(s) {
            return s;
        }
        lean_copy_string_nonlinear(s, lean_string_capacity(s))
    }
}
/// # Safety
/// `s` is an owned string object.
#[inline(always)]
pub unsafe fn lean_string_mark_linear(s: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_string_ensure_exclusive(s);
        lean_string_mark_linear_core(r);
        r
    }
}
/// # Safety
/// `s` is an owned string object and `c` a Unicode scalar value.
#[inline(always)]
pub unsafe fn lean_string_push(s: lean_obj_arg, c: u32) -> lean_obj_res {
    unsafe {
        if lean_is_exclusive(s) {
            let o = lean_to_string(s);
            let sz = (*o).m_size;
            if sz + 4 <= (*o).m_capacity {
                let d = lean_string_wcstr(s).add(sz - 1);
                let n = crate::string::encode_utf8(c, d);
                *d.add(n) = 0;
                (*o).m_size = sz + n;
                (*o).m_length += 1;
                return s;
            }
        }
        lean_string_push_cold(s, c)
    }
}
/// # Safety
/// `s` is a live string object and `i` a boxed valid UTF-8 position inside its text (before the
/// NUL).
#[inline(always)]
pub unsafe fn lean_string_utf8_get_fast(s: b_lean_obj_arg, i: b_lean_obj_arg) -> u32 {
    unsafe {
        let str = lean_string_cstr(s);
        let idx = lean_unbox(i);
        let c = *str.add(idx);
        if c & 0x80 == 0 {
            return c as u32;
        }
        lean_string_utf8_get_fast_cold(str, idx, lean_string_size(s), c)
    }
}
/// # Safety
/// `s` is a live string object and `i` a boxed valid UTF-8 position inside its text (before the
/// NUL).
#[inline(always)]
pub unsafe fn lean_string_utf8_next_fast(s: b_lean_obj_arg, i: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        let idx = lean_unbox(i);
        let c = *lean_string_cstr(s).add(idx);
        if c & 0x80 == 0 {
            return lean_box(idx + 1);
        }
        lean_string_utf8_next_fast_cold(idx, c)
    }
}
/// # Safety
/// `s` is a live string object (borrowed); `i` is any `Nat`.
#[inline(always)]
pub unsafe fn lean_string_utf8_at_end(s: b_lean_obj_arg, i: b_lean_obj_arg) -> u8 {
    unsafe { (!lean_is_scalar(i) || lean_unbox(i) >= lean_string_size(s) - 1) as u8 }
}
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
// Thunks

/// # Safety
/// `c` is an owned closure taking the unit, which the thunk takes over.
#[inline(always)]
pub unsafe fn lean_mk_thunk(c: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let o = lean_alloc_small_object(24);
        lean_set_st_header(o, LeanThunk as u32, 0);
        let t = lean_to_thunk(o);
        (&raw mut (*t).m_value).write(AtomicPtr::new(core::ptr::null_mut()));
        (&raw mut (*t).m_closure).write(AtomicPtr::new(c));
        o
    }
}
/// # Safety
/// `v` is an owned object, which the thunk takes over.
#[inline(always)]
pub unsafe fn lean_thunk_pure(v: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let o = lean_alloc_small_object(24);
        lean_set_st_header(o, LeanThunk as u32, 0);
        let t = lean_to_thunk(o);
        (&raw mut (*t).m_value).write(AtomicPtr::new(v));
        (&raw mut (*t).m_closure).write(AtomicPtr::new(core::ptr::null_mut()));
        o
    }
}
/// # Safety
/// `t` is a live thunk object; the result is borrowed from it (forcing it runs its closure once).
#[inline(always)]
pub unsafe fn lean_thunk_get(t: b_lean_obj_arg) -> b_lean_obj_res {
    unsafe {
        let r = (*lean_to_thunk(t)).m_value.load(Ordering::SeqCst);
        if !r.is_null() {
            return r;
        }
        lean_thunk_get_core(t)
    }
}

// ---------------------------------------------------------------------------------------------
// Tasks

/// A task priority from its `Nat` (owned): `lean_task_prio_of_nat` from Lean v4.37 (a big one, or one
/// of at least `UINT_MAX`, which is reserved for synchronous tasks, is `UINT_MAX - 1`: every
/// priority above `Task.Priority.max` means the same); until v4.36, `lean_unbox` (spec 036 FR3).
///
/// # Safety
/// `prio` is an owned `Nat`.
#[inline(always)]
pub unsafe fn lean_task_prio_of_nat(prio: lean_obj_arg) -> u32 {
    if slean_version::LEAN_MINOR < 37 {
        return lean_unbox(prio) as u32;
    }
    if lean_is_scalar(prio) && lean_unbox(prio) < u32::MAX as usize {
        return lean_unbox(prio) as u32;
    }
    // SAFETY: `prio` is an owned `Nat` (the caller's contract).
    unsafe { lean_dec(prio) };
    u32::MAX - 1
}
/// # Safety
/// `c` is an owned closure and `prio` is an owned `Nat`.
#[inline(always)]
pub unsafe fn lean_task_spawn(c: lean_obj_arg, prio: lean_obj_arg) -> lean_obj_res {
    // SAFETY: `c` and `prio` satisfy `lean_task_spawn_core`'s contract.
    unsafe { lean_task_spawn_core(c, lean_task_prio_of_nat(prio), false) }
}
/// # Safety
/// `x` is an owned task, `f` an owned closure from its value to a task, and `prio` a boxed `Nat`.
#[inline(always)]
pub unsafe fn lean_task_bind(x: lean_obj_arg, f: lean_obj_arg, prio: lean_obj_arg, sync: u8) -> lean_obj_res {
    unsafe { lean_task_bind_core(x, f, lean_task_prio_of_nat(prio), sync != 0, false) }
}
/// # Safety
/// `f` is an owned closure on the task's value, `t` an owned task, and `prio` a boxed `Nat`.
#[inline(always)]
pub unsafe fn lean_task_map(f: lean_obj_arg, t: lean_obj_arg, prio: lean_obj_arg, sync: u8) -> lean_obj_res {
    unsafe { lean_task_map_core(f, t, lean_task_prio_of_nat(prio), sync != 0, false) }
}
/// # Safety
/// `t` is an owned task object; blocks until its value is set and returns a new reference to it.
#[inline(always)]
pub unsafe fn lean_task_get_own(t: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_task_get(t);
        lean_inc(r);
        lean_dec(t);
        r
    }
}
pub const LEAN_TASK_STATE_WAITING: u8 = 0;
pub const LEAN_TASK_STATE_RUNNING: u8 = 1;
pub const LEAN_TASK_STATE_FINISHED: u8 = 2;

// ---------------------------------------------------------------------------------------------
// External objects

/// # Safety
/// `cls` is a registered external class that outlives the object, whose finalizer and foreach
/// accept `data`.
#[inline(always)]
pub unsafe fn lean_alloc_external(cls: *mut lean_external_class, data: *mut c_void) -> lean_obj_res {
    unsafe {
        let o = lean_alloc_small_object(24);
        lean_set_st_header(o, LeanExternal as u32, 0);
        (*lean_to_external(o)).m_class = cls;
        (*lean_to_external(o)).m_data = data;
        o
    }
}
/// # Safety
/// `o` is a live external object.
#[inline(always)]
pub unsafe fn lean_get_external_class(o: *mut lean_object) -> *mut lean_external_class {
    unsafe { (*lean_to_external(o)).m_class }
}
/// # Safety
/// `o` is a live external object.
#[inline(always)]
pub unsafe fn lean_get_external_data(o: *mut lean_object) -> *mut c_void {
    unsafe { (*lean_to_external(o)).m_data }
}

// ---------------------------------------------------------------------------------------------
// Natural numbers

/// # Safety
/// The runtime's allocator is set up (a big number allocates).
#[inline(always)]
pub unsafe fn lean_usize_to_nat(n: usize) -> lean_obj_res {
    if n <= LEAN_MAX_SMALL_NAT { lean_box(n) } else { unsafe { lean_big_usize_to_nat(n) } }
}
/// # Safety
/// The runtime's allocator is set up (a big number allocates).
#[inline(always)]
pub unsafe fn lean_unsigned_to_nat(n: u32) -> lean_obj_res {
    unsafe { lean_usize_to_nat(n as usize) }
}
/// # Safety
/// The runtime's allocator is set up (a big number allocates).
#[inline(always)]
pub unsafe fn lean_uint64_to_nat(n: u64) -> lean_obj_res {
    if n <= LEAN_MAX_SMALL_NAT as u64 { lean_box(n as usize) } else { unsafe { lean_big_uint64_to_nat(n) } }
}
/// # Safety
/// `a` is a live `Nat` (borrowed).
#[inline(always)]
pub unsafe fn lean_nat_succ(a: b_lean_obj_arg) -> lean_obj_res {
    unsafe { if lean_is_scalar(a) { lean_usize_to_nat(lean_unbox(a) + 1) } else { lean_nat_big_succ(a) } }
}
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
pub unsafe fn lean_nat_div(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(a1) && lean_is_scalar(a2) {
            let (n1, n2) = (lean_unbox(a1), lean_unbox(a2));
            lean_box(n1.checked_div(n2).unwrap_or(0))
        } else {
            lean_nat_big_div(a1, a2)
        }
    }
}
/// # Safety
/// `a1` and `a2` are live `Nat`s (borrowed).
#[inline(always)]
pub unsafe fn lean_nat_mod(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(a1) && lean_is_scalar(a2) {
            let (n1, n2) = (lean_unbox(a1), lean_unbox(a2));
            if n2 == 0 { lean_box(n1) } else { lean_box(n1 % n2) }
        } else {
            lean_nat_big_mod(a1, a2)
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
/// # Safety
/// `a1` and `a2` are live `Nat`s (borrowed).
#[inline(always)]
pub unsafe fn lean_nat_land(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(a1) && lean_is_scalar(a2) {
            (a1 as usize & a2 as usize) as lean_obj_res
        } else {
            lean_nat_big_land(a1, a2)
        }
    }
}
/// # Safety
/// `a1` and `a2` are live `Nat`s (borrowed).
#[inline(always)]
pub unsafe fn lean_nat_lor(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(a1) && lean_is_scalar(a2) {
            (a1 as usize | a2 as usize) as lean_obj_res
        } else {
            lean_nat_big_lor(a1, a2)
        }
    }
}
/// # Safety
/// `a1` and `a2` are live `Nat`s (borrowed).
#[inline(always)]
pub unsafe fn lean_nat_lxor(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(a1) && lean_is_scalar(a2) {
            lean_box(lean_unbox(a1) ^ lean_unbox(a2))
        } else {
            lean_nat_big_xor(a1, a2)
        }
    }
}
/// # Safety
/// `a1` and `a2` are live `Nat`s (borrowed).
#[inline(always)]
pub unsafe fn lean_nat_shiftr(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(a1) && lean_is_scalar(a2) {
            let (s1, s2) = (lean_unbox(a1), lean_unbox(a2));
            lean_box(if s2 < usize::BITS as usize { s1 >> s2 } else { 0 })
        } else {
            lean_nat_big_shiftr(a1, a2)
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Integers

/// # Safety
/// The runtime's allocator is set up (a big integer allocates).
#[inline(always)]
pub unsafe fn lean_int64_to_int(n: i64) -> lean_obj_res {
    if (LEAN_MIN_SMALL_INT..=LEAN_MAX_SMALL_INT).contains(&n) {
        lean_box(n as i32 as u32 as usize)
    } else {
        unsafe { lean_big_int64_to_int(n) }
    }
}
/// # Safety
/// `a` is a boxed (small) `Int`.
#[inline(always)]
pub unsafe fn lean_scalar_to_int64(a: b_lean_obj_arg) -> i64 {
    lean_unbox(a) as u32 as i32 as i64
}
/// # Safety
/// `a` is a boxed (small) `Int`.
#[inline(always)]
pub unsafe fn lean_scalar_to_int(a: b_lean_obj_arg) -> i32 {
    lean_unbox(a) as u32 as i32
}
/// # Safety
/// `a` is an owned `Nat`; returns it as an owned `Int`.
#[inline(always)]
pub unsafe fn lean_nat_to_int(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(a) {
            let v = lean_unbox(a);
            if v <= LEAN_MAX_SMALL_INT as usize { a } else { lean_big_size_t_to_int(v) }
        } else {
            a
        }
    }
}
/// # Safety
/// `a` is a live `Int` (borrowed).
#[inline(always)]
pub unsafe fn lean_int_neg(a: b_lean_obj_arg) -> lean_obj_res {
    unsafe { if lean_is_scalar(a) { lean_int64_to_int(-lean_scalar_to_int64(a)) } else { lean_int_big_neg(a) } }
}
macro_rules! int_binop {
    ($name:ident, $big:ident, |$a1:ident, $a2:ident, $x:ident, $y:ident| $e:expr) => {
        /// # Safety
        /// `a1` and `a2` are live `Int`s (borrowed).
        #[inline(always)]
        pub unsafe fn $name($a1: b_lean_obj_arg, $a2: b_lean_obj_arg) -> lean_obj_res {
            unsafe {
                if lean_is_scalar($a1) && lean_is_scalar($a2) {
                    let $x = lean_scalar_to_int64($a1);
                    let $y = lean_scalar_to_int64($a2);
                    $e
                } else {
                    $big($a1, $a2)
                }
            }
        }
    };
}
int_binop!(lean_int_add, lean_int_big_add, |a1, a2, x, y| lean_int64_to_int(x + y));
int_binop!(lean_int_sub, lean_int_big_sub, |a1, a2, x, y| lean_int64_to_int(x - y));
int_binop!(lean_int_mul, lean_int_big_mul, |a1, a2, x, y| lean_int64_to_int(x * y));
int_binop!(lean_int_div, lean_int_big_div, |a1, a2, x, y| if y == 0 { lean_box(0) } else { lean_int64_to_int(x / y) });
int_binop!(lean_int_div_exact, lean_int_big_div_exact, |a1, a2, x, y| if y == 0 {
    lean_box(0)
} else {
    lean_int64_to_int(x / y)
});
int_binop!(lean_int_mod, lean_int_big_mod, |a1, a2, x, y| if y == 0 { a1 } else { lean_int64_to_int(x % y) });
int_binop!(lean_int_ediv, lean_int_big_ediv, |a1, a2, n, d| if d == 0 {
    lean_box(0)
} else {
    let mut q = n / d;
    if n % d < 0 {
        q = if d > 0 { q - 1 } else { q + 1 };
    }
    lean_int64_to_int(q)
});
int_binop!(lean_int_emod, lean_int_big_emod, |a1, a2, n, d| if d == 0 {
    a1
} else {
    let mut r = n % d;
    if r < 0 {
        r = if d > 0 { r + d } else { r - d };
    }
    lean_int64_to_int(r)
});
/// # Safety
/// `a1` and `a2` are live `Int`s (borrowed).
#[inline(always)]
pub unsafe fn lean_int_eq(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    unsafe { if lean_is_scalar(a1) && lean_is_scalar(a2) { a1 == a2 } else { lean_int_big_eq(a1, a2) } }
}
/// # Safety
/// `a1` and `a2` are live `Int`s (borrowed).
#[inline(always)]
pub unsafe fn lean_int_le(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    unsafe {
        if lean_is_scalar(a1) && lean_is_scalar(a2) {
            lean_scalar_to_int(a1) <= lean_scalar_to_int(a2)
        } else {
            lean_int_big_le(a1, a2)
        }
    }
}
/// # Safety
/// `a1` and `a2` are live `Int`s (borrowed).
#[inline(always)]
pub unsafe fn lean_int_lt(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    unsafe {
        if lean_is_scalar(a1) && lean_is_scalar(a2) {
            lean_scalar_to_int(a1) < lean_scalar_to_int(a2)
        } else {
            lean_int_big_lt(a1, a2)
        }
    }
}
/// # Safety
/// `a` is an owned non-negative `Int`; returns it as an owned `Nat`.
#[inline(always)]
pub unsafe fn lean_int_to_nat(a: lean_obj_arg) -> lean_obj_res {
    unsafe { if lean_is_scalar(a) { a } else { lean_big_int_to_nat(a) } }
}
/// # Safety
/// `i` is a live `Int` (borrowed).
#[inline(always)]
pub unsafe fn lean_nat_abs(i: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_int_lt(i, lean_box(0)) {
            lean_int_to_nat(lean_int_neg(i))
        } else {
            lean_inc(i);
            lean_int_to_nat(i)
        }
    }
}
/// # Safety
/// `a1` and `a2` are live `Int`s (borrowed).
#[inline(always)]
pub unsafe fn lean_int_dec_eq(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> u8 {
    unsafe { lean_int_eq(a1, a2) as u8 }
}
/// # Safety
/// `a1` and `a2` are live `Int`s (borrowed).
#[inline(always)]
pub unsafe fn lean_int_dec_lt(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> u8 {
    unsafe { lean_int_lt(a1, a2) as u8 }
}

// ---------------------------------------------------------------------------------------------
// IO results, ST, names, misc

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
/// `r` is a live `IO` result object.
#[inline(always)]
pub unsafe fn lean_io_result_is_error(r: b_lean_obj_arg) -> bool {
    unsafe { lean_ptr_tag(r) == 1 }
}
/// # Safety
/// `r` is a live `ok` `IO` result; the value is borrowed from it.
#[inline(always)]
pub unsafe fn lean_io_result_get_value(r: b_lean_obj_arg) -> b_lean_obj_res {
    unsafe { lean_ctor_get(r, 0) }
}
/// # Safety
/// `r` is a live `error` `IO` result; the error is borrowed from it.
#[inline(always)]
pub unsafe fn lean_io_result_get_error(r: b_lean_obj_arg) -> b_lean_obj_res {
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
/// # Safety
/// `n` is a live `Name.str` or `Name.num` (two object fields, then the cached hash).
#[inline(always)]
pub unsafe fn lean_name_hash_ptr(n: b_lean_obj_arg) -> u64 {
    unsafe { lean_ctor_get_uint64(n, 16) }
}
/// # Safety
/// `n` is a live `Name`.
#[inline(always)]
pub unsafe fn lean_name_hash(n: b_lean_obj_arg) -> u64 {
    if lean_is_scalar(n) { 1723 } else { unsafe { lean_name_hash_ptr(n) } }
}
#[inline(always)]
pub fn lean_get_max_ctor_num_objs(_unit: lean_obj_arg) -> lean_obj_res {
    lean_box(LEAN_MAX_CTOR_NUM_OBJS as usize)
}
/// `Lean.getMaxCtorFields` (<= v4.35, `#define LEAN_MAX_CTOR_FIELDS 256` in v4.35 `lean.h`;
/// replaced by `lean_get_max_ctor_num_objs` = 255 in v4.36 when constructor spilling was added).
pub const LEAN_MAX_CTOR_FIELDS: u32 = 256;
#[inline(always)]
pub fn lean_get_max_ctor_fields(_unit: lean_obj_arg) -> lean_obj_res {
    lean_box(LEAN_MAX_CTOR_FIELDS as usize)
}
#[inline(always)]
pub fn lean_get_max_ctor_scalars_size(_unit: lean_obj_arg) -> lean_obj_res {
    lean_box(LEAN_MAX_CTOR_SCALARS_SIZE as usize)
}
#[inline(always)]
pub fn lean_get_usize_size(_unit: lean_obj_arg) -> lean_obj_res {
    lean_box(core::mem::size_of::<usize>())
}
#[inline(always)]
pub fn lean_get_max_ctor_tag(_unit: lean_obj_arg) -> lean_obj_res {
    lean_box(LeanMaxCtorTag as usize)
}
/// `lean_uint64_mul_mod` (lean.h, Lean v4.37's `UInt64.mulMod`; spec 036 FR3): `a * b % modulus`
/// without losing the product's high half; a `modulus` of 0 gives the wrapped product.
#[inline(always)]
pub fn lean_uint64_mul_mod(a: u64, b: u64, modulus: u64) -> u64 {
    match modulus {
        0 => a.wrapping_mul(b),
        1 => 0,
        _ => ((a as u128 * b as u128) % modulus as u128) as u64,
    }
}

/// `lean_uint32_mix_hash` (lean.h, Lean v4.37): `mixHash32`, the block step of MurmurHash3_x86_32 with
/// `k ^= k >> 15` in place of its rotation.
#[inline(always)]
pub fn lean_uint32_mix_hash(mut h: u32, mut k: u32) -> u32 {
    k = k.wrapping_mul(0xcc9e2d51);
    k ^= k >> 15;
    k = k.wrapping_mul(0x1b873593);
    h ^= k;
    h = h.rotate_left(13);
    h.wrapping_mul(5).wrapping_add(0xe6546b64)
}
slean_version::if_ge_4_37! {
    /// `lean_nat_hash` (lean.h, Lean v4.37): `Literal.natHash`, a boxed number's value, else
    /// `lean_nat_big_hash`.
    #[inline(always)]
    pub unsafe fn lean_nat_hash(a: b_lean_obj_arg) -> u64 {
        // SAFETY: `a` is a live `Nat` (the caller's contract).
        unsafe {
            if lean_is_scalar(a) {
                lean_unbox(a) as u64
            } else {
                crate::nat::lean_nat_big_hash(a)
            }
        }
    }
}
#[inline(always)]
pub fn lean_strict_or(b1: u8, b2: u8) -> u8 {
    (b1 != 0 || b2 != 0) as u8
}
#[inline(always)]
pub fn lean_strict_and(b1: u8, b2: u8) -> u8 {
    (b1 != 0 && b2 != 0) as u8
}
pub const LEAN_VERSION_MAJOR: usize = slean_version::LEAN_MAJOR;
pub const LEAN_VERSION_MINOR: usize = slean_version::LEAN_MINOR;
pub const LEAN_VERSION_PATCH: usize = slean_version::LEAN_PATCH;
pub const LEAN_VERSION_IS_RELEASE: u8 = 1;
pub const LEAN_SPECIAL_VERSION_DESC: &str = slean_version::LEAN_SPECIAL_DESC;
pub const LEAN_MANUAL_ROOT: &str = slean_version::LEAN_MANUAL_ROOT;
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
pub const LEAN_PLATFORM_TARGET: &str = "x86_64-unknown-linux-gnu";
#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
pub const LEAN_PLATFORM_TARGET: &str = "aarch64-unknown-linux-gnu";
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
pub const LEAN_PLATFORM_TARGET: &str = "arm64-apple-darwin";
#[cfg(all(target_arch = "x86_64", target_os = "macos"))]
pub const LEAN_PLATFORM_TARGET: &str = "x86_64-apple-darwin";
#[cfg(all(target_arch = "x86_64", target_os = "windows"))]
pub const LEAN_PLATFORM_TARGET: &str = "x86_64-w64-windows-gnu";
#[inline(always)]
pub fn lean_version_get_major(_unit: lean_obj_arg) -> lean_obj_res {
    lean_box(LEAN_VERSION_MAJOR)
}
#[inline(always)]
pub fn lean_version_get_minor(_unit: lean_obj_arg) -> lean_obj_res {
    lean_box(LEAN_VERSION_MINOR)
}
#[inline(always)]
pub fn lean_version_get_patch(_unit: lean_obj_arg) -> lean_obj_res {
    lean_box(LEAN_VERSION_PATCH)
}
#[inline(always)]
pub fn lean_version_get_is_release(_unit: lean_obj_arg) -> u8 {
    LEAN_VERSION_IS_RELEASE
}
#[inline(always)]
pub fn lean_version_get_special_desc(_unit: lean_obj_arg) -> lean_obj_res {
    // SAFETY: a fresh Lean string from a static UTF-8 constant.
    unsafe { crate::string::mk_string(LEAN_SPECIAL_VERSION_DESC) }
}
#[inline(always)]
pub fn lean_system_platform_target(_unit: lean_obj_arg) -> lean_obj_res {
    // SAFETY: a fresh Lean string from a static UTF-8 constant.
    unsafe { crate::string::mk_string(LEAN_PLATFORM_TARGET) }
}
#[inline(always)]
pub fn lean_internal_is_stage0(_unit: lean_obj_arg) -> u8 {
    0
}
#[inline(always)]
pub fn lean_manual_get_root(_unit: lean_obj_arg) -> lean_obj_res {
    // SAFETY: a fresh Lean string from a static UTF-8 constant.
    unsafe { crate::string::mk_string(LEAN_MANUAL_ROOT) }
}

macro_rules! once_fn {
    ($($name:ident, $cold:ident: $t:ty),* $(,)?) => {$(
        /// # Safety
        /// `loc` and `tok` are the value cell and token of one `_once` constant, and `init`
        /// computes its value; concurrent callers synchronize on `tok`.
        #[inline(always)]
        pub unsafe fn $name(loc: *mut $t, tok: *mut lean_once_cell_t, init: unsafe extern "C-unwind" fn() -> $t) -> $t {
            unsafe {
                if (*tok).state.load(Ordering::Acquire) == 1 {
                    return *loc;
                }
                $cold(loc, tok, init)
            }
        }
    )*};
}
once_fn! {
    lean_obj_once, lean_obj_once_cold: *mut lean_object,
    lean_uint8_once, lean_uint8_once_cold: u8,
    lean_uint16_once, lean_uint16_once_cold: u16,
    lean_uint32_once, lean_uint32_once_cold: u32,
    lean_uint64_once, lean_uint64_once_cold: u64,
    lean_usize_once, lean_usize_once_cold: usize,
    lean_float32_once, lean_float32_once_cold: f32,
    lean_float_once, lean_float_once_cold: f64,
}
