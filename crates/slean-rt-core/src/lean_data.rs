// Included into `lean.rs`: arrays, scalar arrays, strings, thunks, tasks, external objects,
// Nat/Int fast paths, IO results and misc helpers of `lean.h`.

// ---------------------------------------------------------------------------------------------
// Arrays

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
#[inline(always)]
pub unsafe fn lean_array_size(o: b_lean_obj_arg) -> usize {
    unsafe { (*lean_to_array(o)).m_size }
}
#[inline(always)]
pub unsafe fn lean_array_capacity(o: b_lean_obj_arg) -> usize {
    unsafe { (*lean_to_array(o)).m_capacity }
}
#[inline(always)]
pub unsafe fn lean_array_byte_size(o: *mut lean_object) -> usize {
    unsafe { 24 + 8 * lean_array_capacity(o) }
}
#[inline(always)]
pub unsafe fn lean_array_data_byte_size(o: *mut lean_object) -> usize {
    unsafe { 24 + 8 * lean_array_size(o) }
}
#[inline(always)]
pub unsafe fn lean_array_cptr(o: *mut lean_object) -> *mut *mut lean_object {
    unsafe { (&raw mut (*lean_to_array(o)).m_data) as *mut *mut lean_object }
}
#[inline(always)]
pub unsafe fn lean_array_set_size(o: u_lean_obj_arg, sz: usize) {
    unsafe { (*lean_to_array(o)).m_size = sz }
}
#[inline(always)]
pub unsafe fn lean_array_get_core(o: b_lean_obj_arg, i: usize) -> b_lean_obj_res {
    unsafe { *lean_array_cptr(o).add(i) }
}
#[inline(always)]
pub unsafe fn lean_array_set_core(o: u_lean_obj_arg, i: usize, v: lean_obj_arg) {
    unsafe { *lean_array_cptr(o).add(i) = v }
}
#[inline(always)]
pub unsafe fn lean_array_is_marked_linear(o: b_lean_obj_arg) -> bool {
    unsafe { lean_is_marked_linear_core(o) }
}
#[inline(always)]
pub unsafe fn lean_array_mark_linear_core(o: u_lean_obj_arg) {
    unsafe { lean_mark_linear_core(o) }
}
#[inline(always)]
pub unsafe fn lean_array_sz(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_box(lean_array_size(a));
        lean_dec(a);
        r
    }
}
#[inline(always)]
pub unsafe fn lean_array_get_size(a: b_lean_obj_arg) -> lean_obj_res {
    unsafe { lean_box(lean_array_size(a)) }
}
#[inline(always)]
pub unsafe fn lean_mk_empty_array() -> lean_obj_res {
    unsafe { lean_alloc_array(0, 0) }
}
#[inline(always)]
pub unsafe fn lean_mk_empty_array_with_capacity(capacity: b_lean_obj_arg) -> lean_obj_res {
    if !lean_is_scalar(capacity) {
        lean_internal_panic_out_of_memory();
    }
    unsafe { lean_alloc_array(0, lean_unbox(capacity)) }
}
#[inline(always)]
pub unsafe fn lean_array_uget(a: b_lean_obj_arg, i: usize) -> lean_obj_res {
    unsafe {
        let r = lean_array_get_core(a, i);
        lean_inc(r);
        r
    }
}
#[inline(always)]
pub unsafe fn lean_array_uget_borrowed(a: b_lean_obj_arg, i: usize) -> b_lean_obj_res {
    unsafe { lean_array_get_core(a, i) }
}
#[inline(always)]
pub unsafe fn lean_array_fget(a: b_lean_obj_arg, i: b_lean_obj_arg) -> lean_obj_res {
    unsafe { lean_array_uget(a, lean_unbox(i)) }
}
#[inline(always)]
pub unsafe fn lean_array_fget_borrowed(a: b_lean_obj_arg, i: b_lean_obj_arg) -> b_lean_obj_res {
    unsafe { lean_array_get_core(a, lean_unbox(i)) }
}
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
#[inline(always)]
pub unsafe fn lean_ensure_exclusive_array(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_exclusive(a) {
            return a;
        }
        lean_copy_expand_array_nonlinear(a, false)
    }
}
#[inline(always)]
pub unsafe fn lean_array_mark_linear(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_ensure_exclusive_array(a);
        lean_array_mark_linear_core(r);
        r
    }
}
#[inline(always)]
pub unsafe fn lean_array_propagate_mark(src: b_lean_obj_arg, dst: lean_obj_arg) -> lean_obj_res {
    unsafe { if !lean_array_is_marked_linear(src) { dst } else { lean_array_mark_linear(dst) } }
}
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
#[inline(always)]
pub unsafe fn lean_array_fset(a: lean_obj_arg, i: b_lean_obj_arg, v: lean_obj_arg) -> lean_obj_res {
    unsafe { lean_array_uset(a, lean_unbox(i), v) }
}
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
#[inline(always)]
pub unsafe fn lean_array_uswap(a: lean_obj_arg, i: usize, j: usize) -> lean_obj_res {
    unsafe {
        let r = lean_ensure_exclusive_array(a);
        let it = lean_array_cptr(r);
        core::ptr::swap(it.add(i), it.add(j));
        r
    }
}
#[inline(always)]
pub unsafe fn lean_array_fswap(a: lean_obj_arg, i: b_lean_obj_arg, j: b_lean_obj_arg) -> lean_obj_res {
    unsafe { lean_array_uswap(a, lean_unbox(i), lean_unbox(j)) }
}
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
#[inline(always)]
pub unsafe fn lean_sarray_elem_size(o: *mut lean_object) -> u32 {
    unsafe { lean_ptr_other(o) & !(LEAN_LINEAR_MARK_MASK as u32) }
}
#[inline(always)]
pub unsafe fn lean_sarray_capacity(o: *mut lean_object) -> usize {
    unsafe { (*lean_to_sarray(o)).m_capacity }
}
#[inline(always)]
pub unsafe fn lean_sarray_byte_size(o: *mut lean_object) -> usize {
    unsafe { 24 + lean_sarray_elem_size(o) as usize * lean_sarray_capacity(o) }
}
#[inline(always)]
pub unsafe fn lean_sarray_size(o: b_lean_obj_arg) -> usize {
    unsafe { (*lean_to_sarray(o)).m_size }
}
#[inline(always)]
pub unsafe fn lean_sarray_data_byte_size(o: *mut lean_object) -> usize {
    unsafe { 24 + lean_sarray_elem_size(o) as usize * lean_sarray_size(o) }
}
#[inline(always)]
pub unsafe fn lean_sarray_set_size(o: u_lean_obj_arg, sz: usize) {
    unsafe { (*lean_to_sarray(o)).m_size = sz }
}
#[inline(always)]
pub unsafe fn lean_sarray_cptr(o: *mut lean_object) -> *mut u8 {
    unsafe { (&raw mut (*lean_to_sarray(o)).m_data) as *mut u8 }
}
#[inline(always)]
pub unsafe fn lean_sarray_is_marked_linear(o: b_lean_obj_arg) -> bool {
    unsafe { lean_is_marked_linear_core(o) }
}
#[inline(always)]
pub unsafe fn lean_sarray_mark_linear_core(o: u_lean_obj_arg) {
    unsafe { lean_mark_linear_core(o) }
}
#[inline(always)]
pub unsafe fn lean_sarray_ensure_exclusive(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_exclusive(a) {
            return a;
        }
        lean_copy_sarray_nonlinear(a, lean_sarray_capacity(a))
    }
}
#[inline(always)]
pub unsafe fn lean_sarray_mark_linear(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_sarray_ensure_exclusive(a);
        lean_sarray_mark_linear_core(r);
        r
    }
}
#[inline(always)]
pub unsafe fn lean_sarray_propagate_mark(src: b_lean_obj_arg, dst: lean_obj_arg) -> lean_obj_res {
    unsafe { if !lean_sarray_is_marked_linear(src) { dst } else { lean_sarray_mark_linear(dst) } }
}
#[inline(always)]
pub unsafe fn lean_sarray_eq(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    unsafe { a1 == a2 || (lean_sarray_size(a1) == lean_sarray_size(a2) && lean_sarray_eq_cold(a1, a2)) }
}
#[inline(always)]
pub unsafe fn lean_sarray_dec_eq(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> u8 {
    unsafe { lean_sarray_eq(a1, a2) as u8 }
}

#[inline(always)]
pub unsafe fn lean_mk_empty_byte_array(capacity: b_lean_obj_arg) -> lean_obj_res {
    if !lean_is_scalar(capacity) {
        lean_internal_panic_out_of_memory();
    }
    unsafe { lean_alloc_sarray(1, 0, lean_unbox(capacity)) }
}
#[inline(always)]
pub unsafe fn lean_byte_array_size(a: b_lean_obj_arg) -> lean_obj_res {
    unsafe { lean_box(lean_sarray_size(a)) }
}
#[inline(always)]
pub unsafe fn lean_byte_array_uget(a: b_lean_obj_arg, i: usize) -> u8 {
    unsafe { *lean_sarray_cptr(a).add(i) }
}
#[inline(always)]
pub unsafe fn lean_byte_array_get(a: b_lean_obj_arg, i: b_lean_obj_arg) -> u8 {
    unsafe {
        if lean_is_scalar(i) {
            let idx = lean_unbox(i);
            if idx < lean_sarray_size(a) { lean_byte_array_uget(a, idx) } else { 0 }
        } else {
            0
        }
    }
}
#[inline(always)]
pub unsafe fn lean_byte_array_fget(a: b_lean_obj_arg, i: b_lean_obj_arg) -> u8 {
    unsafe { lean_byte_array_uget(a, lean_unbox(i)) }
}
#[inline(always)]
pub unsafe fn lean_byte_array_uset(a: lean_obj_arg, i: usize, v: u8) -> lean_obj_res {
    unsafe {
        let r = lean_sarray_ensure_exclusive(a);
        *lean_sarray_cptr(r).add(i) = v;
        r
    }
}
#[inline(always)]
pub unsafe fn lean_byte_array_set(a: lean_obj_arg, i: b_lean_obj_arg, b: u8) -> lean_obj_res {
    unsafe {
        if !lean_is_scalar(i) {
            return a;
        }
        let idx = lean_unbox(i);
        if idx >= lean_sarray_size(a) { a } else { lean_byte_array_uset(a, idx, b) }
    }
}
#[inline(always)]
pub unsafe fn lean_byte_array_fset(a: lean_obj_arg, i: b_lean_obj_arg, b: u8) -> lean_obj_res {
    unsafe { lean_byte_array_uset(a, lean_unbox(i), b) }
}
#[inline(always)]
pub unsafe fn lean_byte_array_dec_lt(s1: b_lean_obj_arg, s2: b_lean_obj_arg) -> u8 {
    unsafe { lean_byte_array_lt(s1, s2) as u8 }
}

#[inline(always)]
pub unsafe fn lean_mk_empty_float_array(capacity: b_lean_obj_arg) -> lean_obj_res {
    if !lean_is_scalar(capacity) {
        lean_internal_panic_out_of_memory();
    }
    unsafe { lean_alloc_sarray(8, 0, lean_unbox(capacity)) }
}
#[inline(always)]
pub unsafe fn lean_float_array_size(a: b_lean_obj_arg) -> lean_obj_res {
    unsafe { lean_box(lean_sarray_size(a)) }
}
#[inline(always)]
pub unsafe fn lean_float_array_cptr(a: b_lean_obj_arg) -> *mut f64 {
    unsafe { lean_sarray_cptr(a) as *mut f64 }
}
#[inline(always)]
pub unsafe fn lean_float_array_uget(a: b_lean_obj_arg, i: usize) -> f64 {
    unsafe { *lean_float_array_cptr(a).add(i) }
}
#[inline(always)]
pub unsafe fn lean_float_array_fget(a: b_lean_obj_arg, i: b_lean_obj_arg) -> f64 {
    unsafe { lean_float_array_uget(a, lean_unbox(i)) }
}
#[inline(always)]
pub unsafe fn lean_float_array_get(a: b_lean_obj_arg, i: b_lean_obj_arg) -> f64 {
    unsafe {
        if lean_is_scalar(i) {
            let idx = lean_unbox(i);
            if idx < lean_sarray_size(a) { lean_float_array_uget(a, idx) } else { 0.0 }
        } else {
            0.0
        }
    }
}
#[inline(always)]
pub unsafe fn lean_float_array_uset(a: lean_obj_arg, i: usize, d: f64) -> lean_obj_res {
    unsafe {
        let r = lean_sarray_ensure_exclusive(a);
        *lean_float_array_cptr(r).add(i) = d;
        r
    }
}
#[inline(always)]
pub unsafe fn lean_float_array_fset(a: lean_obj_arg, i: b_lean_obj_arg, d: f64) -> lean_obj_res {
    unsafe { lean_float_array_uset(a, lean_unbox(i), d) }
}
#[inline(always)]
pub unsafe fn lean_float_array_set(a: lean_obj_arg, i: b_lean_obj_arg, d: f64) -> lean_obj_res {
    unsafe {
        if !lean_is_scalar(i) {
            return a;
        }
        let idx = lean_unbox(i);
        if idx >= lean_sarray_size(a) { a } else { lean_float_array_uset(a, idx, d) }
    }
}

// ---------------------------------------------------------------------------------------------
// Strings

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
#[inline(always)]
pub unsafe fn lean_string_capacity(o: *mut lean_object) -> usize {
    unsafe { (*lean_to_string(o)).m_capacity }
}
#[inline(always)]
pub unsafe fn lean_string_byte_size(o: *mut lean_object) -> usize {
    unsafe { 32 + lean_string_capacity(o) }
}
#[inline(always)]
pub fn lean_char_default_value() -> u32 {
    'A' as u32
}
#[inline(always)]
pub unsafe fn lean_string_cstr(o: b_lean_obj_arg) -> *const u8 {
    unsafe { (&raw const (*lean_to_string(o)).m_data) as *const u8 }
}
#[inline(always)]
pub unsafe fn lean_string_wcstr(o: b_lean_obj_arg) -> *mut u8 {
    unsafe { (&raw mut (*lean_to_string(o)).m_data) as *mut u8 }
}
#[inline(always)]
pub unsafe fn lean_string_size(o: b_lean_obj_arg) -> usize {
    unsafe { (*lean_to_string(o)).m_size }
}
#[inline(always)]
pub unsafe fn lean_string_len(o: b_lean_obj_arg) -> usize {
    unsafe { (*lean_to_string(o)).m_length }
}
#[inline(always)]
pub unsafe fn lean_string_data_byte_size(o: *mut lean_object) -> usize {
    unsafe { 32 + lean_string_size(o) }
}
/// The bytes of a string, without the terminating NUL.
#[inline(always)]
pub unsafe fn lean_string_bytes<'a>(o: b_lean_obj_arg) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(lean_string_cstr(o), lean_string_size(o) - 1) }
}
#[inline(always)]
pub unsafe fn lean_string_is_marked_linear(o: b_lean_obj_arg) -> bool {
    unsafe { lean_is_marked_linear_core(o) }
}
#[inline(always)]
pub unsafe fn lean_string_mark_linear_core(o: u_lean_obj_arg) {
    unsafe { lean_mark_linear_core(o) }
}
#[inline(always)]
pub unsafe fn lean_string_ensure_exclusive(s: lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_exclusive(s) {
            return s;
        }
        lean_copy_string_nonlinear(s, lean_string_capacity(s))
    }
}
#[inline(always)]
pub unsafe fn lean_string_mark_linear(s: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_string_ensure_exclusive(s);
        lean_string_mark_linear_core(r);
        r
    }
}
#[inline(always)]
pub unsafe fn lean_string_propagate_mark(src: b_lean_obj_arg, dst: lean_obj_arg) -> lean_obj_res {
    unsafe { if !lean_string_is_marked_linear(src) { dst } else { lean_string_mark_linear(dst) } }
}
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
#[inline(always)]
pub unsafe fn lean_string_length(s: b_lean_obj_arg) -> lean_obj_res {
    unsafe { lean_box(lean_string_len(s)) }
}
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
#[inline(always)]
pub unsafe fn lean_string_get_byte_fast(s: b_lean_obj_arg, i: b_lean_obj_arg) -> u8 {
    unsafe { *lean_string_cstr(s).add(lean_unbox(i)) }
}
#[inline(always)]
pub unsafe fn lean_string_uget_byte_fast(s: b_lean_obj_arg, i: usize) -> u8 {
    unsafe { *lean_string_cstr(s).add(i) }
}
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
#[inline(always)]
pub unsafe fn lean_string_utf8_at_end(s: b_lean_obj_arg, i: b_lean_obj_arg) -> u8 {
    unsafe { (!lean_is_scalar(i) || lean_unbox(i) >= lean_string_size(s) - 1) as u8 }
}
#[inline(always)]
pub unsafe fn lean_string_utf8_byte_size(s: b_lean_obj_arg) -> lean_obj_res {
    unsafe { lean_box(lean_string_size(s) - 1) }
}
#[inline(always)]
pub unsafe fn lean_string_eq(s1: b_lean_obj_arg, s2: b_lean_obj_arg) -> bool {
    unsafe { s1 == s2 || (lean_string_size(s1) == lean_string_size(s2) && lean_string_eq_cold(s1, s2)) }
}
#[inline(always)]
pub unsafe fn lean_string_ne(s1: b_lean_obj_arg, s2: b_lean_obj_arg) -> bool {
    unsafe { !lean_string_eq(s1, s2) }
}
#[inline(always)]
pub unsafe fn lean_string_dec_eq(s1: b_lean_obj_arg, s2: b_lean_obj_arg) -> u8 {
    unsafe { lean_string_eq(s1, s2) as u8 }
}
#[inline(always)]
pub unsafe fn lean_string_dec_lt(s1: b_lean_obj_arg, s2: b_lean_obj_arg) -> u8 {
    unsafe { lean_string_lt(s1, s2) as u8 }
}

// ---------------------------------------------------------------------------------------------
// Thunks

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
#[inline(always)]
pub unsafe fn lean_thunk_get_own(t: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_thunk_get(t);
        lean_inc(r);
        r
    }
}

// ---------------------------------------------------------------------------------------------
// Tasks

/// A task priority from its `Nat` (owned): `lean_task_prio_of_nat` from Lean v4.37 (a big one, or one
/// of at least `UINT_MAX`, which is reserved for synchronous tasks, is `UINT_MAX - 1`: every
/// priority above `Task.Priority.max` means the same); until v4.36, `lean_unbox` (spec 036 FR3).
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
#[inline(always)]
pub unsafe fn lean_task_spawn(c: lean_obj_arg, prio: lean_obj_arg) -> lean_obj_res {
    unsafe { lean_task_spawn_core(c, lean_task_prio_of_nat(prio), false) }
}
#[inline(always)]
pub unsafe fn lean_task_bind(x: lean_obj_arg, f: lean_obj_arg, prio: lean_obj_arg, sync: u8) -> lean_obj_res {
    unsafe { lean_task_bind_core(x, f, lean_task_prio_of_nat(prio), sync != 0, false) }
}
#[inline(always)]
pub unsafe fn lean_task_map(f: lean_obj_arg, t: lean_obj_arg, prio: lean_obj_arg, sync: u8) -> lean_obj_res {
    unsafe { lean_task_map_core(f, t, lean_task_prio_of_nat(prio), sync != 0, false) }
}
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
#[inline(always)]
pub unsafe fn lean_get_external_class(o: *mut lean_object) -> *mut lean_external_class {
    unsafe { (*lean_to_external(o)).m_class }
}
#[inline(always)]
pub unsafe fn lean_get_external_data(o: *mut lean_object) -> *mut c_void {
    unsafe { (*lean_to_external(o)).m_data }
}
#[inline(always)]
pub unsafe fn lean_set_external_data(o: *mut lean_object, data: *mut c_void) -> lean_obj_res {
    unsafe {
        if lean_is_exclusive(o) {
            (*lean_to_external(o)).m_data = data;
            o
        } else {
            let o_new = lean_alloc_external(lean_get_external_class(o), data);
            lean_dec_ref(o);
            o_new
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Natural numbers

#[inline(always)]
pub unsafe fn lean_usize_to_nat(n: usize) -> lean_obj_res {
    if n <= LEAN_MAX_SMALL_NAT { lean_box(n) } else { unsafe { lean_big_usize_to_nat(n) } }
}
#[inline(always)]
pub unsafe fn lean_unsigned_to_nat(n: u32) -> lean_obj_res {
    unsafe { lean_usize_to_nat(n as usize) }
}
#[inline(always)]
pub unsafe fn lean_uint64_to_nat(n: u64) -> lean_obj_res {
    if n <= LEAN_MAX_SMALL_NAT as u64 { lean_box(n as usize) } else { unsafe { lean_big_uint64_to_nat(n) } }
}
#[inline(always)]
pub unsafe fn lean_nat_succ(a: b_lean_obj_arg) -> lean_obj_res {
    unsafe { if lean_is_scalar(a) { lean_usize_to_nat(lean_unbox(a) + 1) } else { lean_nat_big_succ(a) } }
}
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
#[inline(always)]
pub unsafe fn lean_nat_div(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(a1) && lean_is_scalar(a2) {
            let (n1, n2) = (lean_unbox(a1), lean_unbox(a2));
            if n2 == 0 { lean_box(0) } else { lean_box(n1 / n2) }
        } else {
            lean_nat_big_div(a1, a2)
        }
    }
}
#[inline(always)]
pub unsafe fn lean_nat_div_exact(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(a1) && lean_is_scalar(a2) {
            let (n1, n2) = (lean_unbox(a1), lean_unbox(a2));
            if n2 == 0 { lean_box(0) } else { lean_box(n1 / n2) }
        } else {
            lean_nat_big_div_exact(a1, a2)
        }
    }
}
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
#[inline(always)]
pub unsafe fn lean_nat_eq(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    unsafe { if lean_is_scalar(a1) && lean_is_scalar(a2) { a1 == a2 } else { lean_nat_big_eq(a1, a2) } }
}
#[inline(always)]
pub unsafe fn lean_nat_dec_eq(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> u8 {
    unsafe { lean_nat_eq(a1, a2) as u8 }
}
#[inline(always)]
pub unsafe fn lean_nat_ne(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    unsafe { !lean_nat_eq(a1, a2) }
}
#[inline(always)]
pub unsafe fn lean_nat_le(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    unsafe {
        if lean_is_scalar(a1) && lean_is_scalar(a2) { (a1 as usize) <= (a2 as usize) } else { lean_nat_big_le(a1, a2) }
    }
}
#[inline(always)]
pub unsafe fn lean_nat_dec_le(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> u8 {
    unsafe { lean_nat_le(a1, a2) as u8 }
}
#[inline(always)]
pub unsafe fn lean_nat_lt(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    unsafe {
        if lean_is_scalar(a1) && lean_is_scalar(a2) { (a1 as usize) < (a2 as usize) } else { lean_nat_big_lt(a1, a2) }
    }
}
#[inline(always)]
pub unsafe fn lean_nat_dec_lt(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> u8 {
    unsafe { lean_nat_lt(a1, a2) as u8 }
}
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
#[inline(always)]
pub unsafe fn lean_nat_pred(n: b_lean_obj_arg) -> lean_obj_res {
    unsafe { lean_nat_sub(n, lean_box(1)) }
}

// ---------------------------------------------------------------------------------------------
// Integers

#[inline(always)]
pub unsafe fn lean_int_to_int(n: i32) -> lean_obj_res {
    lean_box(n as u32 as usize)
}
#[inline(always)]
pub unsafe fn lean_int64_to_int(n: i64) -> lean_obj_res {
    if LEAN_MIN_SMALL_INT <= n && n <= LEAN_MAX_SMALL_INT {
        lean_box(n as i32 as u32 as usize)
    } else {
        unsafe { lean_big_int64_to_int(n) }
    }
}
#[inline(always)]
pub unsafe fn lean_scalar_to_int64(a: b_lean_obj_arg) -> i64 {
    lean_unbox(a) as u32 as i32 as i64
}
#[inline(always)]
pub unsafe fn lean_scalar_to_int(a: b_lean_obj_arg) -> i32 {
    lean_unbox(a) as u32 as i32
}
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
#[inline(always)]
pub unsafe fn lean_int_neg(a: b_lean_obj_arg) -> lean_obj_res {
    unsafe { if lean_is_scalar(a) { lean_int64_to_int(-lean_scalar_to_int64(a)) } else { lean_int_big_neg(a) } }
}
#[inline(always)]
pub unsafe fn lean_int_neg_succ_of_nat(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let s = lean_nat_succ(a);
        lean_dec(a);
        let i = lean_nat_to_int(s);
        let r = lean_int_neg(i);
        lean_dec(i);
        r
    }
}
macro_rules! int_binop {
    ($name:ident, $big:ident, |$a1:ident, $a2:ident, $x:ident, $y:ident| $e:expr) => {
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
#[inline(always)]
pub unsafe fn lean_int_eq(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    unsafe { if lean_is_scalar(a1) && lean_is_scalar(a2) { a1 == a2 } else { lean_int_big_eq(a1, a2) } }
}
#[inline(always)]
pub unsafe fn lean_int_ne(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    unsafe { !lean_int_eq(a1, a2) }
}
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
#[inline(always)]
pub unsafe fn lean_int_to_nat(a: lean_obj_arg) -> lean_obj_res {
    unsafe { if lean_is_scalar(a) { a } else { lean_big_int_to_nat(a) } }
}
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
#[inline(always)]
pub unsafe fn lean_int_dec_eq(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> u8 {
    unsafe { lean_int_eq(a1, a2) as u8 }
}
#[inline(always)]
pub unsafe fn lean_int_dec_le(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> u8 {
    unsafe { lean_int_le(a1, a2) as u8 }
}
#[inline(always)]
pub unsafe fn lean_int_dec_lt(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> u8 {
    unsafe { lean_int_lt(a1, a2) as u8 }
}
#[inline(always)]
pub unsafe fn lean_int_dec_nonneg(a: b_lean_obj_arg) -> u8 {
    unsafe { if lean_is_scalar(a) { (lean_scalar_to_int(a) >= 0) as u8 } else { lean_int_big_nonneg(a) as u8 } }
}

// ---------------------------------------------------------------------------------------------
// IO results, ST, names, misc

#[inline(always)]
pub fn lean_io_mk_world() -> lean_obj_res {
    lean_box(0)
}
#[inline(always)]
pub unsafe fn lean_void_mk(a: lean_obj_arg) -> lean_obj_res {
    unsafe { lean_dec(a) };
    lean_box(0)
}
#[inline(always)]
pub unsafe fn lean_io_result_is_ok(r: b_lean_obj_arg) -> bool {
    unsafe { lean_ptr_tag(r) == 0 }
}
#[inline(always)]
pub unsafe fn lean_io_result_is_error(r: b_lean_obj_arg) -> bool {
    unsafe { lean_ptr_tag(r) == 1 }
}
#[inline(always)]
pub unsafe fn lean_io_result_get_value(r: b_lean_obj_arg) -> b_lean_obj_res {
    unsafe { lean_ctor_get(r, 0) }
}
#[inline(always)]
pub unsafe fn lean_io_result_get_error(r: b_lean_obj_arg) -> b_lean_obj_res {
    unsafe { lean_ctor_get(r, 0) }
}
#[inline(always)]
pub unsafe fn lean_io_result_take_value(r: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let v = lean_ctor_get(r, 0);
        lean_inc(v);
        lean_dec(r);
        v
    }
}
#[inline(always)]
pub unsafe fn lean_io_result_mk_ok(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(r, 0, a);
        r
    }
}
#[inline(always)]
pub unsafe fn lean_io_result_mk_error(e: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(r, 0, e);
        r
    }
}
#[inline(always)]
pub fn lean_ptr_addr(a: b_lean_obj_arg) -> usize {
    a as usize
}
#[inline(always)]
pub unsafe fn lean_name_hash_ptr(n: b_lean_obj_arg) -> u64 {
    unsafe { lean_ctor_get_uint64(n, 16) }
}
#[inline(always)]
pub unsafe fn lean_name_hash(n: b_lean_obj_arg) -> u64 {
    if lean_is_scalar(n) { 1723 } else { unsafe { lean_name_hash_ptr(n) } }
}
#[inline(always)]
pub fn lean_hashmap_mk_idx(sz: lean_obj_arg, hash: u64) -> usize {
    (hash & (lean_unbox(sz) as u64).wrapping_sub(1)) as usize
}
#[inline(always)]
pub fn lean_hashset_mk_idx(sz: lean_obj_arg, hash: u64) -> usize {
    (hash & (lean_unbox(sz) as u64).wrapping_sub(1)) as usize
}
#[inline(always)]
pub unsafe fn lean_expr_data(expr: lean_obj_arg) -> u64 {
    unsafe { lean_ctor_get_uint64(expr, lean_ctor_num_objs(expr) * 8) }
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
#[inline(always)]
pub fn lean_runtime_hold(_a: b_lean_obj_arg) -> lean_obj_res {
    lean_box(0)
}

macro_rules! once_fn {
    ($($name:ident, $cold:ident: $t:ty),* $(,)?) => {$(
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
