//! v4.33's and v4.34's C runtime functions that later releases inline or dropped (spec 036 FR4):
//! their compiled code calls `lean_st_ref_set` (`ST.Prim.Ref.set`) and lean.h's
//! `lean_copy_byte_array`/`lean_copy_float_array`. This binary links slean-rt-core alone.
#![cfg(all(feature = "abi", any(feature = "lean_4_33", feature = "lean_4_34")))]

use slean_rt_core::lean::*;
use slean_rt_core::object::{
    lean_copy_byte_array, lean_copy_float_array, lean_st_mk_ref, lean_st_ref_get, lean_st_ref_set,
    lean_st_ref_take,
};

/// A one-field constructor holding `n` (a counted object whose release is observable).
unsafe fn obj(n: usize) -> *mut lean_object {
    unsafe {
        let o = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(o, 0, lean_box(n));
        o
    }
}

/// spec 036 FR4: on a thread-local ref, `lean_st_ref_set` replaces the value and releases the old
/// one; a later read sees the new value.
#[test]
fn st_ref_set_replaces_and_releases() {
    unsafe {
        let old = obj(1);
        lean_inc(old); // keep it alive to watch its count
        let r = lean_st_mk_ref(old);
        assert!(!lean_is_exclusive(old));
        lean_st_ref_set(r, obj(2));
        assert!(lean_is_exclusive(old), "the replaced value was released");
        let v = lean_st_ref_get(r);
        assert_eq!(lean_unbox(lean_ctor_get(v, 0)), 2);
        lean_dec(v);
        lean_dec(old);
        lean_dec(r);
    }
}

/// spec 036 FR4: v4.34 code sets a shared ref it has taken (`Ref.take` then `Ref.set`), so
/// `lean_st_ref_set` stores into the taken (null) slot without waiting for a put-back, and a read
/// then sees the stored value. A set that waited like `lean_st_ref_swap` would hang here.
#[test]
fn st_ref_set_fills_a_taken_shared_slot() {
    unsafe {
        let r = lean_st_mk_ref(obj(1));
        lean_mark_mt(r);
        let taken = lean_st_ref_take(r);
        assert_eq!(lean_unbox(lean_ctor_get(taken, 0)), 1);
        lean_st_ref_set(r, obj(3));
        let v = lean_st_ref_get(r);
        assert_eq!(lean_unbox(lean_ctor_get(v, 0)), 3);
        lean_dec(v);
        lean_dec(taken);
        lean_dec(r);
    }
}

/// spec 036 FR4: `lean_copy_byte_array`/`lean_copy_float_array` copy a scalar array at its own
/// capacity, releasing the original.
#[test]
fn copy_scalar_arrays_keep_contents_and_capacity() {
    unsafe {
        let a = lean_alloc_sarray(1, 3, 8);
        core::ptr::copy_nonoverlapping([7u8, 8, 9].as_ptr(), lean_sarray_cptr(a), 3);
        let c = lean_copy_byte_array(a);
        assert_eq!(lean_sarray_size(c), 3);
        assert_eq!(lean_sarray_capacity(c), 8);
        assert_eq!(
            core::slice::from_raw_parts(lean_sarray_cptr(c), 3),
            &[7, 8, 9]
        );
        lean_dec(c);

        let f = lean_alloc_sarray(8, 2, 4);
        core::ptr::copy_nonoverlapping(
            [1.5f64, -2.0].as_ptr().cast::<u8>(),
            lean_sarray_cptr(f),
            16,
        );
        let g = lean_copy_float_array(f);
        assert_eq!(lean_sarray_size(g), 2);
        assert_eq!(lean_sarray_capacity(g), 4);
        let vals = core::slice::from_raw_parts(lean_sarray_cptr(g).cast::<f64>(), 2);
        assert_eq!(vals, &[1.5, -2.0]);
        lean_dec(g);
    }
}
