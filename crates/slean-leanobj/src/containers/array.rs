//! `Array` operations on Lean objects as Lean's compiler specializes them
//! (`src/Init/Data/Array/QSort/Basic.lean`), allocating what the compiled modules allocate.

use slean_rt::lean::*;

/// `qpartition.loop`: moves the elements less than `pivot` (by `lt`) before index `i`, scanning
/// `k` up to `hi`, then swaps the pivot into place. Returns the compiled code's pair
/// `(i, as)` (a new constructor, as in Lean). `hi` and `pivot` borrowed, the rest owned.
unsafe fn qpartition_loop(
    lt: unsafe fn(*mut lean_object, *mut lean_object) -> bool,
    hi: *mut lean_object,
    pivot: *mut lean_object,
    mut as_: *mut lean_object,
    mut i: *mut lean_object,
    mut k: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        loop {
            if lean_nat_dec_lt(k, hi) == 0 {
                lean_dec(k);
                let as_ = lean_array_fswap(as_, i, hi);
                let r = lean_alloc_ctor(0, 2, 0);
                lean_ctor_set(r, 0, i);
                lean_ctor_set(r, 1, as_);
                return r;
            }
            if lt(lean_array_fget_borrowed(as_, k), pivot) {
                as_ = lean_array_fswap(as_, i, k);
                let i2 = lean_nat_add(i, lean_box(1));
                lean_dec(i);
                i = i2;
            }
            let k2 = lean_nat_add(k, lean_box(1));
            lean_dec(k);
            k = k2;
        }
    }
}

/// `qsort.sort`: sorts `as[lo..=hi]` by `lt` with Lean's median-of-three quicksort, recursing on
/// the lower part and looping on the upper one. `as` and `lo` owned, `hi` borrowed.
unsafe fn qsort_sort(
    lt: unsafe fn(*mut lean_object, *mut lean_object) -> bool,
    mut as_: *mut lean_object,
    mut lo: *mut lean_object,
    hi: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        loop {
            if lean_nat_dec_lt(lo, hi) == 0 {
                lean_dec(lo);
                return as_;
            }
            let s = lean_nat_add(lo, hi);
            let mid = lean_nat_shiftr(s, lean_box(1));
            lean_dec(s);
            if lt(
                lean_array_fget_borrowed(as_, mid),
                lean_array_fget_borrowed(as_, lo),
            ) {
                as_ = lean_array_fswap(as_, lo, mid);
            }
            if lt(
                lean_array_fget_borrowed(as_, hi),
                lean_array_fget_borrowed(as_, lo),
            ) {
                as_ = lean_array_fswap(as_, lo, hi);
            }
            if lt(
                lean_array_fget_borrowed(as_, mid),
                lean_array_fget_borrowed(as_, hi),
            ) {
                as_ = lean_array_fswap(as_, mid, hi);
            }
            lean_dec(mid);
            let pivot = lean_array_fget(as_, hi);
            lean_inc_n(lo, 2);
            let r = qpartition_loop(lt, hi, pivot, as_, lo, lo);
            lean_dec(pivot);
            let fst = lean_ctor_get(r, 0);
            lean_inc(fst);
            let snd = lean_ctor_get(r, 1);
            lean_inc(snd);
            lean_dec_ref(r);
            if lean_nat_dec_le(hi, fst) == 0 {
                as_ = qsort_sort(lt, snd, lo, fst);
                lo = lean_nat_add(fst, lean_box(1));
                lean_dec(fst);
            } else {
                lean_dec(fst);
                lean_dec(lo);
                return snd;
            }
        }
    }
}

/// `as.qsort lt` (all of `as`, owned).
pub unsafe fn qsort(
    lt: unsafe fn(*mut lean_object, *mut lean_object) -> bool,
    as_: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let n = lean_array_size(as_);
        if n == 0 {
            return as_;
        }
        let hi = lean_box(n - 1);
        qsort_sort(lt, as_, lean_box(0), hi)
    }
}

/// `Nat` `<`.
pub unsafe fn nat_lt(a: *mut lean_object, b: *mut lean_object) -> bool {
    unsafe { lean_nat_dec_lt(a, b) != 0 }
}
