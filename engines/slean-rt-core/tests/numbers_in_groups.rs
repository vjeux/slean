//! A copy of an array that others hold, too, and its release (spec 010 FR123): this binary links slean-rt-core alone and builds its objects with the runtime's own allocator.
#![cfg(feature = "abi")]

use slean_rt_core::lean::*;
use slean_rt_core::object::lean_copy_expand_array;

/// A one-field constructor holding `n`.
unsafe fn leaf(n: usize) -> *mut lean_object {
    // SAFETY: a new object, whose one field gets a number.
    unsafe {
        let o = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(o, 0, lean_box(n));
        o
    }
}

/// spec 010 FR123: whatever an array holds, numbers, objects, or one or two objects somewhere among numbers, and however long it is, its copy has the same elements, each object is
/// counted once more by it, and let go of once by whoever frees either.
#[test]
fn a_copy_counts_each_object_once_wherever_it_is() {
    let same = |n: usize, is_object: &dyn Fn(usize) -> bool| {
        // SAFETY: objects built and owned here; the test holds each once more, so that its count can be read when the arrays are gone.
        unsafe {
            let a = lean_alloc_array(n, n);
            let mut objects = Vec::new();
            for i in 0..n {
                let x = match is_object(i) {
                    true => leaf(i),
                    false => lean_box(i * 7),
                };
                if is_object(i) {
                    lean_inc(x);
                    objects.push(x);
                }
                lean_array_set_core(a, i, x);
            }
            let held = |times: i32| {
                let counts = objects.iter().map(|x| lean_internal_get_rc(*x));
                counts.into_iter().all(|c| c == times)
            };
            for expand in [false, true] {
                lean_inc(a);
                let b = lean_copy_expand_array(a, expand);
                assert!(a != b && lean_array_size(b) == n, "{n}");
                let element = |a, i| lean_array_get_core(a, i);
                assert!((0..n).all(|i| element(a, i) == element(b, i)), "{n}");
                assert!(held(3), "{n}: the test, the array and its copy");
                lean_dec(b);
                assert!(held(2), "{n}: the copy has let go");
            }
            lean_dec(a);
            assert!(held(1), "{n}: the array, too");
            objects.iter().for_each(|x| lean_dec(*x));
        }
    };
    // (from 512 elements on an array is large)
    for n in (0..=20).chain([511, 512, 513, 517, 520, 521]) {
        same(n, &|_| false);
        same(n, &|_| true);
        // near its beginning and its end
        let places = || (0..n).filter(|k| *k < 20 || *k + 20 >= n);
        for k in places() {
            same(n, &|i| i == k);
            same(n, &|i| i != k);
            for l in places().take_while(|l| *l < k) {
                same(n, &|i| i == k || i == l);
            }
        }
    }
}
