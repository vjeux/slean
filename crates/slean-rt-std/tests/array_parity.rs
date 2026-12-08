//! slean-rt-std's array entries against slean-rt's C entries (the code they replace).

use lean_obj::ffi::{as_raw, from_raw};
use lean_obj::{LArray, LByteArray, LFloatArray, Nat, Obj};
use lean_types::prelude::*;
use lean_types::{Boxed, List};
use slean_rt::lean::*;
use slean_rt_std::array as a;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut lean_object) -> *mut lean_object {
    lean_box(0)
}

fn objs(a: &LArray<Obj>) -> Vec<Option<usize>> {
    a.iter().map(|x| x.unbox()).collect()
}

/// spec 010 FR1: the safe array entries give the C entries' results.
#[test]
fn array_entries_match_the_runtime() {
    for n in [0usize, 1, 2, 5, 33] {
        let elems: Vec<Obj> = (0..n).map(|i| Obj::boxed(i * 7 % 256)).collect();
        let arr = LArray::from_vec(elems.clone());
        let list: List<Obj> = List::from_vec(elems.clone());
        // SAFETY: owned arguments (an extra reference each), owned results.
        unsafe {
            let want: LArray<Obj> = from_raw(lean_array_mk(lean_obj::ffi::into_raw(list.clone())));
            let got = a::array_mk(list.clone());
            assert_eq!(objs(&got), objs(&want), "array_mk {n}");
            let want: List<Obj> =
                from_raw(lean_array_to_list(lean_obj::ffi::into_raw(arr.clone())));
            let got = a::array_to_list(arr.clone());
            let (g, w): (Vec<_>, Vec<_>) = (
                got.iter().map(|x| x.unbox()).collect(),
                want.iter().map(|x| x.unbox()).collect(),
            );
            assert_eq!(g, w, "array_to_list {n}");
            let v = Obj::boxed(42);
            let nn = Nat::small(n);
            let want: LArray<Obj> = from_raw(lean_mk_array(
                lean_obj::ffi::into_raw(nn.clone()),
                lean_obj::ffi::into_raw(v.clone()),
            ));
            assert_eq!(objs(&a::mk_array(&nn, v)), objs(&want), "mk_array {n}");
            let want: LByteArray =
                from_raw(lean_byte_array_mk(lean_obj::ffi::into_raw(arr.clone())));
            let ba = a::byte_array_mk(arr.clone());
            assert_eq!(ba.as_slice(), want.as_slice(), "byte_array_mk {n}");
            let want: LArray<Obj> =
                from_raw(lean_byte_array_data(lean_obj::ffi::into_raw(ba.clone())));
            assert_eq!(
                objs(&a::byte_array_data(ba.clone())),
                objs(&want),
                "byte_array_data {n}"
            );
            assert_eq!(
                a::byte_array_hash(&ba),
                lean_byte_array_hash(as_raw(&ba)),
                "hash {n}"
            );
            let floats: LArray<Boxed<f64>> =
                LArray::from_vec((0..n).map(|i| Boxed::new(i as f64 * 1.5 - 3.0)).collect());
            let want: LFloatArray =
                from_raw(lean_float_array_mk(lean_obj::ffi::into_raw(floats.clone())));
            let fa = a::float_array_mk(floats);
            assert_eq!(fa.as_slice(), want.as_slice(), "float_array_mk {n}");
            let want: LArray<Boxed<f64>> =
                from_raw(lean_float_array_data(lean_obj::ffi::into_raw(fa.clone())));
            let got: Vec<f64> = a::float_array_data(fa).iter().map(|x| x.get()).collect();
            assert_eq!(
                got,
                want.iter().map(|x| x.get()).collect::<Vec<_>>(),
                "float_array_data {n}"
            );
        }
    }
    let arrays: Vec<LByteArray> = [&b""[..], b"a", b"ab", b"b", b"\xff", b"abc"]
        .iter()
        .map(|s| LByteArray::from_slice(s))
        .collect();
    for x in &arrays {
        for y in &arrays {
            // SAFETY: borrowed arrays.
            unsafe {
                assert_eq!(
                    a::byte_array_lt(x, y),
                    lean_byte_array_lt(as_raw(x), as_raw(y))
                );
                assert_eq!(
                    a::byte_array_compare(x, y),
                    lean_byte_array_compare(as_raw(x), as_raw(y))
                );
                if x.len() == y.len() {
                    assert_eq!(
                        a::byte_array_eq(x, y),
                        lean_sarray_eq_cold(as_raw(x), as_raw(y))
                    );
                }
            }
        }
    }
}
