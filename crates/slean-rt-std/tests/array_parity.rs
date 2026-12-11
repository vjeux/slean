//! slean-rt-std's byte-array equality against the C entry still in slean-rt-core
//! (`lean_sarray_eq_cold`). The array entries that moved here are checked against their recorded
//! results (array_golden.rs).

// This crate's C entries, which the core's inline arithmetic calls.
use lean_obj::LByteArray;
use lean_obj::ffi::as_raw;
use slean_rt::lean::*;
use slean_rt_full as _;
use slean_rt_std::array as a;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut lean_object) -> *mut lean_object {
    lean_box(0)
}

/// spec 010 FR1: byte-array equality gives the C entry's results.
#[test]
fn byte_array_eq_matches_the_runtime() {
    let arrays: Vec<LByteArray> = [&b""[..], b"a", b"ab", b"b", b"\xff", b"abc"]
        .iter()
        .map(|s| LByteArray::from_slice(s))
        .collect();
    for x in &arrays {
        for y in &arrays {
            if x.len() == y.len() {
                // SAFETY: borrowed arrays of the same size.
                let want = unsafe { lean_sarray_eq_cold(as_raw(x), as_raw(y)) };
                assert_eq!(a::byte_array_eq(x, y), want);
            }
        }
    }
}
