//! `IO.getRandomBytes` (spec 010 FR42): this binary links slean-rt-core alone.
#![cfg(feature = "abi")]

use slean_rt_core::io::lean_io_get_random_bytes;
use slean_rt_core::lean::*;
// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call (big-number arithmetic, float printing)
use slean_rt_std as _;

/// spec 010 FR42: as v4.36.0's runtime, a size whose byte array would overflow the address space
/// fails with an out-of-memory IO error instead of aborting; a small size gives that many bytes
/// (positive control).
#[test]
fn random_bytes_too_large_fail_with_an_io_error() {
    // SAFETY: each result is an owned IO result, read (a byte array within its size) and released.
    unsafe {
        for n in [usize::MAX, usize::MAX - 23] {
            let r = lean_io_get_random_bytes(n);
            assert!(lean_io_result_is_error(r), "{n} bytes");
            lean_dec(r);
        }
        let r = lean_io_get_random_bytes(16);
        assert!(lean_io_result_is_ok(r));
        assert_eq!(lean_sarray_size(lean_io_result_get_value(r)), 16);
        lean_dec(r);
    }
}
