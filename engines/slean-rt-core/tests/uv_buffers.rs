//! The buffer sizes Lean v4.37's sockets refuse (uv/buffer.h, spec 036 FR3), with the errors they give.
//! This binary links slean-init for the `IO.Error` constructors, whose details the test reads.
#![cfg(feature = "abi")]

use slean_rt_core::lean::*;
use slean_rt_core::uv::tcp::{lean_uv_tcp_new, lean_uv_tcp_recv, lean_uv_tcp_send};
// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

/// The details of the error of the failed `IO` result `r` (its last field), which is released.
unsafe fn details(r: *mut lean_object) -> String {
    // SAFETY: `r` is an owned error result, whose error is a constructor ending in its details.
    unsafe {
        assert!(!lean_io_result_is_ok(r));
        let e = lean_io_result_get_error(r);
        let last = lean_ctor_get(e, lean_ctor_num_objs(e) - 1);
        let s = String::from_utf8_lossy(lean_string_bytes(last)).into_owned();
        lean_dec(r);
        s
    }
}

/// spec 036 FR3: a receive buffer that is empty or holds 4 GiB or more, and a buffer to send of 4 GiB
/// or more, are refused before anything is allocated or sent: libuv takes both lengths as 32 bits,
/// and would send the length's low half.
#[test]
fn buffers_libuv_cannot_measure_are_refused() {
    // SAFETY: the runtime initialized once; a socket and arrays made here, passed as the entries'
    // Lean signatures declare them. The array of 4 GiB holds 8 bytes, and none of it is read.
    unsafe {
        slean_rt_core::init::lean_initialize_runtime_module();
        let r = lean_uv_tcp_new();
        let sock = lean_io_result_get_value(r);
        lean_inc(sock);
        lean_dec(r);
        assert_eq!(
            details(lean_uv_tcp_recv(sock, 0)),
            "receive buffer size must be positive"
        );
        assert_eq!(
            details(lean_uv_tcp_recv(sock, 1 << 32)),
            "receive buffer size must be smaller than 4 GiB"
        );
        let b = lean_alloc_sarray(1, 8, 8);
        lean_sarray_set_size(b, 1 << 32);
        let data = lean_array_push(lean_mk_empty_array(), b);
        assert_eq!(
            details(lean_uv_tcp_send(sock, data)),
            "buffer to send must be smaller than 4 GiB"
        );
        lean_dec(sock);
    }
}
