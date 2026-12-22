//! `IO.FS.Handle.read` allocates as the bytes arrive (spec 010 FR22): this binary links
//! slean-rt-core alone and reads through a handle the runtime opens.
#![cfg(feature = "abi")]

use slean_rt_core::io::{
    lean_io_prim_handle_mk, lean_io_prim_handle_read, lean_io_prim_handle_rewind,
};
use slean_rt_core::lean::*;
// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call (big-number arithmetic, float printing)
use slean_rt as _;

/// spec 010 FR22: a read of more bytes than the stream holds returns them all without allocating
/// what was asked for (1 TiB here). An exact size returns exactly that many, the rest comes with
/// the next read, and at the end a read is empty.
#[test]
fn reads_grow_their_buffer_as_the_bytes_arrive() {
    let path = std::env::temp_dir().join(format!("slean-read-{}", std::process::id()));
    let data: Vec<u8> = (0..200_000u32).map(|i| (i * 7 % 251) as u8).collect();
    std::fs::write(&path, &data).unwrap();
    // SAFETY: once per process: the runtime's handle class registered.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    // SAFETY: a handle the runtime opens for reading, read through `lean_io_prim_handle_read`;
    // each result is an owned IO result holding a byte array, read within its size and released;
    // the handle's release closes its stream.
    unsafe {
        let name = slean_rt_core::string::mk_string(&path.to_string_lossy());
        let opened = lean_io_prim_handle_mk(name, 0);
        assert!(lean_io_result_is_ok(opened));
        let h = lean_io_result_get_value(opened);
        lean_inc(h);
        lean_dec(opened);
        lean_dec(name);
        let read = |n: usize| -> (Vec<u8>, usize) {
            let r = lean_io_prim_handle_read(h, n);
            assert!(lean_io_result_is_ok(r));
            let a = lean_io_result_get_value(r);
            let v = std::slice::from_raw_parts(lean_sarray_cptr(a), lean_sarray_size(a)).to_vec();
            let cap = lean_sarray_capacity(a);
            lean_dec(r);
            (v, cap)
        };
        let (all, cap) = read(1 << 40);
        assert_eq!(all, data);
        assert!(cap < 1 << 20, "a capacity of {cap} bytes");
        assert!(read(1 << 40).0.is_empty());
        let r = lean_io_prim_handle_rewind(h);
        assert!(lean_io_result_is_ok(r));
        lean_dec(r);
        assert_eq!(read(100_000).0, &data[..100_000]);
        assert_eq!(read(150_000).0, &data[100_000..]);
        lean_dec(h);
    }
    let _ = std::fs::remove_file(&path);
}
