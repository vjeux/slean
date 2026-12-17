//! `IO.FS.Handle.read` allocates as the bytes arrive (spec 010 FR22): this binary links
//! slean-rt-core alone, with a handle made here around a C stream.
#![cfg(feature = "abi")]

use core::ffi::c_void;
use slean_rt_core::io::lean_io_prim_handle_read;
use slean_rt_core::lean::*;
// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call (big-number arithmetic, float printing)
use slean_rt_std as _;

extern "C-unwind" fn close_stream(p: *mut c_void) {
    // SAFETY: the stream this test's handle owns, closed once by the handle's finalizer.
    unsafe {
        libc::fclose(p as *mut libc::FILE);
    }
}

extern "C-unwind" fn no_children(_: *mut c_void, _: b_lean_obj_arg) {}

/// spec 010 FR22: a read of more bytes than the stream holds returns them all without allocating
/// what was asked for (1 TiB here). An exact size returns exactly that many, the rest comes with
/// the next read, and at the end a read is empty.
#[test]
fn reads_grow_their_buffer_as_the_bytes_arrive() {
    let path = std::env::temp_dir().join(format!("slean-read-{}", std::process::id()));
    let data: Vec<u8> = (0..200_000u32).map(|i| (i * 7 % 251) as u8).collect();
    std::fs::write(&path, &data).unwrap();
    let c = std::ffi::CString::new(path.as_os_str().as_encoded_bytes()).unwrap();
    // SAFETY: a handle (an external object owning the stream, as the runtime's handles are) read
    // through `lean_io_prim_handle_read`; each result is an owned IO result holding a byte array,
    // read within its size and released; the handle's release closes the stream.
    unsafe {
        let fp = libc::fopen(c.as_ptr(), c"rb".as_ptr());
        assert!(!fp.is_null());
        let class = lean_register_external_class(Some(close_stream), Some(no_children));
        let h = lean_alloc_external(class, fp as *mut c_void);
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
        libc::rewind(fp);
        assert_eq!(read(100_000).0, &data[..100_000]);
        assert_eq!(read(150_000).0, &data[100_000..]);
        lean_dec(h);
    }
    let _ = std::fs::remove_file(&path);
}
