//! A process that opens a file before anybody has begun the runtime (spec 003 FR19), as a test of a crate above does which calls one function of Lean's library: this binary links slean-rt-core
//! alone and never begins it.
#![cfg(feature = "abi")]

use slean_rt_core::io::*;
use slean_rt_core::lean::*;

mod frame_stubs;

/// spec 003 FR19: a file's handle can be made, read and let go of there. (Until Dec 30, 2026 a handle's class was the runtime's to register as it began. One made
/// before that had none, and read address 0 as it was freed. `cargo test -p slean-lake --lib` died so, where no `LEAN_SYSROOT` was set.)
#[test]
fn a_file_is_opened_before_the_runtime_begins() {
    let path = std::env::temp_dir().join(format!("slean-io-before-{}", std::process::id()));
    std::fs::write(&path, "one line\n").unwrap();
    // SAFETY: a borrowed path and handles, owned results.
    unsafe {
        let p = slean_rt_core::lean::mk_string(&path.to_string_lossy());
        let opened = lean_io_prim_handle_mk(p, 0);
        assert!(lean_io_result_is_ok(opened));
        let h = lean_io_result_get_value(opened);
        let line = lean_io_prim_handle_get_line(h);
        assert!(lean_io_result_is_ok(line));
        let read = lean_string_cstr(lean_io_result_get_value(line));
        let read = std::ffi::CStr::from_ptr(read.cast()).to_str().unwrap();
        assert_eq!(read, "one line\n");
        lean_dec(line);
        // (its end closes the file)
        lean_dec(opened);
        lean_dec(p);
    }
    std::fs::remove_file(&path).unwrap();
}
