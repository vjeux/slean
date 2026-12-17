//! The runtime's messages go through Lean's stderr stream without Lean's `Init` (spec 010 FR12):
//! this binary links slean-rt-core alone.
#![cfg(feature = "abi")]

use core::ffi::c_void;
use slean_rt_core::io::{io_eprintln, lean_get_set_stderr};
use slean_rt_core::lean::*;
use slean_rt_core::string::mk_string;
use std::sync::Mutex;

static GOT: Mutex<Vec<String>> = Mutex::new(Vec::new());

/// A stream's `putStr`, applied to the string and the world: records the string.
unsafe extern "C" fn record(s: *mut lean_object, _w: *mut lean_object) -> *mut lean_object {
    // SAFETY: an owned Lean string, read within its size, then released.
    unsafe {
        let bytes =
            std::slice::from_raw_parts(lean_string_cstr(s) as *const u8, lean_string_size(s) - 1);
        GOT.lock()
            .unwrap()
            .push(String::from_utf8_lossy(bytes).into_owned());
        lean_dec(s);
        lean_box(0)
    }
}

/// spec 010 FR12: a runtime message goes through the `putStr` of the thread's current stderr
/// stream, a newline appended, as `IO.eprintln` does, with no `Init` linked; with no stream set up
/// (`Init` initializes the default ones), to the process's stderr.
#[test]
fn runtime_messages_go_to_the_current_stderr_stream() {
    // SAFETY: a fresh six-field `IO.FS.Stream` (flush, read, write, getLine, putStr, isTty) whose
    // `putStr` is `record`, installed as this thread's stderr stream for the call; the stream set
    // back is the one taken (the default: null in this binary), and ours is released.
    unsafe {
        let stream = lean_alloc_ctor(0, 6, 0);
        for i in 0..6 {
            lean_ctor_set(stream, i, lean_box(0));
        }
        lean_ctor_set(stream, 4, lean_alloc_closure(record as *mut c_void, 2, 0));
        let old = lean_get_set_stderr(stream);
        io_eprintln(mk_string("a runtime message"));
        let ours = lean_get_set_stderr(old);
        assert_eq!(ours, stream);
        lean_dec(ours);
        assert_eq!(*GOT.lock().unwrap(), ["a runtime message\n"]);
        if old.is_null() {
            io_eprintln(mk_string("printed on the process's stderr"));
        }
        assert_eq!(GOT.lock().unwrap().len(), 1);
    }
}
