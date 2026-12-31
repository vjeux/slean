//! What a test's child does as a user's code does it: it waits for a program, and opens a file.

use slean_rt_core::frame::Owned;
use slean_rt_core::io::lean_io_prim_handle_mk;
use slean_rt_core::lean::{self, lean_object};
use std::path::Path;

/// Waits for the program `child` ([`spawn`]): its exit code.
pub fn wait_for(child: usize) -> u32 {
    // SAFETY: a configuration nobody reads and the child, borrowed.
    unsafe {
        let r = slean_rt_core::process::lean_io_process_child_wait(
            lean::lean_box(0),
            child as *mut lean_object,
        );
        lean::lean_unbox_uint32(lean::lean_io_result_get_value(r))
    }
}

/// `f` applied to the path `path`, a Lean string: its `IO` result, which holds a value.
pub fn on(path: &[u8], f: impl FnOnce(*mut lean_object) -> *mut lean_object) -> Owned {
    let path = Owned::string(path).into_raw();
    // SAFETY: a string this owns, lent to `f` and released; `f`'s result is owned.
    let r = unsafe {
        let r = Owned::from_raw(f(path));
        lean::lean_dec(path);
        r
    };
    assert_eq!(r.borrow().ctor_tag(), Some(0));
    r
}

/// Opens `path` for writing, as `IO.FS.Handle.mk path .write` does.
pub fn write_to(path: &Path) {
    // SAFETY: a borrowed string and a mode.
    on(path.to_str().unwrap().as_bytes(), |p| unsafe {
        lean_io_prim_handle_mk(p, 1)
    });
}
