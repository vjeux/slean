//! The runtime's `std::cerr` writes flush the C library's `stdout` first (spec 010 FR15): this
//! binary links slean-rt-core alone.
#![cfg(feature = "abi")]

use std::io::Read;

/// spec 010 FR15: what the process wrote to `stdout` before the runtime writes to its standard
/// error as Lean's writes `std::cerr` (here `INTERNAL PANIC`; the cumulative profiling times and
/// an uncaught exception go the same way) comes first in output merged from both: `std::cerr` is
/// tied to `std::cout`, which shares `stdout`'s buffer. slean wrote the profiler's cumulative
/// times before every buffered "took" line of a `lean -Dprofiler=true … > f 2>&1`.
#[test]
fn cerr_writes_flush_stdout_first() {
    if std::env::var_os("SLEAN_CERR_CHILD").is_some() {
        // `stdout` is a pipe here, so the C library buffers this line
        // SAFETY: a NUL-terminated string to the C library's own `stdout`.
        unsafe {
            unsafe extern "C" {
                // Darwin's `stdout` is a macro over `__stdoutp` (as slean-rt-core's io.rs links it).
                #[cfg_attr(target_vendor = "apple", link_name = "__stdoutp")]
                static mut stdout: *mut libc::FILE;
            }
            libc::fputs(c"out before\n".as_ptr(), stdout);
        }
        slean_rt_core::object::internal_panic(b"after");
    }
    let (mut r, w) = std::io::pipe().unwrap();
    let mut child = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "cerr_writes_flush_stdout_first", "--nocapture"])
        .env("SLEAN_CERR_CHILD", "1")
        .stdout(w.try_clone().unwrap())
        .stderr(w)
        .spawn()
        .unwrap();
    let mut out = String::new();
    r.read_to_string(&mut out).unwrap();
    child.wait().unwrap();
    let (o, e) = (out.find("out before"), out.find("INTERNAL PANIC: after"));
    assert!(o.is_some() && e.is_some(), "{out}");
    assert!(o < e, "stdout's line first:\n{out}");
}
