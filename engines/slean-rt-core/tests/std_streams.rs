//! The process's standard streams give and take every byte as it is, on every system: this binary links slean-rt-core
//! and starts itself.
#![cfg(feature = "abi")]

use slean_rt_core::lean::*;
use std::io::Write;
use std::process::{Command, Stdio};
// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call (big-number arithmetic, float printing)
use slean_rt as _;

/// What a child does: `copy` its standard input to the other two streams, or only its first `line`.
const CHILD: &str = "SLEAN_STD_STREAMS_CHILD";

/// `IO.FS.Stream`'s functions, by their fields.
const FLUSH: u32 = 0;
const READ: u32 = 1;
const WRITE: u32 = 2;
const GET_LINE: u32 = 3;
const PUT_STR: u32 = 4;

/// What the function `field` of the stream `s` gives for `arg`, a reference of the caller's own.
///
/// # Safety
/// `s` is a live stream, borrowed; `arg`, given away, is what that function takes, and none for one that takes none.
unsafe fn call(s: *mut lean_object, field: u32, arg: Option<*mut lean_object>) -> *mut lean_object {
    // SAFETY: the caller's: the field is a function, whose reference the application takes; its result is an `IO` result.
    unsafe {
        let f = lean_ctor_get(s, field);
        lean_inc(f);
        let r = match arg {
            Some(a) => slean_rt_core::apply::lean_apply_2(f, a, lean_box(0)),
            None => slean_rt_core::apply::lean_apply_1(f, lean_box(0)),
        };
        assert!(lean_io_result_is_ok(r));
        let v = lean_io_result_get_value(r);
        lean_inc(v);
        lean_dec(r);
        v
    }
}

fn child(does: &str) -> ! {
    // SAFETY: once per process: the runtime's handle class and default streams. Then its three streams, each function with
    // what it takes: a number, a byte array, a string.
    unsafe {
        slean_rt_core::init::lean_initialize_runtime_module();
        let input = slean_rt_core::io::lean_get_stdin();
        let outputs = [
            slean_rt_core::io::lean_get_stdout(),
            slean_rt_core::io::lean_get_stderr(),
        ];
        loop {
            let (got, size) = match does {
                "copy" => {
                    let got = call(input, READ, Some(lean_box_usize(1000)));
                    (got, lean_sarray_size(got))
                }
                _ => {
                    let got = call(input, GET_LINE, None);
                    (got, lean_string_size(got) - 1)
                }
            };
            if size == 0 {
                break;
            }
            for out in outputs {
                lean_inc(got);
                call(out, if does == "copy" { WRITE } else { PUT_STR }, Some(got));
                call(out, FLUSH, None);
            }
            lean_dec(got);
        }
    }
    std::process::exit(0)
}

/// spec 035 FR11: what a program reads from its standard input is what it's given, and what it writes on the other two is what
/// they get, whatever the bytes. (Windows' C library opens all three as text: of these 256 bytes a program read 26 and wrote 257,
/// and `lean --server` found no end of its first request's header.)
#[test]
fn every_byte_goes_through_as_it_is() {
    if let Ok(does) = std::env::var(CHILD) {
        child(&does);
    }
    let bytes: Vec<u8> = (0..=255).collect();
    for (does, given) in [
        ("copy", bytes.as_slice()),
        ("line", b"Content-Length: 107\r\n\r\n{}\x1a\nand more\r\n"),
    ] {
        let mut c = Command::new(std::env::current_exe().unwrap());
        c.args(["--exact", "every_byte_goes_through_as_it_is", "--nocapture"])
            .env(CHILD, does)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let mut c = c.spawn().unwrap();
        c.stdin.take().expect("a pipe").write_all(given).unwrap();
        let out = c.wait_with_output().unwrap();
        // (the test's own program writes a line before that)
        let ends = |got: &[u8]| got.ends_with(given);
        assert_eq!(
            (out.status.code(), ends(&out.stdout), ends(&out.stderr)),
            (Some(0), true, true),
            "{does}: {:?} and {:?}",
            out.stdout,
            out.stderr
        );
    }
}
