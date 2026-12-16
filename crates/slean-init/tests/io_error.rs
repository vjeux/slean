//! `Init.System.IOError`'s ports (slean-init's system lane) on slean-rt alone.

use lean_obj::LString;
use lean_types::init::system::io_error::{Error, ErrorApi as _};
use lean_types::{Option, OptionApi as _};
use slean_init::system::init::system::io_error;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    slean_rt::lean::lean_box(0)
}

fn s(x: &str) -> LString {
    LString::new(x)
}

/// spec 002 FR29: `IO.Error.toString` of each kind of error, as Init/System/IOError.lean writes
/// it: a file's errors name the file on a second line, the gist and details start lowercase, and
/// `permissionDenied`, `otherError` use their details as the gist.
#[test]
fn io_errors_print_as_lean_prints_them() {
    let cases: Vec<(Error, &str)> = vec![
        (Error::unexpected_eof(), "end of file"),
        (io_error::user_error(s("Boom")), "Boom"),
        (
            io_error::mk_no_file_or_directory(s("/x"), 2, s("No such file or directory")),
            "no such file or directory (error code: 2)\n  file: /x",
        ),
        (
            io_error::mk_already_exists_file(s("f"), 17, s("File exists")),
            "already exists (error code: 17, file exists)\n  file: f",
        ),
        (
            io_error::mk_already_exists(17, s("File exists")),
            "already exists (error code: 17, file exists)",
        ),
        (
            io_error::mk_permission_denied(13, s("Permission denied")),
            "permission denied (error code: 13)",
        ),
        (
            io_error::mk_permission_denied_file(s("g"), 13, s("Permission denied")),
            "permission denied (error code: 13)\n  file: g",
        ),
        (
            io_error::mk_other_error(5, s("Weird")),
            "weird (error code: 5)",
        ),
        (
            io_error::mk_hardware_fault(5, s("Input/output error")),
            "hardware fault (error code: 5)",
        ),
        (
            io_error::mk_unsatisfied_constraints(39, s("Directory not empty")),
            "directory not empty (error code: 39)",
        ),
        (
            io_error::mk_interrupted(s("h"), 4, s("Interrupted system call")),
            "interrupted system call (error code: 4, interrupted system call)\n  file: h",
        ),
        (
            io_error::mk_resource_busy(16, s("Device or resource busy")),
            "resource busy (error code: 16, device or resource busy)",
        ),
        (
            Error::invalid_argument(Option::none(), 22, s("Invalid argument")),
            "invalid argument (error code: 22, invalid argument)",
        ),
    ];
    for (e, want) in cases {
        assert_eq!(io_error::to_string(e).as_str(), want);
    }
}
