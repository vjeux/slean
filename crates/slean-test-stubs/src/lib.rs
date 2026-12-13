//! Panicking stand-ins for the `Init` functions slean-rt-core calls (`lean_stream_of_handle`, the
//! `IO.Error` constructors), for unit-test binaries that link the runtime's C ABI without Lean's
//! `Init` (spec 010 FR20). With its `abi` feature the runtime keeps every exported function, so the
//! `Init` functions those call need definitions in such a binary; a unit test never calls them.
//!
//! A crate of its own, used only as a dev-dependency and named in the test code
//! (`use slean_test_stubs as _;`) so that it is linked: as a feature of slean-rt-core, the stubs
//! went into every test binary of a workspace build that unified the feature, next to the stubs
//! of the crates whose integration tests define their own (some of which do the work), and the
//! link failed on duplicate symbols.
//!
//! Its only unsafe code is `#[unsafe(no_mangle)]`, which exports the functions under Lean's names:
//! tier 1 with no unsafe block (xtask/src/unsafe_report.rs).

macro_rules! absent {
    ($($name:ident),* $(,)?) => {$(
        #[unsafe(no_mangle)]
        extern "C-unwind" fn $name() -> ! {
            panic!(concat!("`", stringify!($name), "` is defined by Lean's Init, not linked into unit tests"))
        }
    )*};
}

absent!(
    lean_stream_of_handle,
    lean_io_error_to_string,
    lean_mk_io_error_already_exists,
    lean_mk_io_error_already_exists_file,
    lean_mk_io_error_hardware_fault,
    lean_mk_io_error_illegal_operation,
    lean_mk_io_error_inappropriate_type,
    lean_mk_io_error_inappropriate_type_file,
    lean_mk_io_error_interrupted,
    lean_mk_io_error_invalid_argument,
    lean_mk_io_error_invalid_argument_file,
    lean_mk_io_error_no_file_or_directory,
    lean_mk_io_error_no_such_thing,
    lean_mk_io_error_no_such_thing_file,
    lean_mk_io_error_other_error,
    lean_mk_io_error_permission_denied,
    lean_mk_io_error_permission_denied_file,
    lean_mk_io_error_protocol_error,
    lean_mk_io_error_resource_busy,
    lean_mk_io_error_resource_exhausted,
    lean_mk_io_error_resource_exhausted_file,
    lean_mk_io_error_resource_vanished,
    lean_mk_io_error_time_expired,
    lean_mk_io_error_unsatisfied_constraints,
    lean_mk_io_error_unsupported_operation,
    lean_mk_io_user_error,
);
