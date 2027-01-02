//! The functions Lean code defines that the runtime's entries call (`@[export]`), for test binaries
//! that link slean-rt-core alone: no Lean code is there, so these are stand-ins.

use slean_rt_core::lean::*;

// Lean's `Init` defines the `IO.Error` constructors the runtime builds errors with (`@[export]`):
// this binary has no Lean code, so they are stand-ins, each a constructor of its own tag holding
// the file name (when the kind has one) and the details.
macro_rules! io_error_stubs {
    ($($tag:literal $name:ident),* ; $($ftag:literal $fname:ident),*) => {
        $(
            #[unsafe(no_mangle)]
            pub extern "C-unwind" fn $name(_e: u32, d: *mut lean_object) -> *mut lean_object {
                // SAFETY: a fresh constructor taking the owned details.
                unsafe {
                    let o = lean_alloc_ctor($tag, 1, 0);
                    lean_ctor_set(o, 0, d);
                    o
                }
            }
        )*
        $(
            #[unsafe(no_mangle)]
            pub extern "C-unwind" fn $fname(
                f: *mut lean_object,
                _e: u32,
                d: *mut lean_object,
            ) -> *mut lean_object {
                // SAFETY: a fresh constructor taking the owned name and details.
                unsafe {
                    let o = lean_alloc_ctor($ftag, 2, 0);
                    lean_ctor_set(o, 0, f);
                    lean_ctor_set(o, 1, d);
                    o
                }
            }
        )*
    };
}

io_error_stubs!(
    1 lean_mk_io_error_already_exists, 2 lean_mk_io_error_hardware_fault,
    3 lean_mk_io_error_illegal_operation, 4 lean_mk_io_error_inappropriate_type,
    5 lean_mk_io_error_invalid_argument, 6 lean_mk_io_error_no_such_thing,
    7 lean_mk_io_error_other_error, 8 lean_mk_io_error_permission_denied,
    9 lean_mk_io_error_protocol_error, 10 lean_mk_io_error_resource_busy,
    11 lean_mk_io_error_resource_exhausted, 12 lean_mk_io_error_resource_vanished,
    13 lean_mk_io_error_time_expired, 14 lean_mk_io_error_unsatisfied_constraints,
    15 lean_mk_io_error_unsupported_operation;
    16 lean_mk_io_error_already_exists_file, 17 lean_mk_io_error_inappropriate_type_file,
    18 lean_mk_io_error_interrupted, 19 lean_mk_io_error_invalid_argument_file,
    20 lean_mk_io_error_no_file_or_directory, 21 lean_mk_io_error_no_such_thing_file,
    22 lean_mk_io_error_permission_denied_file, 23 lean_mk_io_error_resource_exhausted_file
);

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_mk_io_user_error(s: *mut lean_object) -> *mut lean_object {
    // SAFETY: a fresh constructor taking the owned message.
    unsafe {
        let o = lean_alloc_ctor(24, 1, 0);
        lean_ctor_set(o, 0, s);
        o
    }
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_io_error_to_string(e: *mut lean_object) -> *mut lean_object {
    // SAFETY: the owned error, released.
    unsafe { lean_dec(e) };
    slean_rt_core::lean::mk_string("an IO error")
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_stream_of_handle(h: *mut lean_object) -> *mut lean_object {
    h
}

/// The big-integer `Int` of a value outside the scalar range (slean's big numbers, another crate's):
/// no time here needs one.
#[unsafe(export_name = "lean_big_int64_to_int$slean")]
pub extern "C-unwind" fn lean_big_int64_to_int(n: i64) -> *mut lean_object {
    panic!("no big Int expected here: {n}")
}

/// The big-number `Nat` of a value outside the scalar range (slean's big numbers, another crate's):
/// no clock or count here needs one.
#[unsafe(export_name = "lean_big_uint64_to_nat$slean")]
pub extern "C-unwind" fn lean_big_uint64_to_nat(n: u64) -> *mut lean_object {
    panic!("no big Nat expected here: {n}")
}

/// A big-number `Nat` as a `UInt64` (another crate's): none is made here.
#[unsafe(export_name = "lean_uint64_of_big_nat$slean")]
pub extern "C-unwind" fn lean_uint64_of_big_nat(_: *mut lean_object) -> u64 {
    panic!("no big Nat expected here")
}

/// Two strings of one size compared bytewise (slean-rt-std's, another crate's).
#[unsafe(export_name = "lean_string_eq_cold$slean")]
pub extern "C-unwind" fn lean_string_eq_cold(a: *mut lean_object, b: *mut lean_object) -> bool {
    // SAFETY: two live strings (borrowed), read within their sizes.
    unsafe { lean_string_bytes(a) == lean_string_bytes(b) }
}

/// Big-number `Nat` equality (another crate's): no big `Nat` is made here.
#[unsafe(export_name = "lean_nat_big_eq$slean")]
pub extern "C-unwind" fn lean_nat_big_eq(_: *mut lean_object, _: *mut lean_object) -> bool {
    panic!("no big Nat expected here")
}
