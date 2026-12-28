//! What a process of slean's has, whichever way slean's code gets into it: as the binary, or as `libleanshared` (spec 035
//! FR10). The two packages compile this file each for itself, since each link needs what is here in an object of its own.

/// spec 010 FR67: a reference to the C library's math functions, for which the linker takes the C library's `libm`
/// (build.rs names it first) before it reads Rust's libraries, whose `cbrt`, `floor`, ... would otherwise be the ones
/// Lean's `Float` calls.
#[used]
static C_LIBRARY_MATH: fn(f64) -> f64 = f64::sin;

/// spec 035 FR10: the setup a program linked against slean's `libleanshared` needs before Lean runs in it, which the runtime's
/// initializer calls.
#[lean_obj_macros::c_entry]
pub extern "C" fn slean_library_setup() {
    slean_driver::library_setup()
}

/// spec 035 FR51: [`slean_library_setup`] of a program that this code is linked into, which has it under that name ([`slean_ir::parts`]).
#[lean_obj_macros::c_entry]
pub extern "C" fn slean_program_setup() {
    slean_driver::program_setup()
}

/// Rust allocations go to slean-rt's heap, the runtime's allocator, which is several times faster
/// than glibc's for the small allocations of slean's Rust code (import maps, the IR interpreter's
/// interning).
#[cfg(feature = "slean-runtime")]
#[global_allocator]
static GLOBAL: slean_rt::alloc::RustAlloc = slean_rt::alloc::RustAlloc;
