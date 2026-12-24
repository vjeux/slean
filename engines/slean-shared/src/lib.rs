//! slean's `libleanshared` as a link of its own (spec 035 FR10): the driver, what every process of slean's has, and the
//! binary's entry point for who starts the library as a program. Everything else that it exports is of the crates below.

#![forbid(unsafe_code)]

#[path = "../../slean-cli/src/process.rs"]
mod process;

/// The binary's entry point under the name that its own link has it by ([`ENTRY`] in xtask/src/shared_lib.rs).
#[lean_obj_macros::c_entry]
pub extern "C" fn slean_lib_main() {
    slean_driver::main()
}
