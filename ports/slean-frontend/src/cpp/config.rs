//! Build-configuration constants that Lean v4.36.0 implements in C++ from CMake-substituted
//! files: `src/util/ffi.cpp` (C compiler and linker flags of the toolchain, used by Lake and
//! `Lean.Compiler.FFI`) and `src/util/options.cpp` with `src/stdlib_flags.h` (default verbosity,
//! option overrides). The values are those of the official v4.36.0 release, read from it with
//! `Lean.Compiler.FFI.getCFlags'` and friends and from the disassembly of its libleanshared,
//! not those of the local Lean build slean links against. Lean only splits these strings at
//! spaces (`flagsStringToArray`), so they are written with single spaces.

use lean_obj::{LString, Obj};

lean_obj::export! {
    native fn lean_get_leanc_extra_flags(u: Obj) -> LString = crate::cpp::config::get_leanc_extra_flags;
    native fn lean_get_leanc_internal_flags(u: Obj) -> LString = crate::cpp::config::get_leanc_internal_flags;
    native fn lean_get_linker_flags(link_static: bool) -> LString = crate::cpp::config::get_linker_flags;
    native fn lean_get_internal_linker_flags(u: Obj) -> LString = crate::cpp::config::get_internal_linker_flags;
    native fn lean_internal_get_default_verbose(u: Obj) -> bool = crate::cpp::config::get_default_verbose;
    native fn lean_internal_get_option_overrides(u: Obj) -> Obj = crate::cpp::config::get_option_overrides;
}

/// The C compiler and linker flags: leanc's (one source; spec 035 FR10: on Linux, slean's runtime
/// and libraries in place of stock Lean's C++ runtime and library, GMP and libuv).
pub use slean_ir::leanc::{
    LEANC_EXTRA_CC_FLAGS, LEANC_INTERNAL_FLAGS, LEANC_INTERNAL_LINKER_FLAGS,
    LEANC_SHARED_LINKER_FLAGS, LEANC_STATIC_LINKER_FLAGS,
};

/// `Lean.Compiler.FFI.getLeancExtraFlags`.
pub fn get_leanc_extra_flags(_unit: Obj) -> LString {
    LString::new(LEANC_EXTRA_CC_FLAGS)
}

/// `Lean.Compiler.FFI.getLeancInternalFlags`.
pub fn get_leanc_internal_flags(_unit: Obj) -> LString {
    LString::new(LEANC_INTERNAL_FLAGS)
}

/// `Lean.Compiler.FFI.getBuiltinLinkerFlags`.
pub fn get_linker_flags(link_static: bool) -> LString {
    LString::new(if link_static {
        LEANC_STATIC_LINKER_FLAGS
    } else {
        LEANC_SHARED_LINKER_FLAGS
    })
}

/// `Lean.Compiler.FFI.getBuiltinInternalLinkerFlags`.
pub fn get_internal_linker_flags(_unit: Obj) -> LString {
    LString::new(LEANC_INTERNAL_LINKER_FLAGS)
}

/// `Lean.Internal.getDefaultVerbose`: `LEAN_DEFAULT_VERBOSE`, true in the release.
pub fn get_default_verbose(_unit: Obj) -> bool {
    true
}

lean_obj::import! {
    /// `Lean.Options.empty`'s export (`src/Lean/Data/Options.lean`).
    fn lean_options_get_empty(unit: Obj) -> Obj = "lean_options_get_empty";
}

/// `Lean.Internal.getOptionOverrides`: `stdlib_flags.h`'s overrides, none outside stage 0.
pub fn get_option_overrides(_unit: Obj) -> Obj {
    lean_options_get_empty(Obj::boxed(0))
}
