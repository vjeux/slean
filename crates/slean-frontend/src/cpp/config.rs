//! Build-configuration constants that Lean v4.36.0 implements in C++ from CMake-substituted
//! files: `src/util/ffi.cpp` (C compiler and linker flags of the toolchain, used by Lake and
//! `Lean.Compiler.FFI`) and `src/util/options.cpp` with `src/stdlib_flags.h` (default verbosity,
//! option overrides). The values are those of the official v4.36.0 release, read from it with
//! `Lean.Compiler.FFI.getCFlags'` and friends and from the disassembly of its libleanshared,
//! not those of the local Lean build slean links against. Lean only splits these strings at
//! spaces (`flagsStringToArray`), so they are written with single spaces.

use slean_rt::lean::*;

fn mk_string(s: &str) -> *mut lean_object {
    // SAFETY: `s` is valid UTF-8 without NUL bytes.
    unsafe { lean_mk_string_from_bytes(s.as_ptr() as *const std::ffi::c_char, s.len()) }
}

/// C compiler flags for code including `lean.h`.
pub const LEANC_EXTRA_CC_FLAGS: &str = "-fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC -fvisibility=hidden";

/// Flags for the C compiler bundled with the toolchain (`ROOT` is the toolchain directory).
pub const LEANC_INTERNAL_FLAGS: &str = "--sysroot ROOT -nostdinc -isystem ROOT/include/clang";

/// Linker flags for linking against Lean's static libraries.
pub const LEANC_STATIC_LINKER_FLAGS: &str = "-Wl,--start-group -lleancpp -lLean -Wl,--end-group -lStd \
     -Wl,--start-group -lInit -lleanrt -Wl,--end-group -lcadical -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic \
     -lLake -lLeanExport -Wl,--as-needed -lgmp -luv -lssl -lcrypto -lpthread -ldl -lrt -Wl,--no-as-needed \
     -Wl,--gc-sections -lm -ldl -pthread";

/// Linker flags for linking against Lean's shared libraries.
pub const LEANC_SHARED_LINKER_FLAGS: &str = "-lcadical -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic \
     -Wl,--as-needed -lLake_shared -Wl,--no-as-needed -Wl,-Bsymbolic -Wl,--as-needed -lgmp -luv -lssl \
     -lcrypto -lpthread -ldl -lrt -Wl,--no-as-needed -Wl,--gc-sections -lm -ldl -pthread";

/// Flags for the linker bundled with the toolchain.
pub const LEANC_INTERNAL_LINKER_FLAGS: &str = "--sysroot ROOT -L ROOT/lib -L ROOT/lib/glibc -lc -lc_nonshared \
     -Wl,--as-needed -l:ld.so -Wl,--no-as-needed -lpthread_nonshared -Wl,--as-needed -Wl,-Bstatic -lgmp \
     -lunwind -luv -lssl -lcrypto -Wl,-Bdynamic -Wl,--no-as-needed -fuse-ld=lld";

/// `Lean.Compiler.FFI.getLeancExtraFlags`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_get_leanc_extra_flags(_unit: *mut lean_object) -> *mut lean_object {
    mk_string(LEANC_EXTRA_CC_FLAGS)
}

/// `Lean.Compiler.FFI.getLeancInternalFlags`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_get_leanc_internal_flags(_unit: *mut lean_object) -> *mut lean_object {
    mk_string(LEANC_INTERNAL_FLAGS)
}

/// `Lean.Compiler.FFI.getBuiltinLinkerFlags`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_get_linker_flags(link_static: u8) -> *mut lean_object {
    mk_string(if link_static != 0 {
        LEANC_STATIC_LINKER_FLAGS
    } else {
        LEANC_SHARED_LINKER_FLAGS
    })
}

/// `Lean.Compiler.FFI.getBuiltinInternalLinkerFlags`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_get_internal_linker_flags(_unit: *mut lean_object) -> *mut lean_object {
    mk_string(LEANC_INTERNAL_LINKER_FLAGS)
}

/// `Lean.Internal.getDefaultVerbose`: `LEAN_DEFAULT_VERBOSE`, true in the release.
#[unsafe(no_mangle)]
pub extern "C" fn lean_internal_get_default_verbose(_unit: *mut lean_object) -> u8 {
    1
}

unsafe extern "C-unwind" {
    /// `Lean.Options.empty`'s export (`src/Lean/Data/Options.lean`).
    fn lean_options_get_empty(unit: *mut lean_object) -> *mut lean_object;
}

/// `Lean.Internal.getOptionOverrides`: `stdlib_flags.h`'s overrides, none outside stage 0.
#[unsafe(no_mangle)]
pub extern "C" fn lean_internal_get_option_overrides(_unit: *mut lean_object) -> *mut lean_object {
    unsafe { lean_options_get_empty(lean_box(0)) }
}
