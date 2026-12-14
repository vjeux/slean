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

/// C compiler flags for code including `lean.h`.
#[cfg(not(target_os = "macos"))]
pub const LEANC_EXTRA_CC_FLAGS: &str = "-fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC -fvisibility=hidden";
/// (macOS: the stock darwin_aarch64 toolchain's value, spec 035 FR7.)
#[cfg(target_os = "macos")]
pub const LEANC_EXTRA_CC_FLAGS: &str = "-fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fvisibility=hidden";

/// Flags for the C compiler bundled with the toolchain (`ROOT` is the toolchain directory).
pub const LEANC_INTERNAL_FLAGS: &str = "--sysroot ROOT -nostdinc -isystem ROOT/include/clang";

/// Linker flags for linking against Lean's static libraries.
#[cfg(not(target_os = "macos"))]
pub const LEANC_STATIC_LINKER_FLAGS: &str = slean_version::if_else_ge_4_36!({
    "-Wl,--start-group -lleancpp -lLean -Wl,--end-group -lStd \
     -Wl,--start-group -lInit -lleanrt -Wl,--end-group -lcadical -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic \
     -lLake -lLeanExport -Wl,--as-needed -lgmp -luv -lssl -lcrypto -lpthread -ldl -lrt -Wl,--no-as-needed \
     -Wl,--gc-sections -lm -ldl -pthread"
} else {
    slean_version::if_else_ge_4_35!({
        "-Wl,--start-group -lleancpp -lLean -Wl,--end-group -lStd \
         -Wl,--start-group -lInit -lleanrt -Wl,--end-group -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic \
         -lLake -lLeanExport -Wl,--as-needed -lgmp -luv -lssl -lcrypto -lpthread -ldl -lrt -Wl,--no-as-needed \
         -Wl,--gc-sections -lm -ldl -pthread"
    } else {
        "-Wl,--start-group -lleancpp -lLean -Wl,--end-group -lStd \
         -Wl,--start-group -lInit -lleanrt -Wl,--end-group -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic \
         -lLake -Wl,--as-needed -lgmp -luv -lssl -lcrypto -lpthread -ldl -lrt -Wl,--no-as-needed \
         -Wl,--gc-sections -lm -ldl -pthread"
    })
});
/// (macOS: the stock darwin_aarch64 toolchain's value, spec 035 FR7.)
#[cfg(target_os = "macos")]
pub const LEANC_STATIC_LINKER_FLAGS: &str = slean_version::if_else_ge_4_36!({
    "-lleancpp -lInit -lStd -lLean -lleanrt -lcadical -lc++ -lLake -lLeanExport -lgmp -luv -lssl -lcrypto -Wl,-dead_strip"
} else {
    slean_version::if_else_ge_4_35!({
        "-lleancpp -lInit -lStd -lLean -lleanrt -lc++ -lLake -lLeanExport -lgmp -luv -lssl -lcrypto -Wl,-dead_strip"
    } else {
        "-lleancpp -lInit -lStd -lLean -lleanrt -lc++ -lLake -lgmp -luv -lssl -lcrypto -Wl,-dead_strip"
    })
});

/// Linker flags for linking against Lean's shared libraries.
#[cfg(not(target_os = "macos"))]
pub const LEANC_SHARED_LINKER_FLAGS: &str = slean_version::if_else_ge_4_36!({
    "-lcadical -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic \
     -Wl,--as-needed -lLake_shared -Wl,--no-as-needed -Wl,-Bsymbolic -Wl,--as-needed -lgmp -luv -lssl \
     -lcrypto -lpthread -ldl -lrt -Wl,--no-as-needed -Wl,--gc-sections -lm -ldl -pthread"
} else {
    "-Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic \
     -Wl,--as-needed -lLake_shared -Wl,--no-as-needed -Wl,-Bsymbolic -Wl,--as-needed -lgmp -luv -lssl \
     -lcrypto -lpthread -ldl -lrt -Wl,--no-as-needed -Wl,--gc-sections -lm -ldl -pthread"
});
/// (macOS: the stock darwin_aarch64 toolchain's value, spec 035 FR7.)
#[cfg(target_os = "macos")]
pub const LEANC_SHARED_LINKER_FLAGS: &str = slean_version::if_else_ge_4_36!({
    "-lcadical -lc++ -lLake_shared -Wl,-undefined,dynamic_lookup -Wl,-no_fixup_chains -lgmp -luv -lssl -lcrypto -Wl,-dead_strip"
} else {
    "-lc++ -lLake_shared -Wl,-undefined,dynamic_lookup -Wl,-no_fixup_chains -lgmp -luv -lssl -lcrypto -Wl,-dead_strip"
});

/// Flags for the linker bundled with the toolchain.
#[cfg(not(target_os = "macos"))]
pub const LEANC_INTERNAL_LINKER_FLAGS: &str = "--sysroot ROOT -L ROOT/lib -L ROOT/lib/glibc -lc -lc_nonshared \
     -Wl,--as-needed -l:ld.so -Wl,--no-as-needed -lpthread_nonshared -Wl,--as-needed -Wl,-Bstatic -lgmp \
     -lunwind -luv -lssl -lcrypto -Wl,-Bdynamic -Wl,--no-as-needed -fuse-ld=lld";
/// (macOS: the stock darwin_aarch64 toolchain's value, spec 035 FR7.)
#[cfg(target_os = "macos")]
pub const LEANC_INTERNAL_LINKER_FLAGS: &str =
    "--sysroot ROOT -L ROOT/lib -L ROOT/lib/libc -fuse-ld=lld";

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
