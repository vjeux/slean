//! Port of `Lean.Compiler.FFI` (`src/Lean/Compiler/FFI.lean`): the C compiler and linker flags of
//! the toolchain. The flags themselves come from the runtime's externs; `getCFlags'`, a constant,
//! stays Lean's.

use lean_obj::{LArray, LString, Obj};
use lean_types::init::system::file_path::{FilePath, FilePathApi};

/// `p / a / b / …`, as an argument of the C compiler's.
fn below(p: FilePath, subs: &[&str]) -> String {
    let join = slean_init::system::init::system::file_path::join;
    let file = |sub: &&str| FilePath::mk(LString::new(sub));
    let p = subs.iter().map(file).fold(p, join);
    p.to_string().as_str().to_owned()
}

/// `Lean.Compiler.FFI.flagsStringToArray` (private): the space-separated flags, empty ones
/// dropped.
fn flags_string_to_array(s: &str) -> Vec<String> {
    s.split(' ')
        .filter(|f| !f.is_empty())
        .map(str::to_string)
        .collect()
}

fn to_larray(v: Vec<String>) -> LArray<LString> {
    LArray::from_vec(v.iter().map(|s| LString::new(s)).collect())
}

/// `Lean.Compiler.FFI.getCFlags`: `-I <sysroot>/include` and the extra flags.
#[lean_obj::lean_export("Lean.Compiler.FFI.getCFlags")]
pub fn get_c_flags(lean_sysroot: FilePath) -> LArray<LString> {
    let mut v = vec!["-I".to_string(), below(lean_sysroot, &["include"])];
    v.extend(
        crate::lean_globals::lean::compiler::ffi::GET_C_FLAGS_PRIME
            .get()
            .iter()
            .map(|s| s.as_str().to_string()),
    );
    to_larray(v)
}

/// `Lean.Compiler.FFI.getInternalCFlags`: the bundled C compiler's flags, `ROOT` replaced by the
/// sysroot.
#[lean_obj::lean_export("Lean.Compiler.FFI.getInternalCFlags", boxed)]
pub fn get_internal_c_flags(lean_sysroot: &FilePath) -> LArray<LString> {
    let root = lean_sysroot.to_string().as_str();
    let flags = lean_types::externs::lean::compiler::ffi::get_leanc_internal_flags(Obj::boxed(0));
    to_larray(
        flags_string_to_array(flags.as_str())
            .into_iter()
            .map(|f| f.replace("ROOT", root))
            .collect(),
    )
}

/// `Lean.Compiler.FFI.getLinkerFlags'`.
#[lean_obj::lean_export("Lean.Compiler.FFI.getLinkerFlags'", boxed)]
pub fn get_linker_flags_prime(link_static: bool) -> LArray<LString> {
    let flags = lean_types::externs::lean::compiler::ffi::get_builtin_linker_flags(link_static);
    to_larray(flags_string_to_array(flags.as_str()))
}

/// `Lean.Compiler.FFI.getLinkerFlags`: `-L <sysroot>/lib/lean` and the linker flags.
#[lean_obj::lean_export("Lean.Compiler.FFI.getLinkerFlags", boxed)]
pub fn get_linker_flags(lean_sysroot: FilePath, link_static: bool) -> LArray<LString> {
    let mut v = vec!["-L".to_string(), below(lean_sysroot, &["lib", "lean"])];
    let flags = lean_types::externs::lean::compiler::ffi::get_builtin_linker_flags(link_static);
    v.extend(flags_string_to_array(flags.as_str()));
    to_larray(v)
}

/// `Lean.Compiler.FFI.getInternalLinkerFlags`: the bundled linker's flags, `ROOT` replaced by the
/// sysroot.
#[lean_obj::lean_export("Lean.Compiler.FFI.getInternalLinkerFlags", boxed)]
pub fn get_internal_linker_flags(lean_sysroot: &FilePath) -> LArray<LString> {
    let root = lean_sysroot.to_string().as_str();
    let flags =
        lean_types::externs::lean::compiler::ffi::get_builtin_internal_linker_flags(Obj::boxed(0));
    to_larray(
        flags_string_to_array(flags.as_str())
            .into_iter()
            .map(|f| f.replace("ROOT", root))
            .collect(),
    )
}

/// `def getCFlags' : Array String := flagsStringToArray (getLeancExtraFlags ())` (own constant,
/// spec 002 FR16).
#[lean_obj::lean_export("Lean.Compiler.FFI.getCFlags'", module = "Lean.Compiler.FFI")]
pub fn get_c_flags_prime() -> LArray<LString> {
    let extra =
        lean_types::externs::lean::compiler::ffi::get_leanc_extra_flags(lean_obj::Obj::boxed(0));
    to_larray(flags_string_to_array(extra.as_str()))
}
