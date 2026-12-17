//! The LLVM backend's entry points for a binary that links libLean (Lean's `src/library/llvm.cpp`,
//! Copyright Microsoft Corporation, Apache 2.0): `initLLVM` and `emitLLVM` run the compiled
//! `Lean.Compiler.IR.EmitLLVM`. The bindings themselves (`lean_llvm_*`), as Lean builds them without
//! LLVM, are slean-compiler-ir's natives (`llvm_natives`), which report through
//! [`crate::object::llvm_unavailable`].

use crate::lean::*;

unsafe extern "C-unwind" {
    // Lean.Compiler.IR.EmitLLVM
    fn initialize_Lean_Compiler_IR_EmitLLVM(builtin: u8) -> lean_obj_res;
    fn lean_ir_emit_llvm(
        env: lean_obj_arg,
        mod_name: lean_obj_arg,
        filepath: lean_obj_arg,
    ) -> lean_obj_res;
}

/// `initLLVM : IO Unit`
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_init_llvm() -> lean_obj_res {
    // SAFETY: the compiled module initializer of Lean.Compiler.IR.EmitLLVM, called as Lean's
    // `initLLVM` calls it (not as a builtin initialization).
    unsafe { initialize_Lean_Compiler_IR_EmitLLVM(0) }
}

/// `emitLLVM (env : Environment) (modName : Name) (filepath : FilePath) : IO Unit`
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_emit_llvm(
    env: lean_obj_arg,
    mod_name: lean_obj_arg,
    filepath: lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: the caller's three owned arguments pass on to the compiled `emitLLVM`, which takes
    // them owned.
    unsafe { lean_ir_emit_llvm(env, mod_name, filepath) }
}
