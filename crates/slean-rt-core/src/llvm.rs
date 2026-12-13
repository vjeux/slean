//! The LLVM backend's bindings as Lean builds them without LLVM (`-DLLVM=OFF`, as Lean's releases
//! and slean): every binding but `lean_llvm_initialize_target_info` fails an assertion. Ported
//! from Lean v4.36.0's `src/library/llvm.cpp` (Copyright Microsoft Corporation, Apache 2.0).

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

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_llvm_initialize_target_info() -> lean_obj_res {
    lean_box(0)
}

/// `lean_always_assert(false && "...")`: the assertion report, then `lean_unreachable()`'s
/// exception as the `lean` executable reports it, and exit code 1.
fn llvm_unavailable() -> ! {
    crate::object::raw_stderr(
        b"LEAN ASSERTION VIOLATION\nFile: src/library/llvm.cpp\nLine: 0\nfalse && (\"Please build a version of Lean4 with -DLLVM=ON to invoke \" \"the LLVM backend function.\")\n'unreachable' code was reached\n",
    );
    std::process::exit(1)
}

macro_rules! unavailable {
    ($($name:ident),* $(,)?) => {$(
        #[unsafe(no_mangle)]
        pub extern "C-unwind" fn $name() -> ! { llvm_unavailable() }
    )*};
}

unavailable! {
    lean_llvm_add_attribute_at_index, lean_llvm_add_case, lean_llvm_add_function,
    lean_llvm_add_global, lean_llvm_append_basic_block_in_context, lean_llvm_array_type,
    lean_llvm_build_add, lean_llvm_build_alloca, lean_llvm_build_br, lean_llvm_build_call2,
    lean_llvm_build_cond_br, lean_llvm_build_gep2, lean_llvm_build_global_string,
    lean_llvm_build_icmp, lean_llvm_build_inbounds_gep2, lean_llvm_build_load2,
    lean_llvm_build_mul, lean_llvm_build_not, lean_llvm_build_ptr_to_int, lean_llvm_build_ret,
    lean_llvm_build_sext, lean_llvm_build_sext_or_trunc, lean_llvm_build_store,
    lean_llvm_build_sub, lean_llvm_build_switch, lean_llvm_build_unreachable,
    lean_llvm_build_zext, lean_llvm_clear_insertion_position, lean_llvm_const_array,
    lean_llvm_const_int, lean_llvm_const_pointer_null, lean_llvm_const_string,
    lean_llvm_count_basic_blocks, lean_llvm_create_builder_in_context, lean_llvm_create_context,
    lean_llvm_create_memory_buffer_with_contents_of_file,
    lean_llvm_create_module, lean_llvm_create_pass_manager,
    lean_llvm_create_pass_manager_builder, lean_llvm_create_string_attribute,
    lean_llvm_create_target_machine, lean_llvm_dispose_module, lean_llvm_dispose_pass_manager,
    lean_llvm_dispose_pass_manager_builder, lean_llvm_dispose_target_machine,
    lean_llvm_double_type_in_context, lean_llvm_float_type_in_context, lean_llvm_function_type,
    lean_llvm_get_basic_block_parent, lean_llvm_get_default_target_triple,
    lean_llvm_get_entry_basic_block, lean_llvm_get_first_function, lean_llvm_get_first_global,
    lean_llvm_get_first_instruction, lean_llvm_get_insert_block, lean_llvm_get_named_function,
    lean_llvm_get_named_global, lean_llvm_get_next_function, lean_llvm_get_next_global,
    lean_llvm_get_target_from_triple, lean_llvm_get_undef, lean_llvm_get_value_name2,
    lean_llvm_int_type_in_context, lean_llvm_link_modules, lean_llvm_module_to_string,
    lean_llvm_opaque_pointer_type_in_context, lean_llvm_parse_bitcode,
    lean_llvm_pass_manager_builder_populate_module_pass_manager,
    lean_llvm_pass_manager_builder_set_opt_level, lean_llvm_pointer_type,
    lean_llvm_position_builder_at_end, lean_llvm_position_builder_before,
    lean_llvm_print_module_to_file, lean_llvm_print_module_to_string, lean_llvm_run_pass_manager,
    lean_llvm_set_dll_storage_class, lean_llvm_set_initializer, lean_llvm_set_linkage,
    lean_llvm_set_tail_call, lean_llvm_set_visibility, lean_llvm_target_machine_emit_to_file,
    lean_llvm_type_of, lean_llvm_verify_module, lean_llvm_void_type_in_context,
    lean_llvm_write_bitcode_to_file, llvm_count_params, llvm_get_param, llvm_is_declaration,
}
