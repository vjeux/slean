//! `Lean.Compiler.IR.LLVMBindings`' `@[extern]` declarations (`src/Lean/Compiler/IR/LLVMBindings.lean`,
//! Copyright Microsoft Corporation, Apache 2.0) as Lean builds them without LLVM (`-DLLVM=OFF`, as
//! Lean's releases and slean): every binding but `llvmInitializeTargetInfo` fails the assertion at
//! its line of `src/library/llvm.cpp` (Lean v4.36.0's). They are this crate's natives (`ports.txt`),
//! so Rust callers (slean-server's `EmitLLVM`, `llvm_bindings`) call them directly and a binary
//! without libLean needs no C stand-ins (spec 019 FR7).

/// `lean_always_assert(false && "...")` at `line` of `llvm.cpp`, as `-DLLVM=OFF` builds it.
fn unavailable(line: u32) -> ! {
    slean_rt::object::llvm_unavailable(line)
}

/// `Lean.LLVM.llvmInitializeTargetInfo`: nothing to initialize without LLVM.
pub fn initialize_target_info() {}

/// `Lean.LLVM.Value.getName`.
pub fn get_value_name2(_x0: usize, _x1: usize) -> lean_obj::LString {
    unavailable(1357)
}

/// `Lean.LLVM.createContext`.
pub fn create_context() -> usize {
    unavailable(246)
}

/// `Lean.LLVM.createModule`.
pub fn create_module(_x0: usize, _x1: &lean_obj::LString) -> usize {
    unavailable(258)
}

/// `Lean.LLVM.moduleToString`.
pub fn module_to_string(_x0: usize, _x1: usize) -> lean_obj::LString {
    unavailable(284)
}

/// `Lean.LLVM.writeBitcodeToFile`.
pub fn write_bitcode_to_file(_x0: usize, _x1: usize, _x2: &lean_obj::LString) {
    unavailable(271)
}

/// `Lean.LLVM.addFunction`.
pub fn add_function(_x0: usize, _x1: usize, _x2: &lean_obj::LString, _x3: usize) -> usize {
    unavailable(298)
}

/// `Lean.LLVM.getFirstFunction`.
pub fn get_first_function(_x0: usize, _x1: usize) -> usize {
    unavailable(1323)
}

/// `Lean.LLVM.getNextFunction`.
pub fn get_next_function(_x0: usize, _x1: usize) -> usize {
    unavailable(1334)
}

/// `Lean.LLVM.getNamedFunction`.
pub fn get_named_function(
    _x0: usize,
    _x1: usize,
    _x2: &lean_obj::LString,
) -> lean_types::Option<lean_types::Boxed<usize>> {
    unavailable(311)
}

/// `Lean.LLVM.addGlobal`.
pub fn add_global(_x0: usize, _x1: usize, _x2: &lean_obj::LString, _x3: usize) -> usize {
    unavailable(326)
}

/// `Lean.LLVM.getNamedGlobal`.
pub fn get_named_global(
    _x0: usize,
    _x1: usize,
    _x2: &lean_obj::LString,
) -> lean_types::Option<lean_types::Boxed<usize>> {
    unavailable(340)
}

/// `Lean.LLVM.getFirstGlobal`.
pub fn get_first_global(_x0: usize, _x1: usize) -> usize {
    unavailable(1301)
}

/// `Lean.LLVM.getNextGlobal`.
pub fn get_next_global(_x0: usize, _x1: usize) -> usize {
    unavailable(1312)
}

/// `Lean.LLVM.buildGlobalString`.
pub fn build_global_string(
    _x0: usize,
    _x1: usize,
    _x2: &lean_obj::LString,
    _x3: lean_obj::LString,
) -> usize {
    unavailable(355)
}

/// `Lean.LLVM.isDeclaration`.
pub fn is_declaration(_x0: usize, _x1: usize) -> bool {
    unavailable(1369)
}

/// `Lean.LLVM.setInitializer`.
pub fn set_initializer(_x0: usize, _x1: usize, _x2: usize) {
    unavailable(380)
}

/// `Lean.LLVM.functionType`.
pub fn function_type(
    _x0: usize,
    _x1: usize,
    _x2: &lean_obj::LArray<lean_types::Boxed<usize>>,
    _x3: bool,
) -> usize {
    unavailable(392)
}

/// `Lean.LLVM.voidType`.
pub fn void_type_in_context(_x0: usize) -> usize {
    unavailable(439)
}

/// `Lean.LLVM.intTypeInContext`.
pub fn int_type_in_context(_x0: usize, _x1: u64) -> usize {
    unavailable(419)
}

/// `Lean.LLVM.opaquePointerTypeInContext`.
pub fn opaque_pointer_type_in_context(_x0: usize, _x1: u64) -> usize {
    unavailable(409)
}

/// `Lean.LLVM.floatTypeInContext`.
pub fn float_type_in_context(_x0: usize) -> usize {
    unavailable(429)
}

/// `Lean.LLVM.doubleTypeInContext`.
pub fn double_type_in_context(_x0: usize) -> usize {
    unavailable(449)
}

/// `Lean.LLVM.pointerType`.
pub fn pointer_type(_x0: usize, _x1: usize) -> usize {
    unavailable(459)
}

/// `Lean.LLVM.arrayType`.
pub fn array_type(_x0: usize, _x1: usize, _x2: u64) -> usize {
    unavailable(470)
}

/// `Lean.LLVM.constArray`.
pub fn const_array(
    _x0: usize,
    _x1: usize,
    _x2: &lean_obj::LArray<lean_types::Boxed<usize>>,
) -> usize {
    unavailable(928)
}

/// `Lean.LLVM.constString`.
pub fn const_string(_x0: usize, _x1: &lean_obj::LString) -> usize {
    unavailable(945)
}

/// `Lean.LLVM.constPointerNull`.
pub fn const_pointer_null(_x0: usize, _x1: usize) -> usize {
    unavailable(960)
}

/// `Lean.LLVM.getUndef`.
pub fn get_undef(_x0: usize, _x1: usize) -> usize {
    unavailable(368)
}

/// `Lean.LLVM.createBuilderInContext`.
pub fn create_builder_in_context(_x0: usize) -> usize {
    unavailable(481)
}

/// `Lean.LLVM.appendBasicBlockInContext`.
pub fn append_basic_block_in_context(_x0: usize, _x1: usize, _x2: &lean_obj::LString) -> usize {
    unavailable(492)
}

/// `Lean.LLVM.countBasicBlocks`.
pub fn count_basic_blocks(_x0: usize, _x1: usize) -> u64 {
    unavailable(1395)
}

/// `Lean.LLVM.getEntryBasicBlock`.
pub fn get_entry_basic_block(_x0: usize, _x1: usize) -> usize {
    unavailable(1406)
}

/// `Lean.LLVM.getFirstInstruction`.
pub fn get_first_instruction(
    _x0: usize,
    _x1: usize,
) -> lean_types::Option<lean_types::Boxed<usize>> {
    unavailable(1418)
}

/// `Lean.LLVM.positionBuilderBefore`.
pub fn position_builder_before(_x0: usize, _x1: usize, _x2: usize) {
    unavailable(1435)
}

/// `Lean.LLVM.positionBuilderAtEnd`.
pub fn position_builder_at_end(_x1: lean_obj::Obj, _x2: usize, _x3: usize) {
    unavailable(505)
}

/// `Lean.LLVM.buildCall2`.
pub fn build_call2(
    _x0: usize,
    _x1: usize,
    _x2: usize,
    _x3: usize,
    _x4: &lean_obj::LArray<lean_types::Boxed<usize>>,
    _x5: lean_obj::LString,
) -> usize {
    unavailable(528)
}

/// `Lean.LLVM.setTailCall`.
pub fn set_tail_call(_x0: usize, _x1: usize, _x2: bool) {
    unavailable(996)
}

/// `Lean.LLVM.buildCondBr`.
pub fn build_cond_br(_x0: usize, _x1: usize, _x2: usize, _x3: usize, _x4: usize) -> usize {
    unavailable(547)
}

/// `Lean.LLVM.buildBr`.
pub fn build_br(_x0: usize, _x1: usize, _x2: usize) -> usize {
    unavailable(560)
}

/// `Lean.LLVM.buildAlloca`.
pub fn build_alloca(_x0: usize, _x1: usize, _x2: usize, _x3: lean_obj::LString) -> usize {
    unavailable(599)
}

/// `Lean.LLVM.buildLoad2`.
pub fn build_load2(
    _x0: usize,
    _x1: usize,
    _x2: usize,
    _x3: usize,
    _x4: lean_obj::LString,
) -> usize {
    unavailable(586)
}

/// `Lean.LLVM.buildStore`.
pub fn build_store(_x0: usize, _x1: usize, _x2: usize, _x3: usize) {
    unavailable(573)
}

/// `Lean.LLVM.buildRet`.
pub fn build_ret(_x0: usize, _x1: usize, _x2: usize) -> usize {
    unavailable(611)
}

/// `Lean.LLVM.buildUnreachable`.
pub fn build_unreachable(_x0: usize, _x1: usize) -> usize {
    unavailable(623)
}

/// `Lean.LLVM.buildGEP2`.
pub fn build_gep2(
    _x0: usize,
    _x1: usize,
    _x2: usize,
    _x3: usize,
    _x4: &lean_obj::LArray<lean_types::Boxed<usize>>,
    _x5: lean_obj::LString,
) -> usize {
    unavailable(658)
}

/// `Lean.LLVM.buildInBoundsGEP2`.
pub fn build_inbounds_gep2(
    _x0: usize,
    _x1: usize,
    _x2: usize,
    _x3: usize,
    _x4: &lean_obj::LArray<lean_types::Boxed<usize>>,
    _x5: lean_obj::LString,
) -> usize {
    unavailable(635)
}

/// `Lean.LLVM.buildSext`.
pub fn build_sext(_x0: usize, _x1: usize, _x2: usize, _x3: usize, _x4: lean_obj::LString) -> usize {
    unavailable(677)
}

/// `Lean.LLVM.buildZext`.
pub fn build_zext(_x0: usize, _x1: usize, _x2: usize, _x3: usize, _x4: lean_obj::LString) -> usize {
    unavailable(691)
}

/// `Lean.LLVM.buildSextOrTrunc`.
pub fn build_sext_or_trunc(
    _x0: usize,
    _x1: usize,
    _x2: usize,
    _x3: usize,
    _x4: lean_obj::LString,
) -> usize {
    unavailable(705)
}

/// `Lean.LLVM.buildSwitch`.
pub fn build_switch(_x0: usize, _x1: usize, _x2: usize, _x3: usize, _x4: u64) -> usize {
    unavailable(729)
}

/// `Lean.LLVM.buildPtrToInt`.
pub fn build_ptr_to_int(
    _x0: usize,
    _x1: usize,
    _x2: usize,
    _x3: usize,
    _x4: lean_obj::LString,
) -> usize {
    unavailable(743)
}

/// `Lean.LLVM.buildMul`.
pub fn build_mul(_x0: usize, _x1: usize, _x2: usize, _x3: usize, _x4: lean_obj::LString) -> usize {
    unavailable(760)
}

/// `Lean.LLVM.buildAdd`.
pub fn build_add(_x0: usize, _x1: usize, _x2: usize, _x3: usize, _x4: lean_obj::LString) -> usize {
    unavailable(776)
}

/// `Lean.LLVM.buildSub`.
pub fn build_sub(_x0: usize, _x1: usize, _x2: usize, _x3: usize, _x4: lean_obj::LString) -> usize {
    unavailable(792)
}

/// `Lean.LLVM.buildNot`.
pub fn build_not(_x0: usize, _x1: usize, _x2: usize, _x3: lean_obj::LString) -> usize {
    unavailable(808)
}

/// `Lean.LLVM.buildICmp`.
pub fn build_icmp(
    _x0: usize,
    _x1: usize,
    _x2: u64,
    _x3: usize,
    _x4: usize,
    _x5: lean_obj::LString,
) -> usize {
    unavailable(822)
}

/// `Lean.LLVM.addCase`.
pub fn add_case(_x0: usize, _x1: usize, _x2: usize, _x3: usize) {
    unavailable(838)
}

/// `Lean.LLVM.getInsertBlock`.
pub fn get_insert_block(_x1: lean_obj::Obj, _x2: usize) -> usize {
    unavailable(861)
}

/// `Lean.LLVM.clearInsertionPosition`.
pub fn clear_insertion_position(_x1: lean_obj::Obj, _x2: usize) {
    unavailable(516)
}

/// `Lean.LLVM.getBasicBlockParent`.
pub fn get_basic_block_parent(_x0: usize, _x1: usize) -> usize {
    unavailable(850)
}

/// `Lean.LLVM.typeOf`.
pub fn type_of(_x0: usize, _x1: usize) -> usize {
    unavailable(872)
}

/// `Lean.LLVM.constInt`.
pub fn const_int(_x0: usize, _x1: usize, _x2: u64, _x3: bool) -> usize {
    unavailable(916)
}

/// `Lean.LLVM.printModuletoString`.
pub fn print_module_to_string(_x0: usize, _x1: usize) -> lean_obj::LString {
    unavailable(883)
}

/// `Lean.LLVM.printModuletoFile`.
pub fn print_module_to_file(_x0: usize, _x1: usize, _x2: &lean_obj::LString) {
    unavailable(895)
}

/// `Lean.LLVM.countParams`.
pub fn count_params(_x0: usize, _x1: usize) -> u64 {
    unavailable(984)
}

/// `Lean.LLVM.getParam`.
pub fn get_param(_x0: usize, _x1: usize, _x2: u64) -> usize {
    unavailable(973)
}

/// `Lean.LLVM.createMemoryBufferWithContentsOfFile`.
pub fn create_memory_buffer_with_contents_of_file(_x0: usize, _x1: &lean_obj::LString) -> usize {
    unavailable(1008)
}

/// `Lean.LLVM.parseBitcode`.
pub fn parse_bitcode(_x0: usize, _x1: usize) -> usize {
    unavailable(1030)
}

/// `Lean.LLVM.linkModules`.
pub fn link_modules(_x0: usize, _x1: usize, _x2: usize) {
    unavailable(1052)
}

/// `Lean.LLVM.getDefaultTargetTriple`.
pub fn get_default_target_triple() -> lean_obj::LString {
    unavailable(1114)
}

/// `Lean.LLVM.getTargetFromTriple`.
pub fn get_target_from_triple(_x0: usize, _x1: &lean_obj::LString) -> usize {
    unavailable(1092)
}

/// `Lean.LLVM.createTargetMachine`.
pub fn create_target_machine(
    _x0: usize,
    _x1: usize,
    _x2: &lean_obj::LString,
    _x3: &lean_obj::LString,
    _x4: &lean_obj::LString,
) -> usize {
    unavailable(1071)
}

/// `Lean.LLVM.targetMachineEmitToFile`.
pub fn target_machine_emit_to_file(
    _x0: usize,
    _x1: usize,
    _x2: usize,
    _x3: &lean_obj::LString,
    _x4: u64,
) {
    unavailable(1129)
}

/// `Lean.LLVM.disposeTargetMachine`.
pub fn dispose_target_machine(_x0: usize, _x1: usize) {
    unavailable(1235)
}

/// `Lean.LLVM.disposeModule`.
pub fn dispose_module(_x0: usize, _x1: usize) {
    unavailable(1246)
}

/// `Lean.LLVM.verifyModule`.
pub fn verify_module(_x0: usize, _x1: usize) -> lean_types::Option<lean_obj::LString> {
    unavailable(1379)
}

/// `Lean.LLVM.createStringAttribute`.
pub fn create_string_attribute(
    _x0: usize,
    _x1: lean_obj::LString,
    _x2: lean_obj::LString,
) -> usize {
    unavailable(1279)
}

/// `Lean.LLVM.addAttributeAtIndex`.
pub fn add_attribute_at_index(_x0: usize, _x1: usize, _x2: u64, _x3: usize) {
    unavailable(1290)
}

/// `Lean.LLVM.setVisibility`.
pub fn set_visibility(_x0: usize, _x1: usize, _x2: u64) {
    unavailable(1257)
}

/// `Lean.LLVM.setDLLStorageClass`.
pub fn set_dll_storage_class(_x0: usize, _x1: usize, _x2: u64) {
    unavailable(1268)
}

/// `Lean.LLVM.setLinkage`.
pub fn set_linkage(_x0: usize, _x1: usize, _x2: u64) {
    unavailable(1346)
}

#[cfg(test)]
mod tests {
    use std::os::unix::process::ExitStatusExt as _;

    const CHILD: &str = "SLEAN_INTERNAL_LLVM_NATIVES_CHILD";

    /// Runs `test` of this module in a child process of the test binary with `CHILD=mode`.
    fn child(test: &str, mode: &str) -> std::process::Output {
        std::process::Command::new(std::env::current_exe().expect("the test binary"))
            .args([
                "--exact",
                &format!("compiler::ir::llvm_natives::tests::{test}"),
                "--nocapture",
                "--test-threads=1",
            ])
            .env(CHILD, mode)
            .output()
            .expect("the child runs")
    }

    /// The child's side: with `CHILD` set, call `createContext` (in Lean's shell if `shell`).
    fn call_create_context_in_child() {
        let Some(mode) = std::env::var_os(CHILD) else {
            return;
        };
        if mode == "shell" {
            slean_rt::object::set_shell_catches();
        }
        super::create_context();
        unreachable!("createContext returned");
    }

    /// `lean_always_assert`'s report at `createContext`'s line of the release's `llvm.cpp`.
    const REPORT: &str = concat!(
        "LEAN ASSERTION VIOLATION\nFile: /ho",
        "me/runner/work/lean4/lean4/src/library/llvm.cpp\nLine: 246\n",
        "false && (\"Please build a version of Lean4 with -DLLVM=ON to invoke \" ",
        "\"the LLVM backend function.\")\n",
    );

    /// spec 019 FR7: outside Lean's shell (a task, a compiled program), a binding fails as v4.36.0's
    /// release does: the assertion report, the C++ runtime's report of the uncaught
    /// `unreachable_reached`, and `SIGABRT` (exit 134 in a shell).
    #[test]
    fn a_binding_aborts_as_leans_release_does() {
        call_create_context_in_child();
        let out = child("a_binding_aborts_as_leans_release_does", "program");
        assert_eq!(
            out.status.signal(),
            Some(6),
            "SIGABRT, not {:?}",
            out.status
        );
        let expected = format!(
            "{REPORT}libc++abi: terminating due to uncaught exception of type \
             lean::unreachable_reached: 'unreachable' code was reached\n"
        );
        assert_eq!(String::from_utf8_lossy(&out.stderr), expected);
    }

    /// spec 019 FR7: on the thread of Lean's shell (`lean --run`, `lean --bc`), whose `catch` prints
    /// the exception: the assertion report, the exception's message, exit code 1.
    #[test]
    fn a_binding_in_leans_shell_exits_as_leans_release_does() {
        call_create_context_in_child();
        let out = child(
            "a_binding_in_leans_shell_exits_as_leans_release_does",
            "shell",
        );
        assert_eq!(
            out.status.code(),
            Some(1),
            "exit code 1, not {:?}",
            out.status
        );
        let expected = format!("{REPORT}'unreachable' code was reached\n");
        assert_eq!(String::from_utf8_lossy(&out.stderr), expected);
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    /// `Lean.LLVM.AttributeIndex.AttributeFunctionIndex`
    #[lean_obj::lean_export("Lean.LLVM.AttributeIndex.AttributeFunctionIndex")]
    pub fn c_l_lean_llvm_attributeindex_attributefunctionindex() -> u64 {
        18446744073709551615u64
    }
    /// `Lean.LLVM.AttributeIndex.AttributeReturnIndex`
    #[lean_obj::lean_export("Lean.LLVM.AttributeIndex.AttributeReturnIndex")]
    pub fn c_l_lean_llvm_attributeindex_attributereturnindex() -> u64 {
        0u64
    }
    /// `Lean.LLVM.CodegenFileType.AssemblyFile`
    #[lean_obj::lean_export("Lean.LLVM.CodegenFileType.AssemblyFile")]
    pub fn c_l_lean_llvm_codegenfiletype_assemblyfile() -> u64 {
        0u64
    }
    /// `Lean.LLVM.CodegenFileType.ObjectFile`
    #[lean_obj::lean_export("Lean.LLVM.CodegenFileType.ObjectFile")]
    pub fn c_l_lean_llvm_codegenfiletype_objectfile() -> u64 {
        1u64
    }
    /// `Lean.LLVM.IntPredicate.EQ`
    #[lean_obj::lean_export("Lean.LLVM.IntPredicate.EQ")]
    pub fn c_l_lean_llvm_intpredicate_eq() -> u64 {
        32u64
    }
    /// `Lean.LLVM.IntPredicate.NE`
    #[lean_obj::lean_export("Lean.LLVM.IntPredicate.NE")]
    pub fn c_l_lean_llvm_intpredicate_ne() -> u64 {
        33u64
    }
    /// `Lean.LLVM.IntPredicate.UGT`
    #[lean_obj::lean_export("Lean.LLVM.IntPredicate.UGT")]
    pub fn c_l_lean_llvm_intpredicate_ugt() -> u64 {
        34u64
    }
}
