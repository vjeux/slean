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
#[lean_obj::lean_export(
    "Lean.LLVM.llvmInitializeTargetInfo",
    symbol = "lean_llvm_initialize_target_info",
    world,
    boxed
)]
pub fn initialize_target_info() {}

/// `Lean.LLVM.Value.getName`.
#[lean_obj::lean_export(
    "Lean.LLVM.Value.getName",
    symbol = "lean_llvm_get_value_name2",
    world,
    boxed
)]
pub fn get_value_name2(_x0: usize, _x1: usize) -> lean_obj::LString {
    unavailable(1357)
}

/// `Lean.LLVM.createContext`.
#[lean_obj::lean_export(
    "Lean.LLVM.createContext",
    symbol = "lean_llvm_create_context",
    world,
    boxed
)]
pub fn create_context() -> usize {
    unavailable(246)
}

/// `Lean.LLVM.createModule`.
#[lean_obj::lean_export(
    "Lean.LLVM.createModule",
    symbol = "lean_llvm_create_module",
    world,
    boxed
)]
pub fn create_module(_x0: usize, _x1: &lean_obj::LString) -> usize {
    unavailable(258)
}

/// `Lean.LLVM.moduleToString`.
#[lean_obj::lean_export(
    "Lean.LLVM.moduleToString",
    symbol = "lean_llvm_module_to_string",
    world,
    boxed
)]
pub fn module_to_string(_x0: usize, _x1: usize) -> lean_obj::LString {
    unavailable(284)
}

/// `Lean.LLVM.writeBitcodeToFile`.
#[lean_obj::lean_export(
    "Lean.LLVM.writeBitcodeToFile",
    symbol = "lean_llvm_write_bitcode_to_file",
    world,
    boxed
)]
pub fn write_bitcode_to_file(_x0: usize, _x1: usize, _x2: &lean_obj::LString) {
    unavailable(271)
}

/// `Lean.LLVM.addFunction`.
#[lean_obj::lean_export(
    "Lean.LLVM.addFunction",
    symbol = "lean_llvm_add_function",
    world,
    boxed
)]
pub fn add_function(_x0: usize, _x1: usize, _x2: &lean_obj::LString, _x3: usize) -> usize {
    unavailable(298)
}

/// `Lean.LLVM.getFirstFunction`.
#[lean_obj::lean_export(
    "Lean.LLVM.getFirstFunction",
    symbol = "lean_llvm_get_first_function",
    world,
    boxed
)]
pub fn get_first_function(_x0: usize, _x1: usize) -> usize {
    unavailable(1323)
}

/// `Lean.LLVM.getNextFunction`.
#[lean_obj::lean_export(
    "Lean.LLVM.getNextFunction",
    symbol = "lean_llvm_get_next_function",
    world,
    boxed
)]
pub fn get_next_function(_x0: usize, _x1: usize) -> usize {
    unavailable(1334)
}

/// `Lean.LLVM.getNamedFunction`.
#[lean_obj::lean_export(
    "Lean.LLVM.getNamedFunction",
    symbol = "lean_llvm_get_named_function",
    world,
    boxed
)]
pub fn get_named_function(
    _x0: usize,
    _x1: usize,
    _x2: &lean_obj::LString,
) -> lean_types::Option<lean_types::Boxed<usize>> {
    unavailable(311)
}

/// `Lean.LLVM.addGlobal`.
#[lean_obj::lean_export("Lean.LLVM.addGlobal", symbol = "lean_llvm_add_global", world, boxed)]
pub fn add_global(_x0: usize, _x1: usize, _x2: &lean_obj::LString, _x3: usize) -> usize {
    unavailable(326)
}

/// `Lean.LLVM.getNamedGlobal`.
#[lean_obj::lean_export(
    "Lean.LLVM.getNamedGlobal",
    symbol = "lean_llvm_get_named_global",
    world,
    boxed
)]
pub fn get_named_global(
    _x0: usize,
    _x1: usize,
    _x2: &lean_obj::LString,
) -> lean_types::Option<lean_types::Boxed<usize>> {
    unavailable(340)
}

/// `Lean.LLVM.getFirstGlobal`.
#[lean_obj::lean_export(
    "Lean.LLVM.getFirstGlobal",
    symbol = "lean_llvm_get_first_global",
    world,
    boxed
)]
pub fn get_first_global(_x0: usize, _x1: usize) -> usize {
    unavailable(1301)
}

/// `Lean.LLVM.getNextGlobal`.
#[lean_obj::lean_export(
    "Lean.LLVM.getNextGlobal",
    symbol = "lean_llvm_get_next_global",
    world,
    boxed
)]
pub fn get_next_global(_x0: usize, _x1: usize) -> usize {
    unavailable(1312)
}

/// `Lean.LLVM.buildGlobalString`.
#[lean_obj::lean_export(
    "Lean.LLVM.buildGlobalString",
    symbol = "lean_llvm_build_global_string",
    world,
    boxed
)]
pub fn build_global_string(
    _x0: usize,
    _x1: usize,
    _x2: &lean_obj::LString,
    _x3: lean_obj::LString,
) -> usize {
    unavailable(355)
}

/// `Lean.LLVM.isDeclaration`.
#[lean_obj::lean_export(
    "Lean.LLVM.isDeclaration",
    symbol = "llvm_is_declaration",
    world,
    boxed
)]
pub fn is_declaration(_x0: usize, _x1: usize) -> bool {
    unavailable(1369)
}

/// `Lean.LLVM.setInitializer`.
#[lean_obj::lean_export(
    "Lean.LLVM.setInitializer",
    symbol = "lean_llvm_set_initializer",
    world,
    boxed
)]
pub fn set_initializer(_x0: usize, _x1: usize, _x2: usize) {
    unavailable(380)
}

/// `Lean.LLVM.functionType`.
#[lean_obj::lean_export(
    "Lean.LLVM.functionType",
    symbol = "lean_llvm_function_type",
    world,
    boxed
)]
pub fn function_type(
    _x0: usize,
    _x1: usize,
    _x2: &lean_obj::LArray<lean_types::Boxed<usize>>,
    _x3: bool,
) -> usize {
    unavailable(392)
}

/// `Lean.LLVM.voidType`.
#[lean_obj::lean_export(
    "Lean.LLVM.voidType",
    symbol = "lean_llvm_void_type_in_context",
    world,
    boxed
)]
pub fn void_type_in_context(_x0: usize) -> usize {
    unavailable(439)
}

/// `Lean.LLVM.intTypeInContext`.
#[lean_obj::lean_export(
    "Lean.LLVM.intTypeInContext",
    symbol = "lean_llvm_int_type_in_context",
    world,
    boxed
)]
pub fn int_type_in_context(_x0: usize, _x1: u64) -> usize {
    unavailable(419)
}

/// `Lean.LLVM.opaquePointerTypeInContext`.
#[lean_obj::lean_export(
    "Lean.LLVM.opaquePointerTypeInContext",
    symbol = "lean_llvm_opaque_pointer_type_in_context",
    world,
    boxed
)]
pub fn opaque_pointer_type_in_context(_x0: usize, _x1: u64) -> usize {
    unavailable(409)
}

/// `Lean.LLVM.floatTypeInContext`.
#[lean_obj::lean_export(
    "Lean.LLVM.floatTypeInContext",
    symbol = "lean_llvm_float_type_in_context",
    world,
    boxed
)]
pub fn float_type_in_context(_x0: usize) -> usize {
    unavailable(429)
}

/// `Lean.LLVM.doubleTypeInContext`.
#[lean_obj::lean_export(
    "Lean.LLVM.doubleTypeInContext",
    symbol = "lean_llvm_double_type_in_context",
    world,
    boxed
)]
pub fn double_type_in_context(_x0: usize) -> usize {
    unavailable(449)
}

/// `Lean.LLVM.pointerType`.
#[lean_obj::lean_export(
    "Lean.LLVM.pointerType",
    symbol = "lean_llvm_pointer_type",
    world,
    boxed
)]
pub fn pointer_type(_x0: usize, _x1: usize) -> usize {
    unavailable(459)
}

/// `Lean.LLVM.arrayType`.
#[lean_obj::lean_export("Lean.LLVM.arrayType", symbol = "lean_llvm_array_type", world, boxed)]
pub fn array_type(_x0: usize, _x1: usize, _x2: u64) -> usize {
    unavailable(470)
}

/// `Lean.LLVM.constArray`.
#[lean_obj::lean_export("Lean.LLVM.constArray", symbol = "lean_llvm_const_array", world, boxed)]
pub fn const_array(
    _x0: usize,
    _x1: usize,
    _x2: &lean_obj::LArray<lean_types::Boxed<usize>>,
) -> usize {
    unavailable(928)
}

/// `Lean.LLVM.constString`.
#[lean_obj::lean_export(
    "Lean.LLVM.constString",
    symbol = "lean_llvm_const_string",
    world,
    boxed
)]
pub fn const_string(_x0: usize, _x1: &lean_obj::LString) -> usize {
    unavailable(945)
}

/// `Lean.LLVM.constPointerNull`.
#[lean_obj::lean_export(
    "Lean.LLVM.constPointerNull",
    symbol = "lean_llvm_const_pointer_null",
    world,
    boxed
)]
pub fn const_pointer_null(_x0: usize, _x1: usize) -> usize {
    unavailable(960)
}

/// `Lean.LLVM.getUndef`.
#[lean_obj::lean_export("Lean.LLVM.getUndef", symbol = "lean_llvm_get_undef", world, boxed)]
pub fn get_undef(_x0: usize, _x1: usize) -> usize {
    unavailable(368)
}

/// `Lean.LLVM.createBuilderInContext`.
#[lean_obj::lean_export(
    "Lean.LLVM.createBuilderInContext",
    symbol = "lean_llvm_create_builder_in_context",
    world,
    boxed
)]
pub fn create_builder_in_context(_x0: usize) -> usize {
    unavailable(481)
}

/// `Lean.LLVM.appendBasicBlockInContext`.
#[lean_obj::lean_export(
    "Lean.LLVM.appendBasicBlockInContext",
    symbol = "lean_llvm_append_basic_block_in_context",
    world,
    boxed
)]
pub fn append_basic_block_in_context(_x0: usize, _x1: usize, _x2: &lean_obj::LString) -> usize {
    unavailable(492)
}

/// `Lean.LLVM.countBasicBlocks`.
#[lean_obj::lean_export(
    "Lean.LLVM.countBasicBlocks",
    symbol = "lean_llvm_count_basic_blocks",
    world,
    boxed
)]
pub fn count_basic_blocks(_x0: usize, _x1: usize) -> u64 {
    unavailable(1395)
}

/// `Lean.LLVM.getEntryBasicBlock`.
#[lean_obj::lean_export(
    "Lean.LLVM.getEntryBasicBlock",
    symbol = "lean_llvm_get_entry_basic_block",
    world,
    boxed
)]
pub fn get_entry_basic_block(_x0: usize, _x1: usize) -> usize {
    unavailable(1406)
}

/// `Lean.LLVM.getFirstInstruction`.
#[lean_obj::lean_export(
    "Lean.LLVM.getFirstInstruction",
    symbol = "lean_llvm_get_first_instruction",
    world,
    boxed
)]
pub fn get_first_instruction(
    _x0: usize,
    _x1: usize,
) -> lean_types::Option<lean_types::Boxed<usize>> {
    unavailable(1418)
}

/// `Lean.LLVM.positionBuilderBefore`.
#[lean_obj::lean_export(
    "Lean.LLVM.positionBuilderBefore",
    symbol = "lean_llvm_position_builder_before",
    world,
    boxed
)]
pub fn position_builder_before(_x0: usize, _x1: usize, _x2: usize) {
    unavailable(1435)
}

/// `Lean.LLVM.positionBuilderAtEnd`.
#[lean_obj::lean_export("Lean.LLVM.positionBuilderAtEnd", symbol = "lean_llvm_position_builder_at_end", erased = [0], world, boxed)]
pub fn position_builder_at_end(_x1: lean_obj::Obj, _x2: usize, _x3: usize) {
    unavailable(505)
}

/// `Lean.LLVM.buildCall2`.
#[lean_obj::lean_export("Lean.LLVM.buildCall2", symbol = "lean_llvm_build_call2", world, boxed)]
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
#[lean_obj::lean_export(
    "Lean.LLVM.setTailCall",
    symbol = "lean_llvm_set_tail_call",
    world,
    boxed
)]
pub fn set_tail_call(_x0: usize, _x1: usize, _x2: bool) {
    unavailable(996)
}

/// `Lean.LLVM.buildCondBr`.
#[lean_obj::lean_export(
    "Lean.LLVM.buildCondBr",
    symbol = "lean_llvm_build_cond_br",
    world,
    boxed
)]
pub fn build_cond_br(_x0: usize, _x1: usize, _x2: usize, _x3: usize, _x4: usize) -> usize {
    unavailable(547)
}

/// `Lean.LLVM.buildBr`.
#[lean_obj::lean_export("Lean.LLVM.buildBr", symbol = "lean_llvm_build_br", world, boxed)]
pub fn build_br(_x0: usize, _x1: usize, _x2: usize) -> usize {
    unavailable(560)
}

/// `Lean.LLVM.buildAlloca`.
#[lean_obj::lean_export(
    "Lean.LLVM.buildAlloca",
    symbol = "lean_llvm_build_alloca",
    world,
    boxed
)]
pub fn build_alloca(_x0: usize, _x1: usize, _x2: usize, _x3: lean_obj::LString) -> usize {
    unavailable(599)
}

/// `Lean.LLVM.buildLoad2`.
#[lean_obj::lean_export("Lean.LLVM.buildLoad2", symbol = "lean_llvm_build_load2", world, boxed)]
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
#[lean_obj::lean_export("Lean.LLVM.buildStore", symbol = "lean_llvm_build_store", world, boxed)]
pub fn build_store(_x0: usize, _x1: usize, _x2: usize, _x3: usize) {
    unavailable(573)
}

/// `Lean.LLVM.buildRet`.
#[lean_obj::lean_export("Lean.LLVM.buildRet", symbol = "lean_llvm_build_ret", world, boxed)]
pub fn build_ret(_x0: usize, _x1: usize, _x2: usize) -> usize {
    unavailable(611)
}

/// `Lean.LLVM.buildUnreachable`.
#[lean_obj::lean_export(
    "Lean.LLVM.buildUnreachable",
    symbol = "lean_llvm_build_unreachable",
    world,
    boxed
)]
pub fn build_unreachable(_x0: usize, _x1: usize) -> usize {
    unavailable(623)
}

/// `Lean.LLVM.buildGEP2`.
#[lean_obj::lean_export("Lean.LLVM.buildGEP2", symbol = "lean_llvm_build_gep2", world, boxed)]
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
#[lean_obj::lean_export(
    "Lean.LLVM.buildInBoundsGEP2",
    symbol = "lean_llvm_build_inbounds_gep2",
    world,
    boxed
)]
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
#[lean_obj::lean_export("Lean.LLVM.buildSext", symbol = "lean_llvm_build_sext", world, boxed)]
pub fn build_sext(_x0: usize, _x1: usize, _x2: usize, _x3: usize, _x4: lean_obj::LString) -> usize {
    unavailable(677)
}

/// `Lean.LLVM.buildZext`.
#[lean_obj::lean_export("Lean.LLVM.buildZext", symbol = "lean_llvm_build_zext", world, boxed)]
pub fn build_zext(_x0: usize, _x1: usize, _x2: usize, _x3: usize, _x4: lean_obj::LString) -> usize {
    unavailable(691)
}

/// `Lean.LLVM.buildSextOrTrunc`.
#[lean_obj::lean_export(
    "Lean.LLVM.buildSextOrTrunc",
    symbol = "lean_llvm_build_sext_or_trunc",
    world,
    boxed
)]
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
#[lean_obj::lean_export(
    "Lean.LLVM.buildSwitch",
    symbol = "lean_llvm_build_switch",
    world,
    boxed
)]
pub fn build_switch(_x0: usize, _x1: usize, _x2: usize, _x3: usize, _x4: u64) -> usize {
    unavailable(729)
}

/// `Lean.LLVM.buildPtrToInt`.
#[lean_obj::lean_export(
    "Lean.LLVM.buildPtrToInt",
    symbol = "lean_llvm_build_ptr_to_int",
    world,
    boxed
)]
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
#[lean_obj::lean_export("Lean.LLVM.buildMul", symbol = "lean_llvm_build_mul", world, boxed)]
pub fn build_mul(_x0: usize, _x1: usize, _x2: usize, _x3: usize, _x4: lean_obj::LString) -> usize {
    unavailable(760)
}

/// `Lean.LLVM.buildAdd`.
#[lean_obj::lean_export("Lean.LLVM.buildAdd", symbol = "lean_llvm_build_add", world, boxed)]
pub fn build_add(_x0: usize, _x1: usize, _x2: usize, _x3: usize, _x4: lean_obj::LString) -> usize {
    unavailable(776)
}

/// `Lean.LLVM.buildSub`.
#[lean_obj::lean_export("Lean.LLVM.buildSub", symbol = "lean_llvm_build_sub", world, boxed)]
pub fn build_sub(_x0: usize, _x1: usize, _x2: usize, _x3: usize, _x4: lean_obj::LString) -> usize {
    unavailable(792)
}

/// `Lean.LLVM.buildNot`.
#[lean_obj::lean_export("Lean.LLVM.buildNot", symbol = "lean_llvm_build_not", world, boxed)]
pub fn build_not(_x0: usize, _x1: usize, _x2: usize, _x3: lean_obj::LString) -> usize {
    unavailable(808)
}

/// `Lean.LLVM.buildICmp`.
#[lean_obj::lean_export("Lean.LLVM.buildICmp", symbol = "lean_llvm_build_icmp", world, boxed)]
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
#[lean_obj::lean_export("Lean.LLVM.addCase", symbol = "lean_llvm_add_case", world, boxed)]
pub fn add_case(_x0: usize, _x1: usize, _x2: usize, _x3: usize) {
    unavailable(838)
}

/// `Lean.LLVM.getInsertBlock`.
#[lean_obj::lean_export("Lean.LLVM.getInsertBlock", symbol = "lean_llvm_get_insert_block", erased = [0], world, boxed)]
pub fn get_insert_block(_x1: lean_obj::Obj, _x2: usize) -> usize {
    unavailable(861)
}

/// `Lean.LLVM.clearInsertionPosition`.
#[lean_obj::lean_export("Lean.LLVM.clearInsertionPosition", symbol = "lean_llvm_clear_insertion_position", erased = [0], world, boxed)]
pub fn clear_insertion_position(_x1: lean_obj::Obj, _x2: usize) {
    unavailable(516)
}

/// `Lean.LLVM.getBasicBlockParent`.
#[lean_obj::lean_export(
    "Lean.LLVM.getBasicBlockParent",
    symbol = "lean_llvm_get_basic_block_parent",
    world,
    boxed
)]
pub fn get_basic_block_parent(_x0: usize, _x1: usize) -> usize {
    unavailable(850)
}

/// `Lean.LLVM.typeOf`.
#[lean_obj::lean_export("Lean.LLVM.typeOf", symbol = "lean_llvm_type_of", world, boxed)]
pub fn type_of(_x0: usize, _x1: usize) -> usize {
    unavailable(872)
}

/// `Lean.LLVM.constInt`.
#[lean_obj::lean_export("Lean.LLVM.constInt", symbol = "lean_llvm_const_int", world, boxed)]
pub fn const_int(_x0: usize, _x1: usize, _x2: u64, _x3: bool) -> usize {
    unavailable(916)
}

/// `Lean.LLVM.printModuletoString`.
#[lean_obj::lean_export(
    "Lean.LLVM.printModuletoString",
    symbol = "lean_llvm_print_module_to_string",
    world,
    boxed
)]
pub fn print_module_to_string(_x0: usize, _x1: usize) -> lean_obj::LString {
    unavailable(883)
}

/// `Lean.LLVM.printModuletoFile`.
#[lean_obj::lean_export(
    "Lean.LLVM.printModuletoFile",
    symbol = "lean_llvm_print_module_to_file",
    world,
    boxed
)]
pub fn print_module_to_file(_x0: usize, _x1: usize, _x2: &lean_obj::LString) {
    unavailable(895)
}

/// `Lean.LLVM.countParams`.
#[lean_obj::lean_export("Lean.LLVM.countParams", symbol = "llvm_count_params", world, boxed)]
pub fn count_params(_x0: usize, _x1: usize) -> u64 {
    unavailable(984)
}

/// `Lean.LLVM.getParam`.
#[lean_obj::lean_export("Lean.LLVM.getParam", symbol = "llvm_get_param", world, boxed)]
pub fn get_param(_x0: usize, _x1: usize, _x2: u64) -> usize {
    unavailable(973)
}

/// `Lean.LLVM.createMemoryBufferWithContentsOfFile`.
#[lean_obj::lean_export(
    "Lean.LLVM.createMemoryBufferWithContentsOfFile",
    symbol = "lean_llvm_create_memory_buffer_with_contents_of_file",
    world,
    boxed
)]
pub fn create_memory_buffer_with_contents_of_file(_x0: usize, _x1: &lean_obj::LString) -> usize {
    unavailable(1008)
}

/// `Lean.LLVM.parseBitcode`.
#[lean_obj::lean_export(
    "Lean.LLVM.parseBitcode",
    symbol = "lean_llvm_parse_bitcode",
    world,
    boxed
)]
pub fn parse_bitcode(_x0: usize, _x1: usize) -> usize {
    unavailable(1030)
}

/// `Lean.LLVM.linkModules`.
#[lean_obj::lean_export(
    "Lean.LLVM.linkModules",
    symbol = "lean_llvm_link_modules",
    world,
    boxed
)]
pub fn link_modules(_x0: usize, _x1: usize, _x2: usize) {
    unavailable(1052)
}

/// `Lean.LLVM.getDefaultTargetTriple`.
#[lean_obj::lean_export(
    "Lean.LLVM.getDefaultTargetTriple",
    symbol = "lean_llvm_get_default_target_triple",
    world,
    boxed
)]
pub fn get_default_target_triple() -> lean_obj::LString {
    unavailable(1114)
}

/// `Lean.LLVM.getTargetFromTriple`.
#[lean_obj::lean_export(
    "Lean.LLVM.getTargetFromTriple",
    symbol = "lean_llvm_get_target_from_triple",
    world,
    boxed
)]
pub fn get_target_from_triple(_x0: usize, _x1: &lean_obj::LString) -> usize {
    unavailable(1092)
}

/// `Lean.LLVM.createTargetMachine`.
#[lean_obj::lean_export(
    "Lean.LLVM.createTargetMachine",
    symbol = "lean_llvm_create_target_machine",
    world,
    boxed
)]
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
#[lean_obj::lean_export(
    "Lean.LLVM.targetMachineEmitToFile",
    symbol = "lean_llvm_target_machine_emit_to_file",
    world,
    boxed
)]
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
#[lean_obj::lean_export(
    "Lean.LLVM.disposeTargetMachine",
    symbol = "lean_llvm_dispose_target_machine",
    world,
    boxed
)]
pub fn dispose_target_machine(_x0: usize, _x1: usize) {
    unavailable(1235)
}

/// `Lean.LLVM.disposeModule`.
#[lean_obj::lean_export(
    "Lean.LLVM.disposeModule",
    symbol = "lean_llvm_dispose_module",
    world,
    boxed
)]
pub fn dispose_module(_x0: usize, _x1: usize) {
    unavailable(1246)
}

/// `Lean.LLVM.verifyModule`.
#[lean_obj::lean_export(
    "Lean.LLVM.verifyModule",
    symbol = "lean_llvm_verify_module",
    world,
    boxed
)]
pub fn verify_module(_x0: usize, _x1: usize) -> lean_types::Option<lean_obj::LString> {
    unavailable(1379)
}

/// `Lean.LLVM.createStringAttribute`.
#[lean_obj::lean_export(
    "Lean.LLVM.createStringAttribute",
    symbol = "lean_llvm_create_string_attribute",
    world,
    boxed
)]
pub fn create_string_attribute(
    _x0: usize,
    _x1: lean_obj::LString,
    _x2: lean_obj::LString,
) -> usize {
    unavailable(1279)
}

/// `Lean.LLVM.addAttributeAtIndex`.
#[lean_obj::lean_export(
    "Lean.LLVM.addAttributeAtIndex",
    symbol = "lean_llvm_add_attribute_at_index",
    world,
    boxed
)]
pub fn add_attribute_at_index(_x0: usize, _x1: usize, _x2: u64, _x3: usize) {
    unavailable(1290)
}

/// `Lean.LLVM.setVisibility`.
#[lean_obj::lean_export(
    "Lean.LLVM.setVisibility",
    symbol = "lean_llvm_set_visibility",
    world,
    boxed
)]
pub fn set_visibility(_x0: usize, _x1: usize, _x2: u64) {
    unavailable(1257)
}

/// `Lean.LLVM.setDLLStorageClass`.
#[lean_obj::lean_export(
    "Lean.LLVM.setDLLStorageClass",
    symbol = "lean_llvm_set_dll_storage_class",
    world,
    boxed
)]
pub fn set_dll_storage_class(_x0: usize, _x1: usize, _x2: u64) {
    unavailable(1268)
}

/// `Lean.LLVM.setLinkage`.
#[lean_obj::lean_export("Lean.LLVM.setLinkage", symbol = "lean_llvm_set_linkage", world, boxed)]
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
    #[lean_obj::lean_export(
        "Lean.LLVM.AttributeIndex.AttributeFunctionIndex",
        module = "Lean.Compiler.IR.LLVMBindings"
    )]
    pub fn c_l_lean_llvm_attributeindex_attributefunctionindex() -> u64 {
        18446744073709551615u64
    }
    /// `Lean.LLVM.AttributeIndex.AttributeReturnIndex`
    #[lean_obj::lean_export(
        "Lean.LLVM.AttributeIndex.AttributeReturnIndex",
        module = "Lean.Compiler.IR.LLVMBindings"
    )]
    pub fn c_l_lean_llvm_attributeindex_attributereturnindex() -> u64 {
        0u64
    }
    /// `Lean.LLVM.CodegenFileType.AssemblyFile`
    #[lean_obj::lean_export(
        "Lean.LLVM.CodegenFileType.AssemblyFile",
        module = "Lean.Compiler.IR.LLVMBindings"
    )]
    pub fn c_l_lean_llvm_codegenfiletype_assemblyfile() -> u64 {
        0u64
    }
    /// `Lean.LLVM.CodegenFileType.ObjectFile`
    #[lean_obj::lean_export(
        "Lean.LLVM.CodegenFileType.ObjectFile",
        module = "Lean.Compiler.IR.LLVMBindings"
    )]
    pub fn c_l_lean_llvm_codegenfiletype_objectfile() -> u64 {
        1u64
    }
    /// `Lean.LLVM.IntPredicate.EQ`
    #[lean_obj::lean_export("Lean.LLVM.IntPredicate.EQ", module = "Lean.Compiler.IR.LLVMBindings")]
    pub fn c_l_lean_llvm_intpredicate_eq() -> u64 {
        32u64
    }
    /// `Lean.LLVM.IntPredicate.NE`
    #[lean_obj::lean_export("Lean.LLVM.IntPredicate.NE", module = "Lean.Compiler.IR.LLVMBindings")]
    pub fn c_l_lean_llvm_intpredicate_ne() -> u64 {
        33u64
    }
    /// `Lean.LLVM.IntPredicate.UGT`
    #[lean_obj::lean_export("Lean.LLVM.IntPredicate.UGT", module = "Lean.Compiler.IR.LLVMBindings")]
    pub fn c_l_lean_llvm_intpredicate_ugt() -> u64 {
        34u64
    }
}
