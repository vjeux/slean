//! Port of `Lean.Compiler.IR.LLVMBindings` (`src/Lean/Compiler/IR/LLVMBindings.lean`, Copyright
//! Microsoft Corporation, Apache 2.0): the definitions over the LLVM bindings. The bindings are
//! `@[extern]` declarations (the runtime's `lean_llvm_*`), called through lean-calls; their
//! handles are `USize` pointers (`BaseIO` is erased in the compiled signatures).

use lean_calls::lean::compiler::ir::llvm_bindings::{const_int, int_type_in_context, pointer_type};

/// `Value.isNull v`: `v.ptr == 0`.
pub fn value_is_null(_ctx: usize, v: usize) -> bool {
    v == 0
}

/// `i1Type ctx`.
pub fn i1_type(ctx: usize) -> usize {
    int_type_in_context(ctx, 1)
}

/// `i8Type ctx`.
pub fn i8_type(ctx: usize) -> usize {
    int_type_in_context(ctx, 8)
}

/// `i16Type ctx`.
pub fn i16_type(ctx: usize) -> usize {
    int_type_in_context(ctx, 16)
}

/// `i32Type ctx`.
pub fn i32_type(ctx: usize) -> usize {
    int_type_in_context(ctx, 32)
}

/// `i64Type ctx`.
pub fn i64_type(ctx: usize) -> usize {
    int_type_in_context(ctx, 64)
}

/// `voidPtrType ctx`: a pointer to `i8`.
pub fn void_ptr_type(ctx: usize) -> usize {
    let i8 = int_type_in_context(ctx, 8);
    pointer_type(ctx, i8)
}

/// `i8PtrType ctx`: `voidPtrType ctx`.
pub fn i8_ptr_type(ctx: usize) -> usize {
    void_ptr_type(ctx)
}

/// `constTrue ctx`: the `i1` constant `1`.
pub fn const_true(ctx: usize) -> usize {
    let t = i1_type(ctx);
    const_int(ctx, t, 1, false)
}

/// `constFalse ctx`: the `i1` constant `0`.
pub fn const_false(ctx: usize) -> usize {
    let t = i1_type(ctx);
    const_int(ctx, t, 0, false)
}

/// `constInt' ctx width value signExtend`.
pub fn const_int_prime(ctx: usize, width: u64, value: u64, sign_extend: bool) -> usize {
    let t = int_type_in_context(ctx, width);
    const_int(ctx, t, value, sign_extend)
}

/// `constInt1 ctx value signExtend`.
pub fn const_int1(ctx: usize, value: u64, sign_extend: bool) -> usize {
    const_int_prime(ctx, 1, value, sign_extend)
}

/// `constInt8 ctx value signExtend`.
pub fn const_int8(ctx: usize, value: u64, sign_extend: bool) -> usize {
    const_int_prime(ctx, 8, value, sign_extend)
}

/// `constInt32 ctx value signExtend`.
pub fn const_int32(ctx: usize, value: u64, sign_extend: bool) -> usize {
    const_int_prime(ctx, 32, value, sign_extend)
}

/// `constInt64 ctx value signExtend`.
pub fn const_int64(ctx: usize, value: u64, sign_extend: bool) -> usize {
    const_int_prime(ctx, 64, value, sign_extend)
}

/// `constIntSizeT ctx value signExtend`: a 64-bit constant.
pub fn const_int_size_t(ctx: usize, value: u64, sign_extend: bool) -> usize {
    const_int_prime(ctx, 64, value, sign_extend)
}

/// `constIntUnsigned ctx value signExtend`: a 32-bit constant.
pub fn const_int_unsigned(ctx: usize, value: u64, sign_extend: bool) -> usize {
    const_int_prime(ctx, 32, value, sign_extend)
}

// The `Visibility`, `DLLStorageClass` and `Linkage` constants: one-field structures of a `UInt64`,
// represented by the value itself.

/// `Visibility.default` (`{ val := 0 }`).
pub fn visibility_default() -> u64 {
    0
}

/// `Visibility.hidden` (`{ val := 1 }`).
pub fn visibility_hidden() -> u64 {
    1
}

/// `Visibility.protected` (`{ val := 2 }`).
pub fn visibility_protected() -> u64 {
    2
}

/// `DLLStorageClass.default` (`{ val := 0 }`).
pub fn dll_storage_class_default() -> u64 {
    0
}

/// `DLLStorageClass.import` (`{ val := 1 }`).
pub fn dll_storage_class_import() -> u64 {
    1
}

/// `DLLStorageClass.export` (`{ val := 2 }`).
pub fn dll_storage_class_export() -> u64 {
    2
}

/// `Linkage.external` (`{ val := 0 }`).
pub fn linkage_external() -> u64 {
    0
}

/// `Linkage.availableExternally` (`{ val := 1 }`).
pub fn linkage_available_externally() -> u64 {
    1
}

/// `Linkage.linkOnceAny` (`{ val := 2 }`).
pub fn linkage_link_once_any() -> u64 {
    2
}

/// `Linkage.linkOnceODR` (`{ val := 3 }`).
pub fn linkage_link_once_odr() -> u64 {
    3
}

/// `Linkage.linkOnceODRAutoHide` (`{ val := 4 }`).
pub fn linkage_link_once_odr_auto_hide() -> u64 {
    4
}

/// `Linkage.weakAny` (`{ val := 5 }`).
pub fn linkage_weak_any() -> u64 {
    5
}

/// `Linkage.weakODR` (`{ val := 6 }`).
pub fn linkage_weak_odr() -> u64 {
    6
}

/// `Linkage.appending` (`{ val := 7 }`).
pub fn linkage_appending() -> u64 {
    7
}

/// `Linkage.internal` (`{ val := 8 }`).
pub fn linkage_internal() -> u64 {
    8
}

/// `Linkage.private` (`{ val := 9 }`).
pub fn linkage_private() -> u64 {
    9
}

/// `Linkage.dllImport` (`{ val := 10 }`).
pub fn linkage_dll_import() -> u64 {
    10
}

/// `Linkage.dllExport` (`{ val := 11 }`).
pub fn linkage_dll_export() -> u64 {
    11
}

/// `Linkage.externalWeak` (`{ val := 12 }`).
pub fn linkage_external_weak() -> u64 {
    12
}

/// `Linkage.ghost` (`{ val := 13 }`).
pub fn linkage_ghost() -> u64 {
    13
}

/// `Linkage.common` (`{ val := 14 }`).
pub fn linkage_common() -> u64 {
    14
}

/// `Linkage.linkerPrivate` (`{ val := 15 }`).
pub fn linkage_linker_private() -> u64 {
    15
}

/// `Linkage.linkerPrivateWeak` (`{ val := 16 }`).
pub fn linkage_linker_private_weak() -> u64 {
    16
}
