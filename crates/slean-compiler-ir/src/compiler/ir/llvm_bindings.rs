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
