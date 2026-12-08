//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/ExprPtr.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): pointer equality and pointer hashes of hash-consed expressions.

use crate::entry::boxed_u8;
use slean_leanobj::compiled::O;
use slean_rt::lean::*;

const MODULE: &str = "Lean.Meta.Sym.ExprPtr";

/// `isSameExpr a b`: pointer equality (all expressions in the e-graph are hash-consed).
pub fn is_same_expr(a: O, b: O) -> bool {
    std::ptr::eq(a, b)
}

/// `hashPtrExpr e`: the address shifted right by 3.
pub fn hash_ptr_expr(e: O) -> u64 {
    (e as usize >> 3) as u64
}

slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.isSameExpr",
    fn l_Lean_Meta_Sym_isSameExpr(a: O, b: O) -> u8, owned [], u8::from(is_same_expr(a, b)));
boxed_u8!(l_Lean_Meta_Sym_isSameExpr___boxed, l_Lean_Meta_Sym_isSameExpr, (a, b), dec: [a, b]);
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.hashPtrExpr",
    fn l_Lean_Meta_Sym_hashPtrExpr(e: O) -> u64, owned [], hash_ptr_expr(e));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.hashPtrExpr._unsafe_1",
    fn l_Lean_Meta_Sym_hashPtrExpr_unsafe__1(e: O) -> u64, owned [], hash_ptr_expr(e));

macro_rules! boxed_u64 {
    ($boxed:ident, $name:ident) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed(e: O) -> O {
            unsafe {
                let r = $name(e);
                lean_dec(e);
                lean_box_uint64(r)
            }
        }
    };
}
boxed_u64!(
    l_Lean_Meta_Sym_hashPtrExpr___boxed,
    l_Lean_Meta_Sym_hashPtrExpr
);
boxed_u64!(
    l_Lean_Meta_Sym_hashPtrExpr_unsafe__1___boxed,
    l_Lean_Meta_Sym_hashPtrExpr_unsafe__1
);

/// `instBEqExprPtr`'s `beq` (boxed): `isSameExpr k₁.expr k₂.expr`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed(a: O, b: O) -> O {
    let r = is_same_expr(a, b);
    unsafe {
        lean_dec(a);
        lean_dec(b);
        lean_box(usize::from(r))
    }
}

/// `instHashableExprPtr`'s `hash` (boxed): `hashPtrExpr k.expr`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed(e: O) -> O {
    let r = hash_ptr_expr(e);
    unsafe {
        lean_dec(e);
        lean_box_uint64(r)
    }
}

/// `instBEqExprPtr` and `instHashableExprPtr`: single-method classes, so each is its closure.
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Sym_instBEqExprPtr: O = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Sym_instHashableExprPtr: O = std::ptr::null_mut();

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Sym_ExprPtr, meta_initialize_Lean_Meta_Sym_ExprPtr, initialize_Lean_Meta_Sym_ExprPtr;
    imports: [
        Lean_Expr: runtime_initialize_Lean_Expr, initialize_Lean_Expr,
    ];
    globals: [l_Lean_Meta_Sym_instBEqExprPtr, l_Lean_Meta_Sym_instHashableExprPtr];
    aliases: [];
    runtime: |_| {
        unsafe {
            let beq = lean_alloc_closure(l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed as *mut _, 2, 0);
            lean_mark_persistent(beq);
            l_Lean_Meta_Sym_instBEqExprPtr = beq;
            let hash = lean_alloc_closure(l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed as *mut _, 1, 0);
            lean_mark_persistent(hash);
            l_Lean_Meta_Sym_instHashableExprPtr = hash;
        }
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_Sym_isSameExpr as *const (),
        l_Lean_Meta_Sym_isSameExpr___boxed as *const (),
        l_Lean_Meta_Sym_hashPtrExpr as *const (),
        l_Lean_Meta_Sym_hashPtrExpr___boxed as *const (),
        l_Lean_Meta_Sym_hashPtrExpr_unsafe__1 as *const (),
        l_Lean_Meta_Sym_hashPtrExpr_unsafe__1___boxed as *const (),
        l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed as *const (),
        l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed as *const (),
        runtime_initialize_Lean_Meta_Sym_ExprPtr as *const (),
        meta_initialize_Lean_Meta_Sym_ExprPtr as *const (),
        initialize_Lean_Meta_Sym_ExprPtr as *const (),
    ]
}

unsafe fn ptr_hash_ops(e: O) -> u64 {
    hash_ptr_expr(e)
}

unsafe fn ptr_eq_ops(a: O, b: O) -> bool {
    is_same_expr(a, b)
}

/// `ExprPtr`'s `Hashable` and `BEq`, for the containers keyed by it.
pub const EXPR_PTR: slean_leanobj::containers::KeyOps = slean_leanobj::containers::KeyOps {
    hash: ptr_hash_ops,
    eq: ptr_eq_ops,
};
