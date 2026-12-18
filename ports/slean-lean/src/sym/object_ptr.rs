//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/ObjectPtr.lean` (Copyright (c) 2026 Amazon.com,
//! Inc. or its affiliates, Apache 2.0, new in 4.37): the key of maps and sets that compares
//! objects by address (a safe counterpart of `Lean.Ptr`: the key holds the object, so its address
//! is not reused while the key exists).

use lean_obj::Obj;

/// `ObjectPtr.of a`: the object itself, as its key.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.ObjectPtr.of",
    erased = [0],
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn object_ptr_of(a: &Obj) -> Obj {
    a.clone()
}

/// `ObjectPtr.of`'s `unsafe unsafeCast a`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.ObjectPtr.0.Lean.Meta.Sym.ObjectPtr.of.unsafe_1",
    erased = [0],
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn object_ptr_of_unsafe(a: &Obj) -> Obj {
    a.clone()
}

/// `hash k`: the key's address shifted right by 3 (the object's alignment).
pub fn object_ptr_hash(k: &Obj) -> u64 {
    (k.addr() >> 3) as u64
}

/// `k₁ == k₂`: the same object.
pub fn object_ptr_beq(a: &Obj, b: &Obj) -> bool {
    a.addr() == b.addr()
}

/// `instHashableObjectPtr`'s `hash`.
#[lean_obj::lean_export("Lean.Meta.Sym.instHashableObjectPtr._lam_0", boxed)]
pub fn inst_hashable_lam(k: &Obj) -> u64 {
    object_ptr_hash(k)
}

/// `instHashableObjectPtr`'s `unsafe (ptrAddrUnsafe k.value >>> 3).toUInt64`.
#[lean_obj::lean_export("Lean.Meta.Sym.instHashableObjectPtr.unsafe_1", boxed)]
pub fn inst_hashable_unsafe(k: &Obj) -> u64 {
    object_ptr_hash(k)
}

/// `instBEqObjectPtr`'s `beq`.
#[lean_obj::lean_export("Lean.Meta.Sym.instBEqObjectPtr._lam_0", boxed)]
pub fn inst_beq_lam(a: &Obj, b: &Obj) -> bool {
    object_ptr_beq(a, b)
}

/// `instBEqObjectPtr`'s `unsafe ptrEq k₁.value k₂.value`.
#[lean_obj::lean_export("Lean.Meta.Sym.instBEqObjectPtr.unsafe_1", boxed)]
pub fn inst_beq_unsafe(a: &Obj, b: &Obj) -> bool {
    object_ptr_beq(a, b)
}

lean_obj::import! {
    /// `instBEqObjectPtr`'s `beq` (`_lam_0._boxed`).
    pap fn inst_beq_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_instBEqObjectPtr___lam__0___boxed" / 2;
    /// `instHashableObjectPtr`'s `hash` (`_lam_0._boxed`).
    pap fn inst_hashable_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_instHashableObjectPtr___lam__0___boxed" / 1;
}

/// This module's closed constants (spec 016): the instances (a structure of one field is its
/// field: the closure).
pub mod lean_consts {
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.instBEqObjectPtr", module = "Lean.Meta.Sym.ObjectPtr")] pub c_l_lean_meta_sym_instbeqobjectptr "Lean.Meta.Sym.instBEqObjectPtr" = {
        lean_obj::Value::into_obj(super::inst_beq_pap())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.instHashableObjectPtr", module = "Lean.Meta.Sym.ObjectPtr")] pub c_l_lean_meta_sym_insthashableobjectptr "Lean.Meta.Sym.instHashableObjectPtr" = {
        lean_obj::Value::into_obj(super::inst_hashable_pap())
    } }
}
