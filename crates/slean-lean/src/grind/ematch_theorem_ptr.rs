//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/EMatchTheoremPtr.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): E-matching theorems keyed by pointer. The
//! `UInt64` hash functions and the instances stay Lean's (forwarded): export! has no `_boxed`
//! form for a `UInt64` result yet.
//!
//! Safe code over lean-types handles; its C entries are generated (by its
//! `#[lean_export]` attributes).

use lean_types::lean::meta::tactic::grind::extension::EMatchTheorem;

/// `isSameEMatchTheoremPtr a b`: pointer equality.
#[lean_obj::lean_export("Lean.Meta.Grind.isSameEMatchTheoremPtr", boxed)]
pub fn is_same_ematch_theorem_ptr(a: &EMatchTheorem, b: &EMatchTheorem) -> bool {
    a.ptr_eq(b)
}
