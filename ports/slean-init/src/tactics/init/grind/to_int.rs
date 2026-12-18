//! `Init.Grind.ToInt` (src/Init/Grind/ToInt.lean, v4.34.1; Copyright (c) 2025 Lean FRO, LLC,
//! Apache 2.0): the constants the module's initializer reads. `IntInterval`'s `Inhabited` default,
//! `co 0 0`, is lean-types' derived instance.

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Grind.IntInterval.instMembershipInt", module = "Init.Grind.ToInt")] pub c_l_lean_grind_intinterval_instmembershipint "Lean.Grind.IntInterval.instMembershipInt" = { boxed(0) } }
}
