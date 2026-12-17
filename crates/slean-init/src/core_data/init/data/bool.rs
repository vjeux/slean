//! Init/Data/Bool.lean (Lean 4, Apache 2.0): `Bool.toNat` (spec 002 FR29).

use lean_obj::Nat;

/// `Bool.toNat b`: 1 for `true`, 0 for `false`.
#[lean_obj::lean_export("Bool.toNat", boxed)]
pub fn bool_to_nat(b: bool) -> Nat {
    Nat::small(b as usize)
}

/// `Bool.instMax`'s `max` (`_lam_0`): `x || y`.
#[lean_obj::lean_export("Bool.instMax._lam_0", boxed)]
pub fn bool_inst_max_lam(x: u8, y: u8) -> u8 {
    if x == 0 { y } else { x }
}

/// `Bool.instMin`'s `min` (`_lam_0`): `x && y`.
#[lean_obj::lean_export("Bool.instMin._lam_0", boxed)]
pub fn bool_inst_min_lam(x: u8, y: u8) -> u8 {
    if x == 0 { x } else { y }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        pap fn p_l_bool_instmax_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Bool_instMax___lam__0___boxed" / 2;
        pap fn p_l_bool_instmin_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Bool_instMin___lam__0___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Bool.instLE", module = "Init.Data.Bool")] pub c_l_bool_instle "Bool.instLE" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Bool.instLT", module = "Init.Data.Bool")] pub c_l_bool_instlt "Bool.instLT" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Bool.instMax", module = "Init.Data.Bool")] pub c_l_bool_instmax "Bool.instMax" = { obj(p_l_bool_instmax_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Bool.instMin", module = "Init.Data.Bool")] pub c_l_bool_instmin "Bool.instMin" = { obj(p_l_bool_instmin_lam_0_boxed_0()) } }
}
