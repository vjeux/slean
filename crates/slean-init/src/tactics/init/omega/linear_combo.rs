//! Port of Lean v4.36.0's `src/Init/Omega/LinearCombo.lean` (Copyright Lean FRO, LLC, Apache 2.0):
//! `LinearCombo`, a constant term and the coefficients of the atoms, as `omega` builds them while
//! processing hypotheses.

use super::int_list;
use lean_obj::{Int, Nat};
use lean_types::List;
use lean_types::init::omega::linear_combo::{LinearCombo, LinearComboApi as _};
use lean_types::prelude::*;

/// `LinearCombo.coordinate i`: `⟨0, Coeffs.set .nil i 1⟩`, the `i`-th coordinate function.
#[lean_obj::lean_export("Lean.Omega.LinearCombo.coordinate", boxed)]
pub fn coordinate(i: &Nat) -> LinearCombo {
    LinearCombo::mk(
        Int::from_i64(0),
        int_list::set(List::nil(), i, Int::from_i64(1)),
    )
}

/// `LinearCombo.add l₁ l₂`: the constants and the coefficients added.
#[lean_obj::lean_export("Lean.Omega.LinearCombo.add")]
pub fn add(l1: LinearCombo, l2: LinearCombo) -> LinearCombo {
    LinearCombo::mk(
        l1.r#const().add(l2.r#const()),
        int_list::add(l1.coeffs().clone(), l2.coeffs().clone()),
    )
}

/// `LinearCombo.sub l₁ l₂`: the constants and the coefficients subtracted.
#[lean_obj::lean_export("Lean.Omega.LinearCombo.sub")]
pub fn sub(l1: LinearCombo, l2: LinearCombo) -> LinearCombo {
    LinearCombo::mk(
        l1.r#const().sub(l2.r#const()),
        int_list::sub(l1.coeffs().clone(), l2.coeffs().clone()),
    )
}

/// `LinearCombo.neg lc`: the constant and the coefficients negated.
#[lean_obj::lean_export("Lean.Omega.LinearCombo.neg")]
pub fn neg(lc: LinearCombo) -> LinearCombo {
    LinearCombo::mk(lc.r#const().neg(), int_list::neg(lc.coeffs().clone()))
}

/// `LinearCombo.smul lc i`: the constant and the coefficients multiplied by `i`.
#[lean_obj::lean_export("Lean.Omega.LinearCombo.smul", boxed)]
pub fn smul(lc: LinearCombo, i: &Int) -> LinearCombo {
    LinearCombo::mk(i.mul(lc.r#const()), int_list::smul(lc.coeffs().clone(), i))
}

/// `LinearCombo.mul l₁ l₂`: `l₂.const * l₁ + l₁.const * l₂ - { const := l₁.const * l₂.const }`,
/// the product when either side is constant.
#[lean_obj::lean_export("Lean.Omega.LinearCombo.mul")]
pub fn mul(l1: LinearCombo, l2: LinearCombo) -> LinearCombo {
    let (c1, c2) = (l1.r#const().clone(), l2.r#const().clone());
    let k = LinearCombo::mk(c1.mul(&c2), List::nil());
    sub(add(smul(l1, &c2), smul(l2, &c1)), k)
}

/// `instToString`'s `toString lc` (`Lean.Omega.LinearCombo.instToString._lam_1`,
/// src/Init/Omega/LinearCombo.lean): the constant (the file's private `ToString Int`: its decimal
/// digits, `-` first when negative), then `f` (`fun ⟨c, i⟩ => s!" + {c} * x{i+1}"`) on each
/// coefficient and its index, joined.
#[lean_obj::lean_export("Lean.Omega.LinearCombo.instToString._lam_1")]
pub fn inst_to_string_lam_1(f: lean_obj::Obj, lc: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value as _;
    let lc = LinearCombo::from_obj(lc);
    let mut s = lc.r#const().to_string();
    for (i, c) in lc.coeffs().iter().enumerate() {
        let pair = lean_types::Prod::new(c.clone(), Nat::small(i));
        let piece = lean_obj::closure::Closure::cast_ref(&f).apply1(pair.into_obj());
        s.push_str(lean_obj::LString::from_obj(piece).as_str());
    }
    lean_obj::LString::new(&s).into_obj()
}

/// `instance : HMul Int LinearCombo LinearCombo := ⟨fun i lc => lc.smul i⟩` (`_lam_0`; spec 002
/// FR28; frontend, at the coordinator's request).
#[lean_obj::lean_export("Lean.Omega.LinearCombo.instHMulInt._lam_0", boxed)]
pub fn inst_hmul_int_lam(i: &lean_obj::Obj, lc: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value as _;
    smul(LinearCombo::from_obj(lc), Int::cast_ref(i)).into_obj()
}

/// `instToString`'s term of a coefficient and its index (`_private_1._lam_0`):
/// `s!" + {c} * x{i+1}"` (the file's private `ToString Int`: decimal, `-` first).
#[lean_obj::lean_export("Lean.Omega.LinearCombo.instToString._private_1._lam_0", boxed)]
pub fn inst_to_string_term_lam(x: &lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value as _;
    let p = lean_types::Prod::<Int, Nat>::cast_ref(x);
    use lean_types::ProdApi as _;
    let s = format!(" + {} * x{}", p.fst(), p.snd().add(&Nat::small(1)));
    lean_obj::LString::new(&s).into_obj()
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj};
    lean_obj::import! {
        fn f_lean_nat_to_int(a0: lean_obj::Obj) -> lean_obj::Obj = "lean_nat_to_int";
        pap fn p_l_lean_omega_linearcombo_add_0() -> lean_obj::closure::Closure = "l_Lean_Omega_LinearCombo_add" / 2;
        pap fn p_l_lean_omega_linearcombo_insthmulint_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Omega_LinearCombo_instHMulInt___lam__0___boxed" / 2;
        pap fn p_l_lean_omega_linearcombo_insttostring_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Omega_LinearCombo_instToString___lam__1" / 2;
        pap fn p_l_lean_omega_linearcombo_insttostring_private_1_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Omega_LinearCombo_instToString___private__1___lam__0___boxed" / 1;
        pap fn p_l_lean_omega_linearcombo_neg_0() -> lean_obj::closure::Closure = "l_Lean_Omega_LinearCombo_neg" / 1;
        pap fn p_l_lean_omega_linearcombo_sub_0() -> lean_obj::closure::Closure = "l_Lean_Omega_LinearCombo_sub" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Omega.LinearCombo.instAdd", module = "Init.Omega.LinearCombo")] pub c_l_lean_omega_linearcombo_instadd "Lean.Omega.LinearCombo.instAdd" = { obj(p_l_lean_omega_linearcombo_add_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Omega.LinearCombo.instHMulInt", module = "Init.Omega.LinearCombo")] pub c_l_lean_omega_linearcombo_insthmulint "Lean.Omega.LinearCombo.instHMulInt" = { obj(p_l_lean_omega_linearcombo_insthmulint_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Omega.LinearCombo.instInhabited", module = "Init.Omega.LinearCombo")] pub c_l_lean_omega_linearcombo_instinhabited "Lean.Omega.LinearCombo.instInhabited" = {
        let v1335_x_1 = boxed(0);
        let v1334_x_1 = nat(1);
        let v1335_x_2 = f_lean_nat_to_int(v1334_x_1.clone());
        ctor(0, [v1335_x_2.clone(), v1335_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Omega.LinearCombo.instNeg", module = "Init.Omega.LinearCombo")] pub c_l_lean_omega_linearcombo_instneg "Lean.Omega.LinearCombo.instNeg" = { obj(p_l_lean_omega_linearcombo_neg_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Omega.LinearCombo.instSub", module = "Init.Omega.LinearCombo")] pub c_l_lean_omega_linearcombo_instsub "Lean.Omega.LinearCombo.instSub" = { obj(p_l_lean_omega_linearcombo_sub_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Omega.LinearCombo.instToString", module = "Init.Omega.LinearCombo")] pub c_l_lean_omega_linearcombo_insttostring "Lean.Omega.LinearCombo.instToString" = {
        let v1338_x_1 = obj(p_l_lean_omega_linearcombo_insttostring_private_1_lam_0_boxed_0());
        obj(p_l_lean_omega_linearcombo_insttostring_lam_1_1(v1338_x_1.clone()))
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "linear_combo/derived.rs"]
pub mod derived;
