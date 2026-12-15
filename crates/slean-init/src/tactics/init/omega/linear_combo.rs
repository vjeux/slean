//! Port of Lean v4.36.0's `src/Init/Omega/LinearCombo.lean` (Copyright Lean FRO, LLC, Apache 2.0):
//! `LinearCombo`, a constant term and the coefficients of the atoms, as `omega` builds them while
//! processing hypotheses.

use super::int_list;
use lean_obj::{Int, Nat};
use lean_types::List;
use lean_types::init::omega::linear_combo::{LinearCombo, LinearComboApi as _};
use lean_types::prelude::*;

/// `LinearCombo.coordinate i`: `⟨0, Coeffs.set .nil i 1⟩`, the `i`-th coordinate function.
pub fn coordinate(i: &Nat) -> LinearCombo {
    LinearCombo::mk(
        Int::from_i64(0),
        int_list::set(List::nil(), i, Int::from_i64(1)),
    )
}

/// `LinearCombo.add l₁ l₂`: the constants and the coefficients added.
pub fn add(l1: LinearCombo, l2: LinearCombo) -> LinearCombo {
    LinearCombo::mk(
        l1.r#const().add(l2.r#const()),
        int_list::add(l1.coeffs().clone(), l2.coeffs().clone()),
    )
}

/// `LinearCombo.sub l₁ l₂`: the constants and the coefficients subtracted.
pub fn sub(l1: LinearCombo, l2: LinearCombo) -> LinearCombo {
    LinearCombo::mk(
        l1.r#const().sub(l2.r#const()),
        int_list::sub(l1.coeffs().clone(), l2.coeffs().clone()),
    )
}

/// `LinearCombo.neg lc`: the constant and the coefficients negated.
pub fn neg(lc: LinearCombo) -> LinearCombo {
    LinearCombo::mk(lc.r#const().neg(), int_list::neg(lc.coeffs().clone()))
}

/// `LinearCombo.smul lc i`: the constant and the coefficients multiplied by `i`.
pub fn smul(lc: LinearCombo, i: &Int) -> LinearCombo {
    LinearCombo::mk(i.mul(lc.r#const()), int_list::smul(lc.coeffs().clone(), i))
}

/// `LinearCombo.mul l₁ l₂`: `l₂.const * l₁ + l₁.const * l₂ - { const := l₁.const * l₂.const }`,
/// the product when either side is constant.
pub fn mul(l1: LinearCombo, l2: LinearCombo) -> LinearCombo {
    let (c1, c2) = (l1.r#const().clone(), l2.r#const().clone());
    let k = LinearCombo::mk(c1.mul(&c2), List::nil());
    sub(add(smul(l1, &c2), smul(l2, &c1)), k)
}

/// `instToStringInt._lam_0` (the module's private `ToString Int`): `toString m` for `Int.ofNat m`,
/// `"-" ++ toString (m + 1)` for `Int.negSucc m`.
pub fn inst_to_string_int_lam_0(x: &lean_obj::Obj) -> lean_obj::LString {
    use lean_obj::Value;
    lean_obj::LString::new(&Int::from_obj(x.clone()).to_string())
}
