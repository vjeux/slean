//! Lean module `Init.Data.Nat.ExtendedGcd`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Nat.ExtendedGcdResult")]
#[derive(LeanRepr, LeanInhabited, LeanDecidableEq)]
#[lean(skip(Repr), skip(Inhabited), skip(DecidableEq))]
#[lean(default = <ExtendedGcdResult as ExtendedGcdResultApi>::mk(lean_obj::Nat::from_u64(0), lean_obj::Int::from_i64(0), lean_obj::Int::from_i64(0)))]
pub struct ExtendedGcdResult {
    gcd: lean_obj::Nat,
    coeff_a: lean_obj::Int,
    coeff_b: lean_obj::Int,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ExtendedGcdResult;
}
