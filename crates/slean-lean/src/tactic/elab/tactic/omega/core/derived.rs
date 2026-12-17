//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
lean_types::lean_elim! {
    /// `Lean.Elab.Tactic.Omega.Justification.tidy.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Justification.tidy.elim", erased = [0, 4], boxed, red_arg(x3, x5), types(x1 = "&lean_types::init::omega::constraint::Constraint", x2 = "&lean_types::List<lean_obj::Int>", x3 = "lean_types::lean::elab::tactic::omega::core::Justification", x5 = "lean_obj::Obj"))] pub fn lean_elab_tactic_omega_justification_tidy_elim<A2, A3, A4, A6>(_x_2: &A2, _x_3: &A3, x_4: A4, x_6: A6);
    case x_4 owned, k x_6 owned;
    0 => (0, 1, 2), 1 => (0, 1, 2), 2 => (0, 1, 2, 3, 4), 3 => (0, 1, 2, 3, 4, 5, 6, 7), 4 => (0, 1, 2, 3, 4),
        _ => unreachable
}
lean_types::lean_elim! {
    /// `Lean.Elab.Tactic.Omega.Justification.ctorElim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Justification.ctorElim", erased = [0, 5], boxed, red_arg(x4, x6), types(x1 = "&lean_obj::Nat", x2 = "&lean_types::init::omega::constraint::Constraint", x3 = "&lean_types::List<lean_obj::Int>", x4 = "lean_types::lean::elab::tactic::omega::core::Justification", x6 = "lean_obj::Obj"))] pub fn lean_elab_tactic_omega_justification_ctor_elim<A2, A3, A4, A5, A7>(_x_2: &A2, _x_3: &A3, _x_4: &A4, x_5: A5,
        x_7: A7);
    case x_5 owned, k x_7 owned;
    0 => (0, 1, 2), 1 => (0, 1, 2), 2 => (0, 1, 2, 3, 4), 3 => (0, 1, 2, 3, 4, 5, 6, 7), 4 => (0, 1, 2, 3, 4),
        _ => unreachable
}
lean_types::lean_elim! {
    /// `Lean.Elab.Tactic.Omega.Justification.bmod.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Justification.bmod.elim", erased = [0, 4], boxed, red_arg(x3, x5), types(x1 = "&lean_types::init::omega::constraint::Constraint", x2 = "&lean_types::List<lean_obj::Int>", x3 = "lean_types::lean::elab::tactic::omega::core::Justification", x5 = "lean_obj::Obj"))] pub fn lean_elab_tactic_omega_justification_bmod_elim<A2, A3, A4, A6>(_x_2: &A2, _x_3: &A3, x_4: A4, x_6: A6);
    case x_4 owned, k x_6 owned;
    0 => (0, 1, 2), 1 => (0, 1, 2), 2 => (0, 1, 2, 3, 4), 3 => (0, 1, 2, 3, 4, 5, 6, 7), 4 => (0, 1, 2, 3, 4),
        _ => unreachable
}
lean_types::lean_elim! {
    /// `Lean.Elab.Tactic.Omega.Justification.assumption.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Justification.assumption.elim", erased = [0, 4], boxed, red_arg(x3, x5), types(x1 = "&lean_types::init::omega::constraint::Constraint", x2 = "&lean_types::List<lean_obj::Int>", x3 = "lean_types::lean::elab::tactic::omega::core::Justification", x5 = "lean_obj::Obj"))] pub fn lean_elab_tactic_omega_justification_assumption_elim<A2, A3, A4, A6>(_x_2: &A2, _x_3: &A3, x_4: A4, x_6: A6);
    case x_4 owned, k x_6 owned;
    0 => (0, 1, 2), 1 => (0, 1, 2), 2 => (0, 1, 2, 3, 4), 3 => (0, 1, 2, 3, 4, 5, 6, 7), 4 => (0, 1, 2, 3, 4),
        _ => unreachable
}
lean_types::lean_elim! {
    /// `Lean.Elab.Tactic.Omega.Justification.combo.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Justification.combo.elim", erased = [0, 4], boxed, red_arg(x3, x5), types(x1 = "&lean_types::init::omega::constraint::Constraint", x2 = "&lean_types::List<lean_obj::Int>", x3 = "lean_types::lean::elab::tactic::omega::core::Justification", x5 = "lean_obj::Obj"))] pub fn lean_elab_tactic_omega_justification_combo_elim<A2, A3, A4, A6>(_x_2: &A2, _x_3: &A3, x_4: A4, x_6: A6);
    case x_4 owned, k x_6 owned;
    0 => (0, 1, 2), 1 => (0, 1, 2), 2 => (0, 1, 2, 3, 4), 3 => (0, 1, 2, 3, 4, 5, 6, 7), 4 => (0, 1, 2, 3, 4),
        _ => unreachable
}
lean_types::lean_elim! {
    /// `Lean.Elab.Tactic.Omega.Justification.combine.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Justification.combine.elim", erased = [0, 4], boxed, red_arg(x3, x5), types(x1 = "&lean_types::init::omega::constraint::Constraint", x2 = "&lean_types::List<lean_obj::Int>", x3 = "lean_types::lean::elab::tactic::omega::core::Justification", x5 = "lean_obj::Obj"))] pub fn lean_elab_tactic_omega_justification_combine_elim<A2, A3, A4, A6>(_x_2: &A2, _x_3: &A3, x_4: A4, x_6: A6);
    case x_4 owned, k x_6 owned;
    0 => (0, 1, 2), 1 => (0, 1, 2), 2 => (0, 1, 2, 3, 4), 3 => (0, 1, 2, 3, 4, 5, 6, 7), 4 => (0, 1, 2, 3, 4),
        _ => unreachable
}
}
