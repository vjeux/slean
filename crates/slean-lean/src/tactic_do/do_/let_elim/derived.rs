//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
lean_types::lean_elim! {
    /// `Lean.Elab.Tactic.Do.BVarUses.some.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.BVarUses.some.elim", erased = [1, 3], boxed, red_arg(x2, x4), types(x0 = "&lean_obj::Nat", x2 = "lean_types::lean::elab::tactic::r#do::let_elim::BVarUses", x4 = "lean_obj::Obj"))] pub fn lean_elab_tactic_do_bvar_uses_some_elim<A1, A3, A5>(_x_1: &A1, x_3: A3, x_5: A5);
    case x_3 owned, k x_5 owned;
    0 => k, 1 => (0), _ => unreachable
}
lean_types::lean_elim! {
    /// `Lean.Elab.Tactic.Do.BVarUses.none.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.BVarUses.none.elim", erased = [1, 3], boxed, red_arg(x2, x4), types(x0 = "&lean_obj::Nat", x2 = "lean_types::lean::elab::tactic::r#do::let_elim::BVarUses", x4 = "lean_obj::Obj"))] pub fn lean_elab_tactic_do_bvar_uses_none_elim<A1, A3, A5>(_x_1: &A1, x_3: A3, x_5: A5);
    case x_3 owned, k x_5 owned;
    0 => k, 1 => (0), _ => unreachable
}
lean_types::lean_elim! {
    /// `Lean.Elab.Tactic.Do.BVarUses.ctorElim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.BVarUses.ctorElim", erased = [1, 4], boxed, red_arg(x3, x5), types(x0 = "&lean_obj::Nat", x2 = "&lean_obj::Nat", x3 = "lean_types::lean::elab::tactic::r#do::let_elim::BVarUses", x5 = "lean_obj::Obj"))] pub fn lean_elab_tactic_do_bvar_uses_ctor_elim<A1, A3, A4, A6>(_x_1: &A1, _x_3: &A3, x_4: A4, x_6: A6);
    case x_4 owned, k x_6 owned;
    0 => k, 1 => (0), _ => unreachable
}
}
