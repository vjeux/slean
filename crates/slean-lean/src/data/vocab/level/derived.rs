//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.instInhabitedLevel.default`.
#[lean_obj::lean_export("Lean.instInhabitedLevel.default", module = "Lean.Level")]
pub fn lean_inst_inhabited_level_default() -> lean_types::lean::level::Level {
    <lean_types::lean::level::Level as Inhabited>::default_value()
}
/// `Lean.instInhabitedLevel`: its default (a one-field class is its field).
#[lean_obj::lean_export("Lean.instInhabitedLevel", module = "Lean.Level")]
pub fn lean_inst_inhabited_level() -> lean_types::init::prelude::Inhabited<lean_types::lean::level::Level> {
    <lean_types::init::prelude::Inhabited<lean_types::lean::level::Level> as lean_types::init::prelude::InhabitedApi<lean_types::lean::level::Level>>::mk(
        <lean_types::lean::level::Level as Inhabited>::default_value())
}
/// `Lean.instReprLevel.repr`.
#[lean_obj::lean_export("Lean.instReprLevel.repr", boxed)]
pub fn lean_inst_repr_level_repr(x: lean_types::lean::level::Level,
        prec: &lean_obj::Nat) -> lean_types::init::data::format::basic::Format {
    Repr::repr_prec::<Rt>(&x, lean_types::derive::prec_of(prec))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.instReprLevel.repr`.
    pap fn lean_inst_repr_level_closure() -> lean_obj::closure::Closure = "l_Lean_instReprLevel_repr___boxed" / 2;
}
/// `Lean.instReprLevel`: the closure over its one method.
#[lean_obj::lean_export("Lean.instReprLevel", module = "Lean.Level")]
pub fn lean_inst_repr_level() -> lean_types::init::data::repr::Repr<lean_types::lean::level::Level> {
    <lean_types::init::data::repr::Repr<lean_types::lean::level::Level> as lean_types::init::data::repr::ReprApi<lean_types::lean::level::Level>>::mk(
        lean_obj::Value::into_obj(lean_inst_repr_level_closure()))
}
/// `Lean.instReprLevelMVarId.repr`.
#[lean_obj::lean_export("Lean.instReprLevelMVarId.repr", boxed, red_arg(x0))]
pub fn lean_inst_repr_level_mvar_id_repr(x: lean_types::lean::level::LevelMVarId,
        prec: &lean_obj::Nat) -> lean_types::init::data::format::basic::Format {
    lean_types::derive_hand::level_mvar_id_derived_repr::<Rt>(&x, lean_types::derive::prec_of(prec))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.instReprLevelMVarId.repr`.
    pap fn lean_inst_repr_level_mvar_id_closure() -> lean_obj::closure::Closure = "l_Lean_instReprLevelMVarId_repr___boxed" / 2;
}
/// `Lean.instReprLevelMVarId`: the closure over its one method.
#[lean_obj::lean_export("Lean.instReprLevelMVarId", module = "Lean.Level")]
pub fn lean_inst_repr_level_mvar_id() -> lean_types::init::data::repr::Repr<lean_types::lean::level::LevelMVarId> {
    <lean_types::init::data::repr::Repr<lean_types::lean::level::LevelMVarId> as lean_types::init::data::repr::ReprApi<lean_types::lean::level::LevelMVarId>>::mk(
        lean_obj::Value::into_obj(lean_inst_repr_level_mvar_id_closure()))
}
lean_types::lean_elim! {
    /// `Lean.Level.max.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Level.max.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::level::Level", x3 = "lean_obj::Obj"))] pub fn lean_level_max_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    0 => k, 2 => (0, 1), 3 => (0, 1), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Level.param.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Level.param.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::level::Level", x3 = "lean_obj::Obj"))] pub fn lean_level_param_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    0 => k, 2 => (0, 1), 3 => (0, 1), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Level.succ.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Level.succ.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::level::Level", x3 = "lean_obj::Obj"))] pub fn lean_level_succ_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    0 => k, 2 => (0, 1), 3 => (0, 1), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Level.zero.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Level.zero.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::level::Level", x3 = "lean_obj::Obj"))] pub fn lean_level_zero_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    0 => k, 2 => (0, 1), 3 => (0, 1), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Level.mvar.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Level.mvar.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::level::Level", x3 = "lean_obj::Obj"))] pub fn lean_level_mvar_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    0 => k, 2 => (0, 1), 3 => (0, 1), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Level.imax.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Level.imax.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::level::Level", x3 = "lean_obj::Obj"))] pub fn lean_level_imax_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    0 => k, 2 => (0, 1), 3 => (0, 1), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Level.ctorElim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Level.ctorElim", erased = [0, 3], boxed, red_arg(x2, x4), types(x1 = "&lean_obj::Nat", x2 = "lean_types::lean::level::Level", x4 = "lean_obj::Obj"))] pub fn lean_level_ctor_elim<A2, A3, A5>(_x_2: &A2, x_3: A3, x_5: A5);
    case x_3 owned, k x_5 owned;
    0 => k, 2 => (0, 1), 3 => (0, 1), _ => (0)
}
}
