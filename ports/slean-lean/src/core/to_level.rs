//! Port of Lean v4.37.0's `src/Lean/ToLevel.lean` (Copyright Microsoft Corporation, Apache 2.0):
//! `ToLevel`, the `Level` analogue of `ToExpr`. A `ToLevel.{u}` instance is represented by its
//! `toLevel` field (the `univ` field is a proof, erased).

use lean_types::lean::level::Level;
use lean_types::lean::to_level::{ToLevel, ToLevelApi};
use lean_types::prelude::*;

/// `instance : ToLevel.{0} where toLevel := .zero`
#[lean_obj::lean_export("Lean.instToLevel", module = "Lean.ToLevel")]
pub fn inst_to_level() -> ToLevel {
    ToLevel::mk(Level::zero())
}

/// `instance [ToLevel.{u}] : ToLevel.{u+1} where toLevel := .succ toLevel.{u}`
#[lean_obj::lean_export("Lean.instToLevel_1")]
pub fn inst_to_level_1(inst: ToLevel) -> ToLevel {
    ToLevel::mk(Level::succ(inst.to_level().clone()))
}

/// `ToLevel.max`: `toLevel := .max toLevel.{u} toLevel.{v}`
#[lean_obj::lean_export("Lean.ToLevel.max")]
pub fn max(u: ToLevel, v: ToLevel) -> ToLevel {
    ToLevel::mk(Level::max(u.to_level().clone(), v.to_level().clone()))
}

/// `ToLevel.imax`: `toLevel := .imax toLevel.{u} toLevel.{v}`
#[lean_obj::lean_export("Lean.ToLevel.imax")]
pub fn imax(u: ToLevel, v: ToLevel) -> ToLevel {
    ToLevel::mk(Level::imax(u.to_level().clone(), v.to_level().clone()))
}
