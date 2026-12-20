//! `Lean.Elab.Deriving.*`: the deriving handlers.

use lean_types::init::prelude::{Name, NameApi};

pub mod basic;
pub mod beq;
pub mod dec_eq;
pub mod from_to_json;
// `hashable` and `to_expr` replaced by `Lean.Elab.Deriving.Meta.{Util,Hashable,ToExpr}` in Lean v4.38.
pub mod inhabited;
pub mod lawful_beq;
pub mod meta_hashable;
pub mod meta_to_expr;
pub mod meta_util;
pub mod nonempty;
pub mod ord;
pub mod refl_beq;
pub mod repr;
pub mod size_of;
// `to_expr` replaced by `Lean.Elab.Deriving.Meta.ToExpr` in Lean v4.38.
pub mod util;

/// The name `a.b.c` of its components.
pub(crate) fn dotted(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(crate::tactic::names::anonymous(), |n, s| {
            Name::str(n, lean_obj::LString::new(s))
        })
}
