//! Lean's match compiler and the auxiliary constructions of inductive types, ported to Rust
//! over lean-types and lean-obj (SAFETY.md tier 3; owner: meta-match):
//! `Lean.Meta.Match.*`, `Lean.Meta.Constructions.*`, `Lean.Meta.IndPredBelow` and
//! `Lean.Meta.SizeOf`. One Rust file per Lean file, one function per definition, same names and
//! order. Module paths mirror Lean's below `Lean.Meta`: the port of `Lean.Meta.Match.Basic` is
//! [`match_::basic`]. Each ported declaration's C entry is its function's `#[lean_export]`
//! attribute (spec 016 FR67; `pending` until its batch's landing gate).

#![forbid(unsafe_code)]

pub mod meta_startup;

pub mod constructions;
pub mod ind_pred_below;
pub mod match_;
pub mod match_startup;
pub mod names;
pub mod options_startup;
pub mod shell;
pub mod size_of;
pub mod util;

pub mod with_ptr_eq;
