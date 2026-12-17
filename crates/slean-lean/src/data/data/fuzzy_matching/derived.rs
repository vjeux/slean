//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.FuzzyMatching.instInhabitedScore.default`: a scalar constant.
#[lean_obj::lean_export(
    "Lean.FuzzyMatching.instInhabitedScore.default",
    module = "Lean.Data.FuzzyMatching"
)]
pub fn lean_fuzzy_matching_inst_inhabited_score_default() -> u16 {
    0u16
}
/// `_private.Lean.Data.FuzzyMatching.0.Lean.FuzzyMatching.instInhabitedScore`: its default (a one-field class is its field), a scalar constant.
#[lean_obj::lean_export(
    "_private.Lean.Data.FuzzyMatching.0.Lean.FuzzyMatching.instInhabitedScore",
    module = "Lean.Data.FuzzyMatching"
)]
pub fn _private_lean_data_fuzzy_matching_0_lean_fuzzy_matching_inst_inhabited_score() -> u16 {
    lean_fuzzy_matching_inst_inhabited_score_default()
}
}
