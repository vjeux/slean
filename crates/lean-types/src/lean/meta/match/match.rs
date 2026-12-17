//! Lean module `Lean.Meta.Match.Match`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Match.MkMatcherInput")]
pub struct MkMatcherInput {
    matcher_name: crate::init::prelude::Name,
    match_type: crate::lean::expr::Expr,
    discr_infos: lean_obj::LArray<crate::lean::meta::r#match::matcher_info::DiscrInfo>,
    lhss: crate::List<crate::lean::meta::r#match::basic::AltLHS>,
    is_splitter: crate::Option<crate::lean::meta::r#match::matcher_info::Overlaps>,
}

#[lean_obj::lean_struct("Lean.Meta.Match.State")]
pub struct State {
    used: crate::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat>,
    overlaps: crate::lean::meta::r#match::matcher_info::Overlaps,
    counter_examples: lean_obj::LArray<crate::List<crate::lean::meta::r#match::basic::Example>>,
}

#[lean_obj::lean_struct("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.MatcherKey")]
#[derive(LeanBEq, LeanHashable)]
pub struct MatcherKey {
    value: crate::lean::expr::Expr,
    compile: bool,
    is_private: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MkMatcherInput;
    pub struct State;
    pub struct MatcherKey;
}
