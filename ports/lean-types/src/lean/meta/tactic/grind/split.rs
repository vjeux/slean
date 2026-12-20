//! Lean module `Lean.Meta.Tactic.Grind.Split`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Grind.SplitAnchorRefInfo")]
pub struct SplitAnchorRefInfo {
    num_digits: lean_obj::Nat,
    anchor: u64,
    ordinal: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.SplitCandidateAnchors")]
pub struct SplitCandidateAnchors {
    candidates: lean_obj::LArray<SplitCandidateWithAnchor>,
    num_digits: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.SplitCandidateWithAnchor")]
pub struct SplitCandidateWithAnchor {
    c: crate::lean::meta::tactic::grind::types::SplitInfo,
    num_cases: lean_obj::Nat,
    is_rec: bool,
    e: crate::lean::expr::Expr,
    anchor: u64,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.SplitStatus")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(borrowed(Repr))]
#[lean(default = <SplitStatus as SplitStatusApi>::resolved())]
pub enum SplitStatus {
    Resolved,
    NotReady,
    Ready {
        num_cases: lean_obj::Nat,
        is_rec: bool,
        try_postpone: bool,
    },
}

#[lean_obj::lean_enum("_private.Lean.Meta.Tactic.Grind.Split.0.Lean.Meta.Grind.SplitCandidate")]
pub enum SplitCandidate {
    None,
    Some {
        c: crate::lean::meta::tactic::grind::types::SplitInfo,
        num_cases: lean_obj::Nat,
        is_rec: bool,
        try_postpone: bool,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SplitAnchorRefInfo;
    pub struct SplitCandidateAnchors;
    pub struct SplitCandidateWithAnchor;
    pub struct SplitStatus;
    pub struct SplitCandidate;
}
