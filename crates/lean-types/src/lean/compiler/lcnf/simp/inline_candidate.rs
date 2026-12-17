//! Lean module `Lean.Compiler.LCNF.Simp.InlineCandidate`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.Simp.InlineCandidateInfo")]
pub struct InlineCandidateInfo {
    is_local: bool,
    params: lean_obj::LArray<crate::lean::compiler::lcnf::basic::Param>,
    value: crate::lean::compiler::lcnf::basic::Code,
    f_type: crate::lean::expr::Expr,
    args: lean_obj::LArray<crate::lean::compiler::lcnf::basic::Arg>,
    if_reduce: bool,
    recursive: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct InlineCandidateInfo;
}
