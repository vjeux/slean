//! Lean module `Lean.Elab.PreDefinition.TerminationHint`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.DecreasingBy")]
#[derive(LeanInhabited)]
#[lean(default = <DecreasingBy as DecreasingByApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing())))]
pub struct DecreasingBy {
    r#ref: crate::init::prelude::Syntax,
    tactic: crate::init::prelude::TSyntax,
}

#[lean_obj::lean_struct("Lean.Elab.PartialFixpoint")]
#[derive(LeanInhabited)]
#[lean(default = <PartialFixpoint as PartialFixpointApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::Option<crate::init::prelude::TSyntax> as crate::OptionApi<_>>::none(), crate::lean::elab::pre_definition::termination_hint::PartialFixpointType::PartialFixpoint))]
pub struct PartialFixpoint {
    r#ref: crate::init::prelude::Syntax,
    #[lean("term?")]
    term_q: crate::Option<crate::init::prelude::TSyntax>,
    #[lean(scalar = u8)]
    fixpoint_type: PartialFixpointType,
}

#[lean_obj::lean_enum("Lean.Elab.PartialFixpointType")]
#[derive(LeanInhabited)]
#[lean(default = crate::lean::elab::pre_definition::termination_hint::PartialFixpointType::PartialFixpoint)]
pub enum PartialFixpointType {
    PartialFixpoint,
    CoinductiveFixpoint,
    InductiveFixpoint,
}

#[lean_obj::lean_struct("Lean.Elab.TerminationBy")]
#[derive(LeanInhabited)]
#[lean(default = <TerminationBy as TerminationByApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), false, lean_obj::Value::into_obj(<lean_obj::LArray<lean_obj::Obj>>::new()), <crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing()), false))]
pub struct TerminationBy {
    r#ref: crate::init::prelude::Syntax,
    structural: bool,
    vars: lean_obj::Obj,
    body: crate::init::prelude::TSyntax,
    synthetic: bool,
}

#[lean_obj::lean_struct("Lean.Elab.TerminationHints")]
#[derive(LeanInhabited)]
#[lean(default = <TerminationHints as TerminationHintsApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::Option<crate::init::prelude::Syntax> as crate::OptionApi<_>>::none(), <crate::Option<TerminationBy> as crate::OptionApi<_>>::none(), <crate::Option<PartialFixpoint> as crate::OptionApi<_>>::none(), <crate::Option<DecreasingBy> as crate::OptionApi<_>>::none(), lean_obj::Nat::from_u64(0), true))]
pub struct TerminationHints {
    r#ref: crate::init::prelude::Syntax,
    #[lean("terminationBy??")]
    termination_by_q_q: crate::Option<crate::init::prelude::Syntax>,
    #[lean("terminationBy?")]
    termination_by_q: crate::Option<TerminationBy>,
    #[lean("partialFixpoint?")]
    partial_fixpoint_q: crate::Option<PartialFixpoint>,
    #[lean("decreasingBy?")]
    decreasing_by_q: crate::Option<DecreasingBy>,
    extra_params: lean_obj::Nat,
    warn_if_redundant: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DecreasingBy;
    pub struct PartialFixpoint;
    pub struct TerminationBy;
    pub struct TerminationHints;
}
