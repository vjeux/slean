//! Lean module `Lean.Elab.PreDefinition.WF.GuessLex`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Elab.WF.GuessLex.BasicMeasure")]
#[derive(LeanInhabited)]
#[lean(default =<BasicMeasure as BasicMeasureApi>:: mk (< crate::lean::elab::pre_definition::termination_measure::TerminationMeasure as crate::derive::Inhabited>:: default_value () ,<MeasureCmp as crate::derive::Inhabited>:: default_value ()))]
pub struct BasicMeasure {
    to_termination_measure:
        crate::lean::elab::pre_definition::termination_measure::TerminationMeasure,
    cmp: MeasureCmp,
}

#[lean_obj::lean_enum("Lean.Elab.WF.GuessLex.GuessLexRel")]
#[derive(LeanRepr)]
pub enum GuessLexRel {
    Lt,
    Eq,
    Le,
    #[lean("no_idea")]
    NoIdea,
}

#[lean_obj::lean_enum("Lean.Elab.WF.GuessLex.MutualMeasure")]
pub enum MutualMeasure {
    Args(lean_obj::LArray<lean_obj::Nat>),
    Func(lean_obj::Nat),
}

#[lean_obj::lean_struct(
    "Lean.Elab.WF.GuessLex.RecCallCache",
    ctor = "Lean.Elab.WF.GuessLex.RecCallCache.mk''"
)]
pub struct RecCallCache {
    caller_name: crate::init::prelude::Name,
    #[lean("decrTactic?")]
    decr_tactic_q: crate::Option<crate::lean::elab::pre_definition::termination_hint::DecreasingBy>,
    caller_measures: lean_obj::LArray<BasicMeasure>,
    callee_measures: lean_obj::LArray<BasicMeasure>,
    rcc: RecCallWithContext,
    cache: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Elab.WF.GuessLex.RecCallWithContext")]
pub struct RecCallWithContext {
    r#ref: crate::init::prelude::Syntax,
    caller: lean_obj::Nat,
    params: lean_obj::LArray<crate::lean::expr::Expr>,
    callee: lean_obj::Nat,
    args: lean_obj::LArray<crate::lean::expr::Expr>,
    ctxt: SavedLocalContext,
}

#[lean_obj::lean_struct("Lean.Elab.WF.GuessLex.SavedLocalContext")]
pub struct SavedLocalContext {
    saved_local_context: crate::lean::local_context::LocalContext,
    saved_local_instances: lean_obj::LArray<crate::lean::metavar_context::LocalInstance>,
    saved_state: crate::lean::meta::basic::SavedState,
}

#[lean_obj::lean_enum("Lean.Elab.WF.GuessLex.MeasureCmp")]
#[derive(LeanInhabited)]
#[lean(default =<MeasureCmp as MeasureCmpApi>:: nat (< crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ())))]
pub enum MeasureCmp {
    Nat { nat_fn: crate::lean::expr::Expr },
    WfRel,
}

#[lean_obj::lean_enum("Lean.Elab.WF.GuessLex.ParamWFRel")]
#[derive(LeanBEq)]
pub enum ParamWFRel {
    SizeOf,
    Custom,
    Unusable,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BasicMeasure;
    pub struct MutualMeasure;
    pub struct RecCallCache;
    pub struct RecCallWithContext;
    pub struct SavedLocalContext;
    pub struct MeasureCmp;
}
