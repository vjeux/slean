//! Lean module `Lean.Elab.Tactic.AutoTry`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lean.Elab.Tactic.AutoTry.0.Lean.Elab.Tactic.AutoTry.Candidate")]
pub struct Candidate {
    kind: TriggerKind,
    r#ref: crate::init::prelude::Syntax,
    env: crate::lean::environment::LeanEnvironment,
    mctx: crate::lean::metavar_context::MetavarContext,
    opts: crate::lean::data::options::Options,
    naming_ctx: crate::lean::message::NamingContext,
    goal: crate::lean::expr::MVarId,
}

#[lean_obj::lean_enum("_private.Lean.Elab.Tactic.AutoTry.0.Lean.Elab.Tactic.AutoTry.TriggerKind")]
pub enum TriggerKind {
    UnsolvedGoal {
        tactic_seq: crate::init::prelude::Syntax,
        insert_pos: crate::init::prelude::PosRaw,
    },
    SorryTactic,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Candidate;
    pub struct TriggerKind;
}
