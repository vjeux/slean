//! Lean module `Lean.Elab.Tactic.Do.Internal.VCGen.Frontend`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct(
    "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Frontend.0.Lean.Elab.Tactic.Do.Internal.ParsedArgs"
)]
pub struct ParsedArgs {
    config: crate::lean_std::tactic::r#do::syntax::Config,
    ctx: crate::lean::elab::tactic::r#do::internal::vc_gen::context::Context,
    scope: crate::lean::elab::tactic::r#do::internal::vc_gen::context::Scope,
    #[lean("invariantAlts?")]
    invariant_alts_q: crate::Option<
        crate::lean_std::data::hash_map::basic::HashMap<
            lean_obj::Nat,
            crate::init::prelude::Syntax,
        >,
    >,
    #[lean("frameDB")]
    frame_db: crate::lean::elab::tactic::r#do::internal::vc_gen::context::FrameDB,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ParsedArgs;
}
