//! Lean module `Lean.Meta.Tactic.Grind.Main`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Grind.Params")]
pub struct Params {
    config: crate::init::grind::config::Config,
    identity: crate::init::prelude::Name,
    extensions: lean_obj::LArray<crate::lean::meta::tactic::grind::extension::ExtensionState>,
    extra: lean_obj::Obj,
    extra_inj: lean_obj::Obj,
    extra_facts: lean_obj::Obj,
    sym_prios: crate::lean::meta::tactic::grind::extension::SymbolPriorities,
    norm: crate::lean::meta::tactic::simp::types::Context,
    norm_procs: lean_obj::LArray<crate::lean::meta::tactic::simp::types::Simprocs>,
    #[lean("anchorRefs?")]
    anchor_refs_q:
        crate::Option<lean_obj::LArray<crate::lean::meta::tactic::grind::types::AnchorRef>>,
    interactive: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Result", carries)]
pub struct Result {
    identity: crate::init::prelude::Name,
    #[lean("failure?")]
    failure_q: crate::Option<crate::lean::meta::tactic::grind::types::Goal>,
    issues: crate::List<crate::lean::message::MessageData>,
    config: crate::init::grind::config::Config,
    counters: crate::lean::meta::tactic::grind::types::Counters,
    simp: crate::lean::meta::tactic::simp::types::Stats,
    split_diags: lean_obj::Obj,
    ematch_diags: lean_obj::Obj,
    rings: lean_obj::LArray<crate::lean::meta::sym::arith::types::CommRing>,
    num_branches: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Params;
    pub struct Result;
}
