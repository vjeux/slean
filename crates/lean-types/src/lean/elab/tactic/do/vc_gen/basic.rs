//! Lean module `Lean.Elab.Tactic.Do.VCGen.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.Context")]
pub struct Context {
    config: crate::lean_std::tactic::r#do::syntax::Config,
    spec_thms: crate::lean::elab::tactic::r#do::attr::DoSpecAttrSpecTheorems,
    simp_ctx: crate::lean::meta::tactic::simp::types::Context,
    simprocs: lean_obj::LArray<crate::lean::meta::tactic::simp::types::Simprocs>,
    jps: lean_obj::Obj,
    initial_ctx_size: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.Elab.Tactic.Do.Fuel")]
#[derive(LeanDecidableEq)]
pub enum Fuel {
    Limited { n: lean_obj::Nat },
    Unlimited,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.JumpSiteInfo")]
pub struct JumpSiteInfo {
    num_join_params: lean_obj::Nat,
    alt_idx: lean_obj::Nat,
    alt_params: lean_obj::LArray<crate::lean::expr::Expr>,
    alt_l_ctx_idx: lean_obj::Nat,
    hyps: crate::lean::expr::MVarId,
    join_prf: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.State")]
pub struct State {
    fuel: Fuel,
    simp_state: crate::lean::meta::tactic::simp::types::State,
    invariants: lean_obj::LArray<crate::lean::expr::MVarId>,
    vcs: lean_obj::LArray<crate::lean::expr::MVarId>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct Fuel;
    pub struct JumpSiteInfo;
    pub struct State;
}
