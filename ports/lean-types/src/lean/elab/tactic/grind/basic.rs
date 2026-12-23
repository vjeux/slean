//! Lean module `Lean.Elab.Tactic.Grind.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Elab.Tactic.Grind.Cache")]
pub struct Cache {
    backward_rule_name: lean_obj::Obj,
    backward_rule_syntax: lean_obj::Obj,
    simp_state: crate::lean_std::data::hash_map::basic::HashMap<
        SimpCacheKey,
        crate::lean::meta::sym::simp::simp_m::State,
    >,
    dsimp_state: crate::lean_std::data::hash_map::basic::HashMap<
        DSimpCacheKey,
        crate::lean::meta::sym::d_simp::d_simp_m::State,
    >,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Grind.Context")]
pub struct Context {
    to_context: crate::lean::elab::tactic::basic::Context,
    ctx: crate::lean::meta::tactic::grind::types::Context,
    sctx: crate::lean::meta::sym::sym_m::Context,
    methods: crate::lean::meta::tactic::grind::types::Methods,
    params: crate::lean::meta::tactic::grind::main::Params,
    sym: bool,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Grind.DSimpArgs")]
#[derive(LeanBEq, LeanHashable)]
pub struct DSimpArgs {
    fvar_ids: lean_obj::LArray<crate::lean::expr::FVarId>,
    zeta_delta_all: bool,
    decl_names: lean_obj::LArray<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Grind.DSimpCacheKey")]
#[derive(LeanBEq, LeanHashable)]
pub struct DSimpCacheKey {
    variant: crate::init::prelude::Name,
    args: DSimpArgs,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Grind.EvalTacticFailure", carries)]
pub struct EvalTacticFailure {
    exception: crate::lean::exception::Exception,
    state: SavedState,
}

#[lean_obj::lean_enum("Lean.Elab.Tactic.Grind.ExtraTheorem")]
#[derive(LeanBEq, LeanHashable)]
pub enum ExtraTheorem {
    Const {
        decl_name: crate::init::prelude::Name,
    },
    Fvar {
        fvar_id: crate::lean::expr::FVarId,
    },
}

#[lean_obj::lean_enum("Lean.Elab.Tactic.Grind.LiftActionCoreResult")]
pub enum LiftActionCoreResult {
    Closed,
    Subgoals,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Grind.SavedState", carries)]
pub struct SavedState {
    term: crate::lean::elab::term::term_elab_m::TermSavedState,
    tactic: State,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Grind.SimpCacheKey")]
#[derive(LeanBEq, LeanHashable)]
pub struct SimpCacheKey {
    variant: crate::init::prelude::Name,
    extras: lean_obj::LArray<ExtraTheorem>,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Grind.State", state = 4, carries)]
pub struct State {
    sym_state: crate::lean::meta::sym::sym_m::SymState,
    grind_state: crate::lean::meta::tactic::grind::types::GrindState,
    goals: crate::List<crate::lean::meta::tactic::grind::types::Goal>,
    cache: Cache,
}

/// `Hash`/`Eq` of [`DSimpArgs`] from Lean's derived instances, lean-derive's (spec 016).
impl lean_obj::HashEq for kinds::DSimpArgs {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<DSimpArgs as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <DSimpArgs as lean_obj::Value>::cast_ref(a),
            <DSimpArgs as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// `Hash`/`Eq` of [`DSimpCacheKey`] from Lean's derived instances, lean-derive's (spec 016).
impl lean_obj::HashEq for kinds::DSimpCacheKey {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<DSimpCacheKey as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <DSimpCacheKey as lean_obj::Value>::cast_ref(a),
            <DSimpCacheKey as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// `Hash`/`Eq` of [`ExtraTheorem`] from Lean's derived instances, lean-derive's (spec 016).
impl lean_obj::HashEq for kinds::ExtraTheorem {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<ExtraTheorem as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <ExtraTheorem as lean_obj::Value>::cast_ref(a),
            <ExtraTheorem as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// `Hash`/`Eq` of [`SimpCacheKey`] from Lean's derived instances, lean-derive's (spec 016).
impl lean_obj::HashEq for kinds::SimpCacheKey {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<SimpCacheKey as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <SimpCacheKey as lean_obj::Value>::cast_ref(a),
            <SimpCacheKey as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Cache;
    pub struct Context;
    pub struct DSimpArgs;
    pub struct DSimpCacheKey;
    pub struct EvalTacticFailure;
    pub struct ExtraTheorem;
    pub struct SavedState;
    pub struct SimpCacheKey;
    pub struct State;
}
