//! Lean module `Lean.Meta.Tactic.Injection`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Meta.InjectionResult")]
pub enum InjectionResult {
    Solved,
    Subgoal {
        mvar_id: crate::lean::expr::MVarId,
        new_eqs: lean_obj::LArray<crate::lean::expr::FVarId>,
        remaining_names: crate::List<crate::init::prelude::Name>,
    },
}

#[lean_obj::lean_enum("Lean.Meta.InjectionResultCore")]
pub enum InjectionResultCore {
    Solved,
    Subgoal {
        mvar_id: crate::lean::expr::MVarId,
        num_new_eqs: lean_obj::Nat,
    },
}

#[lean_obj::lean_enum("Lean.Meta.InjectionsResult")]
pub enum InjectionsResult {
    Solved,
    Subgoal {
        mvar_id: crate::lean::expr::MVarId,
        remaining_names: crate::List<crate::init::prelude::Name>,
        forbidden: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct InjectionResult;
    pub struct InjectionResultCore;
    pub struct InjectionsResult;
}
