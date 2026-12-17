//! Lean module `Std.Tactic.BVDecide.LRAT.Internal.Assignment`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Std.Tactic.BVDecide.LRAT.Internal.AssignValue")]
#[lean(skip(Elim))]
pub enum AssignValue {
    Unassigned,
    True,
    False,
}

#[lean_obj::lean_struct("Std.Tactic.BVDecide.LRAT.Internal.Assignment", trivial)]
pub struct Assignment {
    assign:
        crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, crate::Boxed<AssignValue>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Assignment;
}
