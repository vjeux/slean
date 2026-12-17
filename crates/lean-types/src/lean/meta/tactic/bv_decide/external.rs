//! Lean module `Lean.Meta.Tactic.BVDecide.External`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.External.SatOptions")]
pub struct SatOptions {
    configuration: lean_obj::LString,
    long_options: lean_obj::LArray<lean_obj::LString>,
    options: lean_obj::LArray<crate::Prod<lean_obj::LString, crate::Boxed<u32>>>,
}

#[lean_obj::lean_enum("Lean.Meta.Tactic.BVDecide.External.SolverResult")]
pub enum SolverResult {
    Sat {
        assignment: lean_obj::LArray<crate::Prod<crate::Boxed<bool>, lean_obj::Nat>>,
    },
    Unsat,
}

#[lean_obj::lean_enum("Lean.Meta.Tactic.BVDecide.External.TimedOut")]
pub enum TimedOut<T0> {
    Success { x: T0 },
    Timeout,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SatOptions;
    pub struct SolverResult;
    pub struct TimedOut<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
