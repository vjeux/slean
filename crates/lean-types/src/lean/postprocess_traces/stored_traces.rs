//! Lean module `Lean.PostprocessTraces.StoredTraces`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.PostprocessTraces.StoredTrace", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <StoredTrace as StoredTraceApi>::mk(<lean_obj::LArray<crate::lean::message::BaseMessage<crate::lean::message::MessageData>>>::new()))]
pub struct StoredTrace {
    messages:
        lean_obj::LArray<crate::lean::message::BaseMessage<crate::lean::message::MessageData>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct StoredTrace;
}
