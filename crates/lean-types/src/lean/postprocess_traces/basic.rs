//! Lean module `Lean.PostprocessTraces.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.PostprocessTraces.TraceTree")]
pub enum TraceTree {
    Node {
        data: crate::lean::message::TraceData,
        msg: crate::lean::message::MessageData,
        children: lean_obj::LArray<TraceTree>,
        wrap: lean_obj::Obj,
    },
    Leaf {
        msg: crate::lean::message::MessageData,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct TraceTree;
}
