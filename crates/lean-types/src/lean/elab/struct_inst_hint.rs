//! Lean module `Lean.Elab.StructInstHint`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "_private.Lean.Elab.StructInstHint.0.Lean.Elab.Term.StructInst.FieldsHintView"
)]
pub struct FieldsHintView {
    #[lean("initFieldPos?")]
    init_field_pos_q: crate::Option<crate::init::prelude::PosRaw>,
    #[lean("lastFieldTailPos?")]
    last_field_tail_pos_q: crate::Option<crate::init::prelude::PosRaw>,
    has_with: bool,
    num_fields: lean_obj::Nat,
    opening_pos: crate::init::prelude::PosRaw,
    leader_pos: crate::init::prelude::PosRaw,
    leader_tail_pos: crate::init::prelude::PosRaw,
    closing_pos: crate::init::prelude::PosRaw,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct FieldsHintView;
}
