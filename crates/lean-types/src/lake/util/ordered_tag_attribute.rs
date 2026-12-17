//! Lean module `Lake.Util.OrderedTagAttribute`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lake.OrderedTagAttribute")]
pub struct OrderedTagAttribute {
    attr: crate::lean::attributes::AttributeImpl,
    ext: crate::lean::environment::PersistentEnvExtension<
        crate::init::prelude::Name,
        crate::init::prelude::Name,
        lean_obj::LArray<crate::init::prelude::Name>,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct OrderedTagAttribute;
}
