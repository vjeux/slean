//! Lean module `Lean.Elab.AssertExists`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Command.AssertExists")]
#[derive(LeanBEq, LeanHashable)]
pub struct AssertExists {
    is_decl: bool,
    given_name: crate::init::prelude::Name,
    mod_name: crate::init::prelude::Name,
}

/// `Hash`/`Eq` of [`AssertExists`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::AssertExists {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<AssertExists as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <AssertExists as lean_obj::Value>::cast_ref(a),
            <AssertExists as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AssertExists;
}
