//! Lean module `Lean.ExtraModUses`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.ExtraModUse")]
#[derive(LeanBEq, LeanHashable, LeanRepr)]
pub struct ExtraModUse {
    module: crate::init::prelude::Name,
    is_exported: bool,
    is_meta: bool,
}

#[lean_obj::lean_struct("Lean.IndirectModUse")]
#[derive(LeanBEq)]
pub struct IndirectModUse {
    kind: lean_obj::LString,
    decl_name: crate::init::prelude::Name,
}

/// `Hash`/`Eq` of [`ExtraModUse`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::ExtraModUse {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<ExtraModUse as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <ExtraModUse as lean_obj::Value>::cast_ref(a),
            <ExtraModUse as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ExtraModUse;
    pub struct IndirectModUse;
}
