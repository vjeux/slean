//! Lean module `Lean.Compiler.ExternAttr`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.ExternAttrData", trivial)]
#[derive(LeanBEq, LeanHashable, LeanInhabited)]
#[lean(default = <ExternAttrData as ExternAttrDataApi>::mk(<crate::List<ExternEntry> as crate::ListApi<_>>::nil()))]
pub struct ExternAttrData {
    entries: crate::List<ExternEntry>,
}

#[lean_obj::lean_enum("Lean.ExternEntry")]
#[derive(LeanBEq, LeanHashable)]
pub enum ExternEntry {
    Adhoc {
        backend: crate::init::prelude::Name,
    },
    Inline {
        backend: crate::init::prelude::Name,
        pattern: lean_obj::LString,
    },
    Standard {
        backend: crate::init::prelude::Name,
        r#fn: lean_obj::LString,
    },
    Opaque,
}

/// `Hash`/`Eq` of [`ExternAttrData`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::ExternAttrData {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<ExternAttrData as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <ExternAttrData as lean_obj::Value>::cast_ref(a),
            <ExternAttrData as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// `Hash`/`Eq` of [`ExternEntry`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::ExternEntry {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<ExternEntry as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <ExternEntry as lean_obj::Value>::cast_ref(a),
            <ExternEntry as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ExternAttrData;
    pub struct ExternEntry;
}
