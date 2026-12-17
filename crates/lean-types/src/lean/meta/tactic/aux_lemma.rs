//! Lean module `Lean.Meta.Tactic.AuxLemma`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.AuxLemmaKey")]
#[derive(LeanBEq, LeanHashable)]
pub struct AuxLemmaKey {
    r#type: crate::lean::expr::Expr,
    is_private: bool,
    defeq: bool,
}

#[lean_obj::lean_struct("Lean.Meta.AuxLemmas", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <AuxLemmas as AuxLemmasApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct AuxLemmas {
    lemmas: lean_obj::Obj,
}

/// `Hash`/`Eq` of [`AuxLemmaKey`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::AuxLemmaKey {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<AuxLemmaKey as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <AuxLemmaKey as lean_obj::Value>::cast_ref(a),
            <AuxLemmaKey as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AuxLemmaKey;
    pub struct AuxLemmas;
}
