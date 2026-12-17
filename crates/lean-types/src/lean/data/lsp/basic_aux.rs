//! Lean module `Lean.Data.Lsp.BasicAux`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Lsp.Position")]
#[derive(LeanToJson, LeanFromJson, LeanBEq, LeanHashable, LeanRepr, LeanInhabited, LeanOrd)]
#[lean(default = <Position as PositionApi>::mk(lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0)))]
pub struct Position {
    line: lean_obj::Nat,
    character: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Lsp.Range")]
#[derive(LeanToJson, LeanFromJson, LeanBEq, LeanHashable, LeanRepr, LeanInhabited, LeanOrd)]
#[lean(default = <Range as RangeApi>::mk(<Position as crate::derive::Inhabited>::default_value(), <Position as crate::derive::Inhabited>::default_value()))]
pub struct Range {
    start: Position,
    end: Position,
}

/// `Hash`/`Eq` of [`Position`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::Position {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<Position as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <Position as lean_obj::Value>::cast_ref(a),
            <Position as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// `Hash`/`Eq` of [`Range`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::Range {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<Range as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <Range as lean_obj::Value>::cast_ref(a),
            <Range as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Position;
    pub struct Range;
}
