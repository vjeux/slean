//! Lean module `Lean.Compiler.LCNF.FixedParams`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Compiler.LCNF.FixedParams.AbsValue")]
#[derive(LeanBEq, LeanHashable, LeanInhabited)]
#[lean(default = <AbsValue as AbsValueApi>::top())]
pub enum AbsValue {
    Top,
    Erased,
    Val { i: lean_obj::Nat },
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.FixedParams.Context")]
pub struct Context {
    decls: lean_obj::LArray<crate::lean::compiler::lcnf::basic::Decl>,
    main: crate::lean::compiler::lcnf::basic::Decl,
    assignment: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.FixedParams.State")]
pub struct State {
    visited: crate::lean_std::data::hash_set::basic::HashSet<
        crate::Prod<crate::init::prelude::Name, lean_obj::LArray<AbsValue>>,
    >,
    fixed: lean_obj::LArray<crate::Boxed<bool>>,
}

/// `Hash`/`Eq` of [`AbsValue`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::AbsValue {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<AbsValue as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <AbsValue as lean_obj::Value>::cast_ref(a),
            <AbsValue as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AbsValue;
    pub struct Context;
    pub struct State;
}
