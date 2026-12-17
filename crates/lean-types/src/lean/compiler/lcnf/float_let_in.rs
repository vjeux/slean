//! Lean module `Lean.Compiler.LCNF.FloatLetIn`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.FloatLetIn.BaseFloatContext", trivial)]
pub struct BaseFloatContext {
    decls: crate::List<crate::lean::compiler::lcnf::basic::CodeDecl>,
}

#[lean_obj::lean_enum("Lean.Compiler.LCNF.FloatLetIn.Decision")]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(default = <Decision as DecisionApi>::arm(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous()))]
pub enum Decision {
    Arm { name: crate::init::prelude::Name },
    Default,
    Dont,
    Unknown,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.FloatLetIn.FloatState")]
pub struct FloatState {
    decision: crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::FVarId, Decision>,
    new_arms: crate::lean_std::data::hash_map::basic::HashMap<
        Decision,
        crate::List<crate::lean::compiler::lcnf::basic::CodeDecl>,
    >,
}

/// `Hash`/`Eq` of [`Decision`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::Decision {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<Decision as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <Decision as lean_obj::Value>::cast_ref(a),
            <Decision as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BaseFloatContext;
    pub struct Decision;
    pub struct FloatState;
}
