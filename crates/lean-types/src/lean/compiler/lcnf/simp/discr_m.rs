//! Lean module `Lean.Compiler.LCNF.Simp.DiscrM`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Compiler.LCNF.Simp.CtorInfo")]
pub enum CtorInfo {
    Ctor {
        val: crate::lean::declaration::ConstructorVal,
        args: lean_obj::LArray<crate::lean::compiler::lcnf::basic::Arg>,
    },
    NatVal {
        n: lean_obj::Nat,
    },
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.Simp.DiscrM.Context")]
pub struct Context {
    discr_ctor_map: lean_obj::Obj,
    ctor_discr_map: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CtorInfo;
    pub struct Context;
}
