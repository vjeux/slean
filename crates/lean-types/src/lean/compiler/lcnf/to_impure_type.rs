//! Lean module `Lean.Compiler.LCNF.ToImpureType`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Compiler.LCNF.CtorFieldInfo")]
#[derive(LeanInhabited)]
#[lean(default = <CtorFieldInfo as CtorFieldInfoApi>::erased())]
pub enum CtorFieldInfo {
    Erased,
    Object {
        i: lean_obj::Nat,
        r#type: crate::lean::expr::Expr,
    },
    Usize {
        i: lean_obj::Nat,
    },
    Scalar {
        sz: lean_obj::Nat,
        offset: lean_obj::Nat,
        r#type: crate::lean::expr::Expr,
    },
    Void,
    Spilled {
        depth: lean_obj::Nat,
        i: lean_obj::Nat,
        r#type: crate::lean::expr::Expr,
    },
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.CtorLayout")]
#[derive(LeanInhabited)]
#[lean(default = <CtorLayout as CtorLayoutApi>::mk(<crate::lean::compiler::lcnf::basic::CtorInfo as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<CtorFieldInfo>>::new()))]
pub struct CtorLayout {
    ctor_info: crate::lean::compiler::lcnf::basic::CtorInfo,
    field_info: lean_obj::LArray<CtorFieldInfo>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CtorFieldInfo;
    pub struct CtorLayout;
}
