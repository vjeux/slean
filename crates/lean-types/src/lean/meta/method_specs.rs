//! Lean module `Lean.Meta.MethodSpecs`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.MethodSpecsAttrData")]
#[derive(LeanInhabited)]
#[lean(default = <MethodSpecsAttrData as MethodSpecsAttrDataApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), false))]
pub struct MethodSpecsAttrData {
    cls_name: crate::init::prelude::Name,
    private_specs: bool,
}

#[lean_obj::lean_struct("_private.Lean.Meta.MethodSpecs.0.Lean.MethodSpecTheorem")]
pub struct MethodSpecTheorem {
    name: crate::init::prelude::Name,
    level_params: crate::List<crate::init::prelude::Name>,
    r#type: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("_private.Lean.Meta.MethodSpecs.0.Lean.MethodSpecsInfo")]
pub struct MethodSpecsInfo {
    cls_name: crate::init::prelude::Name,
    private_specs: bool,
    field_impls:
        lean_obj::LArray<crate::Prod<crate::init::prelude::Name, crate::init::prelude::Name>>,
    thms: lean_obj::LArray<MethodSpecTheorem>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MethodSpecsAttrData;
    pub struct MethodSpecTheorem;
    pub struct MethodSpecsInfo;
}
