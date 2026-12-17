//! Lean module `Lean.Elab.Structure`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Elab.Command.Structure.StructFieldDefault")]
#[derive(LeanRepr)]
pub enum StructFieldDefault {
    OptParam { value: crate::lean::expr::Expr },
    AutoParam { tactic: crate::lean::expr::Expr },
}

#[lean_obj::lean_struct("Lean.Elab.Command.Structure.StructFieldInfo")]
#[derive(LeanInhabited)]
#[lean(default = <StructFieldInfo as StructFieldInfoApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <StructFieldKind as crate::derive::Inhabited>::default_value(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::lean::expr::BinderInfo as crate::derive::Inhabited>::default_value(), lean_obj::Value::into_obj(<crate::lean_std::data::d_hash_map::raw_def::Raw<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<lean_obj::Obj, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<lean_obj::Obj, lean_obj::Obj>>::nil(); 16]))), lean_obj::Nat::from_u64(0), <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<StructFieldDefault> as crate::OptionApi<_>>::none(), <crate::Option<crate::init::prelude::Name> as crate::OptionApi<_>>::none(), lean_obj::LArray::from_vec(vec![]), <crate::Option<StructFieldDefault> as crate::OptionApi<_>>::none()))]
pub struct StructFieldInfo {
    r#ref: crate::init::prelude::Syntax,
    name: crate::init::prelude::Name,
    kind: StructFieldKind,
    decl_name: crate::init::prelude::Name,
    #[lean(scalar = u8)]
    binfo: crate::lean::expr::BinderInfo,
    param_info_overrides: lean_obj::Obj,
    num_binders: lean_obj::Nat,
    source_struct_names: crate::List<crate::init::prelude::Name>,
    fvar: crate::lean::expr::Expr,
    #[lean("projExpr?")]
    proj_expr_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("default?")]
    default_q: crate::Option<StructFieldDefault>,
    #[lean("projFn?")]
    proj_fn_q: crate::Option<crate::init::prelude::Name>,
    inherited_defaults:
        lean_obj::LArray<crate::Prod<crate::init::prelude::Name, StructFieldDefault>>,
    #[lean("resolvedDefault?")]
    resolved_default_q: crate::Option<StructFieldDefault>,
}

#[lean_obj::lean_enum("Lean.Elab.Command.Structure.StructFieldKind")]
#[derive(LeanRepr, LeanInhabited, LeanDecidableEq)]
#[lean(default = <StructFieldKind as StructFieldKindApi>::new_field())]
pub enum StructFieldKind {
    NewField,
    CopiedField,
    FromSubobject,
    Subobject {
        struct_name: crate::init::prelude::Name,
    },
    OtherParent {
        struct_name: crate::init::prelude::Name,
    },
}

#[lean_obj::lean_struct("Lean.Elab.Command.Structure.StructFieldView")]
pub struct StructFieldView {
    r#ref: crate::init::prelude::Syntax,
    modifiers: crate::lean::elab::decl_modifiers::Modifiers,
    #[lean(scalar = u8)]
    binder_info: crate::lean::expr::BinderInfo,
    decl_name: crate::init::prelude::Name,
    name_id: crate::init::prelude::Syntax,
    name: crate::init::prelude::Name,
    raw_name: crate::init::prelude::Name,
    binders: crate::init::prelude::Syntax,
    #[lean("type?")]
    type_q: crate::Option<crate::init::prelude::Syntax>,
    #[lean("default?")]
    default_q: crate::Option<StructFieldViewDefault>,
}

#[lean_obj::lean_enum("Lean.Elab.Command.Structure.StructFieldViewDefault")]
pub enum StructFieldViewDefault {
    OptParam {
        value: crate::init::prelude::Syntax,
    },
    AutoParam {
        tactic: crate::init::prelude::Syntax,
    },
}

#[lean_obj::lean_struct("Lean.Elab.Command.Structure.StructParentInfo")]
#[derive(LeanInhabited)]
#[lean(default = <StructParentInfo as StructParentInfoApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), false, <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), false))]
pub struct StructParentInfo {
    r#ref: crate::init::prelude::Syntax,
    add_term_info: bool,
    fvar: crate::lean::expr::Expr,
    struct_name: crate::init::prelude::Name,
    name: crate::init::prelude::Name,
    decl_name: crate::init::prelude::Name,
    subobject: bool,
}

#[lean_obj::lean_struct("Lean.Elab.Command.Structure.StructParentView")]
pub struct StructParentView {
    r#ref: crate::init::prelude::Syntax,
    proj_ref: crate::init::prelude::Syntax,
    #[lean("name?")]
    name_q: crate::Option<crate::init::prelude::Name>,
    #[lean("rawName?")]
    raw_name_q: crate::Option<crate::init::prelude::Name>,
    r#type: crate::init::prelude::Syntax,
}

#[lean_obj::lean_struct("Lean.Elab.Command.Structure.StructView")]
#[derive(LeanInhabited)]
#[lean(default = <StructView as StructViewApi>::mk(<crate::lean::elab::mutual_inductive::InductiveView as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<StructParentView>>::new(), <lean_obj::LArray<StructFieldView>>::new()))]
pub struct StructView {
    to_inductive_view: crate::lean::elab::mutual_inductive::InductiveView,
    parents: lean_obj::LArray<StructParentView>,
    fields: lean_obj::LArray<StructFieldView>,
}

#[lean_obj::lean_struct("_private.Lean.Elab.Structure.0.Lean.Elab.Command.Structure.State")]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Elab.Command.Structure.instInhabitedState"))]
#[lean(default = <State as StateApi>::mk(lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf())))]
pub struct State {
    parents: lean_obj::LArray<StructParentInfo>,
    fields: lean_obj::LArray<StructFieldInfo>,
    field_idx: lean_obj::Obj,
    ancestor_field_idx: lean_obj::Obj,
    fvar_id_field_idx: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct StructFieldDefault;
    pub struct StructFieldInfo;
    pub struct StructFieldKind;
    pub struct StructFieldView;
    pub struct StructFieldViewDefault;
    pub struct StructParentInfo;
    pub struct StructParentView;
    pub struct StructView;
    pub struct State;
}
