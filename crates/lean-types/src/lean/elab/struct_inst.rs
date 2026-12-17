//! Lean module `Lean.Elab.StructInst`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Term.StructInst.ExplicitSourceView")]
#[derive(LeanInhabited)]
#[lean(default = <ExplicitSourceView as ExplicitSourceViewApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous()))]
pub struct ExplicitSourceView {
    stx: crate::init::prelude::Syntax,
    fvar: crate::lean::expr::Expr,
    struct_name: crate::init::prelude::Name,
}

#[lean_obj::lean_enum("Lean.Elab.Term.StructInst.FieldLHS")]
#[derive(LeanInhabited)]
#[lean(default = <FieldLHS as FieldLHSApi>::field_name(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing()))]
pub enum FieldLHS {
    FieldName {
        ident: crate::init::prelude::Syntax,
    },
    ParentFieldName {
        r#ref: crate::init::prelude::Syntax,
        struct_name: crate::init::prelude::Name,
        name: crate::init::prelude::Name,
    },
    FieldIndex {
        r#ref: crate::init::prelude::Syntax,
        idx: lean_obj::Nat,
    },
    ModifyOp {
        r#ref: crate::init::prelude::Syntax,
        index: crate::init::prelude::Syntax,
    },
}

#[lean_obj::lean_struct("Lean.Elab.Term.StructInst.FieldView")]
#[derive(LeanInhabited)]
#[lean(default = <FieldView as FieldViewApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::List<FieldLHS> as crate::ListApi<_>>::nil(), <crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing())))]
pub struct FieldView {
    r#ref: crate::init::prelude::Syntax,
    lhs: crate::List<FieldLHS>,
    val: crate::init::prelude::TSyntax,
}

#[lean_obj::lean_struct("Lean.Elab.Term.StructInst.SourcesView")]
#[derive(LeanInhabited)]
#[lean(default = <SourcesView as SourcesViewApi>::mk(<lean_obj::LArray<ExplicitSourceView>>::new(), <crate::Option<crate::init::prelude::Syntax> as crate::OptionApi<_>>::none(), false))]
pub struct SourcesView {
    explicit: lean_obj::LArray<ExplicitSourceView>,
    implicit: crate::Option<crate::init::prelude::Syntax>,
    use_inhabited: bool,
}

#[lean_obj::lean_struct("Lean.Elab.Term.StructInst.StructInstView")]
#[derive(LeanInhabited)]
#[lean(default = <StructInstView as StructInstViewApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <lean_obj::LArray<FieldView>>::new(), <SourcesView as crate::derive::Inhabited>::default_value()))]
pub struct StructInstView {
    r#ref: crate::init::prelude::Syntax,
    fields: lean_obj::LArray<FieldView>,
    sources: SourcesView,
}

#[lean_obj::lean_struct(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.CtorHeaderResult"
)]
pub struct CtorHeaderResult {
    ctor_fn: crate::lean::expr::Expr,
    ctor_fn_type: crate::lean::expr::Expr,
    struct_type: crate::lean::expr::Expr,
    levels: crate::List<crate::lean::level::Level>,
    params: lean_obj::LArray<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.ExpandedField")]
pub struct ExpandedField {
    r#ref: crate::init::prelude::Syntax,
    name: crate::init::prelude::Name,
    val: ExpandedFieldVal,
}

#[lean_obj::lean_enum("_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.ExpandedFieldVal")]
pub enum ExpandedFieldVal {
    Term {
        stx: crate::init::prelude::TSyntax,
    },
    Proj {
        fvar_id: crate::lean::expr::FVarId,
        stx: crate::init::prelude::TSyntax,
        parent_struct_name: crate::init::prelude::Name,
        parent_field_name: crate::init::prelude::Name,
    },
    Source {
        fvar: crate::lean::expr::Expr,
    },
    Nested {
        field_views: lean_obj::LArray<FieldView>,
        sources: lean_obj::LArray<ExplicitSourceView>,
        extra_refs: lean_obj::LArray<crate::init::prelude::Syntax>,
    },
}

#[lean_obj::lean_struct("_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.PendingField")]
pub struct PendingField {
    field_name: crate::init::prelude::Name,
    field_type: crate::lean::expr::Expr,
    required: bool,
    #[lean("val?")]
    val_q: crate::Option<
        crate::Prod<
            crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
            crate::lean::expr::Expr,
        >,
    >,
}

#[lean_obj::lean_struct("_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.SavedState")]
pub struct SavedState {
    term_state: crate::lean::elab::term::term_elab_m::TermSavedState,
    state: StructInstState,
}

#[lean_obj::lean_struct(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.StructInstContext"
)]
pub struct StructInstContext {
    view_: StructInstView,
    use_parent_instance_fields: bool,
    use_defaults: bool,
    use_inhabited: bool,
    unsynthesized_as_m_vars: bool,
    struct_name: crate::init::prelude::Name,
    struct_type: crate::lean::expr::Expr,
    levels: crate::List<crate::lean::level::Level>,
    params: lean_obj::LArray<crate::lean::expr::Expr>,
    val: crate::lean::expr::Expr,
    field_views: lean_obj::Obj,
}

#[lean_obj::lean_struct(
    "_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.StructInstState"
)]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Elab.Term.StructInst.instInhabitedStructInstState"))]
#[lean(default = <StructInstState as StructInstStateApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name> as crate::lean_std::data::tree_set::basic::TreeSetApi<crate::init::prelude::Name>>::mk(<crate::lean_std::data::tree_map::basic::TreeMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::tree_map::basic::TreeMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<crate::init::prelude::Name, lean_obj::Obj>>::leaf()))), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), lean_obj::LArray::from_vec(vec![])))]
pub struct StructInstState {
    r#type: crate::lean::expr::Expr,
    struct_name_set: crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
    field_map: lean_obj::Obj,
    fields: lean_obj::LArray<crate::lean::expr::Expr>,
    inst_m_vars: lean_obj::LArray<crate::lean::expr::MVarId>,
    lifted_f_vars: lean_obj::LArray<crate::lean::expr::Expr>,
    lifted_f_var_remap: lean_obj::Obj,
    opt_param_fields: lean_obj::LArray<
        crate::Prod<
            crate::init::prelude::Name,
            crate::Prod<crate::lean::expr::Expr, crate::Boxed<bool>>,
        >,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ExplicitSourceView;
    pub struct FieldLHS;
    pub struct FieldView;
    pub struct SourcesView;
    pub struct StructInstView;
    pub struct CtorHeaderResult;
    pub struct ExpandedField;
    pub struct ExpandedFieldVal;
    pub struct PendingField;
    pub struct SavedState;
    pub struct StructInstContext;
    pub struct StructInstState;
}
