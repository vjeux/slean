//! Lean module `Lean.Elab.MutualInductive`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Command.ComputedFieldView")]
pub struct ComputedFieldView {
    r#ref: crate::init::prelude::Syntax,
    modifiers: crate::init::prelude::Syntax,
    field_id: crate::init::prelude::Name,
    r#type: crate::init::prelude::TSyntax,
    match_alts: crate::init::prelude::TSyntax,
}

#[lean_obj::lean_struct("Lean.Elab.Command.CtorView")]
#[derive(LeanInhabited)]
#[lean(default = <CtorView as CtorViewApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::lean::elab::decl_modifiers::Modifiers as crate::derive::Inhabited>::default_value(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::Option<crate::init::prelude::Syntax> as crate::OptionApi<_>>::none()))]
pub struct CtorView {
    r#ref: crate::init::prelude::Syntax,
    modifiers: crate::lean::elab::decl_modifiers::Modifiers,
    decl_name: crate::init::prelude::Name,
    decl_id: crate::init::prelude::Syntax,
    binders: crate::init::prelude::Syntax,
    #[lean("type?")]
    type_q: crate::Option<crate::init::prelude::Syntax>,
}

#[lean_obj::lean_struct("Lean.Elab.Command.ElabHeaderResult")]
#[derive(LeanInhabited)]
#[lean(default = <ElabHeaderResult as ElabHeaderResultApi>::mk(<PreElabHeaderResult as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub struct ElabHeaderResult {
    to_pre_elab_header_result: PreElabHeaderResult,
    ind_f_var: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Elab.Command.InductiveElabDescr", trivial)]
pub struct InductiveElabDescr {
    mk_inductive_view: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Elab.Command.InductiveElabStep1")]
pub struct InductiveElabStep1 {
    view_: InductiveView,
    elab_ctors: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Elab.Command.InductiveElabStep2")]
pub struct InductiveElabStep2 {
    ctors: crate::List<crate::lean::declaration::Constructor>,
    collect_used_f_vars: lean_obj::Obj,
    #[lean("collectExtraHeaderLMVars")]
    collect_extra_header_lm_vars: lean_obj::Obj,
    check_universes: lean_obj::Obj,
    finalize_term_elab: lean_obj::Obj,
    prefinalize: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Elab.Command.InductiveElabStep3", trivial)]
pub struct InductiveElabStep3 {
    finalize: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Elab.Command.InductiveView")]
#[derive(LeanInhabited)]
#[lean(default = <InductiveView as InductiveViewApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::lean::elab::decl_modifiers::Modifiers as crate::derive::Inhabited>::default_value(), false, false, false, <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::Option<crate::init::prelude::Syntax> as crate::OptionApi<_>>::none(), <lean_obj::LArray<CtorView>>::new(), <lean_obj::LArray<ComputedFieldView>>::new(), <lean_obj::LArray<crate::lean::elab::deriving::basic::DerivingClassView>>::new(), <crate::Option<crate::init::prelude::TSyntax> as crate::OptionApi<_>>::none(), false, <crate::Option<crate::init::prelude::TSyntax> as crate::OptionApi<_>>::none()))]
pub struct InductiveView {
    r#ref: crate::init::prelude::Syntax,
    decl_id: crate::init::prelude::Syntax,
    modifiers: crate::lean::elab::decl_modifiers::Modifiers,
    is_class: bool,
    allow_indices: bool,
    allow_sort_polymorphism: bool,
    short_decl_name: crate::init::prelude::Name,
    decl_name: crate::init::prelude::Name,
    level_names: crate::List<crate::init::prelude::Name>,
    binders: crate::init::prelude::Syntax,
    #[lean("type?")]
    type_q: crate::Option<crate::init::prelude::Syntax>,
    ctors: lean_obj::LArray<CtorView>,
    computed_fields: lean_obj::LArray<ComputedFieldView>,
    deriving_classes: lean_obj::LArray<crate::lean::elab::deriving::basic::DerivingClassView>,
    #[lean("docString?")]
    doc_string_q: crate::Option<crate::init::prelude::TSyntax>,
    is_coinductive: bool,
    #[lean("monotonicity?")]
    monotonicity_q: crate::Option<crate::init::prelude::TSyntax>,
}

#[lean_obj::lean_struct("Lean.Elab.Command.PreElabHeaderResult")]
#[derive(LeanInhabited)]
#[lean(default = <PreElabHeaderResult as PreElabHeaderResultApi>::mk(<InductiveView as crate::derive::Inhabited>::default_value(), <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil(), lean_obj::Nat::from_u64(0), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <lean_obj::LArray<crate::lean::expr::Expr>>::new()))]
pub struct PreElabHeaderResult {
    view_: InductiveView,
    level_names: crate::List<crate::init::prelude::Name>,
    num_params: lean_obj::Nat,
    r#type: crate::lean::expr::Expr,
    orig_params: lean_obj::LArray<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.AccLevelState",
    trivial
)]
pub struct AccLevelState {
    levels: lean_obj::Obj,
}

#[lean_obj::lean_struct(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.AddAndFinalizeContext"
)]
pub struct AddAndFinalizeContext {
    views: lean_obj::LArray<InductiveView>,
    #[lean("elabs'")]
    elabs_prime: lean_obj::LArray<InductiveElabStep2>,
    ind_f_vars: lean_obj::LArray<crate::lean::expr::Expr>,
    vars: lean_obj::LArray<crate::lean::expr::Expr>,
    level_params: crate::List<crate::init::prelude::Name>,
    num_vars: lean_obj::Nat,
    num_params: lean_obj::Nat,
    ind_types: crate::List<crate::lean::declaration::InductiveType>,
    is_unsafe: bool,
    rs: lean_obj::LArray<ElabHeaderResult>,
    params: lean_obj::LArray<crate::lean::expr::Expr>,
    is_coinductive: bool,
}

#[lean_obj::lean_struct("_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.FinalizeContext")]
pub struct FinalizeContext {
    elabs: lean_obj::LArray<InductiveElabStep2>,
    mctx: crate::lean::metavar_context::MetavarContext,
    level_params: crate::List<crate::init::prelude::Name>,
    params: lean_obj::LArray<crate::lean::expr::Expr>,
    lctx: crate::lean::local_context::LocalContext,
    local_insts: lean_obj::LArray<crate::lean::metavar_context::LocalInstance>,
    replace_ind_f_vars: lean_obj::Obj,
}

#[lean_obj::lean_struct(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.ResultingUniverseResult"
)]
pub struct ResultingUniverseResult {
    u: crate::lean::level::Level,
    #[lean("assign?")]
    assign_q:
        crate::Option<crate::Prod<crate::lean::level::LevelMVarId, crate::lean::level::Level>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ComputedFieldView;
    pub struct CtorView;
    pub struct ElabHeaderResult;
    pub struct InductiveElabDescr;
    pub struct InductiveElabStep1;
    pub struct InductiveElabStep2;
    pub struct InductiveElabStep3;
    pub struct InductiveView;
    pub struct PreElabHeaderResult;
    pub struct AccLevelState;
    pub struct AddAndFinalizeContext;
    pub struct FinalizeContext;
    pub struct ResultingUniverseResult;
}
