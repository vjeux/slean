//! Lean module `Lean.Elab.Term.TermElabM`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Elab.Tactic.SavedState")]
pub struct TacticSavedState {
    term: TermSavedState,
    tactic: TacticState,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.State", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <TacticState as TacticStateApi>::mk(<crate::List<crate::lean::expr::MVarId> as crate::ListApi<_>>::nil()))]
pub struct TacticState {
    goals: crate::List<crate::lean::expr::MVarId>,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.TacticFinishedSnapshot")]
pub struct TacticFinishedSnapshot {
    to_snapshot: crate::lean::language::basic::Snapshot,
    #[lean("state?")]
    state_q: crate::Option<TacticSavedState>,
    #[lean("exception?")]
    exception_q: crate::Option<crate::lean::exception::Exception>,
    more_snaps: lean_obj::LArray<
        crate::lean::language::basic::SnapshotTask<crate::lean::language::basic::SnapshotTree>,
    >,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.TacticParsedSnapshot")]
pub struct TacticParsedSnapshot {
    transformed: crate::lean::language::basic::TransformedSnap<
        TacticParsedSnapshotInner<TacticParsedSnapshot>,
    >,
    next: lean_obj::LArray<crate::lean::language::basic::SnapshotTask<TacticParsedSnapshot>>,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.TacticParsedSnapshotInner")]
pub struct TacticParsedSnapshotInner<T0> {
    to_snapshot: crate::lean::language::basic::Snapshot,
    stx: crate::init::prelude::Syntax,
    #[lean("inner?")]
    inner_q: crate::Option<crate::lean::language::basic::SnapshotTask<T0>>,
    finished: crate::lean::language::basic::SnapshotTask<TacticFinishedSnapshot>,
}

#[lean_obj::lean_struct("Lean.Elab.Term.BodyInfo", trivial)]
pub struct BodyInfo {
    #[lean("value?")]
    value_q: crate::Option<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("Lean.Elab.Term.CoeExpansionTrace", trivial)]
pub struct CoeExpansionTrace {
    expanded_coe_decls: crate::List<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("Lean.Elab.Term.Context")]
pub struct Context {
    #[lean("declName?")]
    decl_name_q: crate::Option<crate::init::prelude::Name>,
    macro_stack: crate::List<crate::lean::elab::util::MacroStackElem>,
    may_postpone: bool,
    err_to_sorry: bool,
    auto_bound_implicit_context:
        crate::Option<crate::lean::elab::auto_bound::AutoBoundImplicitContext>,
    auto_bound_implicit_forbidden: lean_obj::Obj,
    section_vars: lean_obj::Obj,
    section_f_vars: lean_obj::Obj,
    implicit_lambda: bool,
    heed_elab_as_elim: bool,
    is_noncomputable_section: bool,
    is_meta_section: bool,
    #[lean("ignoreTCFailures")]
    ignore_tc_failures: bool,
    in_pattern: bool,
    #[lean("tacSnap?")]
    tac_snap_q: crate::Option<crate::lean::language::basic::SnapshotBundle<TacticParsedSnapshot>>,
    save_rec_app_syntax: bool,
    holes_as_synthetic_opaque: bool,
    fixed_term_elabs: lean_obj::LArray<lean_obj::Obj>,
}

#[lean_obj::lean_enum("Lean.Elab.Term.LVal")]
pub enum LVal {
    FieldIdx {
        r#ref: crate::init::prelude::Syntax,
        i: lean_obj::Nat,
        levels: crate::List<crate::lean::level::Level>,
    },
    FieldName {
        r#ref: crate::init::prelude::Syntax,
        name: lean_obj::LString,
        levels: crate::List<crate::lean::level::Level>,
        #[lean("suffix?")]
        suffix_q: crate::Option<crate::init::prelude::Name>,
        full_ref: crate::init::prelude::Syntax,
    },
}

#[lean_obj::lean_struct("Lean.Elab.Term.LetRecToLift")]
#[derive(LeanInhabited)]
#[lean(default = <LetRecToLift as LetRecToLiftApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<crate::lean::elab::attributes::Attribute>>::new(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::Option<crate::init::prelude::Name> as crate::OptionApi<_>>::none(), <crate::lean::local_context::LocalContext as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<crate::lean::metavar_context::LocalInstance>>::new(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::MVarId as crate::derive::Inhabited>::default_value(), <crate::lean::elab::pre_definition::termination_hint::TerminationHints as crate::derive::Inhabited>::default_value(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::Option<crate::init::prelude::TSyntax> as crate::OptionApi<_>>::none()))]
pub struct LetRecToLift {
    r#ref: crate::init::prelude::Syntax,
    fvar_id: crate::lean::expr::FVarId,
    attrs: lean_obj::LArray<crate::lean::elab::attributes::Attribute>,
    short_decl_name: crate::init::prelude::Name,
    decl_name: crate::init::prelude::Name,
    #[lean("parentName?")]
    parent_name_q: crate::Option<crate::init::prelude::Name>,
    lctx: crate::lean::local_context::LocalContext,
    local_instances: lean_obj::LArray<crate::lean::metavar_context::LocalInstance>,
    r#type: crate::lean::expr::Expr,
    val: crate::lean::expr::Expr,
    mvar_id: crate::lean::expr::MVarId,
    termination: crate::lean::elab::pre_definition::termination_hint::TerminationHints,
    binders: crate::init::prelude::Syntax,
    #[lean("docString?")]
    doc_string_q: crate::Option<crate::init::prelude::TSyntax>,
}

#[lean_obj::lean_struct("Lean.Elab.Term.LevelMVarErrorInfo")]
#[derive(LeanInhabited)]
#[lean(default = <LevelMVarErrorInfo as LevelMVarErrorInfoApi>::mk(<crate::lean::local_context::LocalContext as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::Option<crate::lean::message::MessageData> as crate::OptionApi<_>>::none()))]
pub struct LevelMVarErrorInfo {
    lctx: crate::lean::local_context::LocalContext,
    expr: crate::lean::expr::Expr,
    r#ref: crate::init::prelude::Syntax,
    #[lean("msgData?")]
    msg_data_q: crate::Option<crate::lean::message::MessageData>,
}

#[lean_obj::lean_struct("Lean.Elab.Term.MVarErrorInfo")]
#[derive(LeanInhabited)]
#[lean(default = <MVarErrorInfo as MVarErrorInfoApi>::mk(<crate::lean::expr::MVarId as crate::derive::Inhabited>::default_value(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <MVarErrorKind as crate::derive::Inhabited>::default_value()))]
pub struct MVarErrorInfo {
    mvar_id: crate::lean::expr::MVarId,
    r#ref: crate::init::prelude::Syntax,
    kind: MVarErrorKind,
}

#[lean_obj::lean_enum("Lean.Elab.Term.MVarErrorKind")]
#[derive(LeanInhabited)]
#[lean(default = <MVarErrorKind as MVarErrorKindApi>::implicit_arg(<crate::lean::local_context::LocalContext as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub enum MVarErrorKind {
    ImplicitArg {
        lctx: crate::lean::local_context::LocalContext,
        ctx: crate::lean::expr::Expr,
    },
    Hole,
    Custom {
        msg_data: crate::lean::message::MessageData,
    },
}

#[lean_obj::lean_struct("Lean.Elab.Term.SavedContext")]
pub struct SavedContext {
    #[lean("declName?")]
    decl_name_q: crate::Option<crate::init::prelude::Name>,
    options: crate::lean::data::options::Options,
    open_decls: crate::List<crate::lean::data::open_decl::OpenDecl>,
    macro_stack: crate::List<crate::lean::elab::util::MacroStackElem>,
    err_to_sorry: bool,
    level_names: crate::List<crate::init::prelude::Name>,
    fixed_term_elabs: lean_obj::LArray<lean_obj::Obj>,
    #[lean(scalar = u8)]
    check_deprecated: crate::lean::core_m::DeprecationCheck,
}

#[lean_obj::lean_struct("Lean.Elab.Term.SavedState")]
pub struct TermSavedState {
    meta: crate::lean::meta::basic::SavedState,
    elab: TermState,
}

#[lean_obj::lean_struct("Lean.Elab.Term.State")]
#[derive(LeanInhabited)]
#[lean(default = <TermState as TermStateApi>::mk(<crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil(), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), <crate::List<crate::lean::expr::MVarId> as crate::ListApi<_>>::nil(), <crate::List<MVarErrorInfo> as crate::ListApi<_>>::nil(), <crate::List<LevelMVarErrorInfo> as crate::ListApi<_>>::nil(), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), <crate::List<LetRecToLift> as crate::ListApi<_>>::nil(), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf())))]
pub struct TermState {
    level_names: crate::List<crate::init::prelude::Name>,
    synthetic_m_vars: lean_obj::Obj,
    pending_m_vars: crate::List<crate::lean::expr::MVarId>,
    mvar_error_infos: crate::List<MVarErrorInfo>,
    level_m_var_error_infos: crate::List<LevelMVarErrorInfo>,
    mvar_arg_names: lean_obj::Obj,
    let_recs_to_lift: crate::List<LetRecToLift>,
    #[lean("stuckTCMVars")]
    stuck_tcm_vars: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Elab.Term.DeclValueInfo")]
pub struct DeclValueInfo {
    decl_name: crate::init::prelude::Name,
    header_ref: crate::init::prelude::Syntax,
    is_proof: bool,
}

#[lean_obj::lean_struct("Lean.Elab.Term.SyntheticMVarDecl")]
#[derive(LeanInhabited)]
#[lean(default = <SyntheticMVarDecl as SyntheticMVarDeclApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <SyntheticMVarKind as crate::derive::Inhabited>::default_value()))]
pub struct SyntheticMVarDecl {
    stx: crate::init::prelude::Syntax,
    kind: SyntheticMVarKind,
}

#[lean_obj::lean_enum("Lean.Elab.Term.SyntheticMVarKind")]
#[derive(LeanInhabited)]
#[lean(default = <SyntheticMVarKind as SyntheticMVarKindApi>::type_class(<crate::Option<crate::lean::message::MessageData> as crate::OptionApi<_>>::none()))]
pub enum SyntheticMVarKind {
    TypeClass {
        #[lean("extraErrorMsg?")]
        extra_error_msg_q: crate::Option<crate::lean::message::MessageData>,
    },
    Coe {
        #[lean("header?")]
        header_q: crate::Option<lean_obj::LString>,
        expected_type: crate::lean::expr::Expr,
        e: crate::lean::expr::Expr,
        #[lean("f?")]
        f_q: crate::Option<crate::lean::expr::Expr>,
        #[lean("mkErrorMsg?")]
        mk_error_msg_q: crate::Option<lean_obj::Obj>,
    },
    Tactic {
        tactic_code: crate::init::prelude::Syntax,
        ctx: SavedContext,
        kind: TacticMVarKind,
        delay_on_m_vars: bool,
    },
    Postponed {
        ctx: SavedContext,
    },
}

#[lean_obj::lean_enum("Lean.Elab.Term.TacticMVarKind")]
pub enum TacticMVarKind {
    Term,
    AutoParam {
        arg_name: crate::init::prelude::Name,
    },
    FieldAutoParam {
        field_name: crate::init::prelude::Name,
        struct_name: crate::init::prelude::Name,
    },
}

#[lean_obj::lean_enum("Lean.Elab.Term.UseImplicitLambdaResult")]
pub enum UseImplicitLambdaResult {
    No,
    Yes {
        expected_type: crate::lean::expr::Expr,
    },
    Postpone,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct TacticSavedState;
    pub struct TacticState;
    pub struct TacticFinishedSnapshot;
    pub struct TacticParsedSnapshot;
    pub struct TacticParsedSnapshotInner<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct BodyInfo;
    pub struct CoeExpansionTrace;
    pub struct Context;
    pub struct LVal;
    pub struct LetRecToLift;
    pub struct LevelMVarErrorInfo;
    pub struct MVarErrorInfo;
    pub struct MVarErrorKind;
    pub struct SavedContext;
    pub struct TermSavedState;
    pub struct TermState;
    pub struct DeclValueInfo;
    pub struct SyntheticMVarDecl;
    pub struct SyntheticMVarKind;
    pub struct TacticMVarKind;
    pub struct UseImplicitLambdaResult;
}
