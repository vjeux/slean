//! Lean module `Lean.Elab.InfoTree.Types`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Elab.ChoiceInfo", trivial)]
pub struct ChoiceInfo {
    to_elab_info: ElabInfo,
}

#[lean_obj::lean_struct("Lean.Elab.ChoiceResolutionInfo")]
#[derive(LeanInhabited)]
#[lean(default = <ChoiceResolutionInfo as ChoiceResolutionInfoApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), lean_obj::Nat::from_u64(0)))]
pub struct ChoiceResolutionInfo {
    stx: crate::init::prelude::Syntax,
    chosen_alt_idx: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Elab.CommandContextInfo")]
pub struct CommandContextInfo {
    env: crate::lean::environment::LeanEnvironment,
    #[lean("cmdEnv?")]
    cmd_env_q: crate::Option<crate::lean::environment::LeanEnvironment>,
    file_map: crate::lean::data::position::FileMap,
    mctx: crate::lean::metavar_context::MetavarContext,
    options: crate::lean::data::options::Options,
    curr_namespace: crate::init::prelude::Name,
    open_decls: crate::List<crate::lean::data::open_decl::OpenDecl>,
    ngen: crate::init::meta_types::NameGenerator,
}

#[lean_obj::lean_struct("Lean.Elab.CommandInfo", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <CommandInfo as CommandInfoApi>::mk(<ElabInfo as crate::derive::Inhabited>::default_value()))]
pub struct CommandInfo {
    to_elab_info: ElabInfo,
}

#[lean_obj::lean_enum("Lean.Elab.CompletionInfo")]
pub enum CompletionInfo {
    Dot {
        term_info: TermInfo,
        #[lean("expectedType?")]
        expected_type_q: crate::Option<crate::lean::expr::Expr>,
    },
    Id {
        stx: crate::init::prelude::Syntax,
        id: crate::init::prelude::Name,
        dangling_dot: bool,
        lctx: crate::lean::local_context::LocalContext,
        #[lean("expectedType?")]
        expected_type_q: crate::Option<crate::lean::expr::Expr>,
    },
    DotId {
        stx: crate::init::prelude::Syntax,
        id: crate::init::prelude::Name,
        lctx: crate::lean::local_context::LocalContext,
        #[lean("expectedType?")]
        expected_type_q: crate::Option<crate::lean::expr::Expr>,
    },
    FieldId {
        stx: crate::init::prelude::Syntax,
        id: crate::Option<crate::init::prelude::Name>,
        lctx: crate::lean::local_context::LocalContext,
        struct_name: crate::init::prelude::Name,
    },
    NamespaceId {
        stx: crate::init::prelude::Syntax,
    },
    Option {
        stx: crate::init::prelude::Syntax,
    },
    ErrorName {
        stx: crate::init::prelude::Syntax,
        partial_id: crate::init::prelude::Syntax,
    },
    EndSection {
        stx: crate::init::prelude::Syntax,
        #[lean("id?")]
        id_q: crate::Option<crate::init::prelude::Name>,
        dangling_dot: bool,
        scope_names: crate::List<lean_obj::LString>,
    },
    Tactic {
        stx: crate::init::prelude::Syntax,
    },
}

#[lean_obj::lean_struct("Lean.Elab.ContextInfo")]
pub struct ContextInfo {
    to_command_context_info: CommandContextInfo,
    #[lean("parentDecl?")]
    parent_decl_q: crate::Option<crate::init::prelude::Name>,
    auto_implicits: lean_obj::LArray<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("Lean.Elab.CustomInfo")]
pub struct CustomInfo {
    stx: crate::init::prelude::Syntax,
    value: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Elab.DelabTermInfo")]
pub struct DelabTermInfo {
    to_term_info: TermInfo,
    #[lean("location?")]
    location_q: crate::Option<crate::lean::data::declaration_range::DeclarationLocation>,
    #[lean("mkDocString?")]
    mk_doc_string_q: crate::Option<lean_obj::Obj>,
    explicit: bool,
}

#[lean_obj::lean_struct("Lean.Elab.DocElabInfo")]
pub struct DocElabInfo {
    to_elab_info: ElabInfo,
    name: crate::init::prelude::Name,
    #[lean(scalar = u8)]
    kind: DocElabKind,
}

#[lean_obj::lean_enum("Lean.Elab.DocElabKind")]
#[derive(LeanRepr)]
pub enum DocElabKind {
    Role,
    CodeBlock,
    Directive,
    Command,
}

#[lean_obj::lean_struct("Lean.Elab.DocInfo", trivial)]
pub struct DocInfo {
    to_elab_info: ElabInfo,
}

#[lean_obj::lean_struct("Lean.Elab.ElabInfo")]
#[derive(LeanInhabited)]
#[lean(default = <ElabInfo as ElabInfoApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing()))]
pub struct ElabInfo {
    elaborator: crate::init::prelude::Name,
    stx: crate::init::prelude::Syntax,
}

#[lean_obj::lean_struct("Lean.Elab.ErrorNameInfo")]
pub struct ErrorNameInfo {
    stx: crate::init::prelude::Syntax,
    error_name: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.Elab.FVarAliasInfo")]
pub struct FVarAliasInfo {
    user_name: crate::init::prelude::Name,
    id: crate::lean::expr::FVarId,
    base_id: crate::lean::expr::FVarId,
}

#[lean_obj::lean_struct("Lean.Elab.FieldInfo")]
#[derive(LeanInhabited)]
#[lean(default = <FieldInfo as FieldInfoApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::lean::local_context::LocalContext as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing()))]
pub struct FieldInfo {
    proj_name: crate::init::prelude::Name,
    field_name: crate::init::prelude::Name,
    lctx: crate::lean::local_context::LocalContext,
    val: crate::lean::expr::Expr,
    stx: crate::init::prelude::Syntax,
}

#[lean_obj::lean_struct("Lean.Elab.FieldRedeclInfo", trivial)]
pub struct FieldRedeclInfo {
    stx: crate::init::prelude::Syntax,
}

#[lean_obj::lean_enum("Lean.Elab.Info")]
#[derive(LeanInhabited)]
#[lean(default = <Info as InfoApi>::of_tactic_info(<TacticInfo as crate::derive::Inhabited>::default_value()))]
pub enum Info {
    OfTacticInfo {
        i: crate::lean::elab::info_tree::types::TacticInfo,
    },
    OfTermInfo {
        i: crate::lean::elab::info_tree::types::TermInfo,
    },
    OfPartialTermInfo {
        i: crate::lean::elab::info_tree::types::PartialTermInfo,
    },
    OfCommandInfo {
        i: crate::lean::elab::info_tree::types::CommandInfo,
    },
    OfMacroExpansionInfo {
        i: crate::lean::elab::info_tree::types::MacroExpansionInfo,
    },
    OfOptionInfo {
        i: crate::lean::elab::info_tree::types::OptionInfo,
    },
    OfErrorNameInfo {
        i: crate::lean::elab::info_tree::types::ErrorNameInfo,
    },
    OfFieldInfo {
        i: crate::lean::elab::info_tree::types::FieldInfo,
    },
    OfCompletionInfo {
        i: crate::lean::elab::info_tree::types::CompletionInfo,
    },
    OfUserWidgetInfo {
        i: crate::lean::elab::info_tree::types::UserWidgetInfo,
    },
    OfCustomInfo {
        i: crate::lean::elab::info_tree::types::CustomInfo,
    },
    OfFVarAliasInfo {
        i: crate::lean::elab::info_tree::types::FVarAliasInfo,
    },
    OfFieldRedeclInfo {
        i: crate::lean::elab::info_tree::types::FieldRedeclInfo,
    },
    OfDelabTermInfo {
        i: crate::lean::elab::info_tree::types::DelabTermInfo,
    },
    OfChoiceInfo {
        i: crate::lean::elab::info_tree::types::ChoiceInfo,
    },
    OfDocInfo {
        i: crate::lean::elab::info_tree::types::DocInfo,
    },
    OfDocElabInfo {
        i: crate::lean::elab::info_tree::types::DocElabInfo,
    },
}

#[lean_obj::lean_struct("Lean.Elab.InfoState")]
#[derive(LeanInhabited)]
#[lean(default = <InfoState as InfoStateApi>::mk(true, <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::expr::MVarId, InfoTree> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::expr::MVarId, InfoTree>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, InfoTree> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::expr::MVarId, InfoTree>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::expr::MVarId, InfoTree, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, InfoTree>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::expr::MVarId, InfoTree, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, InfoTree>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::expr::MVarId, crate::Task<InfoTree>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::expr::MVarId, crate::Task<InfoTree>>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::Task<InfoTree>> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::expr::MVarId, crate::Task<InfoTree>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::expr::MVarId, crate::Task<InfoTree>, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::Task<InfoTree>>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::expr::MVarId, crate::Task<InfoTree>, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::Task<InfoTree>>>>::null(); 32]))), <crate::lean::data::persistent_array::PersistentArray<InfoTree> as crate::lean::data::persistent_array::PersistentArrayApi<InfoTree>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<InfoTree> as crate::lean::data::persistent_array::PersistentArrayNodeApi<InfoTree>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<InfoTree>>>::new()), <lean_obj::LArray<InfoTree>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))))]
pub struct InfoState {
    enabled: bool,
    assignment: crate::lean::data::persistent_hash_map::PersistentHashMap<
        crate::lean::expr::MVarId,
        InfoTree,
    >,
    lazy_assignment: crate::lean::data::persistent_hash_map::PersistentHashMap<
        crate::lean::expr::MVarId,
        crate::Task<InfoTree>,
    >,
    trees: crate::lean::data::persistent_array::PersistentArray<InfoTree>,
}

#[lean_obj::lean_enum("Lean.Elab.InfoTree")]
#[derive(LeanInhabited)]
#[lean(default = <InfoTree as InfoTreeApi>::node(<Info as crate::derive::Inhabited>::default_value(), <crate::lean::data::persistent_array::PersistentArray<InfoTree> as crate::lean::data::persistent_array::PersistentArrayApi<InfoTree>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<InfoTree> as crate::lean::data::persistent_array::PersistentArrayNodeApi<InfoTree>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<InfoTree>>>::new()), <lean_obj::LArray<InfoTree>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))))]
pub enum InfoTree {
    Context {
        i: PartialContextInfo,
        t: InfoTree,
    },
    Node {
        i: Info,
        children: crate::lean::data::persistent_array::PersistentArray<InfoTree>,
    },
    Hole {
        mvar_id: crate::lean::expr::MVarId,
    },
}

#[lean_obj::lean_struct("Lean.Elab.MacroExpansionInfo")]
#[derive(LeanInhabited)]
#[lean(default = <MacroExpansionInfo as MacroExpansionInfoApi>::mk(<crate::lean::local_context::LocalContext as crate::derive::Inhabited>::default_value(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing()))]
pub struct MacroExpansionInfo {
    lctx: crate::lean::local_context::LocalContext,
    stx: crate::init::prelude::Syntax,
    output: crate::init::prelude::Syntax,
}

#[lean_obj::lean_struct("Lean.Elab.MonadAutoImplicits", trivial)]
pub struct MonadAutoImplicits<T0> {
    get_auto_implicits: T0,
}

#[lean_obj::lean_struct("Lean.Elab.MonadInfoTree")]
pub struct MonadInfoTree<T0> {
    get_info_state: T0,
    modify_info_state: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Elab.MonadParentDecl", trivial)]
pub struct MonadParentDecl<T0> {
    #[lean("getParentDeclName?")]
    get_parent_decl_name_q: T0,
}

#[lean_obj::lean_struct("Lean.Elab.OptionInfo")]
pub struct OptionInfo {
    stx: crate::init::prelude::Syntax,
    option_name: crate::init::prelude::Name,
    decl_name: crate::init::prelude::Name,
}

#[lean_obj::lean_enum("Lean.Elab.PartialContextInfo")]
pub enum PartialContextInfo {
    CommandCtx {
        info: CommandContextInfo,
    },
    ParentDeclCtx {
        parent_decl: crate::init::prelude::Name,
    },
    AutoImplicitCtx {
        auto_implicits: lean_obj::LArray<crate::lean::expr::Expr>,
    },
}

#[lean_obj::lean_struct("Lean.Elab.PartialTermInfo")]
#[derive(LeanInhabited)]
#[lean(default = <PartialTermInfo as PartialTermInfoApi>::mk(<ElabInfo as crate::derive::Inhabited>::default_value(), <crate::lean::local_context::LocalContext as crate::derive::Inhabited>::default_value(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none()))]
pub struct PartialTermInfo {
    to_elab_info: ElabInfo,
    lctx: crate::lean::local_context::LocalContext,
    #[lean("expectedType?")]
    expected_type_q: crate::Option<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("Lean.Elab.TacticInfo")]
#[derive(LeanInhabited)]
#[lean(default = <TacticInfo as TacticInfoApi>::mk(<ElabInfo as crate::derive::Inhabited>::default_value(), <crate::lean::metavar_context::MetavarContext as crate::lean::metavar_context::MetavarContextApi>::mk(lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl, crate::lean::data::persistent_hash_map::Node<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl, crate::lean::data::persistent_hash_map::Node<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::init::prelude::Name, crate::lean::expr::MVarId> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::init::prelude::Name, crate::lean::expr::MVarId>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::lean::expr::MVarId> as crate::lean::data::persistent_hash_map::NodeApi<crate::init::prelude::Name, crate::lean::expr::MVarId>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::init::prelude::Name, crate::lean::expr::MVarId, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::lean::expr::MVarId>> as crate::lean::data::persistent_hash_map::EntryApi<crate::init::prelude::Name, crate::lean::expr::MVarId, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::lean::expr::MVarId>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::level::LevelMVarId, crate::lean::level::Level> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::level::LevelMVarId, crate::lean::level::Level>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::level::LevelMVarId, crate::lean::level::Level> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::level::LevelMVarId, crate::lean::level::Level>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::level::LevelMVarId, crate::lean::level::Level, crate::lean::data::persistent_hash_map::Node<crate::lean::level::LevelMVarId, crate::lean::level::Level>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::level::LevelMVarId, crate::lean::level::Level, crate::lean::data::persistent_hash_map::Node<crate::lean::level::LevelMVarId, crate::lean::level::Level>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::expr::MVarId, crate::lean::expr::Expr> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::expr::MVarId, crate::lean::expr::Expr>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::expr::Expr> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::expr::MVarId, crate::lean::expr::Expr>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::expr::MVarId, crate::lean::expr::Expr, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::expr::Expr>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::expr::MVarId, crate::lean::expr::Expr, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::expr::Expr>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::expr::MVarId, lean_obj::Obj> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::expr::MVarId, lean_obj::Obj>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::expr::MVarId, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::expr::MVarId, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::expr::MVarId, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, lean_obj::Obj>>>::null(); 32])))), <crate::List<crate::lean::expr::MVarId> as crate::ListApi<_>>::nil(), <crate::lean::metavar_context::MetavarContext as crate::lean::metavar_context::MetavarContextApi>::mk(lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl, crate::lean::data::persistent_hash_map::Node<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl, crate::lean::data::persistent_hash_map::Node<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::init::prelude::Name, crate::lean::expr::MVarId> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::init::prelude::Name, crate::lean::expr::MVarId>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::lean::expr::MVarId> as crate::lean::data::persistent_hash_map::NodeApi<crate::init::prelude::Name, crate::lean::expr::MVarId>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::init::prelude::Name, crate::lean::expr::MVarId, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::lean::expr::MVarId>> as crate::lean::data::persistent_hash_map::EntryApi<crate::init::prelude::Name, crate::lean::expr::MVarId, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::lean::expr::MVarId>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::level::LevelMVarId, crate::lean::level::Level> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::level::LevelMVarId, crate::lean::level::Level>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::level::LevelMVarId, crate::lean::level::Level> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::level::LevelMVarId, crate::lean::level::Level>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::level::LevelMVarId, crate::lean::level::Level, crate::lean::data::persistent_hash_map::Node<crate::lean::level::LevelMVarId, crate::lean::level::Level>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::level::LevelMVarId, crate::lean::level::Level, crate::lean::data::persistent_hash_map::Node<crate::lean::level::LevelMVarId, crate::lean::level::Level>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::expr::MVarId, crate::lean::expr::Expr> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::expr::MVarId, crate::lean::expr::Expr>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::expr::Expr> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::expr::MVarId, crate::lean::expr::Expr>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::expr::MVarId, crate::lean::expr::Expr, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::expr::Expr>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::expr::MVarId, crate::lean::expr::Expr, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::expr::Expr>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::expr::MVarId, lean_obj::Obj> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::expr::MVarId, lean_obj::Obj>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::expr::MVarId, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::expr::MVarId, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::expr::MVarId, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, lean_obj::Obj>>>::null(); 32])))), <crate::List<crate::lean::expr::MVarId> as crate::ListApi<_>>::nil()))]
pub struct TacticInfo {
    to_elab_info: ElabInfo,
    mctx_before: crate::lean::metavar_context::MetavarContext,
    goals_before: crate::List<crate::lean::expr::MVarId>,
    mctx_after: crate::lean::metavar_context::MetavarContext,
    goals_after: crate::List<crate::lean::expr::MVarId>,
}

#[lean_obj::lean_struct("Lean.Elab.TermInfo")]
#[derive(LeanInhabited)]
#[lean(default = <TermInfo as TermInfoApi>::mk(<ElabInfo as crate::derive::Inhabited>::default_value(), <crate::lean::local_context::LocalContext as crate::derive::Inhabited>::default_value(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), false, false))]
pub struct TermInfo {
    to_elab_info: ElabInfo,
    lctx: crate::lean::local_context::LocalContext,
    #[lean("expectedType?")]
    expected_type_q: crate::Option<crate::lean::expr::Expr>,
    expr: crate::lean::expr::Expr,
    is_binder: bool,
    is_displayable_term: bool,
}

#[lean_obj::lean_struct("Lean.Elab.UserWidgetInfo")]
pub struct UserWidgetInfo {
    to_widget_instance: crate::lean::widget::types::WidgetInstance,
    stx: crate::init::prelude::Syntax,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ChoiceInfo;
    pub struct ChoiceResolutionInfo;
    pub struct CommandContextInfo;
    pub struct CommandInfo;
    pub struct CompletionInfo;
    pub struct ContextInfo;
    pub struct CustomInfo;
    pub struct DelabTermInfo;
    pub struct DocElabInfo;
    pub struct DocInfo;
    pub struct ElabInfo;
    pub struct ErrorNameInfo;
    pub struct FVarAliasInfo;
    pub struct FieldInfo;
    pub struct FieldRedeclInfo;
    pub struct Info;
    pub struct InfoState;
    pub struct InfoTree;
    pub struct MacroExpansionInfo;
    pub struct MonadAutoImplicits<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct MonadInfoTree<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct MonadParentDecl<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct OptionInfo;
    pub struct PartialContextInfo;
    pub struct PartialTermInfo;
    pub struct TacticInfo;
    pub struct TermInfo;
    pub struct UserWidgetInfo;
}
