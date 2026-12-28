//! The generated types' API traits (`<T>Api`: constructors, getters, updates) that most of slean's code calls, in scope with
//! `use lean_types::prelude::*`. Every other one is imported by the module that calls it; the compiler names it where it's missing.
//!
//! They aren't all here (spec 004 FR95): rustc looks through the traits in scope wherever a method is called, on one thread, and does so
//! anew after every edit of a crate, whatever it was.

pub use crate::containers::{BoxedApi as _, ListApi as _, OptionApi as _, ProdApi as _};
pub use crate::expr_data::ExprDataApi as _;
pub use crate::init::core::{SigmaApi as _, SumApi as _};
pub use crate::init::data::format::basic::FormatApi as _;
pub use crate::init::data::int::linear::{ExprApi as _, PolyApi as _};
pub use crate::init::data::rat::basic::RatApi as _;
pub use crate::init::data::string::defs::StringPosApi as _;
pub use crate::init::dynamic::TypeNameApi as _;
pub use crate::init::grind::config::ConfigApi as _;
pub use crate::init::grind::ordered::linarith::{ExprApi as _, PolyApi as _};
pub use crate::init::grind::ring::comm_solver::{
    ExprApi as _, MonApi as _, PolyApi as _, PowerApi as _,
};
pub use crate::init::meta::defs::ApplyConfigApi as _;
pub use crate::init::meta_types::{NameGeneratorApi as _, OccurrencesApi as _, SimpConfigApi as _};
pub use crate::init::prelude::{
    ApplicativeApi as _, BindApi as _, BitVecApi as _, ExceptApi as _, ExceptionApi as _,
    FinApi as _, FunctorApi as _, InhabitedApi as _, MacroScopesViewApi as _, MonadApi as _,
    MonadExceptOfApi as _, NameApi as _, PosRawApi as _, PreresolvedApi as _, PureApi as _,
    ResultApi as _, SourceInfoApi as _, SubstringRawApi as _, SyntaxApi as _, TSyntaxApi as _,
};
pub use crate::init::system::file_path::FilePathApi as _;
pub use crate::init::system::io::{
    ChildApi as _, SpawnArgsApi as _, StdioConfigApi as _, StreamApi as _,
};
pub use crate::init::system::io_error::ErrorApi as _;
pub use crate::lean::attributes::{AttributeImplApi as _, AttributeImplCoreApi as _};
pub use crate::lean::compacted_region::CompactedRegionApi as _;
pub use crate::lean::compiler::ir::basic::{DeclApi as _, ParamApi as _};
pub use crate::lean::compiler::lcnf::basic::{
    AltApi as _, ArgApi as _, CasesApi as _, CodeApi as _, CodeDeclApi as _, CtorInfoApi as _,
    DeclApi as _, DeclValueApi as _, FunDeclApi as _, LetDeclApi as _, LetValueApi as _,
    LitValueApi as _, ParamApi as _, SignatureApi as _,
};
pub use crate::lean::compiler::lcnf::compiler_m::{ContextApi as _, StateApi as _};
pub use crate::lean::compiler::lcnf::config_options::ConfigOptionsApi as _;
pub use crate::lean::compiler::lcnf::irrelevant::TrivialStructureInfoApi as _;
pub use crate::lean::compiler::lcnf::pass_manager::PassApi as _;
pub use crate::lean::core_m::{
    CacheApi as _, ColdApi as _, ContextApi as _, DeclNameGeneratorApi as _, StateApi as _,
};
pub use crate::lean::data::assoc_list::AssocListApi as _;
pub use crate::lean::data::declaration_range::{
    DeclarationRangeApi as _, DeclarationRangesApi as _,
};
pub use crate::lean::data::json::basic::{JsonApi as _, JsonNumberApi as _, StructuredApi as _};
pub use crate::lean::data::json_rpc::{
    MessageApi as _, NotificationApi as _, RequestApi as _, RequestIDApi as _, ResponseApi as _,
    ResponseErrorApi as _,
};
pub use crate::lean::data::kv_map::{DataValueApi as _, KVMapApi as _};
pub use crate::lean::data::l_option::LOptionApi as _;
pub use crate::lean::data::lsp::basic::{
    LocationApi as _, MarkupContentApi as _, TextDocumentIdentifierApi as _,
    TextDocumentPositionParamsApi as _, VersionedTextDocumentIdentifierApi as _,
};
pub use crate::lean::data::lsp::basic_aux::{PositionApi as _, RangeApi as _};
pub use crate::lean::data::lsp::code_actions::CodeActionParamsApi as _;
pub use crate::lean::data::lsp::diagnostics::DiagnosticWithApi as _;
pub use crate::lean::data::lsp::language_features::{
    CompletionItemApi as _, ResolvableCompletionItemDataApi as _,
};
pub use crate::lean::data::options::{
    MonadOptionsApi as _, OptionApi as _, OptionDeclApi as _, OptionsApi as _,
};
pub use crate::lean::data::persistent_array::PersistentArrayApi as _;
pub use crate::lean::data::position::{FileMapApi as _, PositionApi as _};
pub use crate::lean::data::s_map::SMapApi as _;
pub use crate::lean::declaration::{
    AxiomValApi as _, ConstantValApi as _, ConstructorApi as _, ConstructorValApi as _,
    DeclarationApi as _, DefinitionValApi as _, InductiveTypeApi as _, InductiveValApi as _,
    OpaqueValApi as _, QuotValApi as _, RecursorValApi as _, ReducibilityHintsApi as _,
    TheoremProof as _, TheoremValApi as _,
};
pub use crate::lean::doc_string::types::InlineApi as _;
pub use crate::lean::doc_string::view::RoleViewApi as _;
pub use crate::lean::elab::arg::ArgApi as _;
pub use crate::lean::elab::command::scope::ScopeApi as _;
pub use crate::lean::elab::command::{ContextApi as _, StateApi as _};
pub use crate::lean::elab::config_eval::types::ConfigItemApi as _;
pub use crate::lean::elab::decl_modifiers::ModifiersApi as _;
pub use crate::lean::elab::deriving::util::{ContextApi as _, HeaderApi as _};
pub use crate::lean::elab::r#do::basic::{
    ContextApi as _, DoElemContApi as _, MonadInfoApi as _, MutVarApi as _, ReturnContApi as _,
};
pub use crate::lean::elab::r#do::infer_control_info::ControlInfoApi as _;
pub use crate::lean::elab::info_tree::types::{
    CommandContextInfoApi as _, CommandInfoApi as _, CompletionInfoApi as _, ContextInfoApi as _,
    CustomInfoApi as _, DelabTermInfoApi as _, DocElabInfoApi as _, DocInfoApi as _,
    ElabInfoApi as _, ErrorNameInfoApi as _, FieldInfoApi as _, InfoApi as _, InfoStateApi as _,
    InfoTreeApi as _, MacroExpansionInfoApi as _, OptionInfoApi as _, PartialContextInfoApi as _,
    TacticInfoApi as _, TermInfoApi as _,
};
pub use crate::lean::elab::info_tree::util::{GoalsAtResultApi as _, InfoWithCtxApi as _};
pub use crate::lean::elab::pre_definition::basic::PreDefinitionApi as _;
pub use crate::lean::elab::pre_definition::fixed_params::FixedParamPermsApi as _;
pub use crate::lean::elab::pre_definition::structural::ind_group_info::IndGroupInstApi as _;
pub use crate::lean::elab::pre_definition::structural::rec_arg_info::RecArgInfoApi as _;
pub use crate::lean::elab::pre_definition::termination_hint::TerminationHintsApi as _;
pub use crate::lean::elab::tactic::basic::ContextApi as _;
pub use crate::lean::elab::tactic::r#do::attr::{
    DoSpecAttrSpecTheoremApi as _, VCGenSpecAttrSpecTheoremApi as _,
};
pub use crate::lean::elab::tactic::r#do::proof_mode::focus::FocusResultApi as _;
pub use crate::lean::elab::tactic::r#do::proof_mode::m_goal::{HypApi as _, MGoalApi as _};
pub use crate::lean::elab::tactic::grind::basic::{ContextApi as _, StateApi as _};
pub use crate::lean::elab::tactic::location::LocationApi as _;
pub use crate::lean::elab::tactic::vc_gen::wp_app::WPAppApi as _;
pub use crate::lean::elab::term::term_elab_m::{ContextApi as _, TermStateApi as _};
pub use crate::lean::env_extension::MapDeclarationExtensionApi as _;
pub use crate::lean::environment::{
    AsyncConstantInfoApi as _, AsyncModeApi as _, ContextApi as _, EffectiveImportApi as _,
    EnvExtensionApi as _, EnvironmentHeaderApi as _, KernelEnvironmentApi as _,
    LeanEnvironmentApi as _, ModuleDataApi as _, MonadEnvApi as _, OLeanEntriesApi as _,
    PersistentEnvExtensionApi as _, PersistentEnvExtensionDescrApi as _,
    PersistentEnvExtensionStateApi as _, VisibilityMapApi as _,
};
pub use crate::lean::exception::ExceptionApi as _;
pub use crate::lean::expr::{ExprApi as _, FVarIdApi as _, LiteralApi as _, MVarIdApi as _};
pub use crate::lean::head_index::HeadIndexApi as _;
pub use crate::lean::hygiene::NameSanitizerStateApi as _;
pub use crate::lean::internal_exception_id::InternalExceptionIdApi as _;
pub use crate::lean::language::basic::{
    DiagnosticsApi as _, ProcessingContextApi as _, ReportingRangeApi as _, SnapshotApi as _,
    SnapshotBundleApi as _, SnapshotLeafApi as _, SnapshotTaskApi as _, SnapshotTreeApi as _,
    SyntaxGuardedApi as _,
};
pub use crate::lean::language::lean::types::{
    CommandElaboratingSnapshotApi as _, CommandParsedSnapshotApi as _,
    CommandResultSnapshotApi as _, HeaderParsedSnapshotApi as _, HeaderParsedStateApi as _,
    HeaderProcessedSnapshotApi as _, HeaderProcessedStateApi as _,
};
pub use crate::lean::level::{LevelApi as _, LevelMVarIdApi as _};
pub use crate::lean::linter::init::LinterOptionsApi as _;
pub use crate::lean::local_context::{LocalContextApi as _, LocalDeclApi as _};
pub use crate::lean::message::{
    BaseMessageApi as _, MessageDataApi as _, MessageDataContextApi as _, MessageLogApi as _,
    NamingContextApi as _, TraceDataApi as _,
};
pub use crate::lean::meta::basic::{
    AbstractMVarsResultApi as _, ConfigApi as _, ConfigWithKeyApi as _, ContextApi as _,
    FunInfoApi as _, ParamInfoApi as _, StateApi as _,
};
pub use crate::lean::meta::coe_attr::CoeFnInfoApi as _;
pub use crate::lean::meta::congr_theorems::CongrTheoremApi as _;
pub use crate::lean::meta::discr_tree::types::DiscrTreeApi as _;
pub use crate::lean::meta::hint::SuggestionApi as _;
pub use crate::lean::meta::r#match::basic::AltLHSApi as _;
pub use crate::lean::meta::r#match::match_eqs_ext::MatchEqnsApi as _;
pub use crate::lean::meta::r#match::matcher_app::basic::MatcherAppApi as _;
pub use crate::lean::meta::r#match::matcher_info::{
    AltParamInfoApi as _, DiscrInfoApi as _, MatcherInfoApi as _,
};
pub use crate::lean::meta::sym::alpha_share_common::AlphaShareCommonStateApi as _;
pub use crate::lean::meta::sym::arith::types::{
    CommRingApi as _, CommSemiringApi as _, OrderApi as _, RingApi as _, SemiringApi as _,
    StateApi as _,
};
pub use crate::lean::meta::sym::d_simp::d_simp_m::{
    ConfigApi as _, MethodsApi as _, ResultApi as _,
};
pub use crate::lean::meta::sym::expr_ptr::ExprPtrApi as _;
pub use crate::lean::meta::sym::lit_values::BitVecValueApi as _;
pub use crate::lean::meta::sym::pattern::{MatchUnifyResultApi as _, PatternApi as _};
pub use crate::lean::meta::sym::simp::simp_m::{
    ConfigApi as _, MethodsApi as _, ResultApi as _, StateApi as _,
};
pub use crate::lean::meta::sym::simp::theorems::TheoremApi as _;
pub use crate::lean::meta::sym::sym_m::{
    ProofInstArgInfoApi as _, ProofInstInfoApi as _, SymStateApi as _,
};
pub use crate::lean::meta::tactic::assert::HypothesisApi as _;
pub use crate::lean::meta::tactic::bv_decide::normalize::basic::{
    HypApi as _, HypSourceApi as _, PreProcessContextApi as _, PreProcessStateApi as _,
    TargetApi as _, TypeAnalysisApi as _,
};
pub use crate::lean::meta::tactic::bv_decide::prover::basic::ReflectionResultApi as _;
pub use crate::lean::meta::tactic::bv_decide::prover::cegar::basic::{
    ContextApi as _, StateApi as _, TheoryStateApi as _,
};
pub use crate::lean::meta::tactic::bv_decide::reflect::basic::SatAtBVLogicalApi as _;
pub use crate::lean::meta::tactic::bv_decide::tactic_context::TacticContextApi as _;
pub use crate::lean::meta::tactic::cases::{ByCasesSubgoalApi as _, CasesSubgoalApi as _};
pub use crate::lean::meta::tactic::contradiction::ConfigApi as _;
pub use crate::lean::meta::tactic::ext::ExtTheoremApi as _;
pub use crate::lean::meta::tactic::generalize::GeneralizeArgApi as _;
pub use crate::lean::meta::tactic::grind::ac::types::{StateApi as _, StructApi as _};
pub use crate::lean::meta::tactic::grind::arith::comm_ring::ring_m::ContextApi as _;
pub use crate::lean::meta::tactic::grind::arith::comm_ring::types::{
    CommRingStateApi as _, DiseqCnstrApi as _, EqCnstrApi as _, RingStateApi as _,
    SemiringStateApi as _, StateApi as _,
};
pub use crate::lean::meta::tactic::grind::arith::cutsat::types::{
    CooperSplitPredApi as _, DiseqCnstrApi as _, DvdCnstrApi as _, DvdCnstrProofApi as _,
    EqCnstrApi as _, EqCnstrProofApi as _, LeCnstrApi as _, LeCnstrProofApi as _, StateApi as _,
    UnsatProofApi as _,
};
pub use crate::lean::meta::tactic::grind::arith::linear::of_nat_module::ContextApi as _;
pub use crate::lean::meta::tactic::grind::arith::linear::types::{
    DiseqCnstrApi as _, DiseqCnstrProofApi as _, EqCnstrApi as _, IneqCnstrApi as _,
    IneqCnstrProofApi as _, NatStructApi as _, StateApi as _, StructApi as _,
};
pub use crate::lean::meta::tactic::grind::e_match::ContextApi as _;
pub use crate::lean::meta::tactic::grind::extension::{
    EMatchTheoremApi as _, EMatchTheoremKindApi as _, ExtensionStateApi as _,
};
pub use crate::lean::meta::tactic::grind::theorems::OriginApi as _;
pub use crate::lean::meta::tactic::grind::types::{
    ActionResultApi as _, ContextApi as _, CountersApi as _, EMatchDiagSourceApi as _,
    EMatchStateApi as _, ENodeApi as _, GoalApi as _, GoalStateApi as _, GrindStateApi as _,
    ParentSetApi as _, SolverExtensionApi as _, SplitSourceApi as _, SplitStateApi as _,
};
pub use crate::lean::meta::tactic::induction::InductionSubgoalApi as _;
pub use crate::lean::meta::tactic::rewrite::RewriteResultApi as _;
pub use crate::lean::meta::tactic::simp::simp_theorems::{
    OriginApi as _, SimpEntryApi as _, SimpTheoremApi as _, SimpTheoremsApi as _,
};
pub use crate::lean::meta::tactic::simp::types::{
    ContextApi as _, ResultApi as _, StatsApi as _, StepApi as _,
};
pub use crate::lean::meta::transform::TransformStepApi as _;
pub use crate::lean::meta::try_this::{SuggestionApi as _, SuggestionTextApi as _};
pub use crate::lean::metavar_context::{
    DelayedMetavarAssignmentApi as _, LocalInstanceApi as _, MetavarContextApi as _,
    MetavarDeclApi as _,
};
pub use crate::lean::parser::basic::ParserCategoryApi as _;
pub use crate::lean::parser::extension::{AliasValueApi as _, ParserAliasInfoApi as _};
pub use crate::lean::parser::module::ModuleParserStateApi as _;
pub use crate::lean::parser::types::{
    CacheableParserContextApi as _, ErrorApi as _, FirstTokensApi as _, InputContextApi as _,
    ParserApi as _, ParserContextApi as _, ParserContextCoreApi as _, ParserInfoApi as _,
    ParserModuleContextApi as _, ParserStateApi as _,
};
pub use crate::lean::proj_fns::ProjectionFunctionInfoApi as _;
pub use crate::lean::scoped_env_extension::ScopedEnvExtensionApi as _;
pub use crate::lean::server::completion::completion_utils::ContextualizedCompletionInfoApi as _;
pub use crate::lean::server::file_worker::utils::{
    EditableDocumentApi as _, EditableDocumentCoreApi as _,
};
pub use crate::lean::server::requests::{RequestContextApi as _, RequestErrorApi as _};
pub use crate::lean::server::rpc::basic::RpcEncodableApi as _;
pub use crate::lean::server::snapshots::SnapshotApi as _;
pub use crate::lean::server::utils::DocumentMetaApi as _;
pub use crate::lean::setup::ImportApi as _;
pub use crate::lean::structure::{StructureFieldInfoApi as _, StructureInfoApi as _};
pub use crate::lean::sub_expr::SubExprApi as _;
pub use crate::lean::syntax::{RangeApi as _, TraverserApi as _};
pub use crate::lean::to_expr::ToExprApi as _;
pub use crate::lean::util::collect_f_vars::StateApi as _;
pub use crate::lean::util::collect_level_params::StateApi as _;
pub use crate::lean::util::pp_ext::FormatWithInfosApi as _;
pub use crate::lean::util::trace::{TraceElemApi as _, TraceStateApi as _};
pub use crate::lean::widget::tagged_text::TaggedTextApi as _;
pub use crate::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi as _;
