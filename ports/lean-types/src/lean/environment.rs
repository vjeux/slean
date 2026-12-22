//! Lean module `Lean.Environment`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.AsyncBranch")]
#[derive(LeanBEq)]
pub enum AsyncBranch {
    MainEnv,
    AsyncEnv,
}

#[lean_obj::lean_struct("Lean.AsyncConstantInfo")]
#[derive(LeanInhabited)]
#[lean(default = <AsyncConstantInfo as AsyncConstantInfoApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <ConstantKind as crate::derive::Inhabited>::default_value(), <crate::Task<crate::lean::declaration::ConstantVal>>::pure(<crate::lean::declaration::ConstantVal as crate::derive::Inhabited>::default_value()), <crate::Task<crate::lean::declaration::ConstantInfo>>::pure(<crate::lean::declaration::ConstantInfo as crate::derive::Inhabited>::default_value())))]
pub struct AsyncConstantInfo {
    name: crate::init::prelude::Name,
    #[lean(scalar = u8)]
    kind: ConstantKind,
    sig: crate::Task<crate::lean::declaration::ConstantVal>,
    /// A theorem's proof among it: whoever reads it records the read (spec 031 FR88, spec 043 FR5:
    /// slean-lean's `aci_to_constant_info`, `record_info`), or has no recording to keep.
    #[lean("constInfo")]
    const_info_unrecorded: crate::Task<crate::lean::declaration::ConstantInfo>,
}

#[lean_obj::lean_enum("Lean.ConstantKind")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::environment::ConstantKind::Defn)]
pub enum ConstantKind {
    Defn,
    Thm,
    Axiom,
    Opaque,
    Quot,
    Induct,
    Ctor,
    Recursor,
}

#[lean_obj::lean_struct("Lean.DeclChangeLog")]
#[derive(LeanInhabited)]
#[lean(default = <DeclChangeLog as DeclChangeLogApi>::mk(lean_obj::Nat::from_u64(0), <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil()))]
pub struct DeclChangeLog {
    size: lean_obj::Nat,
    entries: crate::List<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("Lean.EffectiveImport")]
#[derive(LeanInhabited)]
#[lean(default = <EffectiveImport as EffectiveImportApi>::mk(<crate::lean::setup::Import as crate::derive::Inhabited>::default_value(), <crate::lean::setup::IRPhases as crate::derive::Inhabited>::default_value(), false))]
pub struct EffectiveImport {
    to_import: crate::lean::setup::Import,
    #[lean(scalar = u8)]
    ir_phases: crate::lean::setup::IRPhases,
    has_data: bool,
}

#[lean_obj::lean_struct(
    "Lean.EnvExtension",
    ctor = "_private.Lean.Environment.0.Lean.EnvExtension.mk"
)]
pub struct EnvExtension<T0> {
    idx: lean_obj::Nat,
    mk_initial: lean_obj::Obj,
    async_mode: AsyncMode,
    #[lean("replay?")]
    replay_q: crate::Option<lean_obj::Obj>,
    name: crate::init::prelude::Name,
    #[lean("genIdx?")]
    gen_idx_q: crate::Option<lean_obj::Nat>,
    log_writes: bool,
}

#[lean_obj::lean_enum("Lean.EnvExtension.AsyncMode")]
#[derive(LeanInhabited)]
#[lean(borrowed(Elim))]
#[lean(default = <AsyncMode as AsyncModeApi>::sync())]
pub enum AsyncMode {
    Sync,
    Local,
    MainOnly,
    Async {
        #[lean(scalar = u8)]
        branch: AsyncBranch,
    },
}

#[lean_obj::lean_enum("Lean.EnvExtension.WriteLog")]
pub enum WriteLog {
    Missing,
    Decl {
        decl_name: crate::init::prelude::Name,
    },
    Unlogged,
}

#[lean_obj::lean_struct(
    "Lean.Environment",
    ctor = "_private.Lean.Environment.0.Lean.Environment.mk"
)]
pub struct LeanEnvironment {
    base: VisibilityMap<KernelEnvironment>,
    server_base_exts: lean_obj::LArray<lean_obj::Obj>,
    checked: crate::Task<KernelEnvironment>,
    async_consts_map: VisibilityMap<AsyncConsts>,
    #[lean("asyncCtx?")]
    async_ctx_q: crate::Option<AsyncContext>,
    #[lean("importRealizationCtx?")]
    import_realization_ctx_q: crate::Option<RealizationContext>,
    local_realization_ctx_map: lean_obj::Obj,
    all_realizations: crate::Task<lean_obj::Obj>,
    is_exporting: bool,
    is_recording_deps: bool,
    #[lean("synthCacheRaw?")]
    synth_cache_raw_q: crate::Option<crate::init::core::NonScalar>,
    decl_change_log: DeclChangeLog,
    recording_const_gen: lean_obj::Nat,
    const_added_gens: lean_obj::Obj,
    const_gen: lean_obj::Nat,
}

#[lean_obj::lean_struct(
    "Lean.Environment.AddConstAsyncResult",
    ctor = "_private.Lean.Environment.0.Lean.Environment.AddConstAsyncResult.mk"
)]
pub struct AddConstAsyncResult {
    main_env: LeanEnvironment,
    async_env: LeanEnvironment,
    const_name: crate::init::prelude::Name,
    #[lean(scalar = u8)]
    kind: ConstantKind,
    #[lean("exportedKind?")]
    exported_kind_q: crate::Option<crate::Boxed<ConstantKind>>,
    sig_promise: crate::init::system::promise::Promise<crate::lean::declaration::ConstantVal>,
    const_promise: crate::init::system::promise::Promise<ConstPromiseVal>,
    checked_env_promise: crate::init::system::promise::Promise<KernelEnvironment>,
    all_realizations_promise: crate::init::system::promise::Promise<lean_obj::Obj>,
}

#[lean_obj::lean_struct(
    "Lean.Environment.PromiseCheckedResult",
    ctor = "_private.Lean.Environment.0.Lean.Environment.PromiseCheckedResult.mk"
)]
pub struct PromiseCheckedResult {
    main_env: LeanEnvironment,
    async_env: LeanEnvironment,
    checked_env_promise: crate::init::system::promise::Promise<KernelEnvironment>,
}

#[lean_obj::lean_enum("Lean.Environment.Visibility")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = crate::lean::environment::Visibility::Private)]
pub enum Visibility {
    Private,
    Public,
}

#[lean_obj::lean_struct(
    "Lean.EnvironmentHeader",
    ctor = "_private.Lean.Environment.0.Lean.EnvironmentHeader.mk"
)]
pub struct EnvironmentHeader {
    trust_level: u32,
    main_module: crate::init::prelude::Name,
    is_module: bool,
    imports: lean_obj::LArray<crate::lean::setup::Import>,
    regions: lean_obj::LArray<crate::lean::compacted_region::CompactedRegion>,
    modules: lean_obj::LArray<EffectiveImport>,
    module_names: lean_obj::LArray<crate::init::prelude::Name>,
    module_name2_idx:
        crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, lean_obj::Nat>,
    import_all_modules: lean_obj::LArray<EffectiveImport>,
    module_data: lean_obj::LArray<ModuleData>,
}

#[lean_obj::lean_struct("Lean.ImportM.Context")]
pub struct Context {
    env: LeanEnvironment,
    opts: crate::lean::data::options::Options,
}

#[lean_obj::lean_struct(
    "Lean.ImportState",
    ctor = "_private.Lean.Environment.0.Lean.ImportState.mk"
)]
#[derive(LeanInhabited)]
#[lean(default = <ImportState as ImportStateApi>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, ImportedModule> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::init::prelude::Name, ImportedModule>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::init::prelude::Name, lean_obj::Obj>>::nil(); 16])))), lean_obj::LArray::from_vec(vec![])))]
pub struct ImportState {
    module_name_map:
        crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, ImportedModule>,
    module_names: lean_obj::LArray<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("Lean.Kernel.Diagnostics")]
#[derive(LeanInhabited)]
#[lean(default = <Diagnostics as DiagnosticsApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), false))]
pub struct Diagnostics {
    unfold_counter: lean_obj::Obj,
    enabled: bool,
}

#[lean_obj::lean_struct(
    "Lean.Kernel.Environment",
    ctor = "_private.Lean.Environment.0.Lean.Kernel.Environment.mk"
)]
pub struct KernelEnvironment {
<<<<<<< branch
    constants: crate::lean::const_map::ConstMap,
||||||| base
    constants: crate::lean::data::s_map::SMap<
        crate::init::prelude::Name,
        crate::lean::declaration::ConstantInfo,
    >,
=======
    /// Every constant, its proof or value among it: whoever reads one records the read (spec 031
    /// FR88, spec 043 FR5: slean-lean's `kernel_find` and `constants_up_to`, the kernel's loader),
    /// or has no recording to keep.
    #[lean("constants")]
    constants_unrecorded: crate::lean::data::s_map::SMap<
        crate::init::prelude::Name,
        crate::lean::declaration::ConstantInfo,
    >,
>>>>>>> main
    quot_init: bool,
    diagnostics: Diagnostics,
    imported_extra_consts: crate::lean::const_trie::ImportedConsts<lean_obj::Obj>,
    extensions: lean_obj::LArray<lean_obj::Obj>,
    ir_base_exts: lean_obj::LArray<lean_obj::Obj>,
    ext_gens: lean_obj::LArray<lean_obj::Nat>,
    tracked_gen: lean_obj::Nat,
    header: EnvironmentHeader,
}

#[lean_obj::lean_enum("Lean.Kernel.Exception")]
pub enum Exception {
    UnknownConstant {
        env: KernelEnvironment,
        name: crate::init::prelude::Name,
    },
    AlreadyDeclared {
        env: KernelEnvironment,
        name: crate::init::prelude::Name,
    },
    DeclTypeMismatch {
        env: KernelEnvironment,
        decl: crate::lean::declaration::Declaration,
        given_type: crate::lean::expr::Expr,
    },
    DeclHasMVars {
        env: KernelEnvironment,
        name: crate::init::prelude::Name,
        expr: crate::lean::expr::Expr,
    },
    DeclHasFVars {
        env: KernelEnvironment,
        name: crate::init::prelude::Name,
        expr: crate::lean::expr::Expr,
    },
    FunExpected {
        env: KernelEnvironment,
        lctx: crate::lean::local_context::LocalContext,
        expr: crate::lean::expr::Expr,
    },
    TypeExpected {
        env: KernelEnvironment,
        lctx: crate::lean::local_context::LocalContext,
        expr: crate::lean::expr::Expr,
    },
    LetTypeMismatch {
        env: KernelEnvironment,
        lctx: crate::lean::local_context::LocalContext,
        name: crate::init::prelude::Name,
        given_type: crate::lean::expr::Expr,
        expected_type: crate::lean::expr::Expr,
    },
    ExprTypeMismatch {
        env: KernelEnvironment,
        lctx: crate::lean::local_context::LocalContext,
        expr: crate::lean::expr::Expr,
        expected_type: crate::lean::expr::Expr,
    },
    AppTypeMismatch {
        env: KernelEnvironment,
        lctx: crate::lean::local_context::LocalContext,
        app: crate::lean::expr::Expr,
        fun_type: crate::lean::expr::Expr,
        arg_type: crate::lean::expr::Expr,
    },
    InvalidProj {
        env: KernelEnvironment,
        lctx: crate::lean::local_context::LocalContext,
        proj: crate::lean::expr::Expr,
    },
    ThmTypeIsNotProp {
        env: KernelEnvironment,
        name: crate::init::prelude::Name,
        r#type: crate::lean::expr::Expr,
    },
    Other {
        msg: lean_obj::LString,
    },
    DeterministicTimeout,
    ExcessiveMemory,
    DeepRecursion,
    Interrupted,
}

#[lean_obj::lean_struct("Lean.ModuleData")]
#[derive(LeanInhabited)]
#[lean(default = <ModuleData as ModuleDataApi>::mk(false, <lean_obj::LArray<crate::lean::setup::Import>>::new(), <lean_obj::LArray<crate::init::prelude::Name>>::new(), <lean_obj::LArray<crate::lean::declaration::ConstantInfo>>::new(), <lean_obj::LArray<crate::init::prelude::Name>>::new(), <lean_obj::LArray<crate::Prod<crate::init::prelude::Name, lean_obj::LArray<lean_obj::Obj>>>>::new(), <crate::Option<crate::lean::const_trie::ConstTrie<crate::lean::declaration::ConstantInfo>> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::const_trie::ConstTrie<lean_obj::Obj>> as crate::OptionApi<_>>::none()))]
pub struct ModuleData {
    is_module: bool,
    imports: lean_obj::LArray<crate::lean::setup::Import>,
    const_names: lean_obj::LArray<crate::init::prelude::Name>,
    constants: lean_obj::LArray<crate::lean::declaration::ConstantInfo>,
    extra_const_names: lean_obj::LArray<crate::init::prelude::Name>,
    entries:
        lean_obj::LArray<crate::Prod<crate::init::prelude::Name, lean_obj::LArray<lean_obj::Obj>>>,
    #[lean("constTrie?")]
    const_trie_q:
        crate::Option<crate::lean::const_trie::ConstTrie<crate::lean::declaration::ConstantInfo>>,
    #[lean("extraConstTrie?")]
    extra_const_trie_q: crate::Option<crate::lean::const_trie::ConstTrie<lean_obj::Obj>>,
}

#[lean_obj::lean_struct("Lean.MonadEnv")]
pub struct MonadEnv<T0> {
    get_env: T0,
    modify_env: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.OLeanEntries")]
pub struct OLeanEntries<T0> {
    exported: T0,
    server: T0,
    private: T0,
}

#[lean_obj::lean_enum("Lean.OLeanLevel")]
#[derive(LeanRepr, LeanOrd)]
pub enum OLeanLevel {
    Exported,
    Server,
    Private,
}

#[lean_obj::lean_struct("Lean.PersistentEnvExtension")]
pub struct PersistentEnvExtension<T0, T1, T2> {
    to_env_extension: EnvExtension<PersistentEnvExtensionState<T0, T2>>,
    name: crate::init::prelude::Name,
    add_imported_fn: lean_obj::Obj,
    add_entry_fn: lean_obj::Obj,
    export_entries_fn: lean_obj::Obj,
    stats_fn: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.PersistentEnvExtensionDescr")]
pub struct PersistentEnvExtensionDescr<T0, T1, T2> {
    to_persistent_env_extension_descr_core: PersistentEnvExtensionDescrCore<T0, T1, T2>,
    export_entries_fn: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.PersistentEnvExtensionDescrCore")]
pub struct PersistentEnvExtensionDescrCore<T0, T1, T2> {
    name: crate::init::prelude::Name,
    mk_initial: lean_obj::Obj,
    add_imported_fn: lean_obj::Obj,
    add_entry_fn: lean_obj::Obj,
    export_entries_fn_ex: lean_obj::Obj,
    stats_fn: lean_obj::Obj,
    async_mode: AsyncMode,
    #[lean("replay?")]
    replay_q: crate::Option<lean_obj::Obj>,
    track_gen: bool,
    log_writes: bool,
}

#[lean_obj::lean_struct("Lean.PersistentEnvExtensionState")]
pub struct PersistentEnvExtensionState<T0, T1> {
    imported_entries: lean_obj::LArray<lean_obj::LArray<T0>>,
    state: T1,
}

#[lean_obj::lean_struct("_private.Lean.Environment.0.Lean.AsyncConst")]
pub struct AsyncConst {
    const_info: AsyncConstantInfo,
    #[lean("exts?")]
    exts_q: crate::Option<crate::Task<lean_obj::LArray<lean_obj::Obj>>>,
    aconsts_impl: crate::Task<lean_obj::Obj>,
    is_realized: bool,
}

#[lean_obj::lean_struct("_private.Lean.Environment.0.Lean.AsyncConsts")]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.instInhabitedAsyncConsts"))]
#[lean(default = <AsyncConsts as AsyncConstsApi>::mk(lean_obj::Nat::from_u64(0), <crate::List<AsyncConst> as crate::ListApi<_>>::nil(), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), lean_obj::Value::into_obj(<crate::lean::data::prefix_tree::PrefixTreeNode<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::prefix_tree::PrefixTreeNodeApi<lean_obj::Obj, lean_obj::Obj>>::mk(<crate::Option<lean_obj::Obj> as crate::OptionApi<_>>::none(), <crate::lean_std::data::tree_map::raw::basic::Raw<lean_obj::Obj, crate::lean::data::prefix_tree::PrefixTreeNode<lean_obj::Obj, lean_obj::Obj>> as crate::lean_std::data::tree_map::raw::basic::RawApi<lean_obj::Obj, crate::lean::data::prefix_tree::PrefixTreeNode<lean_obj::Obj, lean_obj::Obj>>>::mk(<crate::lean_std::data::d_tree_map::raw::basic::Raw<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::raw::basic::RawApi<lean_obj::Obj, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()))))))]
pub struct AsyncConsts {
    size: lean_obj::Nat,
    rev_list: crate::List<AsyncConst>,
    map: lean_obj::Obj,
    normalized_trie: lean_obj::Obj,
}

#[lean_obj::lean_struct(
    "_private.Lean.Environment.0.Lean.AsyncContext",
    ctor = "_private.Lean.Environment.0.Lean.AsyncContext.mkRaw"
)]
pub struct AsyncContext {
    decl_prefix: crate::init::prelude::Name,
    realizing_stack: crate::List<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("_private.Lean.Environment.0.Lean.Environment.ConstPromiseVal")]
pub struct ConstPromiseVal {
    private_const_info: crate::lean::declaration::ConstantInfo,
    exported_const_info: crate::lean::declaration::ConstantInfo,
    exts: lean_obj::LArray<lean_obj::Obj>,
    nested_consts: VisibilityMap<AsyncConsts>,
}

#[lean_obj::lean_struct(
    "_private.Lean.Environment.0.Lean.Environment.RealizeConstKey",
    trivial
)]
#[derive(LeanBEq, LeanHashable)]
pub struct RealizeConstKey {
    const_name: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("_private.Lean.Environment.0.Lean.Environment.RealizeConstResult")]
pub struct RealizeConstResult {
    new_consts: VisibilityMap<crate::List<AsyncConst>>,
    replay_kernel: lean_obj::Obj,
    r#dyn: lean_obj::Obj,
}

#[lean_obj::lean_struct("_private.Lean.Environment.0.Lean.ImportedModule")]
pub struct ImportedModule {
    to_effective_import: EffectiveImport,
    parts:
        lean_obj::LArray<crate::Prod<ModuleData, crate::lean::compacted_region::CompactedRegion>>,
    ir_parts:
        lean_obj::LArray<crate::Prod<ModuleData, crate::lean::compacted_region::CompactedRegion>>,
    #[lean("needsIRTrans")]
    needs_ir_trans: bool,
}

#[lean_obj::lean_struct("_private.Lean.Environment.0.Lean.RealizationContext")]
pub struct RealizationContext {
    env: crate::init::core::NonScalar,
    opts: crate::lean::data::options::Options,
    realize_map_ref: lean_obj::Obj,
}

#[lean_obj::lean_struct("_private.Lean.Environment.0.Lean.VisibilityMap")]
pub struct VisibilityMap<T0> {
    private: T0,
    public: T0,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AsyncConstantInfo;
    pub struct DeclChangeLog;
    pub struct EffectiveImport;
    pub struct EnvExtension<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct AsyncMode;
    pub struct WriteLog;
    pub struct LeanEnvironment;
    pub struct AddConstAsyncResult;
    pub struct PromiseCheckedResult;
    pub struct EnvironmentHeader;
    pub struct Context;
    pub struct ImportState;
    pub struct Diagnostics;
    pub struct KernelEnvironment;
    pub struct Exception;
    pub struct ModuleData;
    pub struct MonadEnv<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct OLeanEntries<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct PersistentEnvExtension<T0, T1, T2>(core::marker::PhantomData<fn() -> (T0, T1, T2)>);
    pub struct PersistentEnvExtensionDescr<T0, T1, T2>(
        core::marker::PhantomData<fn() -> (T0, T1, T2)>,
    );
    pub struct PersistentEnvExtensionDescrCore<T0, T1, T2>(
        core::marker::PhantomData<fn() -> (T0, T1, T2)>,
    );
    pub struct PersistentEnvExtensionState<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct AsyncConst;
    pub struct AsyncConsts;
    pub struct AsyncContext;
    pub struct ConstPromiseVal;
    pub struct RealizeConstKey;
    pub struct RealizeConstResult;
    pub struct ImportedModule;
    pub struct RealizationContext;
    pub struct VisibilityMap<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
