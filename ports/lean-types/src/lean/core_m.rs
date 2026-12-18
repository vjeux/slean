//! Lean module `Lean.CoreM`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Core.Cache")]
#[derive(LeanInhabited)]
#[lean(default = <Cache as CacheApi>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>> as crate::lean::data::persistent_hash_map::NodeApi<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>>> as crate::lean::data::persistent_hash_map::EntryApi<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>> as crate::lean::data::persistent_hash_map::NodeApi<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>>> as crate::lean::data::persistent_hash_map::EntryApi<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>>>>::null(); 32])))))]
pub struct Cache {
    inst_level_type: crate::lean::data::persistent_hash_map::PersistentHashMap<
        crate::init::prelude::Name,
        crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>,
    >,
    inst_level_value: crate::lean::data::persistent_hash_map::PersistentHashMap<
        crate::init::prelude::Name,
        crate::Prod<crate::List<crate::lean::level::Level>, crate::lean::expr::Expr>,
    >,
}

#[lean_obj::lean_struct("Lean.Core.Context")]
pub struct Context {
    file_name: lean_obj::LString,
    file_map: crate::lean::data::position::FileMap,
    options: crate::lean::data::options::Options,
    curr_rec_depth: lean_obj::Nat,
    max_rec_depth: lean_obj::Nat,
    r#ref: crate::init::prelude::Syntax,
    curr_namespace: crate::init::prelude::Name,
    open_decls: crate::List<crate::lean::data::open_decl::OpenDecl>,
    init_heartbeats: lean_obj::Nat,
    max_heartbeats: lean_obj::Nat,
    quot_context: crate::init::prelude::Name,
    curr_macro_scope: lean_obj::Nat,
    diag: bool,
    #[lean("cancelTk?")]
    cancel_tk_q: crate::Option<crate::init::system::cancel_token::CancelToken>,
    suppress_elab_errors: bool,
    inherited_trace_options:
        crate::lean_std::data::hash_set::basic::HashSet<crate::init::prelude::Name>,
}

/// v4.34.1's `Core.Context` is one flat structure: `Context.Cold` (its rarely updated fields) was
/// split out in v4.35. The cold fields are the context's own here, so a `Cold` is a `Context`:
/// `to_cold` views the context itself and `with_to_cold` takes another context's cold fields,
/// keeping this one's `currRecDepth`, `ref`, `diag` and `suppressElabErrors` (spec 036 FR4).
pub type Cold = Context;

/// `Context.toCold` and its update on v4.34.1's flat `Core.Context` (see [`Cold`]).
pub trait ColdApi: Sized {
    /// The context's cold fields: the context itself.
    fn to_cold(&self) -> &Self;
    /// `{ self with <cold's cold fields> }`.
    fn with_to_cold(self, cold: Self) -> Self;
}

impl ColdApi for Context {
    #[inline]
    fn to_cold(&self) -> &Self {
        self
    }

    fn with_to_cold(self, cold: Self) -> Self {
        Context::mk(
            cold.file_name().clone(),
            cold.file_map().clone(),
            cold.options().clone(),
            self.curr_rec_depth().clone(),
            cold.max_rec_depth().clone(),
            self.r#ref().clone(),
            cold.curr_namespace().clone(),
            cold.open_decls().clone(),
            cold.init_heartbeats().clone(),
            cold.max_heartbeats().clone(),
            cold.quot_context().clone(),
            cold.curr_macro_scope().clone(),
            self.diag(),
            cold.cancel_tk_q().clone(),
            self.suppress_elab_errors(),
            cold.inherited_trace_options().clone(),
        )
    }
}

#[lean_obj::lean_struct("Lean.Core.SavedState")]
pub struct SavedState {
    to_state: State,
    passed_heartbeats: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Core.State")]
pub struct State {
    env: crate::lean::environment::LeanEnvironment,
    next_macro_scope: lean_obj::Nat,
    ngen: crate::init::meta_types::NameGenerator,
    aux_decl_n_gen: DeclNameGenerator,
    trace_state: crate::lean::util::trace::TraceState,
    cache: Cache,
    messages: crate::lean::message::MessageLog,
    info_state: crate::lean::elab::info_tree::types::InfoState,
    snapshot_tasks: lean_obj::LArray<
        crate::lean::language::basic::SnapshotTask<crate::lean::language::basic::SnapshotTree>,
    >,
}

#[lean_obj::lean_struct("Lean.DeclNameGenerator")]
#[derive(LeanInhabited)]
#[lean(default = <DeclNameGenerator as DeclNameGeneratorApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::Nat::from_u64(1), <crate::List<lean_obj::Nat> as crate::ListApi<_>>::nil()))]
pub struct DeclNameGenerator {
    name_prefix: crate::init::prelude::Name,
    idx: lean_obj::Nat,
    parent_idxs: crate::List<lean_obj::Nat>,
}

#[lean_obj::lean_struct("Lean.MonadDeclNameGenerator")]
pub struct MonadDeclNameGenerator<T0> {
    get_decl_n_gen: T0,
    set_decl_n_gen: lean_obj::Obj,
}

/// `Lean.OptionFlags`, represented by its field `bits`.
pub type OptionFlags = u16;

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Cache;
    pub struct Context;
    pub struct SavedState;
    pub struct State;
    pub struct DeclNameGenerator;
    pub struct MonadDeclNameGenerator<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
