//! Lean module `Lean.Elab.Command`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Elab.Command.Context")]
pub struct Context {
    file_name: lean_obj::LString,
    file_map: crate::lean::data::position::FileMap,
    curr_rec_depth: lean_obj::Nat,
    cmd_pos: crate::init::prelude::PosRaw,
    macro_stack: crate::List<crate::lean::elab::util::MacroStackElem>,
    #[lean("quotContext?")]
    quot_context_q: crate::Option<crate::init::prelude::Name>,
    curr_macro_scope: lean_obj::Nat,
    r#ref: crate::init::prelude::Syntax,
    #[lean("snap?")]
    snap_q: crate::Option<
        crate::lean::language::basic::SnapshotBundle<crate::lean::language::basic::DynamicSnapshot>,
    >,
    #[lean("cancelTk?")]
    cancel_tk_q: crate::Option<crate::init::system::cancel_token::CancelToken>,
    suppress_elab_errors: bool,
    #[lean(scalar = u8)]
    check_deprecated: crate::lean::core_m::DeprecationCheck,
}

#[lean_obj::lean_struct("Lean.Elab.Command.Linter")]
pub struct Linter {
    run: lean_obj::Obj,
    name: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.Elab.Command.MacroExpandedSnapshot")]
pub struct MacroExpandedSnapshot {
    to_snapshot: crate::lean::language::basic::Snapshot,
    macro_decl: crate::init::prelude::Name,
    new_stx: crate::init::prelude::Syntax,
    new_next_macro_scope: lean_obj::Nat,
    has_traces: bool,
    next: lean_obj::LArray<
        crate::lean::language::basic::SnapshotTask<crate::lean::language::basic::DynamicSnapshot>,
    >,
}

#[lean_obj::lean_struct("Lean.Elab.Command.ModuleLinter")]
pub struct ModuleLinter {
    run: lean_obj::Obj,
    name: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.Elab.Command.State")]
pub struct State {
    env: crate::lean::environment::LeanEnvironment,
    messages: crate::lean::message::MessageLog,
    scopes: crate::List<crate::lean::elab::command::scope::Scope>,
    used_quot_ctxts: crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
    next_macro_scope: lean_obj::Nat,
    max_rec_depth: lean_obj::Nat,
    ngen: crate::init::meta_types::NameGenerator,
    aux_decl_n_gen: crate::lean::core_m::DeclNameGenerator,
    info_state: crate::lean::elab::info_tree::types::InfoState,
    trace_state: crate::lean::util::trace::TraceState,
    snapshot_tasks: lean_obj::LArray<
        crate::lean::language::basic::SnapshotTask<crate::lean::language::basic::SnapshotTree>,
    >,
    prev_linter_states: crate::Option<crate::Task<lean_obj::LArray<lean_obj::Obj>>>,
    code_quality_entry_tasks: lean_obj::LArray<
        crate::Task<
            lean_obj::LArray<crate::lean::linter::persistent_lint_log::CodeQualityLogEntry>,
        >,
    >,
}

#[lean_obj::lean_struct(
    "Lean.Elab.Command.StatefulLinter",
    ctor = "_private.Lean.Elab.Command.0.Lean.Elab.Command.StatefulLinter.mk",
    trivial
)]
pub struct StatefulLinter<T0, T1> {
    idx: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Elab.Command.StatefulLinterEntry")]
pub struct StatefulLinterEntry {
    init: lean_obj::Obj,
    pre: lean_obj::Obj,
    post: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct Linter;
    pub struct MacroExpandedSnapshot;
    pub struct ModuleLinter;
    pub struct State;
    pub struct StatefulLinter<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct StatefulLinterEntry;
}

pub mod scope;
pub mod with_weak_namespace;
