//! Lean module `Lean.Language.Lean.Types`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Language.Lean.CommandElaboratingSnapshot")]
pub struct CommandElaboratingSnapshot {
    to_snapshot: crate::lean::language::basic::Snapshot,
    elab_snap:
        crate::lean::language::basic::SnapshotTask<crate::lean::language::basic::DynamicSnapshot>,
    result_snap: crate::lean::language::basic::SnapshotTask<CommandResultSnapshot>,
    info_tree_snap:
        crate::lean::language::basic::SnapshotTask<crate::lean::language::basic::SnapshotLeaf>,
    report_snap:
        crate::lean::language::basic::SnapshotTask<crate::lean::language::basic::SnapshotTree>,
}

#[lean_obj::lean_struct("Lean.Language.Lean.CommandParsedSnapshot")]
pub struct CommandParsedSnapshot {
    to_snapshot: crate::lean::language::basic::Snapshot,
    stx: crate::init::prelude::Syntax,
    parser_state: crate::lean::parser::module::ModuleParserState,
    elab_snap: CommandElaboratingSnapshot,
    #[lean("nextCmdSnap?")]
    next_cmd_snap_q:
        crate::Option<crate::lean::language::basic::SnapshotTask<CommandParsedSnapshot>>,
}

#[lean_obj::lean_struct("Lean.Language.Lean.CommandResultSnapshot")]
pub struct CommandResultSnapshot {
    to_snapshot: crate::lean::language::basic::Snapshot,
    cmd_state: crate::lean::elab::command::State,
    code_quality_entry_tasks: lean_obj::LArray<
        crate::Task<
            lean_obj::LArray<crate::lean::linter::persistent_lint_log::CodeQualityLogEntry>,
        >,
    >,
}

#[lean_obj::lean_struct("Lean.Language.Lean.HeaderParsedSnapshot")]
pub struct HeaderParsedSnapshot {
    to_snapshot: crate::lean::language::basic::Snapshot,
    meta_snap:
        crate::lean::language::basic::SnapshotTask<crate::lean::language::basic::SnapshotLeaf>,
    ictx: crate::lean::parser::types::InputContext,
    stx: crate::init::prelude::Syntax,
    #[lean("result?")]
    result_q: crate::Option<HeaderParsedState>,
}

#[lean_obj::lean_struct("Lean.Language.Lean.HeaderParsedState")]
pub struct HeaderParsedState {
    parser_state: crate::lean::parser::module::ModuleParserState,
    processed_snap: crate::lean::language::basic::SnapshotTask<HeaderProcessedSnapshot>,
}

#[lean_obj::lean_struct("Lean.Language.Lean.HeaderProcessedSnapshot")]
pub struct HeaderProcessedSnapshot {
    to_snapshot: crate::lean::language::basic::Snapshot,
    meta_snap:
        crate::lean::language::basic::SnapshotTask<crate::lean::language::basic::SnapshotLeaf>,
    #[lean("result?")]
    result_q: crate::Option<HeaderProcessedState>,
}

#[lean_obj::lean_struct("Lean.Language.Lean.HeaderProcessedState")]
pub struct HeaderProcessedState {
    cmd_state: crate::lean::elab::command::State,
    first_cmd_snap: crate::lean::language::basic::SnapshotTask<CommandParsedSnapshot>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CommandElaboratingSnapshot;
    pub struct CommandParsedSnapshot;
    pub struct CommandResultSnapshot;
    pub struct HeaderParsedSnapshot;
    pub struct HeaderParsedState;
    pub struct HeaderProcessedSnapshot;
    pub struct HeaderProcessedState;
}
