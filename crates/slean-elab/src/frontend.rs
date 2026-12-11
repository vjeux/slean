//! Port of Lean v4.36.0's `src/Lean/Elab/Frontend.lean` (Copyright (c) 2019 Microsoft
//! Corporation, Apache 2.0): the command-line frontend — processing a file's commands through
//! the Lean language processor (`IO.processCommandsIncrementally`, `IO.processCommands`,
//! `process`), the incremental snapshots saved and loaded by `--incr-save`/`--incr-load`, and
//! `runFrontend`, the `lean` executable's driver.
//!
//! Safe code over lean-types handles; calls into compiled Lean go through lean-calls; its C
//! entries are generated (`ports.txt`, `gen/exports.rs`).

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, PosRaw, Syntax};
use lean_types::lean::elab::frontend::{IncrementalState, State};
use lean_types::lean::language::basic::{SnapshotTask, SnapshotTree};
use lean_types::lean::language::lean::types::{
    CommandParsedSnapshot, CommandResultSnapshot, HeaderParsedSnapshot, HeaderProcessedSnapshot,
};
use lean_types::lean::message::MessageLog;
use lean_types::lean::parser::module::ModuleParserState;
use lean_types::lean::parser::types::InputContext;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

/// A typed snapshot task's value (`t.get`), waiting for it.
fn task_get<T: Value>(t: &SnapshotTask<T>) -> T {
    t.task().get().clone()
}

/// `IO.processCommandsIncrementally inputCtx parserState commandState old?`: the commands
/// processed by the language processor (reusing `old?`'s snapshots up to the first edit),
/// waiting for every command; the final state with all messages and info trees.
pub fn io_process_commands_incrementally(
    input_ctx: InputContext,
    parser_state: ModuleParserState,
    command_state: lean_types::lean::elab::command::State,
    old_q: LOption<IncrementalState>,
) -> IncrementalState {
    let old = match old_q.get() {
        Some(old) => LOption::some(Prod::new(
            old.input_ctx().clone(),
            old.initial_snap().clone(),
        )),
        None => LOption::none(),
    };
    let task =
        crate::language::lean::main::process_commands(&input_ctx, parser_state, command_state, old);
    let initial_snap = task.get().clone();
    io_process_commands_incrementally_go(input_ctx, initial_snap, task, LArray::new())
}

/// `IO.processCommandsIncrementally.go initialSnap t commands`: the command snapshots collected
/// in order, then the incremental state of the last one.
pub fn io_process_commands_incrementally_go(
    input_ctx: InputContext,
    initial_snap: CommandParsedSnapshot,
    t: lean_types::Task<CommandParsedSnapshot>,
    commands: LArray<CommandParsedSnapshot>,
) -> IncrementalState {
    let (mut t, mut commands) = (t, commands);
    loop {
        let snap = t.get().clone();
        commands = commands.push(snap.clone());
        if let Some(next) = snap.next_cmd_snap_q().get() {
            t = next.task().clone();
            continue;
        }
        let tree = SnapshotTree::from_obj(
            crate::language::lean::types::inst_to_snapshot_tree_command_parsed_snapshot_go(
                initial_snap.clone(),
                &crate::language::basic::default_transform(),
            ),
        );
        let messages = crate::language::basic::get_all(tree)
            .iter()
            .map(|s| s.diagnostics().msg_log().clone())
            .fold(lean_calls::lean::message::EMPTY.get().clone(), |a, b| {
                lean_calls::lean::message::append(a, b)
            });
        let trees: Vec<lean_types::lean::elab::info_tree::types::InfoTree> = commands
            .iter()
            .filter_map(|c| {
                task_get(c.elab_snap().info_tree_snap())
                    .to_snapshot()
                    .info_tree_q()
                    .get()
                    .cloned()
            })
            .collect();
        let trees = trees.into_iter().fold(
            lean_calls::lean::data::persistent_array::empty(),
            lean_calls::lean::data::persistent_array::push,
        );
        let cmd_state = task_get::<CommandResultSnapshot>(snap.elab_snap().result_snap())
            .cmd_state()
            .clone();
        let info_state = cmd_state.info_state().clone().with_trees(trees);
        let cmd_state = cmd_state
            .with_messages(messages)
            .with_info_state(info_state);
        let stxs: Vec<Syntax> = commands.iter().map(|c| c.stx().clone()).collect();
        return IncrementalState::mk(
            State::mk(
                cmd_state,
                snap.parser_state().clone(),
                snap.parser_state().pos().clone(),
                LArray::from_vec(stxs),
            ),
            input_ctx,
            initial_snap,
        );
    }
}

/// `IO.processCommands inputCtx parserState commandState`: the commands processed, the final
/// frontend state.
pub fn io_process_commands(
    input_ctx: InputContext,
    parser_state: ModuleParserState,
    command_state: lean_types::lean::elab::command::State,
) -> Result<State, lean_types::init::system::io_error::Error> {
    let st =
        io_process_commands_incrementally(input_ctx, parser_state, command_state, LOption::none());
    Ok(st.to_state().clone())
}

/// `process input env opts fileName?`: `input`'s commands processed on `env` (no header), the
/// final environment and messages.
pub fn process(
    input: LString,
    env: lean_types::lean::environment::LeanEnvironment,
    opts: lean_types::lean::data::options::Options,
    file_name: LOption<LString>,
) -> Result<
    Prod<lean_types::lean::environment::LeanEnvironment, MessageLog>,
    lean_types::init::system::io_error::Error,
> {
    let file_name = file_name
        .get()
        .cloned()
        .unwrap_or_else(|| LString::new("<input>"));
    let end_pos = PosRaw::mk(Nat::small(input.as_str().len()));
    let input_ctx =
        lean_calls::lean::parser::extension::mk_input_context(input, file_name, true, end_pos);
    let s = io_process_commands(
        input_ctx,
        ModuleParserState::mk(PosRaw::mk(Nat::small(0)), false, true),
        lean_calls::lean::elab::command::mk_state(
            env,
            lean_calls::lean::message::EMPTY.get().clone(),
            opts,
        ),
    )?;
    Ok(Prod::new(
        s.command_state().env().clone(),
        s.command_state().messages().clone(),
    ))
}

/// `collectCommandLints t cmdStx? acc` (private): each node's diagnostics paired with the syntax
/// of the command that produced them, in pre-order.
pub fn collect_command_lints(
    t: SnapshotTree,
    cmd_stx_q: LOption<Syntax>,
    acc: LArray<Prod<LOption<Syntax>, MessageLog>>,
) -> LArray<Prod<LOption<Syntax>, MessageLog>> {
    let mut acc = acc.push(Prod::new(
        cmd_stx_q.clone(),
        t.element().diagnostics().msg_log().clone(),
    ));
    for child in t.children().iter() {
        let stx = if child.stx_q().get().is_some() {
            child.stx_q().clone()
        } else {
            cmd_stx_q.clone()
        };
        acc = collect_command_lints(task_get(child), stx, acc);
    }
    acc
}

/// `resolveCancelTokensForSave s` (private): every cancellation token reachable from `s` set,
/// so that their promises do not block the compactor's traversal during a save.
pub fn resolve_cancel_tokens_for_save(s: &SnapshotTree) {
    for child in s.children().iter() {
        if let Some(tk) = child.cancel_tk_q().get() {
            lean_calls::init::system::cancel_token::set(tk);
        }
        resolve_cancel_tokens_for_save(&task_get(child));
    }
}

/// `setMainModule snap m` (private): `snap`'s post-import command state with main module `m`
/// (and the auxiliary declaration name generator's private prefix re-derived), when it differs.
pub fn set_main_module(snap: HeaderParsedSnapshot, m: Name) -> HeaderParsedSnapshot {
    let Some(parsed) = snap.result_q().get().cloned() else {
        return snap;
    };
    let processed: HeaderProcessedSnapshot = task_get(parsed.processed_snap());
    let Some(hps) = processed.result_q().get().cloned() else {
        return snap;
    };
    if lean_calls::lean::environment::header(hps.cmd_state().env()).main_module() == &m {
        return snap;
    }
    let new_env = lean_calls::lean::environment::set_main_module(hps.cmd_state().env().clone(), m);
    let prefix = lean_calls::lean::modifiers::mk_private_name(&new_env, Name::anonymous());
    let aux = hps
        .cmd_state()
        .aux_decl_n_gen()
        .clone()
        .with_name_prefix(prefix);
    let new_cmd_state = hps
        .cmd_state()
        .clone()
        .with_env(new_env)
        .with_aux_decl_n_gen(aux);
    let new_processed = processed.with_result_q(LOption::some(hps.with_cmd_state(new_cmd_state)));
    let finished = crate::language::basic::finished(LOption::none(), new_processed.into_obj());
    snap.with_result_q(LOption::some(
        parsed.with_processed_snap(SnapshotTask::from_obj(finished.into_obj())),
    ))
}

#[allow(dead_code)]
fn _unused(_: &List<Obj>) {}
