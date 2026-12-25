//! Port of Lean v4.37.0's `src/Lean/Elab/Frontend.lean` (Copyright (c) 2019 Microsoft
//! Corporation, Apache 2.0): the command-line frontend — processing a file's commands through
//! the Lean language processor (`IO.processCommandsIncrementally`, `IO.processCommands`,
//! `process`), the incremental snapshots saved and loaded by `--incr-save`/`--incr-load`, and
//! `runFrontend`, the `lean` executable's driver.
//!
//! Safe code over lean-types handles; its C
//! entries are generated (by its `#[lean_export]` attributes).

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, PosRaw, Syntax};
use lean_types::lean::elab::command::ContextApi as _;
use lean_types::lean::elab::frontend::{IncrementalState, State};
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::language::basic::{SnapshotTask, SnapshotTree};
use lean_types::lean::language::lean::types::{
    CommandParsedSnapshot, CommandResultSnapshot, HeaderParsedSnapshot, HeaderProcessedSnapshot,
};
use lean_types::lean::message::MessageLog;
use lean_types::lean::parser::module::ModuleParserState;
use lean_types::lean::parser::types::InputContext;
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};
use slean_kernel_lean::headers::ImportRead;

use crate::env::add_decl::{AtWork, asks_for_unchecked};

mod snapshot;

/// A typed snapshot task's value (`t.get`), waiting for it.
fn task_get<T: Value>(t: &SnapshotTask<T>) -> T {
    t.task().get().clone()
}

/// `IO.processCommandsIncrementally inputCtx parserState commandState old?`: the commands
/// processed by the language processor (reusing `old?`'s snapshots up to the first edit),
/// waiting for every command; the final state with all messages and info trees.
#[lean_obj::lean_export("Lean.Elab.IO.processCommandsIncrementally", world, boxed)]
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
    let _text = AtWork::file(|| {
        asks_for_unchecked(
            input_ctx.input_string().as_str(),
            &crate::elab::command::options_of(&command_state),
        )
    });
    let task = crate::elab::language::lean::main::process_commands(
        &input_ctx,
        parser_state,
        command_state,
        old,
    );
    let initial_snap = task.get().clone();
    io_process_commands_incrementally_go(input_ctx, initial_snap, task, LArray::new())
}

/// `IO.processCommandsIncrementally.go initialSnap t commands`: the command snapshots collected
/// in order, then the incremental state of the last one.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Frontend.0.Lean.Elab.IO.processCommandsIncrementally.go",
    world,
    boxed
)]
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
            crate::elab::language::lean::types::inst_to_snapshot_tree_command_parsed_snapshot_go(
                initial_snap.clone(),
                &crate::elab::language::basic::default_transform(),
            ),
        );
        let messages = crate::elab::language::basic::get_all(tree)
            .iter()
            .map(|s| s.diagnostics().msg_log().clone())
            .fold(
                crate::lean_globals::lean::message::EMPTY.get().clone(),
                |a, b| crate::data::vocab::message::message_log_append(a, b),
            );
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
            lean_obj::retype(crate::data::data::persistent_array::empty()),
            crate::data::data::persistent_array::push,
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
#[lean_obj::lean_export("Lean.Elab.IO.processCommands", io, boxed)]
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
#[lean_obj::lean_export("Lean.Elab.process", io, boxed)]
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
    let input_ctx = crate::parser::safe::extension::ext_entries3::mk_input_context(
        input, file_name, true, end_pos,
    );
    let s = io_process_commands(
        input_ctx,
        // `{ : Parser.ModuleParserState }`: `pos := 0`, `recovering := false`,
        // `leadingStartPos? := some 0`
        ModuleParserState::mk(
            PosRaw::mk(Nat::small(0)),
            false,
            LOption::some(PosRaw::mk(Nat::small(0))),
        ),
        crate::elab::command::mk_state(
            env,
            crate::lean_globals::lean::message::EMPTY.get().clone(),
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
#[lean_obj::lean_export("_private.Lean.Elab.Frontend.0.Lean.Elab.collectCommandLints")]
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

/// spec 043 FR2: [`collect_command_lints`] as a run with minimal snapshots
/// (`internal.cmdlineSnapshots`, every run without `--incr-save` or `--incr-load` unless its
/// options turn them off) collects them: there a command's snapshot tasks hold no syntax
/// (`default`, which has no position), so the lint log's entries have none; a run that saves or
/// loads a snapshot keeps the commands' syntax, and its entries had the commands' positions (spec
/// 043 OQ3, stock's `--incr-load` too). A terminal command keeps its syntax in both.
pub fn collect_command_lints_minimal(
    t: SnapshotTree,
    cmd_stx_q: LOption<Syntax>,
    acc: LArray<Prod<LOption<Syntax>, MessageLog>>,
) -> LArray<Prod<LOption<Syntax>, MessageLog>> {
    let mut acc = acc.push(Prod::new(
        cmd_stx_q.clone(),
        t.element().diagnostics().msg_log().clone(),
    ));
    for child in t.children().iter() {
        let stx = match child.stx_q().get() {
            Some(s) if !crate::parser::safe::module::is_terminal_command(s) => {
                LOption::some(Syntax::missing())
            }
            Some(_) => child.stx_q().clone(),
            None => cmd_stx_q.clone(),
        };
        acc = collect_command_lints_minimal(task_get(child), stx, acc);
    }
    acc
}

/// `resolveCancelTokensForSave s` (private): every cancellation token reachable from `s` set,
/// so that their promises do not block the compactor's traversal during a save.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Frontend.0.Lean.Elab.resolveCancelTokensForSave",
    world,
    boxed
)]
pub fn resolve_cancel_tokens_for_save(s: &SnapshotTree) {
    for child in s.children().iter() {
        if let Some(tk) = child.cancel_tk_q().get() {
            slean_init::system::init::system::cancel_token::set(tk);
        }
        resolve_cancel_tokens_for_save(&task_get(child));
    }
}

/// `setMainModule snap m` (private): `snap`'s post-import command state with main module `m`
/// (and the auxiliary declaration name generator's private prefix re-derived), when it differs.
#[lean_obj::lean_export("_private.Lean.Elab.Frontend.0.Lean.Elab.setMainModule")]
pub fn set_main_module(snap: HeaderParsedSnapshot, m: Name) -> HeaderParsedSnapshot {
    let Some(parsed) = snap.result_q().get().cloned() else {
        return snap;
    };
    let processed: HeaderProcessedSnapshot = task_get(parsed.processed_snap());
    let Some(hps) = processed.result_q().get().cloned() else {
        return snap;
    };
    if crate::env::environment::header(hps.cmd_state().env()).main_module() == &m {
        return snap;
    }
    let new_env = crate::env::environment::set_main_module(hps.cmd_state().env().clone(), m);
    let prefix = crate::core::modifiers::mk_private_name(&new_env, Name::anonymous());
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
    let finished =
        crate::elab::language::basic::finished(LOption::none(), new_processed.into_obj());
    snap.with_result_q(LOption::some(
        parsed.with_processed_snap(SnapshotTask::from_obj(finished.into_obj())),
    ))
}

type IoError = lean_types::init::system::io_error::Error;
type FilePath = lean_types::init::system::file_path::FilePath;

/// `ModuleArtifacts.oleanParts arts` (Lean/Setup.lean): the `.olean` and its `.server` and
/// `.private` parts, each only after the previous one.
fn olean_parts(arts: &lean_types::lean::setup::ModuleArtifacts) -> Vec<FilePath> {
    let mut fnames = Vec::new();
    if let Some(m) = arts.olean_q().get() {
        fnames.push(m.clone());
        if let Some(s) = arts.olean_server_q().get() {
            fnames.push(s.clone());
            if let Some(p) = arts.olean_private_q().get() {
                fnames.push(p.clone());
            }
        }
    }
    fnames
}

/// `ModuleArtifacts.irParts arts` (Lean/Setup.lean): the `.ir.sig` and then the `.ir`.
fn ir_parts(arts: &lean_types::lean::setup::ModuleArtifacts) -> Vec<FilePath> {
    let mut fnames = Vec::new();
    if let Some(s) = arts.ir_sig_q().get() {
        fnames.push(s.clone());
        if let Some(i) = arts.ir_q().get() {
            fnames.push(i.clone());
        }
    }
    fnames
}

/// `regionsToModuleArtifacts regions` (private): the regions grouped by module (by their base
/// `.olean` path, in first-seen order) as the `--incr-save` helper file's `ModuleArtifacts`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Frontend.0.Lean.Elab.regionsToModuleArtifacts",
    boxed
)]
pub fn regions_to_module_artifacts(
    regions: &LArray<lean_types::lean::compacted_region::CompactedRegion>,
) -> LArray<lean_types::lean::setup::ModuleArtifacts> {
    use lean_types::lean::setup::ModuleArtifacts;
    let none = || LOption::<FilePath>::none();
    let empty = || {
        ModuleArtifacts::mk(
            none(),
            none(),
            none(),
            none(),
            none(),
            none(),
            none(),
            none(),
            none(),
        )
    };
    let mut order: Vec<String> = Vec::new();
    let mut by_base: std::collections::HashMap<String, ModuleArtifacts> =
        std::collections::HashMap::new();
    for region in regions.iter() {
        let p = region.file_path().clone();
        let ext = slean_init::system::init::system::file_path::extension(p.clone());
        let ext = ext.get().map(|e| e.as_str().to_string());
        let (base, upd): (
            FilePath,
            Box<dyn FnOnce(ModuleArtifacts) -> ModuleArtifacts>,
        ) = match ext.as_deref() {
            Some("server") => {
                let q = p.clone();
                (
                    slean_init::system::init::system::file_path::with_extension(
                        p,
                        &LString::new(""),
                    ),
                    Box::new(move |a| a.with_olean_server_q(LOption::some(q))),
                )
            }
            Some("private") => {
                let q = p.clone();
                (
                    slean_init::system::init::system::file_path::with_extension(
                        p,
                        &LString::new(""),
                    ),
                    Box::new(move |a| a.with_olean_private_q(LOption::some(q))),
                )
            }
            Some("ir") => {
                let q = p.clone();
                (
                    slean_init::system::init::system::file_path::with_extension(
                        p,
                        &LString::new(slean_base::part::Part::Olean.ext()),
                    ),
                    Box::new(move |a| a.with_ir_q(LOption::some(q))),
                )
            }
            Some("sig") => {
                let q = p.clone();
                let b = slean_init::system::init::system::file_path::with_extension(
                    slean_init::system::init::system::file_path::with_extension(
                        p,
                        &LString::new(""),
                    ),
                    &LString::new(slean_base::part::Part::Olean.ext()),
                );
                (b, Box::new(move |a| a.with_ir_sig_q(LOption::some(q))))
            }
            _ => {
                let q = p.clone();
                (p, Box::new(move |a| a.with_olean_q(LOption::some(q))))
            }
        };
        let base = base.to_string().as_str().to_string();
        if !by_base.contains_key(&base) {
            order.push(base.clone());
        }
        let cur = by_base.remove(&base).unwrap_or_else(empty);
        by_base.insert(base, upd(cur));
    }
    LArray::from_vec(order.iter().map(|b| by_base[b].clone()).collect())
}

mod region_imports {
    lean_obj::import! {
        /// `CompactedRegion.read fname depRegions` (unsafe in Lean: the root's type is the caller's).
        pub fn compacted_region_read(fname: &lean_types::init::system::file_path::FilePath, dep_regions: &lean_obj::LArray<lean_types::lean::compacted_region::CompactedRegion>) -> core::result::Result<lean_types::Prod<lean_obj::Obj, lean_types::lean::compacted_region::CompactedRegion>, lean_types::init::system::io_error::Error> = "lean_compacted_region_read";
        /// spec 043 FR25: a snapshot's region saved at `fname`, over `dep_regions`, its seal saying `also` too, one thing a
        /// line: the compactor.
        pub fn snapshot_region_save(fname: &lean_types::init::system::file_path::FilePath, key: &lean_types::init::prelude::Name, data: &lean_obj::Obj, dep_regions: &lean_obj::LArray<lean_types::lean::compacted_region::CompactedRegion>, also: &lean_obj::LString) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "slean_snapshot_region_save";
        /// `CompactedRegion.read fname depRegions` of the snapshot with the seal `seal`.
        pub fn snapshot_region_read(fname: &lean_types::init::system::file_path::FilePath, dep_regions: &lean_obj::LArray<lean_types::lean::compacted_region::CompactedRegion>, seal: &lean_obj::LString) -> core::result::Result<lean_types::Prod<lean_obj::Obj, lean_types::lean::compacted_region::CompactedRegion>, lean_types::init::system::io_error::Error> = "slean_snapshot_region_read";
        /// `CompactedRegion.save fname key data depRegions prev allowClosures`.
        pub fn compacted_region_save(fname: &lean_types::init::system::file_path::FilePath, key: &lean_types::init::prelude::Name, data: &lean_obj::Obj, dep_regions: &lean_obj::LArray<lean_types::lean::compacted_region::CompactedRegion>, prev: lean_obj::Obj, allow_closures: u8) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_compacted_region_save";
    }
}

/// `readModuleArtifactRegions arts` (private, unsafe in Lean): a module's `.olean` parts read in
/// order (each with the previous ones as dependencies), then its `.ir` parts likewise.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Frontend.0.Lean.Elab.readModuleArtifactRegions",
    io,
    boxed
)]
pub fn read_module_artifact_regions(
    arts: lean_types::lean::setup::ModuleArtifacts,
) -> Result<LArray<lean_types::lean::compacted_region::CompactedRegion>, IoError> {
    // spec 017 FR54: a module a pack holds has no region to map: its objects are built from the
    // pack's rows, its parts' regions are empty and named after the pack's file (the artifact a
    // snapshot's `.deps` lists), and a snapshot saved over them holds them whole
    // (`CompactedRegion.save` refers to no byte of an empty region).
    if let Some(first) = olean_parts(&arts).first() {
        let p = std::path::PathBuf::from(first.to_string().as_str());
        if crate::env::pack_read::is_pack_file(&p) {
            return Ok(LArray::new());
        }
    }
    let mut olean_regions = LArray::new();
    for part in olean_parts(&arts) {
        let r = region_imports::compacted_region_read(&part, &olean_regions)?;
        olean_regions = olean_regions.push(r.snd().clone());
    }
    let mut ir_regions = LArray::new();
    for part in ir_parts(&arts) {
        // accumulate so `.ir` is read with `.ir.sig` as a dep (its cross-part pointers)
        let r = region_imports::compacted_region_read(&part, &ir_regions)?;
        ir_regions = ir_regions.push(r.snd().clone());
    }
    let mut all: Vec<_> = olean_regions.iter().cloned().collect();
    all.extend(ir_regions.iter().cloned());
    Ok(LArray::from_vec(all))
}

/// spec 015 FR77: the precompiled libraries that a run given the setup `setup_q` and `plugins` loads in memory, in order:
/// their files, and the plugins among them. `None` where it loads a shared library too: what a snapshot has of that one's
/// code is another process's, and may be another build's, so the run starts from nothing.
#[allow(clippy::type_complexity)]
fn libraries_in_memory(
    setup_q: &LOption<lean_types::lean::setup::ModuleSetup>,
    plugins: &LArray<lean_types::lean::setup::Plugin>,
) -> Result<Option<(Vec<String>, Vec<lean_types::lean::setup::Plugin>)>, IoError> {
    use lean_types::lean::setup::{ModuleSetupApi as _, PluginApi as _};
    let setup = setup_q.get();
    let dynlibs = setup.map(|s| s.dynlibs().clone());
    let its = setup.map(|s| s.plugins().clone());
    let dynlibs = dynlibs.iter().flat_map(|d| d.iter()).map(|p| (p, None));
    let plugins = plugins.iter().chain(its.iter().flat_map(|p| p.iter()));
    let plugins = plugins.map(|p| (p.path(), Some(p)));
    let (mut lists, mut of_plugins) = (Vec::<String>::new(), Vec::new());
    for (path, plugin) in dynlibs.chain(plugins) {
        let p = path.to_string();
        if slean_base::natives::is_load_list(p.as_str()) {
            if !lists.iter().any(|l| l == p.as_str()) {
                lists.push(p.as_str().to_string());
            }
            of_plugins.extend(plugin.cloned());
        } else if crate::env::load_dynlib::real_library(path)?.1 {
            // (Lean's own: what its initializers set isn't in the region)
            of_plugins.extend(plugin.cloned());
        } else {
            let p = p.as_str();
            slean_base::logln!(
                "incr",
                "slean incr: the run loads the shared library {p}: no cut-off"
            );
            return Ok(None);
        }
    }
    Ok(Some((lists, of_plugins)))
}

/// spec 015 FR77: loads the precompiled libraries `lists`, with the plugins `plugins` among them, for the environments of
/// `incr`, which was saved with them ([`snapshot::load`]).
fn load_snapshot_libraries(
    incr: &lean_types::lean::elab::frontend::IncrSnapshot,
    lists: &[String],
    plugins: Vec<lean_types::lean::setup::Plugin>,
) -> Result<(), IoError> {
    use crate::compiler_ir::compiler::init_attr;
    if lists.is_empty() && plugins.is_empty() {
        return Ok(());
    }
    for p in lists {
        init_attr::load_list(p);
    }
    init_attr::load_plugins(&LArray::from_vec(plugins))?;
    if let Some(env) = header_env(incr.snap()) {
        let header = crate::env::environment::header(&env);
        init_attr::note_libraries(header.module_data().as_obj());
    }
    Ok(())
}

/// `loadIncrSnapshot fname` (private, unsafe in Lean): a snapshot saved by `--incr-save` (or
/// `--incr-header-save`) mapped back in, after the dependency regions its `.deps` file names.
#[lean_obj::lean_export("_private.Lean.Elab.Frontend.0.Lean.Elab.loadIncrSnapshot", io, boxed)]
pub fn load_incr_snapshot(
    fname: FilePath,
) -> Result<lean_types::lean::elab::frontend::IncrSnapshot, IoError> {
    // (nothing of precompiled libraries is known here)
    let other = || snapshot::not_read(&fname, "a run with precompiled libraries saved it");
    snapshot::load(&fname, Some(&[]))?.ok_or_else(other)
}

/// The environment `snap`'s header made, when it was read without an error.
fn header_env(
    snap: &HeaderParsedSnapshot,
) -> Option<lean_types::lean::environment::LeanEnvironment> {
    let parsed = snap.result_q().get()?;
    let processed = parsed.processed_snap().task().get();
    Some(processed.result_q().get()?.cmd_state().env().clone())
}

/// `runFrontend`'s `unsafe loadIncrSnapshot incrFile` (its `_unsafe_1`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Frontend.0.Lean.Elab.runFrontend.unsafe_1",
    io,
    boxed
)]
pub fn run_frontend_unsafe_1(
    incr_file: FilePath,
) -> Result<lean_types::lean::elab::frontend::IncrSnapshot, IoError> {
    load_incr_snapshot(incr_file)
}

/// `runFrontend`'s `unsafe Lean.runInitAttrsForModules res.cmdState.env incr.initModIdxs opts`
/// (its `_unsafe_4`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Frontend.0.Lean.Elab.runFrontend.unsafe_4",
    io,
    boxed
)]
pub fn run_frontend_unsafe_4(
    opts: &lean_types::lean::data::options::Options,
    incr: &lean_types::lean::elab::frontend::IncrSnapshot,
    res: lean_types::lean::language::lean::types::HeaderProcessedState,
) -> Result<(), IoError> {
    crate::compiler_ir::compiler::init_attr::run_init_attrs_for_modules(
        res.cmd_state().env().clone(),
        incr.init_mod_idxs(),
        opts,
    )?;
    Ok(())
}

/// `runFrontend`'s `unsafe enableInitializersExecution` (its `_unsafe_7`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Frontend.0.Lean.Elab.runFrontend.unsafe_7",
    world,
    boxed
)]
pub fn run_frontend_unsafe_7() -> Obj {
    crate::data::util::importing_flag::enable_initializers_execution()
}

/// `runFrontend`'s `unsafe CompactedRegion.save incrFile `_snap toSave env.header.regions none
/// (allowClosures := true)` (its `_unsafe_12`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Frontend.0.Lean.Elab.runFrontend.unsafe_12",
    io,
    boxed
)]
pub fn run_frontend_unsafe_12(
    env: &lean_types::lean::environment::LeanEnvironment,
    incr_file: &FilePath,
    to_save: &Obj,
) -> Result<Obj, IoError> {
    let key = Name::str(Name::anonymous(), LString::new("_snap"));
    let regions = crate::env::environment::header(env).regions().clone();
    region_imports::compacted_region_save(
        incr_file,
        &key,
        to_save,
        &regions,
        LOption::<Obj>::none().into_obj(),
        1,
    )
}

/// spec 043 FR2: the info trees of a run that saves or loads a snapshot (`--incr-save`,
/// `--incr-load`), for its `.ilean`, as a run without either reports them. Such a run keeps full
/// snapshots (`internal.cmdlineSnapshots` off, which the commands a loaded snapshot gives keep in
/// their options), so each command's own elaborator also reported its tactic blocks' info trees,
/// without the context of the declaration holding them; their references come first in the
/// snapshot tree and `dedupReferences` keeps the first of equal ones, so the `.ilean`'s usages lost
/// the name of their declaration (stock Lean's `--incr-load` too). The command's whole info tree,
/// which holds those trees with their context, is the one a run without the snapshot reports: the
/// elaborator's own snapshots are left out, as that run, which makes none, leaves them. The trees
/// come in two parts: those of the commands but `spliced` (the first of a run of commands, and how
/// many), and theirs.
#[allow(clippy::type_complexity)]
fn ilean_info_trees(
    snap: &HeaderParsedSnapshot,
    spliced: Option<(&CommandParsedSnapshot, usize)>,
) -> (
    Vec<lean_types::lean::elab::info_tree::types::InfoTree>,
    Vec<lean_types::lean::elab::info_tree::types::InfoTree>,
) {
    use lean_types::lean::language::basic::{
        SnapshotApi as _, SnapshotLeafApi as _, SnapshotTaskApi as _,
    };
    let (mut own, mut given) = (Vec::new(), Vec::new());
    let push = |out: &mut Vec<_>, s: &lean_types::lean::language::basic::Snapshot| {
        if let Some(t) = s.info_tree_q().get() {
            out.push(t.clone());
        }
    };
    push(&mut own, snap.to_snapshot());
    let Some(parsed) = snap.result_q().get() else {
        return (own, given);
    };
    let processed = parsed.processed_snap().task().get().clone();
    push(&mut own, processed.to_snapshot());
    let Some(hps) = processed.result_q().get() else {
        return (own, given);
    };
    let mut cmd = hps.first_cmd_snap().task().get().clone();
    // The spliced commands left, from the first of them on (by identity: the commands this run
    // elaborated keep no position when their snapshots are minimal).
    let mut left = 0;
    loop {
        if let Some((first, count)) = spliced
            && first.as_obj().ptr_eq(cmd.as_obj())
        {
            left = count;
        }
        let out = if left > 0 { &mut given } else { &mut own };
        left = left.saturating_sub(1);
        push(out, cmd.to_snapshot());
        let e = cmd.elab_snap();
        push(out, e.to_snapshot());
        push(out, e.result_snap().task().get().to_snapshot());
        push(out, e.info_tree_snap().task().get().to_snapshot());
        for s in crate::elab::language::basic::get_all(e.report_snap().task().get().clone()).iter()
        {
            push(out, s);
        }
        let next = cmd.next_cmd_snap_q().get().map(|n| n.task().get().clone());
        match next {
            Some(n) => cmd = n,
            None => break,
        }
    }
    (own, given)
}

/// spec 043 FR2: `findModuleRefs` over the info trees of the commands before the spliced ones
/// (`trees`, positions in the new text, read with its file map `text`) and of the spliced ones
/// (`later`, positions in the loaded text, read with its file map `old_text`): a spliced
/// command's reference moved as `shift` says, its columns kept (the later commands start lines
/// of their own and keep their text), one before them (a `variable` binder's, which every later
/// declaration elaborates again) kept. Then, as `findModuleRefs`, over all of them in that order:
/// identifiers combined, equal references deduplicated (the first kept), local variables left out.
fn find_module_refs_moved(
    text: lean_types::lean::data::position::FileMap,
    trees: Vec<lean_types::lean::elab::info_tree::types::InfoTree>,
    old_text: lean_types::lean::data::position::FileMap,
    later: Vec<lean_types::lean::elab::info_tree::types::InfoTree>,
    shift: crate::reuse::shift::Shift,
) -> crate::server::server::references::ModuleRefs {
    use crate::server::server::references as refs_mod;
    use lean_types::lean::server::references::ReferenceApi as _;
    use slean_rt::containers::TreeMapExt as _;
    let refs = refs_mod::find_references(text, &LArray::from_vec(trees.clone()));
    let later_refs = refs_mod::find_references(old_text, &LArray::from_vec(later.clone()));
    let mut all: Vec<_> = refs.iter().cloned().collect();
    // (none is in the edited commands: what would hold their syntax, a `variable` or an extension, had changed)
    all.extend(later_refs.iter().map(|r| match shift.lsp_range(r.range()) {
        Some(moved) => r.clone().with_range(moved),
        None => r.clone(),
    }));
    let mut all_trees = trees;
    all_trees.extend(later);
    let all_trees = LArray::from_vec(all_trees);
    let combined = refs_mod::combine::combine_idents(&all_trees, &LArray::from_vec(all));
    let deduped = refs_mod::combine::dedup_references(&combined, false);
    deduped
        .iter()
        .filter(|r| {
            !matches!(
                r.ident().view(),
                lean_types::lean::data::lsp::internal::RefIdentView::Fvar { .. }
            )
        })
        .cloned()
        .fold(
            lean_types::lean_std::data::tree_map::basic::TreeMap::empty(),
            refs_mod::module_refs_add_ref,
        )
}

/// spec 043 FR2: the `.ilean`'s declarations with those the spliced commands added (`later`), read
/// from those commands' own environments, moved by the edit's lines.
fn shift_decls(
    decls: crate::server::server::references::Decls,
    later: &std::collections::HashSet<String>,
    shift: crate::reuse::shift::Shift,
) -> crate::server::server::references::Decls {
    use lean_types::lean::data::lsp::internal::DeclInfo;
    use slean_rt::containers::TreeMapExt as _;
    let entries = decls.foldl(Vec::new(), |mut v, k, x| {
        if later.contains(k.as_str()) {
            v.push((k.clone(), x.clone()));
        }
        v
    });
    entries
        .into_iter()
        .fold(decls, |m, (k, d): (LString, DeclInfo)| {
            // (none is in the edited commands: their ranges in the environment were moved before)
            let moved = shift.decl_info(&d).unwrap_or(d);
            m.insert(crate::server::server::watchdog::cmp_str, k, moved)
        })
}

/// `runFrontend`'s `setup stx`: the setup of the imports from `setup?` (its dynlibs loaded, its
/// options over the command line's) or from the header itself.
fn run_frontend_setup(
    caps: &[Obj],
    stx: &lean_types::init::prelude::TSyntax,
) -> Result<Obj, IoError> {
    use lean_types::lean::language::lean::SetupImportsResult;
    let setup_q = LOption::<lean_types::lean::setup::ModuleSetup>::cast_ref(&caps[0]);
    let trust_level = caps[1].unbox().unwrap_or(0) as u32;
    let plugins = LArray::<lean_types::lean::setup::Plugin>::cast_ref(&caps[2]).clone();
    let opts = lean_types::lean::data::options::Options::cast_ref(&caps[3]).clone();
    let main_module_name = Name::cast_ref(&caps[4]).clone();
    let result = match setup_q.get() {
        Some(setup) => {
            for dynlib in setup.dynlibs().iter() {
                crate::env::load_dynlib::load_dynlib(dynlib.clone())?;
            }
            let mut all_plugins: Vec<_> = plugins.iter().cloned().collect();
            all_plugins.extend(setup.plugins().iter().cloned());
            // override cmdline options with setup options
            let keep_second =
                lean_obj::closure::Closure::from_fn_with(Vec::new(), 3, |_, mut args| {
                    args[2].take()
                });
            let opts = crate::data::data::options::merge_by(
                keep_second.into_obj(),
                opts,
                crate::data::util::lean_options::to_options(setup.options().clone()),
            );
            let stx_is_module = crate::elab::import::header_is_module(stx);
            SetupImportsResult::mk(
                setup.name().clone(),
                setup.package_q().clone(),
                setup.is_module() || stx_is_module,
                match setup.imports_q().get() {
                    Some(i) => i.clone(),
                    None => crate::elab::import::header_imports(stx.clone(), true),
                },
                opts,
                trust_level,
                setup.import_arts().clone(),
                LArray::from_vec(all_plugins),
            )
        }
        None => SetupImportsResult::mk(
            main_module_name,
            LOption::none(),
            crate::elab::import::header_is_module(stx),
            crate::elab::import::header_imports(stx.clone(), true),
            opts,
            trust_level,
            crate::data::data::name_map::basic::mk_name_map(),
            plugins,
        ),
    };
    Ok(
        lean_types::init::prelude::Except::<HeaderProcessedSnapshot, SetupImportsResult>::ok(
            result,
        )
        .into_obj(),
    )
}

/// spec 011 FR32, spec 014 FR99: an error unless the module is one of the imports that the text `input` names, read from it
/// again, and a `module` where it says so (or of those that the setup `setup_q` gives instead, as Lean's `runFrontend` takes
/// them: its imports for the text's, and a `module` where either says so). That's asked of the environment that `snap`, the
/// processed file, was given for its header, and, where the run writes a module, of what the import read whose constants are in the
/// environment `written`, which its files are written with. (A snapshot that a run saves keeps the header, and the run that goes
/// on from it and writes the module asks it then.) And `written` has to have each module of the file that the one
/// of the header has it from (spec 014 FR104). What that import read: the module is written with it or not at all.
fn check_imports(
    snap: &HeaderParsedSnapshot,
    input: &InputContext,
    setup_q: &LOption<lean_types::lean::setup::ModuleSetup>,
    written: Option<&lean_types::lean::environment::LeanEnvironment>,
) -> Result<Option<std::sync::Arc<ImportRead>>, IoError> {
    use lean_types::lean::setup::{ImportApi as _, ModuleSetupApi as _};
    let result =
        crate::elab::language::lean::types::header_parsed_snapshot_processed_result(snap.clone());
    let result = task_get(&result);
    let Some(r) = result.get() else {
        return written.map(crate::env::module_data::import_of).transpose();
    };
    let env = r.cmd_state().env();
    let header = crate::parser::safe::module::parse_header_again(input.clone(), env.clone())?;
    let header = lean_types::init::prelude::TSyntax::mk(header);
    let is_module = crate::elab::import::header_is_module(&header);
    let (asked, is_module) = match setup_q.get() {
        Some(s) => {
            let imports = s.imports_q().get().cloned();
            let imports =
                imports.unwrap_or_else(|| crate::elab::import::header_to_imports(header, true));
            (imports, s.is_module() || is_module)
        }
        None => (
            crate::elab::import::header_to_imports(header, true),
            is_module,
        ),
    };
    crate::elab::import::check_is_of(env, &asked)?;
    let import = |i: &lean_types::lean::setup::Import| {
        let how = [i.import_all(), i.is_exported(), i.is_meta()];
        (lean_types::names::kept(i.module()), how)
    };
    let source: Vec<_> = asked.iter().map(import).collect();
    let Some(written) = written else {
        return Ok(None);
    };
    let is_the_source_s =
        |read: &ImportRead| read.itself.imports == source && read.itself.is_module == is_module;
    let says_now = ImportRead::by(&crate::env::environment::header(written));
    let read = crate::env::module_data::import_of(written);
    if !read
        .as_deref()
        .map_or(is_the_source_s(&says_now), is_the_source_s)
    {
        return Err(slean_init::system::init::system::io_error::user_error(
            LString::new(
                "import failed: the module's header isn't what its source says: the file's own code changed the environment's",
            ),
        ));
    }
    let (read, given) = (read?, crate::env::module_data::import_of(env)?);
    crate::elab::import::check_files(written, &read, Some((env, &given)))?;
    Ok(Some(read))
}

/// `runFrontend input opts fileName mainModuleName …`: the `lean` executable's driver — the
/// file processed by the Lean language processor (from a loaded incremental snapshot when
/// given), its messages reported, the snapshots saved when asked, and the `.olean`, `.ilean`
/// and profile written. The final environment unless there were errors.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.runFrontend", io, boxed)]
pub fn run_frontend(
    input: LString,
    opts: lean_types::lean::data::options::Options,
    file_name: LString,
    main_module_name: Name,
    trust_level: u32,
    olean_file_name_q: LOption<FilePath>,
    ilean_file_name_q: &LOption<FilePath>,
    json_output: bool,
    error_on_kinds: &LArray<Name>,
    plugins: LArray<lean_types::lean::setup::Plugin>,
    print_stats: bool,
    setup_q: LOption<lean_types::lean::setup::ModuleSetup>,
    incr_save_file_name_q: LOption<FilePath>,
    incr_load_file_name_q: LOption<FilePath>,
    incr_header_save_file_name_q: LOption<FilePath>,
) -> Result<LOption<lean_types::lean::environment::LeanEnvironment>, IoError> {
    run_frontend_with_c(
        input,
        opts,
        file_name,
        main_module_name,
        trust_level,
        olean_file_name_q,
        ilean_file_name_q,
        json_output,
        error_on_kinds,
        plugins,
        print_stats,
        setup_q,
        incr_save_file_name_q,
        incr_load_file_name_q,
        incr_header_save_file_name_q,
        false,
    )
}

/// [`run_frontend`]; with `keep_c` (Lake's `lean -o M.slean -c M.c`, spec 017 FR69) the module's C
/// goes into its `.slean`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_frontend_with_c(
    input: LString,
    opts: lean_types::lean::data::options::Options,
    file_name: LString,
    main_module_name: Name,
    trust_level: u32,
    olean_file_name_q: LOption<FilePath>,
    ilean_file_name_q: &LOption<FilePath>,
    json_output: bool,
    error_on_kinds: &LArray<Name>,
    plugins: LArray<lean_types::lean::setup::Plugin>,
    print_stats: bool,
    setup_q: LOption<lean_types::lean::setup::ModuleSetup>,
    incr_save_file_name_q: LOption<FilePath>,
    incr_load_file_name_q: LOption<FilePath>,
    incr_header_save_file_name_q: LOption<FilePath>,
    keep_c: bool,
) -> Result<LOption<lean_types::lean::environment::LeanEnvironment>, IoError> {
    use slean_rt::containers::TreeMapExt;
    // spec 044 FR26: env-loader's lines about this session's import name its module
    crate::env::session_base::set_importer(main_module_name.to_string());
    crate::env::module_data::leave_lakes_process_as(&main_module_name)?;
    // spec 017 FR48: the proof-term cache hands its entries to the module's `.slean` only when the
    // module's file is written.
    crate::elab::proof_cache::set_writes_module(olean_file_name_q.get().is_some());
    // spec 017 FR54: a run that saves a snapshot keeps the memos of the packs it imports from,
    // before it imports, so that the snapshot refers to the rows its objects were built from
    // instead of copying them.
    let incr = [
        &incr_save_file_name_q,
        &incr_header_save_file_name_q,
        &incr_load_file_name_q,
    ];
    if incr.iter().any(|file| file.get().is_some()) {
        // (a snapshot's seal says what the module files are that it's over: spec 043 FR25)
        slean_olean_abi::reader::ask_each_file();
    }
    if incr_save_file_name_q.get().is_some() || incr_header_save_file_name_q.get().is_some() {
        crate::env::pack_read::keep_memos(true);
    }
    // spec 017 FR48: a theorem's body may come from the proof-term cache (not where a snapshot is saved, which holds its info
    // trees).
    let _batch = incr_save_file_name_q
        .get()
        .is_none()
        .then(crate::elab::info_tree::batch::enter_batch);
    // spec 043 FR4: a run saving or loading a snapshot records every command's reads.
    // spec 043 FR1: a cut-off of this run's own (a Lake worker runs several modules' `lean`).
    crate::reuse::batch::reset(
        incr_save_file_name_q.get().is_some() || incr_load_file_name_q.get().is_some(),
    );
    let input_text = input.as_str().to_string();
    let start_time = {
        let n = lean_types::externs::init::system::io::mono_nanos_now();
        n.to_u64().map_or(f64::MAX, |n| n as f64) / 1_000_000_000.0
    };
    let end_pos = PosRaw::mk(Nat::small(input.as_str().len()));
    let input_ctx = crate::parser::safe::extension::ext_entries3::mk_input_context(
        input,
        file_name.clone(),
        true,
        end_pos,
    );
    let bool_value = || {
        crate::lean_globals::lean::data::kv_map::INST_VALUE_BOOL
            .get()
            .clone()
    };
    // spec 043 FR2, FR7: whether a run without `--incr-save` and `--incr-load` would keep minimal
    // snapshots: the setup's `internal.cmdlineSnapshots` (Lake sets it off to record a lint's
    // exception, which needs the lint log's positions), else the command line's, else on. A run
    // with a snapshot elaborates, reports and collects its lints as that run would.
    let of_setup = setup_q.get().map(|s| {
        use lean_types::lean::setup::ModuleSetupApi as _;
        crate::data::util::lean_options::to_options(s.options().clone())
    });
    let plain_minimal = {
        let opt = crate::lean_globals::lean::core_m::CMDLINE_SNAPSHOTS.get();
        (of_setup.as_ref())
            .and_then(|opts| crate::data::data::options::get_q(opts, opt))
            .or_else(|| crate::data::data::options::get_q(&opts, opt))
            .unwrap_or(true)
    };
    let _text = AtWork::file(|| {
        let opts = [Some(&opts), of_setup.as_ref()].into_iter().flatten();
        opts.into_iter()
            .any(|opts| asks_for_unchecked(&input_text, opts))
    });
    // default `cmdlineSnapshots` to true (not done as default value for API back-compat reasons)
    // except when full-snapshotting so that enough information for resumption is available
    let opts = crate::data::data::options::option_set_if_not_set(
        bool_value(),
        opts,
        crate::lean_globals::lean::core_m::CMDLINE_SNAPSHOTS
            .get()
            .clone(),
        lean_types::Boxed::new(incr_save_file_name_q.get().is_none()),
    );
    // default to async elaboration; see also `Elab.async` docs
    let opts = crate::data::data::options::option_set_if_not_set(
        bool_value(),
        opts,
        crate::lean_globals::lean::core_m::R_ASYNC.get().clone(),
        lean_types::Boxed::new(true),
    );
    let ctx = lean_types::lean::language::basic::ProcessingContext::mk(input_ctx.clone());
    let plugins_given = plugins.clone();
    let setup = lean_obj::closure::Closure::from_fn_with(
        vec![
            setup_q.clone().into_obj(),
            Obj::boxed(trust_level as usize),
            plugins.into_obj(),
            opts.clone().into_obj(),
            main_module_name.clone().into_obj(),
        ],
        3,
        |caps, args| {
            let stx = lean_types::init::prelude::TSyntax::cast_ref(&args[0]);
            lean_obj::closure::est_out(run_frontend_setup(caps, stx).map_err(|e| e.into_obj()))
        },
    );
    // spec 043 FR8: a snapshot that can't be read ends the run, as in stock Lean.
    let read = |f: &FilePath| {
        let libraries = libraries_in_memory(&setup_q, &plugins_given)?;
        let incr = snapshot::load(f, libraries.as_ref().map(|(lists, _)| &**lists))?;
        if let (Some(incr), Some((lists, plugins))) = (&incr, libraries) {
            load_snapshot_libraries(incr, &lists, plugins)?;
        }
        Ok::<_, IoError>(incr)
    };
    let loaded = incr_load_file_name_q.get().map(read).transpose()?.flatten();
    let old_q = match loaded {
        Some(incr) => {
            // A loaded snapshot may have been saved from a different file and so bake in a
            // different `mainModule`; patch it to match this invocation.
            let snap = set_main_module(incr.snap().clone(), main_module_name.clone());
            let res = crate::elab::language::lean::types::header_parsed_snapshot_processed_result(
                snap.clone(),
            );
            if let Some(res) = task_get(&res).get() {
                let act = lean_obj::closure::Closure::from_fn_with(
                    vec![
                        opts.clone().into_obj(),
                        incr.clone().into_obj(),
                        res.clone().into_obj(),
                    ],
                    1,
                    |caps, _| {
                        let r = run_frontend_unsafe_4(
                            lean_types::lean::data::options::Options::cast_ref(&caps[0]),
                            lean_types::lean::elab::frontend::IncrSnapshot::cast_ref(&caps[1]),
                            lean_types::lean::language::lean::types::HeaderProcessedState::cast_ref(&caps[2]).clone(),
                        );
                        lean_obj::closure::est_out(
                            r.map(|()| Obj::boxed(0)).map_err(|e| e.into_obj()),
                        )
                    },
                );
                crate::data::util::importing_flag::with_importing(act.into_obj())?;
                // `withImporting` resets the initializer-execution flag; the slow path of
                // `Language.Lean.process` needs it set. Restore it.
                run_frontend_unsafe_7();
            }
            // spec 043 FR1: the cut-off after the edit, with the recordings beside the snapshot.
            crate::reuse::batch::arm(&snap, &input_text, ilean_file_name_q.get().is_some());
            crate::reuse::batch::set_minimal_snapshots(
                incr_save_file_name_q.get().is_none() && plain_minimal,
            );
            LOption::some(snap)
        }
        None => LOption::none(),
    };
    let snap = crate::elab::language::lean::main::process(setup.into_obj(), old_q, &ctx);
    let snaps = crate::elab::language::basic::to_snapshot_tree(
        Value::from_obj(
            crate::elab::language::lean::types::inst_to_snapshot_tree_header_parsed_snapshot(),
        ),
        snap.clone().into_obj(),
    );
    let severity_overrides = error_on_kinds.iter().fold(
        lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Obj>::empty(),
        // `MessageSeverity.error`
        |m, k| {
            m.insert(
                slean_rt::containers::name::quick_cmp,
                k.clone(),
                Obj::boxed(2),
            )
        },
    );
    // reporting should be done before any early exit from the function
    let has_errors = crate::elab::language::basic::run_and_report(
        snaps.clone(),
        &opts,
        json_output,
        severity_overrides.as_obj(),
    )?;
    let Some(cmd_state) =
        crate::elab::language::lean::main::wait_for_final_cmd_state_q(snap.clone())
            .get()
            .cloned()
    else {
        return Ok(LOption::none());
    };
    let mut env = cmd_state.env().clone();
    let snapshot = incr_save_file_name_q.get().is_some();
    let asks = slean_kernel_lean::open::asked_for();
    if has_errors || snapshot || olean_file_name_q.get().is_none() {
        // (else the module's writer asks; the next run believes a snapshot)
        crate::env::module_data::check_declared(&env, header_env(&snap).as_ref(), asks)?;
    }
    // `cmdState.scopes[0]!`, which says something else of an empty list than `head!`
    let final_opts = lean_types::lean::elab::command::scope::Scope::from_obj(
        slean_init::core_data::init::get_elem::list_get_bang_internal_red_arg(
            crate::lean_globals::lean::elab::command::scope::INST_INHABITED_SCOPE
                .get()
                .as_obj(),
            cmd_state.scopes().as_obj(),
            Nat::small(0).into_obj(),
        ),
    )
    .opts()
    .clone();
    let tasks: LArray<Obj> = {
        // the accumulator taken by value, so that each push extends it in place
        let collect = lean_obj::closure::Closure::from_fn_with(Vec::new(), 2, |_, args| {
            let mut args = args.into_iter();
            let mut acc = LArray::<Obj>::from_obj(args.next().expect("the accumulator"));
            let s = args.next().expect("the snapshot");
            let s = CommandParsedSnapshot::cast_ref(&s);
            let r: CommandResultSnapshot = task_get(s.elab_snap().result_snap());
            for t in r.code_quality_entry_tasks().iter() {
                acc = acc.push(t.clone().into_obj());
            }
            acc.into_obj()
        });
        // the fold cannot fail as `waitForFinalCmdState?` succeeded, so the header was processed
        let tasks = crate::elab::language::lean::main::fold_cmd_snaps_q(
            snap.clone(),
            LArray::<Obj>::new().into_obj(),
            collect.into_obj(),
        );
        tasks
            .get()
            .map_or_else(LArray::<Obj>::new, |t| LArray::cast_ref(t).clone())
    };
    for task in tasks.iter() {
        // `entries ++ task.get`, the entries taken by value so that they grow in place
        let f = lean_obj::closure::Closure::from_fn_with(vec![task.clone()], 1, |caps, args| {
            let mut entries =
                LArray::<Obj>::from_obj(args.into_iter().next().expect("the entries"));
            let more = lean_types::Task::<LArray<Obj>>::cast_ref(&caps[0]).get();
            for e in more.iter() {
                entries = entries.push(e.clone());
            }
            entries.into_obj()
        });
        let ext: lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj> =
            Value::from_obj(code_quality::CODE_QUALITY_LOG_EXT.get().clone());
        let async_mode = ext.to_env_extension().async_mode().clone();
        env = crate::env::environment::persistent_modify_state(
            ext,
            env,
            f.into_obj(),
            &async_mode,
            Name::anonymous(),
            true,
            lean_types::lean::environment::WriteLog::missing(),
        );
    }
    // Saves `snapToSave` wrapped with the init-mod indices used on load, and the `.deps` helper.
    let save_snap = |incr_file: &FilePath,
                     snap_to_save: HeaderParsedSnapshot,
                     environments: &[u8],
                     recordings: Option<Vec<u8>>|
     -> Result<(), IoError> {
        // (spec 014 FR105: whoever loads it takes the word of the file's own header for what was read, which has to be true; an
        // environment that a command made can have another one)
        let given = header_env(&snap_to_save).unwrap_or_else(|| env.clone());
        crate::env::module_data::import_of(&given)?;
        let to_save = lean_types::lean::elab::frontend::IncrSnapshot::mk(
            snap_to_save,
            crate::compiler_ir::compiler::init_attr::get_regular_init_attr_mod_idxs(&env),
        );
        // spec 043 FR4: the commands' recordings in the region, beside the snapshot.
        let root = crate::reuse::batch::wrap_root(to_save.into_obj(), recordings);
        let root = snapshot::with_environments(root, environments);
        snapshot::save(incr_file, &given, &root)
    };
    // The header alone, as its import left it: without what the commands had worked out for the constants it imports, which
    // can have states of extensions registered since.
    let save_header = |incr_file: &FilePath| {
        let header = crate::elab::language::lean::main::truncate_to_header(snap.clone());
        crate::env::environment::with_nothing_realized(header_env(&snap).as_ref(), || {
            save_snap(incr_file, header, &[], None)
        })
    };
    // save full incremental snapshot for next invocation (spec 043: not after a splice whose
    // commands the edit moved)
    if let Some(incr_file) = incr_save_file_name_q.get()
        && crate::reuse::batch::save_allowed()
    {
        // Per-command `CancelToken`s are left unresolved on success; fire them all before save.
        resolve_cancel_tokens_for_save(&crate::elab::language::basic::to_snapshot_tree(
            Value::from_obj(
                crate::elab::language::lean::types::inst_to_snapshot_tree_header_parsed_snapshot(),
            ),
            snap.clone().into_obj(),
        ));
        // The header's alone where a run that goes on from a later command couldn't have what it finds there: states of what a command
        // had registered, whose places are other extensions' in that process (spec 011 FR30); a constant that nobody checked, as the
        // file asked for, or that's wrong, in an environment that isn't the last (spec 014 FR98, FR103).
        let environments = match header_env(&snap) {
            None => Some(Vec::new()),
            Some(env) if asks || !crate::env::environment::has_every_extension(&env) => None,
            Some(env) => slean_kernel_lean::environment::taken_over(&snapshot::bases(&env)),
        };
        match environments {
            Some(environments) => {
                let recordings = crate::reuse::batch::encode(&input_text, &snap);
                save_snap(incr_file, snap.clone(), &environments, recordings)?;
            }
            None => save_header(incr_file)?,
        }
    }
    // save header-only snapshot (skips elaborated command bodies)
    if let Some(incr_file) = incr_header_save_file_name_q.get() {
        save_header(incr_file)?;
    }
    // stats should be displayed even if there are (non-import) errors
    if print_stats {
        crate::env::environment::display_stats(env.clone())?;
    }
    if has_errors {
        return Ok(LOption::none());
    }
    // spec 044 FR48: a run that starts over in a process of its own writes none of the module's files
    if !slean_rt::session::writes_result() {
        return Ok(LOption::none());
    }
    let written = olean_file_name_q.get().map(|_| &env);
    let read = check_imports(&snap, &input_ctx, &setup_q, written)?;
    let ilean_json = if let Some(ilean_file_name) = ilean_file_name_q.get() {
        // spec 043 FR2: the info trees a run without the snapshot reports (`ilean_info_trees`);
        // those of the commands a cut-off spliced hold the loaded text's positions, which the
        // edit moved (`crate::reuse::batch::ilean_shift`).
        let shift = crate::reuse::batch::ilean_shift();
        let (trees, later_trees) = if plain_minimal
            && (incr_load_file_name_q.get().is_some() || incr_save_file_name_q.get().is_some())
        {
            ilean_info_trees(&snap, shift.as_ref().map(|s| (&s.head, s.count)))
        } else {
            let all = crate::elab::language::basic::get_all(snaps.clone())
                .iter()
                .filter_map(|s| s.info_tree_q().get().cloned())
                .collect();
            (all, Vec::new())
        };
        let references = match &shift {
            Some(s) => find_module_refs_moved(
                input_ctx.file_map().clone(),
                trees,
                crate::data::data::position::of_string(LString::new(&s.old_text)),
                later_trees,
                s.shift,
            ),
            None => crate::server::server::references::find_module_refs(
                input_ctx.file_map().clone(),
                &LArray::from_vec(trees),
                false,
                false,
            ),
        };
        let refs = crate::server::server::references::module_refs_to_lsp_module_refs(
            ::lean_obj::retype(references),
        );
        let decls = match &shift {
            Some(s) => shift_decls(refs.snd().clone(), &s.decls, s.shift),
            None => refs.snd().clone(),
        };
        let ilean = lean_types::lean::server::references::Ilean::mk(
            // `Ilean.version`'s default (Lean/Server/References.lean).
            Nat::small(6),
            main_module_name.clone(),
            crate::server::server::references::collect_imports(
                lean_types::init::prelude::TSyntax::mk(snap.stx().clone()),
            ),
            ::lean_obj::retype(refs.fst().clone()),
            ::lean_obj::retype(decls),
        );
        let inst = crate::lean_globals::lean::server::references::INST_TO_JSON_ILEAN.get();
        use lean_types::lean::data::json::from_to_json::basic::ToJsonApi as _;
        let json = lean_obj::closure::Closure::cast_ref(inst.to_json()).apply1(ilean.into_obj());
        Some((
            ilean_file_name.clone(),
            crate::data::data::json::compress(Value::from_obj(json)),
        ))
    } else {
        None
    };
    // spec 017 FR62: a module written as a `.slean` (not under `SLEAN_PACK=0`) keeps its
    // `.ilean` there, not in a file of its own.
    let slean_stem = olean_file_name_q
        .get()
        .filter(|f| crate::env::module_data::writes_slean(f))
        .map(|f| {
            std::path::Path::new(f.to_string().as_str())
                .with_extension("")
                .to_string_lossy()
                .into_owned()
        });
    let ilean_in_pack = ilean_json.is_some() && slean_stem.is_some();
    // spec 017 FR69: and its C. One that cannot be emitted fails the run where `lean -c` emits it,
    // once the module's file is written.
    let mut c_error = None;
    if let Some(stem) = &slean_stem {
        use crate::env::native_slean::{ModuleText, put_text};
        if let Some((_, text)) = &ilean_json {
            put_text(stem, ModuleText::Ilean, text.as_bytes().to_vec());
        }
        if keep_c {
            match crate::meta_match::shell::c_of(
                env.clone(),
                main_module_name.clone(),
                file_name.clone(),
                &opts,
            ) {
                Ok(text) => put_text(stem, ModuleText::C, text.as_bytes().to_vec()),
                Err(e) => c_error = Some(e),
            }
        }
    }
    if let Some((olean_file_name, read)) = olean_file_name_q.get().zip(read) {
        // spec 043 FR2: a run with a snapshot collects its lints as a run with minimal
        // snapshots does.
        let command_lints = if plain_minimal
            && (incr_load_file_name_q.get().is_some() || incr_save_file_name_q.get().is_some())
        {
            collect_command_lints_minimal(snaps.clone(), LOption::none(), LArray::new())
        } else {
            collect_command_lints(snaps.clone(), LOption::none(), LArray::new())
        };
        let act = lean_obj::closure::Closure::from_fn_with(
            vec![
                command_lints.into_obj(),
                input_ctx.file_map().clone().into_obj(),
                env.clone().into_obj(),
                final_opts.clone().into_obj(),
                olean_file_name.clone().into_obj(),
                snaps.clone().into_obj(),
            ],
            1,
            move |caps, _| {
                let env = Value::from_obj(caps[2].take());
                let command_lints =
                    LArray::<Prod<LOption<Syntax>, MessageLog>>::cast_ref(&caps[0]).clone();
                let env = crate::elab::linter::persistent_lint_log::entries::record_lints(
                    lean_types::lean::data::position::FileMap::cast_ref(&caps[1]),
                    env,
                    &command_lints,
                );
                let write_ir = !crate::data::data::options::get(
                    lean_types::lean::data::options::Options::cast_ref(&caps[3]),
                    crate::lean_globals::lean::compiler::options::POSTPONE_COMPILE.get(),
                );
                // `SLEAN_LOG=import-census`: the heap the elaboration's results hold (olean/db).
                crate::env::import_census::report_module(&env, &caps[5]);
                let r = crate::env::module_data::write_module_as(
                    env,
                    FilePath::cast_ref(&caps[4]).clone(),
                    write_ir,
                    read.clone(),
                );
                lean_obj::closure::est_out(r.map_err(|e| e.into_obj()))
            },
        );
        crate::data::util::profile::profileit_io_unsafe_as::<IoError, Obj>(
            &LString::new(".olean serialization"),
            &final_opts,
            act.into_obj(),
            Name::anonymous(),
        )?;
    }
    if !ilean_in_pack && let Some((ilean_file_name, text)) = &ilean_json {
        slean_init::system::init::system::io::write_file(ilean_file_name, text)?;
    }
    let profiler_output = crate::lean_globals::lean::util::trace::OUTPUT.get();
    let out = crate::data::data::options::get_q(&opts, profiler_output);
    let export =
        |snaps: &SnapshotTree| -> Result<lean_types::lean::util::profiler::Profile, IoError> {
            let trace_states: Vec<lean_types::lean::util::trace::TraceState> =
                crate::elab::language::basic::get_all(snaps.clone())
                    .iter()
                    .map(|s| s.traces().clone())
                    .collect();
            crate::data::util::profiler::profile_export(
                slean_init::core_data::init::data::to_string::name::name_to_string(
                    main_module_name.clone(),
                    true,
                ),
                start_time,
                &LArray::from_vec(trace_states),
                &opts,
            )
        };
    if let Some(out) = out {
        let profile = export(&snaps)?;
        slean_init::system::init::system::io::write_file(
            &FilePath::mk(out),
            &crate::data::data::json::compress(::lean_obj::retype(
                ::lean_types::lean::util::profiler::lean_firefox_inst_to_json_profile_to_json::<
                    crate::data::derive_rt::Rt,
                >(profile),
            )),
        )?;
    } else if crate::data::data::options::get(
        &final_opts,
        crate::lean_globals::lean::util::trace::SERVE.get(),
    ) {
        let profile = export(&snaps)?;
        crate::data::util::profiler_server::profile_serve(crate::data::data::json::compress(
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
                ::lean_types::lean::util::profiler::lean_firefox_inst_to_json_profile_to_json::<
                    crate::data::derive_rt::Rt,
                >(profile),
            )),
        ))?;
    }
    // no point in freeing the snapshot graph and all referenced data this close to process exit
    lean_types::externs::init::system::io::forget(snaps);
    match c_error {
        Some(e) => Err(e),
        None => Ok(LOption::some(env)),
    }
}

mod code_quality {
    lean_obj::global! {
        /// `Lean.Linter.codeQualityLogExt`.
        pub static CODE_QUALITY_LOG_EXT: lean_obj::Obj = "l_Lean_Linter_codeQualityLogExt";
    }
}

// ---- Frontend.FrontendM (`ReaderT Frontend.Context (StateRefT Frontend.State IO)`) ----

use lean_types::monad::FrontendM;

type CommandState = lean_types::lean::elab::command::State;

/// `Frontend.setCommandState commandState`.
#[lean_obj::lean_export("Lean.Elab.Frontend.setCommandState", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn frontend_set_command_state(
    m: &mut FrontendM<'_>,
    command_state: CommandState,
) -> Result<(), IoError> {
    m.state().update(|s| s.with_command_state(command_state));
    Ok(())
}

/// `Frontend.runCommandElabM x` for a Rust `x`: `x` on the frontend's command state, under a
/// command context at the current command position (no snapshot, no cancellation token); an
/// exception escaping it is an internal error.
fn run_command_elab<R>(
    m: &mut FrontendM<'_>,
    x: impl FnOnce(
        &mut lean_types::monad::CommandM<'_>,
    ) -> Result<R, lean_types::lean::exception::Exception>,
) -> Result<R, IoError> {
    use lean_types::lean::parser::types::InputContextApi as _;
    let ictx = m.ctx().input_ctx().clone();
    let s = m.get_state();
    let cmd_ctx = lean_types::lean::elab::command::Context::mk(
        ictx.file_name().clone(),
        ictx.file_map().clone(),
        Nat::small(0),
        s.cmd_pos().clone(),
        lean_types::List::nil(),
        LOption::none(),
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .clone(),
        Syntax::missing(),
        LOption::none(),
        LOption::none(),
        false,
        lean_types::lean::core_m::DeprecationCheck::All,
    );
    let (r, s_new) = lean_obj::monad::Layer::run_io(&cmd_ctx, s.command_state().clone(), x);
    // `EIO.toIO'`, the exception an `IO` error: Lean catches every exception here.
    match r {
        Err(e) => {
            let msg = crate::env::exception::to_message_data(e);
            let text = crate::data::vocab::message_format::message_to_string(msg);
            Err(IoError::user_error(LString::new(&format!(
                "unexpected internal error: {}",
                text.as_str()
            ))))
        }
        Ok(a) => {
            frontend_set_command_state(m, s_new)?;
            Ok(a)
        }
    }
}

/// `Frontend.runCommandElabM x`.
#[lean_obj::lean_export("Lean.Elab.Frontend.runCommandElabM", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn frontend_run_command_elab_m(m: &mut FrontendM<'_>, x: Obj) -> Result<Obj, IoError> {
    let x = lean_obj::closure::Closure::from_obj(x);
    run_command_elab(m, |cm| {
        x.into_call(cm, vec![])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}

/// `Frontend.elabCommandAtFrontend stx`.
#[lean_obj::lean_export("Lean.Elab.Frontend.elabCommandAtFrontend", boxed)]
pub fn frontend_elab_command_at_frontend(
    m: &mut FrontendM<'_>,
    stx: Syntax,
) -> Result<(), IoError> {
    run_command_elab(m, |cm| {
        crate::elab::command::elab_command_top_level(cm, stx).map(drop)
    })
}

/// `Frontend.updateCmdPos`.
#[lean_obj::lean_export("Lean.Elab.Frontend.updateCmdPos", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn frontend_update_cmd_pos(m: &mut FrontendM<'_>) -> Result<(), IoError> {
    use lean_types::lean::parser::module::ModuleParserStateApi as _;
    m.state().update(|s| {
        let pos = s.parser_state().pos().clone();
        s.with_cmd_pos(pos)
    });
    Ok(())
}

/// `Frontend.getParserState`.
#[lean_obj::lean_export("Lean.Elab.Frontend.getParserState", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn frontend_get_parser_state(m: &mut FrontendM<'_>) -> Result<ModuleParserState, IoError> {
    Ok(m.get_state().parser_state().clone())
}

/// `Frontend.getCommandState`.
#[lean_obj::lean_export("Lean.Elab.Frontend.getCommandState", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn frontend_get_command_state(m: &mut FrontendM<'_>) -> Result<CommandState, IoError> {
    Ok(m.get_state().command_state().clone())
}

/// `Frontend.setParserState ps`.
#[lean_obj::lean_export("Lean.Elab.Frontend.setParserState", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn frontend_set_parser_state(
    m: &mut FrontendM<'_>,
    ps: ModuleParserState,
) -> Result<(), IoError> {
    m.state().update(|s| s.with_parser_state(ps));
    Ok(())
}

/// `Frontend.setMessages msgs`.
#[lean_obj::lean_export("Lean.Elab.Frontend.setMessages", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn frontend_set_messages(m: &mut FrontendM<'_>, msgs: MessageLog) -> Result<(), IoError> {
    use lean_types::lean::elab::command::StateApi as _;
    m.state().update(|s| {
        let cs = s.command_state().clone().with_messages(msgs);
        s.with_command_state(cs)
    });
    Ok(())
}

/// `Frontend.getInputContext`.
#[lean_obj::lean_export("Lean.Elab.Frontend.getInputContext", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn frontend_get_input_context(m: &mut FrontendM<'_>) -> Result<InputContext, IoError> {
    Ok(m.ctx().input_ctx().clone())
}

/// `Frontend.processCommand`: the next command parsed (under `profileit "parsing"`) and
/// elaborated; whether it was the terminal one.
#[lean_obj::lean_export("Lean.Elab.Frontend.processCommand", boxed)]
pub fn frontend_process_command(m: &mut FrontendM<'_>) -> Result<bool, IoError> {
    use lean_types::lean::elab::command::StateApi as _;
    frontend_update_cmd_pos(m)?;
    let cmd_state = frontend_get_command_state(m)?;
    let ictx = frontend_get_input_context(m)?;
    let pstate = frontend_get_parser_state(m)?;
    let log = cmd_state.messages().clone();
    let scope = crate::elab::command::head_scope(cmd_state.scopes());
    let r = crate::elab::language::lean::main::parse(&ictx, &pstate, &cmd_state, &scope, log);
    let (cmd, ps, messages) = (
        r.fst().clone(),
        r.snd().fst().clone(),
        r.snd().snd().clone(),
    );
    // The commands taken out of the state: the push reuses the array (a copy per command made
    // processing a file quadratic).
    m.state()
        .update(|s| s.update_commands(|commands| commands.push(cmd.clone())));
    frontend_set_parser_state(m, ps)?;
    frontend_set_messages(m, messages)?;
    frontend_elab_command_at_frontend(m, cmd.clone())?;
    Ok(crate::parser::safe::entries2::is_terminal_command(cmd))
}

/// `Frontend.processCommands`: commands processed until the terminal one.
#[lean_obj::lean_export("Lean.Elab.Frontend.processCommands", boxed)]
pub fn frontend_process_commands(m: &mut FrontendM<'_>) -> Result<(), IoError> {
    while !frontend_process_command(m)? {}
    Ok(())
}
