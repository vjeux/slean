//! Port of Lean v4.36.0's `src/Lean/Language/Lean.lean` (Copyright (c) 2023 Lean FRO, Apache
//! 2.0), as slean builds it (with lean-patches/0070's command frames): the Lean language
//! processor — the incremental driver that parses the header and the commands of a file,
//! processes the imports and elaborates each command, as a tree of snapshot tasks that a later
//! run reuses up to the first edit.
//!
//! `LeanProcessingM` (`ReaderT LeanProcessingContext BaseIO`) functions take the context
//! borrowed; their `BaseIO` actions run directly. Tasks, promises and cancellation tokens are
//! Lean's (`IO.Promise`, `IO.CancelToken`, `BaseIO.asTask`/`bindTask`/`chainTask`);
//! the continuations handed to them are closures over captured Lean values
//! (`Closure::from_fn_with`, spec 003 FR13). Safe code over lean-types handles; its C entries are
//! generated (by its `#[lean_export]` attributes).

use crate::elab::command::head_scope;
use crate::elab::language::basic::trace_state_default as empty_traces;
use crate::elab::language::basic::{
    diagnostics_empty, diagnostics_of_header_error, finished, get as snapshot_task_get, get_q,
};
use crate::env::fs_view::Whose;
use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::{LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::prelude::{Name, PosRaw, Syntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::init::system::promise::Promise;
use lean_types::lean::data::kv_map::{DataValue, DataValueView};
use lean_types::lean::data::options::{OptionDecl, Options};
use lean_types::lean::elab::command::scope::Scope;
use lean_types::lean::language::basic::{ProcessingContext, Snapshot, SnapshotTask, SnapshotTree};
use lean_types::lean::language::lean::types::{
    CommandElaboratingSnapshot, CommandParsedSnapshot, CommandResultSnapshot, HeaderParsedSnapshot,
    HeaderParsedState, HeaderProcessedSnapshot, HeaderProcessedState,
};
use lean_types::lean::language::lean::{
    LeanProcessingContext, LeanProcessingContextApi, SetupImportsResultApi,
};
use lean_types::lean::message::MessageLog;
use lean_types::lean::parser::module::ModuleParserState;
use lean_types::lean::parser::types::InputContext;
use lean_types::lean::util::trace::TraceState;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

/// `Name.mkNum`/`Name.mkStr` components as a name: a number when the component parses as one.
fn mk_name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |n, p| match p.parse::<u64>() {
            Ok(i) => Name::num(n, Nat::from_u64(i)),
            Err(_) => Name::str(n, LString::new(p)),
        })
}

/// `decl_name%.toString` of a private declaration of this module (`Snapshot.desc`'s default).
fn private_desc(parts: &[&str]) -> LString {
    let mut all = vec![
        "_private", "Lean", "Language", "Lean", "0", "Lean", "Language", "Lean",
    ];
    all.extend_from_slice(parts);
    slean_init::core_data::init::data::to_string::name::name_to_string(mk_name(&all), true)
}

macro_rules! desc {
    ($name:ident = $($part:literal),+) => {
        static $name: LeanLazy<LString> = LeanLazy::new(|| private_desc(&[$($part),+]));
    };
}

desc!(WITH_HEADER_EXCEPTIONS_DESC = "withHeaderExceptions");
desc!(PARSE_HEADER_DESC = "process", "parseHeader");
desc!(PROCESS_HEADER_DESC = "process", "processHeader");
desc!(PARSE_CMD_DESC = "process", "parseCmd");
desc!(DO_ELAB_DESC = "process", "doElab");

/// `Snapshot.desc` where `truncateToHeader` builds a snapshot.
static TRUNCATE_TO_HEADER_DESC: LeanLazy<LString> = LeanLazy::new(|| {
    slean_init::core_data::init::data::to_string::name::name_to_string(
        mk_name(&["Lean", "Language", "Lean", "truncateToHeader"]),
        true,
    )
});

/// `{ diagnostics, infoTree?, traces, isFatal }` with the given `desc`.
fn snapshot(
    desc: &'static LeanLazy<LString>,
    diagnostics: lean_types::lean::language::basic::Diagnostics,
    info_tree_q: LOption<lean_types::lean::elab::info_tree::types::InfoTree>,
    traces: TraceState,
    is_fatal: bool,
) -> Snapshot {
    Snapshot::mk(
        desc.get().clone(),
        diagnostics,
        info_tree_q,
        traces,
        is_fatal,
    )
}

/// `{ diagnostics := .empty }` with the given `desc`.
fn empty_snapshot(desc: &'static LeanLazy<LString>) -> Snapshot {
    snapshot(
        desc,
        diagnostics_empty(),
        LOption::none(),
        empty_traces(),
        false,
    )
}

/// A typed snapshot task seen as `SnapshotTask Obj` (the type argument is erased).
fn erased<T: Value>(t: &SnapshotTask<T>) -> SnapshotTask<Obj> {
    SnapshotTask::from_obj(t.clone().into_obj())
}

/// A `SnapshotTask Obj` seen at its type.
fn typed<T: Value>(t: SnapshotTask<Obj>) -> SnapshotTask<T> {
    SnapshotTask::from_obj(t.into_obj())
}

/// `.finished stx? a`, typed.
fn finished_typed<T: Value>(stx: LOption<Syntax>, a: T) -> SnapshotTask<T> {
    typed(finished(stx, a.into_obj()))
}

/// `default : SnapshotTask α` for the `Inhabited α` instance `inst`.
fn default_task<T: Value>(inst: &lean_types::init::prelude::Inhabited<T>) -> SnapshotTask<T> {
    ::lean_obj::retype(
        crate::elab::language::basic::derived::lean_language_inst_inhabited_snapshot_task_default(
            inst.clone(),
        ),
    )
}

/// `default : SnapshotTask SnapshotLeaf`.
fn no_leaf() -> SnapshotTask<lean_types::lean::language::basic::SnapshotLeaf> {
    default_task(crate::lean_globals::lean::language::basic::INST_INHABITED_SNAPSHOT_LEAF.get())
}

/// `LeanProcessingM.run act oldInputCtx?`: `act` under the context with the position of the
/// first difference from the old input, when there is one.
#[lean_obj::lean_export("Lean.Language.Lean.LeanProcessingM.run", erased = [0], world, boxed, red_arg(x1, x2, x3 borrowed, void), red_arg_boxed)]
pub fn lean_processing_m_run(
    act: Obj,
    old_input_ctx_q: LOption<InputContext>,
    ctx: &ProcessingContext,
) -> Obj {
    let input = ctx.to_input_context().input_string();
    let first_diff_pos_q = match old_input_ctx_q.get() {
        Some(old) => LOption::some(
            slean_init::core_data::init::data::string::basic::string_first_diff_pos(
                old.input_string(),
                input,
            ),
        ),
        None => LOption::none(),
    };
    let lctx = LeanProcessingContext::mk(ctx.clone(), first_diff_pos_q);
    Closure::from_obj(act).into_apply2(lctx.into_obj(), Obj::boxed(0))
}

/// `isBeforeEditPos pos`: whether there was a previous run and `pos` is before the first textual
/// change.
#[lean_obj::lean_export("Lean.Language.Lean.isBeforeEditPos", world, boxed)]
pub fn is_before_edit_pos(pos: &PosRaw, ctx: &LeanProcessingContext) -> bool {
    ctx.first_diff_pos_q()
        .get()
        .is_some_and(|d| pos.byte_idx() < d.byte_idx())
}

/// `withHeaderExceptions ex act` (private): `act`, or `ex` of a snapshot whose diagnostics are
/// `act`'s exception as a header error.
#[lean_obj::lean_export("_private.Lean.Language.Lean.0.Lean.Language.Lean.withHeaderExceptions", erased = [0], world, boxed, red_arg(x1, x2, x3 borrowed, void), red_arg_boxed)]
pub fn with_header_exceptions(ex: Obj, act: Obj, ctx: &LeanProcessingContext) -> Obj {
    let r = Closure::from_obj(act).into_apply2(ctx.clone().into_obj(), Obj::boxed(0));
    // not a Lean exception: the action's `IO` error (`(act ctx).toBaseIO`).
    match decode_est_out(r) {
        Ok(a) => a,
        Err(e) => Closure::from_obj(ex).into_apply1(header_error_snapshot(e, ctx).into_obj()),
    }
}

/// `{ diagnostics := (← diagnosticsOfHeaderError e.toString) }` for `withHeaderExceptions`.
fn header_error_snapshot(e: Obj, ctx: &LeanProcessingContext) -> Snapshot {
    let msg = slean_init::system::init::system::io_error::to_string(IoError::from_obj(e));
    let diagnostics = diagnostics_of_header_error(msg, ctx.to_processing_context());
    snapshot(
        &WITH_HEADER_EXCEPTIONS_DESC,
        diagnostics,
        LOption::none(),
        empty_traces(),
        false,
    )
}

/// `IO.userError msg`.
fn user_error(msg: String) -> IoError {
    IoError::user_error(LString::new(&msg))
}

/// `setOption opts decl name val`: `val` parsed by the type of `decl`'s default value and set in
/// `opts`.
#[lean_obj::lean_export("Lean.Language.Lean.setOption", io, boxed)]
pub fn set_option(
    opts: Options,
    decl: OptionDecl,
    name: Name,
    val: LString,
) -> Result<Options, IoError> {
    match decl.def_value().view() {
        DataValueView::OfBool { .. } => match val.as_str() {
            "true" => Ok(crate::data::data::options::insert(
                opts,
                name,
                DataValue::of_bool(true),
            )),
            "false" => Ok(crate::data::data::options::insert(
                opts,
                name,
                DataValue::of_bool(false),
            )),
            v => Err(user_error(format!(
                "invalid -D parameter, invalid configuration option '{v}' value, it must be true/false"
            ))),
        },
        DataValueView::OfNat { .. } => {
            match slean_init::core_data::init::data::string::slice::str_to_nat_q(val.as_str()) {
                Some(n) => Ok(crate::data::data::options::insert(
                    opts,
                    name,
                    DataValue::of_nat(n),
                )),
                None => Err(user_error(format!(
                    "invalid -D parameter, invalid configuration option '{}' value, it must be a natural number",
                    val.as_str()
                ))),
            }
        }
        DataValueView::OfString { .. } => Ok(crate::data::data::options::insert(
            opts,
            name,
            DataValue::of_string(val),
        )),
        _ => Err(user_error(format!(
            "invalid -D parameter, configuration option '{}' cannot be set in the command line, use set_option command",
            name
        ))),
    }
}

/// `reparseOptions opts`: the options registered during import and left by the command line as
/// strings parsed by their declarations; `weak.` prefixes removed, and an unknown option name an
/// error unless it was weak.
#[lean_obj::lean_export("Lean.Language.Lean.reparseOptions", io, boxed)]
pub fn reparse_options(opts: Options) -> Result<Options, IoError> {
    reparse_options_in(None, opts)
}

/// [`reparse_options`] knowing the options of `env`, the imported environment, when there is one
/// (spec 011 FR32: another closure's option is unknown).
pub fn reparse_options_in(
    env: Option<&lean_types::lean::environment::LeanEnvironment>,
    opts: Options,
) -> Result<Options, IoError> {
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt;
    let mut opts2 = crate::data::data::options::get_empty(Obj::boxed(0));
    let decls = crate::data::data::options::option_decls(env)?;
    let decls = TreeMap::<Name, OptionDecl>::cast_ref(&decls);
    let weak = mk_name(&["weak"]);
    let mut entries: Vec<(Name, DataValue)> = Vec::new();
    TreeMap::<Name, DataValue>::cast_ref(opts.map()).foldl((), |(), k, v| {
        entries.push((k.clone(), v.clone()));
    });
    for (name, val) in entries {
        // Options can be prefixed with `weak` in order to turn off the error when the option is
        // not defined.
        let is_weak = slean_init::core_data::init::meta::defs::name_get_root(&name) == weak;
        let name = slean_init::core_data::init::meta::defs::name_replace_prefix(
            name,
            &weak,
            &Name::anonymous(),
        );
        let Some(decl) = decls
            .get(slean_rt::containers::name::quick_cmp, &name)
            .cloned()
        else {
            if !is_weak {
                let n = slean_init::core_data::init::data::to_string::name::name_to_string(
                    name.clone(),
                    true,
                );
                let wn = slean_init::core_data::init::data::to_string::name::name_to_string(
                    slean_init::core_data::init::prelude::name_append(weak.clone(), name),
                    true,
                );
                return Err(user_error(format!(
                    "invalid -D parameter, unknown configuration option '{}'\n\nIf the option is defined in a library, use '-D{}' to set it conditionally",
                    n.as_str(),
                    wn.as_str()
                )));
            }
            continue;
        };
        let DataValueView::OfString { v } = val.view() else {
            // Already parsed.
            opts2 = crate::data::data::options::insert(opts2, name, val.clone());
            continue;
        };
        let v = v.clone();
        opts2 = set_option(opts2, decl, name, v)?;
    }
    Ok(opts2)
}

/// `getNiceCommandStartPos? stx` (private): the command's position, after its declaration
/// modifiers (which are morally before the actual declaration).
#[lean_obj::lean_export("_private.Lean.Language.Lean.0.Lean.Language.Lean.getNiceCommandStartPos?", reads = place)]
pub fn get_nice_command_start_pos_q(stx: Syntax) -> LOption<PosRaw> {
    let mut stx = stx;
    let k = mk_name(&["Lean", "Parser", "Command", "declModifiers"]);
    if crate::elab::quot::is_of_kind(&crate::elab::quot::arg(&stx, 0), &k) {
        stx = crate::elab::quot::arg(&stx, 1);
    }
    slean_init::core_data::init::prelude::syntax_get_pos_q(&stx, false)
}

/// `waitForFinalCmdState? snap`: the final command state, waiting for every command, when the
/// header was processed.
#[lean_obj::lean_export("Lean.Language.Lean.waitForFinalCmdState?")]
pub fn wait_for_final_cmd_state_q(
    snap: HeaderParsedSnapshot,
) -> LOption<lean_types::lean::elab::command::State> {
    let Some(parsed) = snap.result_q().get() else {
        return LOption::none();
    };
    let processed =
        HeaderProcessedSnapshot::from_obj(snapshot_task_get(erased(parsed.processed_snap())));
    let Some(hps) = processed.result_q().get() else {
        return LOption::none();
    };
    let first = CommandParsedSnapshot::from_obj(snapshot_task_get(erased(hps.first_cmd_snap())));
    wait_for_final_cmd_state_q_go_cmd(first)
}

/// `waitForFinalCmdState?.goCmd snap`.
#[lean_obj::lean_export(
    "_private.Lean.Language.Lean.0.Lean.Language.Lean.waitForFinalCmdState?.goCmd"
)]
pub fn wait_for_final_cmd_state_q_go_cmd(
    snap: CommandParsedSnapshot,
) -> LOption<lean_types::lean::elab::command::State> {
    let mut snap = snap;
    loop {
        let next = match snap.next_cmd_snap_q().get() {
            Some(next) => CommandParsedSnapshot::from_obj(snapshot_task_get(erased(next))),
            None => {
                let r = CommandResultSnapshot::from_obj(snapshot_task_get(erased(
                    snap.elab_snap().result_snap(),
                )));
                return LOption::some(r.cmd_state().clone());
            }
        };
        snap = next;
    }
}

/// `foldCmdSnaps? snap init f`: `f` folded over the command snapshots in order, waiting for each
/// command to be parsed; `none` if the header could not be processed.
#[lean_obj::lean_export("Lean.Language.Lean.foldCmdSnaps?", erased = [0], red_arg(x1, x2, x3))]
pub fn fold_cmd_snaps_q(snap: HeaderParsedSnapshot, init: Obj, f: Obj) -> LOption<Obj> {
    let Some(parsed) = snap.result_q().get() else {
        return LOption::none();
    };
    let processed =
        HeaderProcessedSnapshot::from_obj(snapshot_task_get(erased(parsed.processed_snap())));
    let Some(hps) = processed.result_q().get() else {
        return LOption::none();
    };
    let first = CommandParsedSnapshot::from_obj(snapshot_task_get(erased(hps.first_cmd_snap())));
    LOption::some(fold_cmd_snaps_q_go(f, first, init))
}

/// `foldCmdSnaps?.go snap acc`.
#[lean_obj::lean_export("_private.Lean.Language.Lean.0.Lean.Language.Lean.foldCmdSnaps?.go", erased = [0], red_arg(x1, x2, x3))]
pub fn fold_cmd_snaps_q_go(f: Obj, snap: CommandParsedSnapshot, acc: Obj) -> Obj {
    let (mut snap, mut acc) = (snap, acc);
    loop {
        acc = Closure::cast_ref(&f).apply2(acc, snap.clone().into_obj());
        let next = match snap.next_cmd_snap_q().get() {
            Some(next) => CommandParsedSnapshot::from_obj(snapshot_task_get(erased(next))),
            None => return acc,
        };
        snap = next;
    }
}

/// `{ diagnostics := .empty, elabSnap := default, resultSnap := .finished none resultSnap,
/// infoTreeSnap := .finished none { diagnostics := .empty }, reportSnap := default }`.
fn elaborating_snapshot(
    to_snapshot: Snapshot,
    result_snap: SnapshotTask<CommandResultSnapshot>,
    info_tree_snap: SnapshotTask<lean_types::lean::language::basic::SnapshotLeaf>,
) -> CommandElaboratingSnapshot {
    CommandElaboratingSnapshot::mk(
        to_snapshot,
        default_task(
            crate::lean_globals::lean::language::basic::INST_INHABITED_DYNAMIC_SNAPSHOT.get(),
        ),
        result_snap,
        info_tree_snap,
        default_task(
            crate::lean_globals::lean::language::basic::INST_INHABITED_SNAPSHOT_TREE.get(),
        ),
    )
}

/// `{ diagnostics := .empty : SnapshotLeaf }` with the given `desc`, finished.
fn finished_leaf(
    desc: &'static LeanLazy<LString>,
) -> SnapshotTask<lean_types::lean::language::basic::SnapshotLeaf> {
    let leaf = lean_types::lean::language::basic::SnapshotLeaf::mk(empty_snapshot(desc));
    finished_typed(LOption::none(), leaf)
}

/// `truncateToHeader snap`: `snap` with all elaborated command data discarded, retaining only the
/// imported environment from the header (a synthetic terminal command whose state is the
/// post-import one).
#[lean_obj::lean_export("Lean.Language.Lean.truncateToHeader")]
pub fn truncate_to_header(snap: HeaderParsedSnapshot) -> HeaderParsedSnapshot {
    let Some(parsed) = snap.result_q().get().cloned() else {
        return snap;
    };
    let processed =
        HeaderProcessedSnapshot::from_obj(snapshot_task_get(erased(parsed.processed_snap())));
    let Some(hps) = processed.result_q().get().cloned() else {
        return snap;
    };
    let base = empty_snapshot(&TRUNCATE_TO_HEADER_DESC);
    let result_snap =
        CommandResultSnapshot::mk(base.clone(), hps.cmd_state().clone(), LArray::new());
    let elab_snap = elaborating_snapshot(
        base.clone(),
        finished_typed(LOption::none(), result_snap),
        finished_leaf(&TRUNCATE_TO_HEADER_DESC),
    );
    let term_cmd = CommandParsedSnapshot::mk(
        base,
        Syntax::missing(),
        crate::lean_globals::lean::parser::module::DEFAULT
            .get()
            .clone(),
        elab_snap,
        LOption::none(),
    );
    let new_processed = processed.with_result_q(LOption::some(
        hps.with_first_cmd_snap(finished_typed(LOption::none(), term_cmd)),
    ));
    snap.with_result_q(LOption::some(
        parsed.with_processed_snap(finished_typed(LOption::none(), new_processed)),
    ))
}

mod record_imports {
    lean_obj::import! {
        /// lean-patches/0070's `sleanRecordCommandBegin pos stx`: the identity on `stx` (slean's
        /// recorder notes the command's frame).
        pub fn slean_record_command_begin(pos: &lean_obj::Nat, stx: lean_types::init::prelude::Syntax) -> lean_types::init::prelude::Syntax = "slean_record_command_begin";
        /// lean-patches/0070's `sleanRecordCommandEnd pos s`: the identity on `s` (slean's
        /// recorder logs the command's frame).
        pub fn slean_record_command_end(pos: &lean_obj::Nat, s: lean_types::lean::elab::command::State) -> lean_types::lean::elab::command::State = "slean_record_command_end";
    }
}

/// What `parseCommand` returns: the command, the parser state after it and its messages.
type Parsed = Prod<Syntax, Prod<ModuleParserState, MessageLog>>;

/// `profileitM "parsing"` of `parseCommand` at `ps` in the module context of `scope`, `st`'s own, after `log`. A
/// parser of a program can read all of the environment and any state, so a command is parsed when the one
/// before it has ended, never before (spec 045 FR12).
pub(crate) fn parse(
    ictx: &InputContext,
    ps: &ModuleParserState,
    st: &lean_types::lean::elab::command::State,
    scope: &Scope,
    log: MessageLog,
) -> Parsed {
    let pmctx = lean_types::lean::parser::types::ParserModuleContext::mk(
        st.env().clone(),
        scope.opts().clone(),
        scope.curr_namespace().clone(),
        scope.open_decls().clone(),
    );
    let caps = vec![
        ictx.clone().into_obj(),
        pmctx.into_obj(),
        ps.clone().into_obj(),
        log.into_obj(),
    ];
    let parse = Closure::from_fn_with(caps, 1, |caps, _| {
        crate::parser::safe::entries2::parse_command(
            Value::from_obj(caps[0].take()),
            Value::from_obj(caps[1].take()),
            Value::from_obj(caps[2].take()),
            Value::from_obj(caps[3].take()),
        )
        .into_obj()
    });
    lean_types::externs::lean::util::profile::profileit(
        &LString::new("parsing"),
        scope.opts(),
        parse.into_obj(),
        Name::anonymous(),
    )
}

/// `process.doElab stx revCmds cmdState beginPos snap cancelTk` (private): the command `stx`
/// elaborated on `cmdState` (its per-command state reset), its exceptions logged and its
/// captured output a message; the elaboration snapshot resolved. The full resulting state.
#[lean_obj::lean_export(
    "_private.Lean.Language.Lean.0.Lean.Language.Lean.process.doElab",
    world,
    boxed
)]
pub fn process_do_elab(
    stx: Syntax,
    rev_cmds: List<Syntax>,
    cmd_state: lean_types::lean::elab::command::State,
    begin_pos: PosRaw,
    snap: lean_types::lean::language::basic::SnapshotBundle<
        lean_types::lean::language::basic::DynamicSnapshot,
    >,
    cancel_tk: lean_types::init::system::cancel_token::CancelToken,
    ctx: &LeanProcessingContext,
) -> lean_types::lean::elab::command::State {
    do_elab(
        stx, rev_cmds, cmd_state, begin_pos, snap, cancel_tk, None, ctx,
    )
}

/// [`process_do_elab`]; spec 043 FR21: with `given`, the command isn't elaborated, and only its linters run.
#[allow(clippy::too_many_arguments)]
fn do_elab(
    stx: Syntax,
    rev_cmds: List<Syntax>,
    cmd_state: lean_types::lean::elab::command::State,
    begin_pos: PosRaw,
    snap: lean_types::lean::language::basic::SnapshotBundle<
        lean_types::lean::language::basic::DynamicSnapshot,
    >,
    cancel_tk: lean_types::init::system::cancel_token::CancelToken,
    given: Option<GivenBack>,
    ctx: &LeanProcessingContext,
) -> lean_types::lean::elab::command::State {
    use lean_types::lean::elab::command::State as CommandState;
    let ictx = ctx.to_processing_context().to_input_context().clone();
    // spec 011 FR30: a program that an earlier command ran may have imported modules that register extensions.
    let mut cmd_state = cmd_state;
    if !crate::env::environment::has_every_extension(cmd_state.env()) {
        let env = cmd_state.env().clone();
        cmd_state = cmd_state.with_env(crate::env::environment::states_for_next_command(env));
    }
    if crate::reuse::commands::writes_down() {
        let env = cmd_state.env().clone();
        cmd_state = cmd_state.with_env(crate::env::journal::next_command(env));
    }
    let before = crate::reuse::commands::is_compared().then(|| cmd_state.clone());
    let scopes = cmd_state.scopes().clone();
    let scope = head_scope(&scopes);
    let stx = record_imports::slean_record_command_begin(begin_pos.byte_idx(), stx);
    // (what a command that's given back left there is in its recording)
    let leaves = given.as_ref().map(|g| g.state.clone());
    let is_given = leaves.is_some();
    let given = given.map(|g| {
        slean_record::given_back(&g.rec);
        g.left
    });
    let own = crate::reuse::kept::Own::of(&stx, &begin_pos, ictx.file_map());
    // (the linters of one that's given back look at the names that it had then, whatever numbers these have)
    match cmd_state.ngen().idx().to_u64() {
        _ if is_given => slean_record::numbers_from(0),
        Some(first) => slean_record::numbers_from(first),
        None => slean_record::a_number_shows(),
    }
    // reset per-command state
    let init: CommandState = cmd_state
        .with_messages(crate::lean_globals::lean::message::EMPTY.get().clone())
        .with_trace_state(empty_traces())
        .with_snapshot_tasks(LArray::new());
    let init: CommandState = init.with_code_quality_entry_tasks(LArray::new());
    let snap_q = if crate::data::data::options::get(
        scope.opts(),
        crate::lean_globals::lean::core_m::CMDLINE_SNAPSHOTS.get(),
    ) || crate::reuse::batch::minimal_snapshots()
    {
        LOption::none()
    } else {
        LOption::some(snap.clone())
    };
    let cmd_ctx = lean_types::compat::command_context_mk(
        ictx.file_name().clone(),
        ictx.file_map().clone(),
        Nat::small(0),
        begin_pos.clone(),
        List::nil(),
        LOption::none(),
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .clone(),
        Syntax::missing(),
        snap_q,
        LOption::some(cancel_tk),
        false,
    );
    let isolate_stderr = crate::data::data::options::get(
        scope.opts(),
        crate::lean_globals::lean::core_m::STDERR_AS_MESSAGES.get(),
    );
    let (output, ((), cmd_state)) = crate::env::isolated_streams::isolated(isolate_stderr, || {
        lean_obj::monad::Layer::run_io(&cmd_ctx, init, |m| {
            // `withLoggingExceptions act`
            let r: Result<(), lean_types::lean::exception::Exception> = (|| {
                let _ = crate::elab::info_tree::main::get_reset_info_trees(m);
                crate::elab::command::elab_command_top_level_with(
                    m,
                    stx.clone(),
                    LArray::new(),
                    given,
                )?;
                if crate::parser::safe::module::is_terminal_command(&stx) {
                    let cmds: Vec<Syntax> = rev_cmds.iter().cloned().collect();
                    let cmds: Vec<Syntax> = cmds.into_iter().rev().collect();
                    crate::elab::command_linters::run_module_linters_async(
                        m,
                        LArray::from_vec(cmds),
                    )?;
                }
                Ok(())
            })();
            // `withLoggingExceptions`: `withLogging` (`Command.tryCatch`), then
            // `EIO.catchExceptions`: Lean catches every exception here.
            let _ = lean_obj::except::try_catch_runtime(
                m,
                |_| r,
                |m, ex| crate::elab::command::log_exception(m, ex),
            );
        })
    });
    let mut messages = cmd_state.messages().clone();
    if !output.as_str().is_empty() {
        use lean_types::lean::message::{BaseMessage, MessageSeverity};
        let msg = BaseMessage::mk(
            ictx.file_name().clone(),
            crate::data::data::position::to_position(ictx.file_map().clone(), &begin_pos),
            LOption::none(),
            false,
            MessageSeverity::Information,
            false,
            LString::new(""),
            crate::data::vocab::message::of_format(
                lean_types::init::data::format::basic::Format::text(output),
            ),
        );
        messages = crate::data::vocab::message::add(msg, messages);
    }
    let cmd_state = cmd_state.with_messages(messages);
    let cmd_state = match leaves {
        Some(s) => cmd_state
            .with_ngen(s.ngen().clone())
            .with_aux_decl_n_gen(s.aux_decl_n_gen().clone())
            .with_next_macro_scope(s.next_macro_scope().clone()),
        None => cmd_state,
    };
    if !is_given {
        crate::reuse::kept::look_at_scopes(&scopes, cmd_state.scopes(), own);
    }
    if slean_record::collecting() {
        // spec 043 FR19: the reference cells the command leaves in it are its own (the snapshot, which shares
        // them, is made when its recording has ended)
        drop(lean_obj::Shared::new(cmd_state.clone()));
    }
    let cmd_state = record_imports::slean_record_command_end(begin_pos.byte_idx(), cmd_state);
    if let Some(before) = before {
        crate::reuse::commands::compares(&before, &cmd_state, &begin_pos);
    }
    // definitely resolve eventually
    let leaf = lean_types::lean::language::basic::SnapshotLeaf::mk(empty_snapshot(&DO_ELAB_DESC));
    let dynamic = crate::elab::language::basic::dynamic_snapshot_of_typed(
        lean_types::init::dynamic::TypeName::from_obj(
            crate::lean_globals::lean::language::basic::INST_TYPE_NAME_SNAPSHOT_LEAF
                .get()
                .clone()
                .into_obj(),
        ),
        lean_types::lean::language::basic::ToSnapshotTree::from_obj(
            crate::lean_globals::lean::language::basic::INST_TO_SNAPSHOT_TREE_SNAPSHOT_LEAF
                .get()
                .clone()
                .into_obj(),
        ),
        leaf.into_obj(),
    );
    lean_types::externs::init::system::promise::resolve(dynamic, snap.new());
    // spec 010 FR31: a declaration that grew this thread's heap by a burst gives the burst's
    // memory back now (a long-lived LSP worker, REPL or build keeps no peak until it idles); any
    // other declaration costs a comparison
    crate::meta::arena::declaration_done();
    // The reported `cmdState` in the snapshot may be minimized, so the full state is returned
    // here for further processing on the same thread.
    cmd_state
}

/// `IO.Promise.new`.
fn new_promise<T: Value>() -> lean_types::init::system::promise::Promise<T> {
    lean_types::externs::init::system::promise::new()
}

/// `prom.result!`.
fn promise_result<T: Value>(
    prom: &lean_types::init::system::promise::Promise<T>,
) -> lean_types::Task<T> {
    ::lean_obj::retype(slean_init::system::init::system::promise::result_bang(
        ::lean_obj::retype_ref(prom),
    ))
}

/// `prom.resolve a`.
fn resolve<T: Value>(prom: &lean_types::init::system::promise::Promise<T>, a: T) {
    lean_types::externs::init::system::promise::resolve(a, prom);
}

/// `{ stx?, reportingRange, task, cancelTk? }`.
fn snapshot_task<T: Value>(
    stx: LOption<Syntax>,
    reporting_range: lean_types::lean::language::basic::ReportingRange,
    task: lean_types::Task<T>,
    cancel_tk: LOption<lean_types::init::system::cancel_token::CancelToken>,
) -> SnapshotTask<T> {
    SnapshotTask::mk(stx, reporting_range, cancel_tk, task)
}

/// `.some ⟨start, stop⟩`.
fn reporting_range_some(
    start: PosRaw,
    stop: PosRaw,
) -> lean_types::lean::language::basic::ReportingRange {
    lean_types::lean::language::basic::ReportingRange::some(lean_types::lean::syntax::Range::mk(
        start, stop,
    ))
}

/// `SnapshotTask.defaultReportingRange`-free `stx? := s` as an option.
fn some_stx(stx: &Syntax) -> LOption<Syntax> {
    LOption::some(stx.clone())
}

/// `t.get?` of a typed snapshot task.
fn task_get_q<T: Value>(t: &SnapshotTask<T>) -> Option<T> {
    get_q(erased(t)).get().map(|o| T::from_obj(o.clone()))
}

/// `toSnapshotTreeM`'s instance of `CommandParsedSnapshot`, as an instance value.
fn command_parsed_inst() -> lean_types::lean::language::basic::ToSnapshotTree<CommandParsedSnapshot>
{
    Value::from_obj(
        crate::elab::language::lean::types::inst_to_snapshot_tree_command_parsed_snapshot(),
    )
}

/// `process.parseCmd.unchanged old newParserState`: the old command's snapshot reused as is
/// (its syntax unchanged), the next command parsed again once the old command's result and next
/// snapshot are there.
fn parse_cmd_unchanged(
    old: CommandParsedSnapshot,
    new_parser_state: lean_types::lean::parser::module::ModuleParserState,
    prom: &lean_types::init::system::promise::Promise<CommandParsedSnapshot>,
    sync: bool,
    rev_cmds: &List<Syntax>,
    ctx: &LeanProcessingContext,
) {
    let Some(old_next) = old.next_cmd_snap_q().get().cloned() else {
        // terminal command, we're done!
        resolve(prom, old);
        return;
    };
    let new_prom = new_promise::<CommandParsedSnapshot>();
    let cancel_tk = slean_init::system::init::system::cancel_token::new();
    let k = Closure::from_fn_with(
        vec![
            old_next.task().clone().into_obj(),
            new_parser_state.clone().into_obj(),
            new_prom.clone().into_obj(),
            Obj::boxed(sync as usize),
            cancel_tk.clone().into_obj(),
            List::cons(old.stx().clone(), rev_cmds.clone()).into_obj(),
            ctx.clone().into_obj(),
        ],
        2,
        |caps, args| {
            let old_result = CommandResultSnapshot::cast_ref(&args[0]).clone();
            let k2 = Closure::from_fn_with(
                vec![
                    caps[1].take(),
                    old_result.cmd_state().clone().into_obj(),
                    caps[2].take(),
                    caps[3].take(),
                    caps[4].take(),
                    caps[5].take(),
                    caps[6].take(),
                ],
                2,
                |caps, args| {
                    process_parse_cmd(
                        LOption::some(CommandParsedSnapshot::cast_ref(&args[0]).clone()),
                        Value::from_obj(caps[0].take()),
                        Value::from_obj(caps[1].take()),
                        Value::from_obj(caps[2].take()),
                        caps[3].unbox() == Some(1),
                        Value::from_obj(caps[4].take()),
                        Value::from_obj(caps[5].take()),
                        LeanProcessingContext::cast_ref(&caps[6]),
                    );
                    Obj::boxed(0)
                },
            );
            slean_init::system::init::system::io::base_io_chain_task(
                Value::from_obj(caps[0].take()),
                k2.into_obj(),
                Nat::small(0),
                true,
            );
            Obj::boxed(0)
        },
    );
    slean_init::system::init::system::io::base_io_chain_task(
        ::lean_obj::retype(old.elab_snap().result_snap().task().clone()),
        k.into_obj(),
        Nat::small(0),
        true,
    );
    let end_pos = ctx
        .to_processing_context()
        .to_input_context()
        .end_pos()
        .clone();
    let next = snapshot_task(
        LOption::none(),
        reporting_range_some(new_parser_state.pos().clone(), end_pos),
        promise_result(&new_prom),
        LOption::some(cancel_tk),
    );
    resolve(prom, old.with_next_cmd_snap_q(LOption::some(next)));
}

/// `process.parseCmd old? parserState cmdState prom sync parseCancelTk revCmds` (private): the
/// next command parsed (or the old one reused when it is before the edit or unchanged) and its
/// snapshot resolved into `prom`, then elaborated (in a new task when `sync`, as the
/// fast-forwarding path is left), the following command parsed after it.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Language.Lean.0.Lean.Language.Lean.process.parseCmd",
    world,
    boxed
)]
pub fn process_parse_cmd(
    old_q: LOption<CommandParsedSnapshot>,
    parser_state: lean_types::lean::parser::module::ModuleParserState,
    cmd_state: lean_types::lean::elab::command::State,
    prom: lean_types::init::system::promise::Promise<CommandParsedSnapshot>,
    sync: bool,
    parse_cancel_tk: lean_types::init::system::cancel_token::CancelToken,
    rev_cmds: List<Syntax>,
    ctx: &LeanProcessingContext,
) {
    let old_q = old_q.get().cloned();
    let states = (parser_state, cmd_state);
    parse_from(
        Some((old_q, states, prom, parse_cancel_tk, rev_cmds)),
        sync,
        ctx,
    );
}

/// What `parseCmd` is given for a command.
type ToParse = (
    Option<CommandParsedSnapshot>,
    (
        lean_types::lean::parser::module::ModuleParserState,
        lean_types::lean::elab::command::State,
    ),
    Promise<CommandParsedSnapshot>,
    lean_types::init::system::cancel_token::CancelToken,
    List<Syntax>,
);

/// `parseCmd` of a command and of those after it, one after the other. (Lean's calls itself for the next one. Done so here, what each command
/// was given stayed on the stack to the end of the file: 8 KB, and before Lean 4.36 a copy of all the commands before it.)
fn parse_from(mut next: Option<ToParse>, sync: bool, ctx: &LeanProcessingContext) {
    while let Some(command) = next {
        next = parse_cmd(command, sync, ctx);
    }
}

/// `parseCmd` of one command; what's to be parsed after it, unless that's done elsewhere.
fn parse_cmd(command: ToParse, sync: bool, ctx: &LeanProcessingContext) -> Option<ToParse> {
    let (old_q, (parser_state, cmd_state), prom, parse_cancel_tk, rev_cmds) = command;
    // Whether nobody waits for the later commands any more: the language server moved past this version, or the run's
    // client is gone.
    let unwanted = || slean_rt::wanted::should_stop(Some(parse_cancel_tk.as_obj()), 0).is_some();
    // fast path, do not even start new task for this snapshot (see [Incremental Parsing])
    if let Some(old) = &old_q
        && let Some(next_com) = old.next_cmd_snap_q().get().and_then(task_get_q)
        && let Some(next_next_com) = next_com.next_cmd_snap_q().get().and_then(task_get_q)
        && is_before_edit_pos(next_next_com.parser_state().pos(), ctx)
    {
        let ps = old.parser_state().clone();
        parse_cmd_unchanged(old.clone(), ps, &prom, sync, &rev_cmds, ctx);
        return None;
    }
    let ictx = ctx.to_processing_context().to_input_context().clone();
    // spec 043 FR1: the later commands of a run loading a snapshot, from the snapshot up to the
    // first that reads what the edited commands changed, which is elaborated after them.
    // A run being cancelled splices nothing.
    if old_q.is_none() && !unwanted() {
        let mut next = None;
        let spliced = crate::reuse::batch::try_splice(
            &parser_state,
            &cmd_state,
            ctx,
            &rev_cmds,
            &mut |start| {
                let prom = next.insert(new_promise::<CommandParsedSnapshot>());
                snapshot_task(
                    LOption::none(),
                    reporting_range_some(start.clone(), ictx.end_pos().clone()),
                    promise_result(prom),
                    LOption::some(parse_cancel_tk.clone()),
                )
            },
        );
        if let (Some(s), Some(next)) = (spliced, next) {
            resolve(&prom, s.head);
            let states = (s.parser_state, s.cmd_state);
            return Some((None, states, next, parse_cancel_tk, s.rev_cmds));
        }
    }
    let begin_pos = parser_state.pos().clone();
    let log = crate::lean_globals::lean::message::EMPTY.get().clone();
    let scope = head_scope(cmd_state.scopes());
    crate::env::raw_fields::a_files_text(ictx.input_string());
    crate::env::raw_fields::a_files_text(ictx.file_map().source());
    let (r, frame) = slean_record::parsing(|| parse(&ictx, &parser_state, &cmd_state, &scope, log));
    let stx = r.fst().clone();
    let parser_state = r.snd().fst().clone();
    let msg_log = r.snd().snd().clone();
    // semi-fast path
    if let Some(old) = &old_q {
        if crate::data::vocab::syntax::eq_with_info(&stx, &old.stx()) {
            // Here we must make sure to pass the *new* parser state; see NOTE in `unchanged`
            parse_cmd_unchanged(old.clone(), parser_state, &prom, sync, &rev_cmds, ctx);
            return None;
        }
        // On first change, immediately cancel old invocation for all subsequent commands.
        if let Some(next) = old.next_cmd_snap_q().get() {
            crate::elab::language::basic::entry_cancel_rec_full(
                ::lean_obj::retype(command_parsed_inst()),
                ::lean_obj::retype(next.clone()),
            );
        }
    }
    // check for cancellation, most likely during elaboration of previous command, before
    // starting processing of next command
    if unwanted() {
        if let Some(old) = &old_q {
            // all of `old` is discarded, so cancel all of it
            let tree = SnapshotTree::from_obj(
                crate::elab::language::lean::types::inst_to_snapshot_tree_command_parsed_snapshot_go(
                    old.clone(),
                    &crate::elab::language::basic::default_transform(),
                ),
            );
            let tree_inst = Value::from_obj(
                crate::elab::language::basic::inst_to_snapshot_tree_snapshot_tree(),
            );
            for c in tree.children().iter() {
                crate::elab::language::basic::entry_cancel_rec_full(
                    lean_types::lean::language::basic::ToSnapshotTree::clone(&tree_inst),
                    ::lean_obj::retype(c.clone()),
                );
            }
        }
        let result =
            CommandResultSnapshot::mk(empty_snapshot(&PARSE_CMD_DESC), cmd_state, LArray::new());
        let elab_snap = elaborating_snapshot(
            empty_snapshot(&PARSE_CMD_DESC),
            finished_typed(LOption::none(), result),
            finished_leaf(&PARSE_CMD_DESC),
        );
        resolve(
            &prom,
            CommandParsedSnapshot::mk(
                empty_snapshot(&PARSE_CMD_DESC),
                Syntax::missing(),
                parser_state,
                elab_snap,
                LOption::none(),
            ),
        );
        return None;
    }
    slean_record::parsed(stx.as_obj(), frame);
    // Start new task when leaving fast-forwarding path; see "General notes" above
    let args = ParseCmdElab {
        old_q,
        parser_state,
        cmd_state,
        prom,
        parse_cancel_tk,
        rev_cmds,
        stx,
        msg_log,
        begin_pos,
        scope,
    };
    if !sync {
        return parse_cmd_elab(args, ctx);
    }
    let act = Closure::from_fn_with(args.into_captures(ctx), 1, |caps, _| {
        let (args, ctx) = ParseCmdElab::of_captures(caps);
        parse_from(parse_cmd_elab(args, &ctx), false, &ctx);
        Obj::boxed(0)
    });
    let _ = lean_types::externs::init::system::io::base_io_as_task::<Obj>(
        act.into_obj(),
        Nat::small(0),
    );
    None
}

/// The arguments of `parseCmd`'s elaboration part (the `do` block run in a new task when
/// leaving the fast-forwarding path).
struct ParseCmdElab {
    old_q: Option<CommandParsedSnapshot>,
    parser_state: lean_types::lean::parser::module::ModuleParserState,
    cmd_state: lean_types::lean::elab::command::State,
    prom: lean_types::init::system::promise::Promise<CommandParsedSnapshot>,
    parse_cancel_tk: lean_types::init::system::cancel_token::CancelToken,
    rev_cmds: List<Syntax>,
    stx: Syntax,
    msg_log: lean_types::lean::message::MessageLog,
    begin_pos: PosRaw,
    /// `cmd_state`'s, as it was parsed with.
    scope: Scope,
}

impl ParseCmdElab {
    /// The arguments and the context as a closure's captures.
    fn into_captures(self, ctx: &LeanProcessingContext) -> Vec<Obj> {
        vec![
            LOption::from_option(self.old_q).into_obj(),
            self.parser_state.into_obj(),
            self.cmd_state.into_obj(),
            self.prom.into_obj(),
            self.parse_cancel_tk.into_obj(),
            self.rev_cmds.into_obj(),
            self.stx.into_obj(),
            self.msg_log.into_obj(),
            self.begin_pos.into_obj(),
            self.scope.into_obj(),
            ctx.clone().into_obj(),
        ]
    }

    /// The arguments and the context back from a closure's captures, which are the closure's until it returns, at the file's end:
    /// so they're taken out of it.
    fn of_captures(caps: &mut [Obj]) -> (ParseCmdElab, LeanProcessingContext) {
        (
            ParseCmdElab {
                old_q: LOption::from_obj(caps[0].take()).into_option(),
                parser_state: Value::from_obj(caps[1].take()),
                cmd_state: Value::from_obj(caps[2].take()),
                prom: Value::from_obj(caps[3].take()),
                parse_cancel_tk: Value::from_obj(caps[4].take()),
                rev_cmds: Value::from_obj(caps[5].take()),
                stx: Value::from_obj(caps[6].take()),
                msg_log: Value::from_obj(caps[7].take()),
                begin_pos: Value::from_obj(caps[8].take()),
                scope: Value::from_obj(caps[9].take()),
            },
            Value::from_obj(caps[10].take()),
        )
    }
}

/// `inheritedTraceOptions.get`.
fn inherited_trace_options() -> lean_types::lean_std::data::hash_set::basic::HashSet<Name> {
    lean_obj::monad::LeanRef::<lean_types::lean_std::data::hash_set::basic::HashSet<Name>>::new(
        crate::lean_globals::lean::util::trace::INHERITED_TRACE_OPTIONS
            .get()
            .clone(),
    )
    .expect("inheritedTraceOptions is a reference")
    .get()
}

/// `{ fileName, severity := .information, pos := ctx.fileMap.toPosition beginPos, data }`.
fn info_message(
    ictx: &InputContext,
    begin_pos: &PosRaw,
    data: lean_types::lean::message::MessageData,
) -> lean_types::lean::message::BaseMessage<lean_types::lean::message::MessageData> {
    use lean_types::lean::message::{BaseMessage, MessageSeverity};
    BaseMessage::mk(
        ictx.file_name().clone(),
        crate::data::data::position::to_position(ictx.file_map().clone(), begin_pos),
        LOption::none(),
        false,
        MessageSeverity::Information,
        false,
        LString::new(""),
        data,
    )
}

/// `parseCmd`'s elaboration part: the command's snapshot resolved (its elaboration, result, info
/// tree and report tasks as promises), the command elaborated, the promises resolved as their
/// data arrives; what's to be parsed next.
fn parse_cmd_elab(a: ParseCmdElab, ctx: &LeanProcessingContext) -> Option<ToParse> {
    let ictx = ctx.to_processing_context().to_input_context().clone();
    // definitely resolved in `doElab` task
    let to = Reports::new();
    let cmdline_snapshots = crate::data::data::options::get(
        a.scope.opts(),
        crate::lean_globals::lean::core_m::CMDLINE_SNAPSHOTS.get(),
    ) || crate::reuse::batch::minimal_snapshots();
    let is_terminal = crate::parser::safe::module::is_terminal_command(&a.stx);
    let (stx2, parser_state2) = if cmdline_snapshots && !is_terminal {
        (
            Syntax::missing(),
            crate::lean_globals::lean::parser::module::DEFAULT
                .get()
                .clone(),
        )
    } else {
        (a.stx.clone(), a.parser_state.clone())
    };
    // report terminal tasks on first line of decl such as not to hide incremental tactics'
    // progress
    let init_range = crate::elab::language::basic::of_option_inheriting(LOption::from_option(
        get_nice_command_start_pos_q(a.stx.clone())
            .get()
            .map(|pos| lean_types::lean::syntax::Range::mk(pos.clone(), pos.clone())),
    ));
    // for now, wait on "command finished" snapshot before parsing next command
    let next_q = (!is_terminal).then(new_promise::<CommandParsedSnapshot>);
    let next_cmd_snap_q = LOption::from_option(next_q.as_ref().map(|next| {
        snapshot_task(
            LOption::none(),
            reporting_range_some(a.parser_state.pos().clone(), ictx.end_pos().clone()),
            promise_result(next),
            LOption::some(a.parse_cancel_tk.clone()),
        )
    }));
    let diagnostics = crate::elab::language::basic::of_message_log(a.msg_log.clone());
    // use per-command cancellation token for elaboration so that cancellation of further
    // commands does not affect current command
    let elab_cmd_cancel_tk = slean_init::system::init::system::cancel_token::new();
    let elab_snap = CommandElaboratingSnapshot::mk(
        empty_snapshot(&PARSE_CMD_DESC),
        snapshot_task(
            some_stx(&stx2),
            crate::elab::language::basic::default_reporting_range(&some_stx(&stx2)),
            promise_result(&to.elab),
            LOption::some(elab_cmd_cancel_tk.clone()),
        ),
        snapshot_task(
            some_stx(&stx2),
            init_range.clone(),
            promise_result(&to.result),
            LOption::none(),
        ),
        snapshot_task(
            some_stx(&stx2),
            init_range.clone(),
            promise_result(&to.finished),
            LOption::none(),
        ),
        snapshot_task(
            LOption::none(),
            init_range.clone(),
            promise_result(&to.report),
            LOption::none(),
        ),
    );
    resolve(
        &a.prom,
        CommandParsedSnapshot::mk(
            snapshot(
                &PARSE_CMD_DESC,
                diagnostics,
                LOption::none(),
                empty_traces(),
                false,
            ),
            stx2.clone(),
            parser_state2,
            elab_snap,
            next_cmd_snap_q,
        ),
    );
    let old_bundle = LOption::from_option(a.old_q.as_ref().map(|old| {
        lean_types::lean::language::basic::SyntaxGuarded::mk(
            old.stx().clone(),
            old.elab_snap().elab_snap().clone(),
        )
    }));
    let cmd_state = elab_and_report(
        &to,
        Elaboration {
            stx: a.stx.clone(),
            kept_stx: stx2,
            begin_pos: a.begin_pos,
            before: a.cmd_state,
            scope: a.scope,
            rev_cmds: a.rev_cmds.clone(),
            old: old_bundle,
            cancel_tk: elab_cmd_cancel_tk.clone(),
            init_range,
            given: None,
            given_tree: LOption::none(),
        },
        ctx,
    );
    // We're definitely off the fast-forwarding path now
    let (states, rev_cmds) = ((a.parser_state, cmd_state), List::cons(a.stx, a.rev_cmds));
    next_q.map(|next| (None, states, next, elab_cmd_cancel_tk, rev_cmds))
}

/// `parseCmd`'s call of `doElab` for the command `e` and what it reports of it, resolving `to`; the state after
/// it.
fn elab_and_report(
    to: &Reports,
    e: Elaboration,
    ctx: &LeanProcessingContext,
) -> lean_types::lean::elab::command::State {
    let cmd_state = do_elab(
        e.stx.clone(),
        e.rev_cmds,
        e.before,
        e.begin_pos.clone(),
        lean_types::lean::language::basic::SnapshotBundle::mk(e.old, to.elab.clone()),
        e.cancel_tk,
        e.given,
        ctx,
    );
    let cmd_state = crate::reuse::batch::left(&e.begin_pos, cmd_state, ctx);
    let mut reported_cmd_state = cmd_state.clone();
    let cmdline = (crate::data::data::options::get(
        e.scope.opts(),
        crate::lean_globals::lean::core_m::CMDLINE_SNAPSHOTS.get(),
    ) || crate::reuse::batch::minimal_snapshots())
        && !crate::parser::safe::module::is_terminal_command(&e.stx);
    if cmdline {
        // discard all metadata apart from the environment; see `internal.cmdlineSnapshots`
        reported_cmd_state = crate::elab::command::mk_state(
            reported_cmd_state.env().clone(),
            crate::lean_globals::lean::message::EMPTY.get().clone(),
            crate::lean_globals::lean::data::options::EMPTY
                .get()
                .clone(),
        )
        .with_max_rec_depth(Nat::small(0));
    }
    let snap_base = snapshot(
        &PARSE_CMD_DESC,
        crate::elab::language::basic::of_message_log(cmd_state.messages().clone()),
        LOption::none(),
        cmd_state.trace_state().clone(),
        false,
    );
    resolve(
        &to.result,
        CommandResultSnapshot::mk(
            snap_base,
            reported_cmd_state,
            cmd_state.code_quality_entry_tasks().clone(),
        ),
    );
    // report info tree when relevant tasks are finished
    {
        let k = Closure::from_fn_with(
            vec![
                ctx.clone().into_obj(),
                e.begin_pos.clone().into_obj(),
                head_scope(cmd_state.scopes()).opts().clone().into_obj(),
                to.finished.clone().into_obj(),
                e.given_tree.into_obj(),
            ],
            2,
            |caps, args| {
                let ictx = LeanProcessingContext::cast_ref(&caps[0])
                    .to_processing_context()
                    .to_input_context()
                    .clone();
                let begin_pos = PosRaw::cast_ref(&caps[1]);
                let opts = Options::cast_ref(&caps[2]);
                let info_st =
                    lean_types::lean::elab::info_tree::types::InfoState::cast_ref(&args[0]);
                let mut msg_log = crate::lean_globals::lean::message::EMPTY.get().clone();
                let info_tree_q = {
                    let info_tree = crate::data::data::persistent_array::get_elem_bang(
                        crate::lean_globals::lean::elab::info_tree::types::INST_INHABITED_INFO_TREE
                            .get(),
                        info_st.trees(),
                        &Nat::small(0),
                    );
                    let elab_info = mk_name(&["Elab", "info"]);
                    if crate::data::util::trace::check_trace_option(
                        &inherited_trace_options(),
                        opts,
                        elab_info.clone(),
                    ) && let Ok(msg) = crate::elab::info_tree::main::info_tree_format(
                        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(info_tree.clone())),
                        LOption::none(),
                    ) {
                        use lean_types::lean::message::{MessageData, TraceData};
                        let data = MessageData::tagged(
                            mk_name(&["trace"]),
                            MessageData::trace(
                                TraceData::mk(
                                    elab_info,
                                    LOption::none(),
                                    0.0,
                                    0.0,
                                    true,
                                    LString::new(""),
                                ),
                                crate::lean_globals::lean::message::NIL.get().clone(),
                                LArray::from_vec(vec![crate::data::vocab::message::of_format(msg)]),
                            ),
                        );
                        msg_log = crate::data::vocab::message::add(
                            info_message(&ictx, begin_pos, data),
                            msg_log,
                        );
                    }
                    // (spec 023 FR8: kept to the end of the file, whoever reads it: what a package has put into it lives as
                    // long as it does)
                    use crate::server::server::references::moved::numbered_as;
                    use lean_types::lean::elab::info_tree::types::InfoTree;
                    let given = LOption::<InfoTree>::cast_ref(&caps[4]);
                    LOption::some(match given.get() {
                        Some(given) => numbered_as(info_tree, given),
                        None => info_tree,
                    })
                };
                resolve(
                    &lean_types::init::system::promise::Promise::<
                        lean_types::lean::language::basic::SnapshotLeaf,
                    >::cast_ref(&caps[3])
                    .clone(),
                    lean_types::lean::language::basic::SnapshotLeaf::mk(snapshot(
                        &PARSE_CMD_DESC,
                        crate::elab::language::basic::of_message_log(msg_log),
                        info_tree_q,
                        empty_traces(),
                        false,
                    )),
                );
                Obj::boxed(0)
            },
        );
        slean_init::system::init::system::io::base_io_chain_task(
            ::lean_obj::retype(crate::elab::info_tree::basic::info_state_substitute_lazy(
                cmd_state.info_state().clone(),
            )),
            k.into_obj(),
            Nat::small(0),
            true,
        );
    }
    // report traces when *all* tasks are finished
    let trace_task = if crate::data::util::trace::check_trace_option(
        &inherited_trace_options(),
        head_scope(cmd_state.scopes()).opts(),
        mk_name(&["Elab", "snapshotTree"]),
    ) {
        parse_cmd_trace_task(
            &e.kept_stx,
            &to.elab,
            &to.result,
            &to.finished,
            &cmd_state,
            &e.begin_pos,
            ctx,
        )
    } else {
        lean_types::Task::pure(SnapshotTree::mk(
            empty_snapshot(&PARSE_CMD_DESC),
            LArray::new(),
        ))
    };
    let trace_snap = snapshot_task(LOption::none(), e.init_range, trace_task, LOption::none());
    resolve(
        &to.report,
        SnapshotTree::mk(
            empty_snapshot(&PARSE_CMD_DESC),
            cmd_state.snapshot_tasks().clone().push(trace_snap),
        ),
    );
    cmd_state
}

/// The parts of a command's snapshots that its elaboration resolves.
struct Reports {
    elab: Promise<lean_types::lean::language::basic::DynamicSnapshot>,
    result: Promise<CommandResultSnapshot>,
    finished: Promise<lean_types::lean::language::basic::SnapshotLeaf>,
    report: Promise<SnapshotTree>,
}

impl Reports {
    fn new() -> Reports {
        Reports {
            elab: new_promise(),
            result: new_promise(),
            finished: new_promise(),
            report: new_promise(),
        }
    }
}

/// spec 043 FR21: what a command of an earlier version of the file left when its linters were about to start
/// (moved onto this one's text), and its recording.
pub struct GivenBack {
    pub left: lean_types::lean::elab::command::State,
    pub rec: std::sync::Arc<slean_record::Recording>,
    /// What it leaves in this version: the commands below take their names' numbers from there. (Its linters take theirs from `left`, behind those that the
    /// command had: spec 043 FR38.)
    pub state: lean_types::lean::elab::command::State,
}

/// A command to elaborate ([`elab_and_report`]).
struct Elaboration {
    stx: Syntax,
    /// `stx` as its snapshots keep it.
    kept_stx: Syntax,
    begin_pos: PosRaw,
    before: lean_types::lean::elab::command::State,
    /// `before`'s.
    scope: Scope,
    /// The commands before it, the latest first.
    rev_cmds: List<Syntax>,
    old: LOption<
        lean_types::lean::language::basic::SyntaxGuarded<
            SnapshotTask<lean_types::lean::language::basic::DynamicSnapshot>,
        >,
    >,
    cancel_tk: lean_types::init::system::cancel_token::CancelToken,
    init_range: lean_types::lean::language::basic::ReportingRange,
    /// Its elaboration, where it isn't elaborated: only its linters run.
    given: Option<GivenBack>,
    /// Its info tree of the version before then.
    given_tree: LOption<lean_types::lean::elab::info_tree::types::InfoTree>,
}

/// spec 043 FR21: `cmd`, a command of an earlier version (moved onto the text of `ctx`), given back but for its
/// linters, which run again: they see the state of the process as it is now, as they do in Lean, which
/// elaborates the command again. `before` is the state before it, `rev_cmds` the commands.
pub fn lint_again(
    cmd: CommandParsedSnapshot,
    given: GivenBack,
    begin_pos: PosRaw,
    before: lean_types::lean::elab::command::State,
    rev_cmds: List<Syntax>,
    ctx: &LeanProcessingContext,
) -> (
    CommandParsedSnapshot,
    lean_types::lean::elab::command::State,
) {
    let to = Reports::new();
    let elab = cmd.elab_snap().clone();
    resolve(&to.elab, elab.elab_snap().task().get().clone());
    let e = Elaboration {
        stx: cmd.stx().clone(),
        kept_stx: cmd.stx().clone(),
        begin_pos,
        scope: head_scope(before.scopes()),
        before,
        rev_cmds,
        old: LOption::none(),
        cancel_tk: slean_init::system::init::system::cancel_token::new(),
        init_range: elab.report_snap().reporting_range().clone(),
        given: Some(given),
        given_tree: elab
            .info_tree_snap()
            .task()
            .get()
            .to_snapshot()
            .info_tree_q()
            .clone(),
    };
    let state = elab_and_report(&to, e, ctx);
    let (result, info) = (elab.result_snap().clone(), elab.info_tree_snap().clone());
    let report = elab.report_snap().clone();
    let elab = elab
        .with_result_snap(result.with_task(promise_result(&to.result)))
        .with_info_tree_snap(info.with_task(promise_result(&to.finished)))
        .with_report_snap(report.with_task(promise_result(&to.report)));
    (cmd.with_elab_snap(elab), state)
}

/// `{ ctx with options := opts : Core.Context }`: the file name and map of the input context,
/// `opts`, and the other fields' defaults.
fn core_context_of(ictx: &InputContext, opts: &Options) -> lean_types::lean::core_m::Context {
    use slean_rt::containers::HashSetExt;
    let cold = lean_types::compat::core_cold_mk(
        ictx.file_name().clone(),
        ictx.file_map().clone(),
        opts.clone(),
        Nat::small(1000),
        Name::anonymous(),
        List::nil(),
        Nat::small(0),
        crate::env::core_m::get_max_heartbeats(opts),
        Name::anonymous(),
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .clone(),
        LOption::none(),
        lean_types::lean_std::data::hash_set::basic::HashSet::<Name>::empty(),
    );
    lean_types::compat::core_ctx_mk(
        cold,
        Nat::small(0),
        Syntax::missing(),
        crate::env::core_m::option_flags_of_options(opts),
        false,
        false,
    )
}

/// `{ env : Core.State }`: the other fields' defaults.
fn core_state_of(
    env: lean_types::lean::environment::LeanEnvironment,
) -> lean_types::lean::core_m::State {
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use slean_rt::containers::PersistentHashMapExt as _;
    let recorded_deps: Obj = lean_types::compat::recorded_deps_mk(
        LArray::new(),
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
        LArray::new(),
        Nat::small(0),
        Nat::small(0),
        Nat::small(0),
    )
    .into_obj();
    lean_types::compat::core_state_mk(
        env,
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .add(&Nat::small(1)),
        lean_types::init::meta_types::NameGenerator::mk(mk_name(&["_uniq"]), Nat::small(1)),
        lean_types::lean::core_m::DeclNameGenerator::mk(
            Name::anonymous(),
            Nat::small(1),
            List::nil(),
        ),
        empty_traces(),
        lean_types::lean::core_m::Cache::mk(PersistentHashMap::empty(), PersistentHashMap::empty()),
        recorded_deps,
        crate::lean_globals::lean::message::EMPTY.get().clone(),
        lean_types::lean::elab::info_tree::types::InfoState::mk(
            true,
            PersistentHashMap::empty(),
            PersistentHashMap::empty(),
            ::lean_obj::retype(crate::data::data::persistent_array::empty()),
        ),
        LArray::new(),
    )
}

/// `{ stx? := stx', task := p.result!.map (sync := true) toSnapshotTree, cancelTk? := none }`
/// for a promise of a snapshot type with instance `inst`.
fn tree_task_of<T: Value>(
    stx: &Syntax,
    prom: &lean_types::init::system::promise::Promise<T>,
    inst: Obj,
) -> SnapshotTask<SnapshotTree> {
    let f = Closure::from_fn_with(vec![inst], 1, |caps, mut args| {
        crate::elab::language::basic::to_snapshot_tree(
            Value::from_obj(caps[0].take()),
            args[0].take(),
        )
        .into_obj()
    });
    let task = crate::elab::language::lean::util::map_sync(promise_result(prom).into_obj(), f);
    snapshot_task(
        some_stx(stx),
        crate::elab::language::basic::default_reporting_range(&some_stx(stx)),
        Value::from_obj(task),
        LOption::none(),
    )
}

/// `parseCmd`'s `traceTask` under `trace.Elab.snapshotTree`: once all of the command's tasks
/// are finished, the trace of a snapshot tree of them (without itself) as messages.
#[allow(clippy::too_many_arguments)]
fn parse_cmd_trace_task(
    stx2: &Syntax,
    elab_promise: &lean_types::init::system::promise::Promise<
        lean_types::lean::language::basic::DynamicSnapshot,
    >,
    result_promise: &lean_types::init::system::promise::Promise<CommandResultSnapshot>,
    finished_promise: &lean_types::init::system::promise::Promise<
        lean_types::lean::language::basic::SnapshotLeaf,
    >,
    cmd_state: &lean_types::lean::elab::command::State,
    begin_pos: &PosRaw,
    ctx: &LeanProcessingContext,
) -> lean_types::Task<SnapshotTree> {
    // We want to trace all of `CommandParsedSnapshot` but `traceTask` is part of it, so let's
    // create a temporary snapshot tree containing all tasks but it
    let mut snaps = vec![
        tree_task_of(
            stx2,
            elab_promise,
            crate::elab::language::basic::inst_to_snapshot_tree_dynamic_snapshot(),
        ),
        tree_task_of(
            stx2,
            result_promise,
            crate::elab::language::lean::types::inst_to_snapshot_tree_command_result_snapshot(),
        ),
        tree_task_of(
            stx2,
            finished_promise,
            crate::elab::language::basic::inst_to_snapshot_tree_snapshot_leaf(),
        ),
    ];
    snaps.extend(cmd_state.snapshot_tasks().iter().cloned());
    let tree = SnapshotTree::mk(empty_snapshot(&PARSE_CMD_DESC), LArray::from_vec(snaps));
    let opts = head_scope(cmd_state.scopes()).opts().clone();
    let k = Closure::from_fn_with(
        vec![
            tree.clone().into_obj(),
            ctx.clone().into_obj(),
            opts.into_obj(),
            cmd_state.env().clone().into_obj(),
            begin_pos.clone().into_obj(),
        ],
        2,
        |caps, _| {
            let tree = SnapshotTree::cast_ref(&caps[0]).clone();
            let ictx = LeanProcessingContext::cast_ref(&caps[1])
                .to_processing_context()
                .to_input_context()
                .clone();
            let core_ctx = core_context_of(&ictx, Options::cast_ref(&caps[2]));
            let st = core_state_of(Value::from_obj(caps[3].take()));
            let (r, s) = lean_obj::monad::Layer::run_io(&core_ctx, st, |m| {
                crate::elab::language::util::snapshot_tree_trace(m, tree)
            });
            // `let .ok (_, s) ← EIO.toBaseIO .. | ..`: Lean catches every exception here.
            if r.is_err() {
                return lean_types::Task::pure(SnapshotTree::mk(
                    empty_snapshot(&PARSE_CMD_DESC),
                    LArray::new(),
                ))
                .into_obj();
            }
            let mut msg_log = crate::lean_globals::lean::message::EMPTY.get().clone();
            for trace in
                crate::data::data::persistent_array::to_array(s.trace_state().traces()).iter()
            {
                msg_log = crate::data::vocab::message::add(
                    info_message(&ictx, PosRaw::cast_ref(&caps[4]), trace.msg().clone()),
                    msg_log,
                );
            }
            lean_types::Task::pure(SnapshotTree::mk(
                snapshot(
                    &PARSE_CMD_DESC,
                    crate::elab::language::basic::of_message_log(msg_log),
                    LOption::none(),
                    empty_traces(),
                    false,
                ),
                LArray::new(),
            ))
            .into_obj()
        },
    );
    lean_types::externs::init::system::io::base_io_bind_task::<Obj, SnapshotTree>(
        crate::elab::language::basic::wait_all(tree),
        k.into_obj(),
        Nat::small(0),
        false,
    )
}

/// `as.toPArray'`.
fn to_p_array<T: Value>(
    xs: Vec<T>,
) -> lean_types::lean::data::persistent_array::PersistentArray<T> {
    xs.into_iter().fold(
        ::lean_obj::retype(crate::data::data::persistent_array::empty()),
        crate::data::data::persistent_array::push,
    )
}

/// `Elab.Info.ofCommandInfo { elaborator, stx }` as a leaf-or-node.
fn command_info_node(
    elaborator: Name,
    stx: Syntax,
    children: lean_types::lean::data::persistent_array::PersistentArray<
        lean_types::lean::elab::info_tree::types::InfoTree,
    >,
) -> lean_types::lean::elab::info_tree::types::InfoTree {
    use lean_types::lean::elab::info_tree::types::{CommandInfo, ElabInfo, Info, InfoTree};
    InfoTree::node(
        Info::of_command_info(CommandInfo::mk(ElabInfo::mk(elaborator, stx))),
        children,
    )
}

/// `IO.monoNanosNow` in seconds, as a `Float`.
fn mono_seconds() -> f64 {
    let n = slean_rt::observe::own(lean_types::externs::init::system::io::mono_nanos_now);
    n.to_u64().map_or(f64::MAX, |n| n as f64) / 1_000_000_000.0
}

/// `process.processHeader stx origStx parserState` (private): a task processing the imports of
/// the header `stx` (after `setupImports`), then the first command parsed (synchronously, the
/// fast-forwarding path continuing in the task).
#[lean_obj::lean_export(
    "_private.Lean.Language.Lean.0.Lean.Language.Lean.process.processHeader",
    world,
    boxed,
    given(whose = slean_lean::env::fs_view::Whose::Programs)
)]
pub fn process_process_header(
    setup_imports: Obj,
    stx: lean_types::init::prelude::TSyntax,
    orig_stx: lean_types::init::prelude::TSyntax,
    parser_state: lean_types::lean::parser::module::ModuleParserState,
    ctx: &LeanProcessingContext,
    whose: Whose,
) -> SnapshotTask<HeaderProcessedSnapshot> {
    // version-diff 4.35..4.36 (V4_36): v4.36 keeps the earlier commands in a reversed list instead of
    // an array: the same commands.
    let end_pos = ctx
        .to_processing_context()
        .to_input_context()
        .end_pos()
        .clone();
    let act = Closure::from_fn_with(
        vec![
            setup_imports,
            stx.into_obj(),
            orig_stx.into_obj(),
            parser_state.into_obj(),
            ctx.clone().into_obj(),
        ],
        1,
        move |caps, _| {
            let (stx, orig_stx, parser_state) = (caps[1].take(), caps[2].take(), caps[3].take());
            let ctx = LeanProcessingContext::cast_ref(&caps[4]);
            // re-enter reader in new task; `withHeaderExceptions`
            let r = process_header_body(
                &caps[0],
                Value::from_obj(stx),
                Value::from_obj(orig_stx),
                Value::from_obj(parser_state),
                ctx,
                whose,
            );
            match r {
                Ok(s) => s.into_obj(),
                Err(e) => HeaderProcessedSnapshot::mk(
                    header_error_snapshot(e.into_obj(), ctx),
                    no_leaf(),
                    LOption::none(),
                )
                .into_obj(),
            }
        },
    );
    typed(crate::elab::language::basic::of_io(
        LOption::none(),
        LOption::none(),
        reporting_range_some(PosRaw::mk(Nat::small(0)), end_pos),
        act.into_obj(),
    ))
}

/// The body of `processHeader`'s task, inside `withHeaderExceptions`.
fn process_header_body(
    setup_imports: &Obj,
    stx: lean_types::init::prelude::TSyntax,
    orig_stx: lean_types::init::prelude::TSyntax,
    parser_state: lean_types::lean::parser::module::ModuleParserState,
    ctx: &LeanProcessingContext,
    whose: Whose,
) -> Result<HeaderProcessedSnapshot, IoError> {
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfo, InfoState, InfoTree, PartialContextInfo,
    };
    use lean_types::lean::language::lean::SetupImportsResult;
    let ictx = ctx.to_processing_context().to_input_context().clone();
    let r = Closure::cast_ref(setup_imports).apply3(
        stx.clone().into_obj(),
        ctx.to_processing_context().clone().into_obj(),
        Obj::boxed(0),
    );
    let setup = decode_est_out(r).map_err(IoError::from_obj)?;
    let setup = match lean_types::init::prelude::Except::<HeaderProcessedSnapshot, SetupImportsResult>::from_obj(setup).view() {
        lean_types::init::prelude::ExceptView::Ok { a0 } => a0.clone(),
        lean_types::init::prelude::ExceptView::Error { a0 } => return Ok(a0.clone()),
        lean_types::init::prelude::ExceptView::_Phantom(n, _) => match n {},
    };
    let start_time = mono_seconds();
    let before = slean_rt::alloc::get_num_heartbeats();
    let opts = setup.opts().clone();
    // allows `headerEnv` to be leaked, which would live until the end of the process anyway
    let r = crate::elab::import::process_header_core(
        crate::elab::import::header_start_pos(&stx),
        setup.imports().clone(),
        setup.is_module(),
        setup.opts().clone(),
        crate::lean_globals::lean::message::EMPTY.get().clone(),
        ictx.clone(),
        setup.trust_level(),
        setup.plugins().clone(),
        true,
        setup.main_module_name().clone(),
        setup.package_q().clone(),
        setup.import_arts().clone(),
        LOption::some(stx.clone()),
        LOption::some(orig_stx),
        whose,
    )?;
    let (header_env, msg_log) = (r.fst().clone(), r.snd().clone());
    let stop_time = mono_seconds();
    // spec 031 FR147
    let modules = crate::env::environment::header_ref(&header_env).module_names();
    slean_rt::runs::imports_are_there(modules.len());
    // (what the imports took isn't counted: it goes by what's in them and by how much of it this thread did, and each
    // command's context has the count at its start)
    slean_rt::alloc::set_heartbeats(before);
    let diagnostics = crate::elab::language::basic::of_message_log(msg_log.clone());
    if crate::data::vocab::message::has_errors(&msg_log) {
        return Ok(HeaderProcessedSnapshot::mk(
            snapshot(
                &PROCESS_HEADER_DESC,
                diagnostics,
                LOption::none(),
                empty_traces(),
                true,
            ),
            no_leaf(),
            LOption::none(),
        ));
    }
    let mut trace_state = empty_traces();
    if crate::data::util::trace::profiler_is_exporting(setup.opts()) {
        use lean_types::lean::message::{MessageData, TraceData};
        use lean_types::lean::util::trace::TraceElem;
        let elem = TraceElem::mk(
            Syntax::missing(),
            MessageData::trace(
                TraceData::mk(
                    mk_name(&["Import"]),
                    LOption::none(),
                    start_time,
                    stop_time,
                    true,
                    LString::new(""),
                ),
                crate::data::vocab::message::of_format(
                    lean_types::init::data::format::basic::Format::text(LString::new("importing")),
                ),
                LArray::new(),
            ),
        );
        trace_state = TraceState::mk(0, to_p_array(vec![elem]));
    }
    // now that imports have been loaded, check options again
    let opts = reparse_options_in(Some(&header_env), opts)?;
    let cmd_state = crate::elab::command::mk_state(header_env.clone(), msg_log, opts);
    let imports: Vec<InfoTree> = crate::elab::quot::args(&crate::elab::quot::arg(stx.raw(), 2))
        .into_iter()
        .map(|import_stx| {
            command_info_node(
                mk_name(&["import"]),
                import_stx,
                ::lean_obj::retype(crate::data::data::persistent_array::empty()),
            )
        })
        .collect();
    let tree = InfoTree::context(
        PartialContextInfo::command_ctx(CommandContextInfo::mk(
            header_env,
            LOption::none(),
            ictx.file_map().clone(),
            crate::core::rt::imports::metavar_context_default(),
            crate::lean_globals::lean::data::options::EMPTY
                .get()
                .clone(),
            Name::anonymous(),
            List::nil(),
            lean_types::init::meta_types::NameGenerator::mk(mk_name(&["_import"]), Nat::small(1)),
        )),
        command_info_node(mk_name(&["header"]), stx.raw().clone(), to_p_array(imports)),
    );
    let info_state = InfoState::mk(
        true,
        cmd_state.info_state().assignment().clone(),
        cmd_state.info_state().lazy_assignment().clone(),
        to_p_array(vec![tree]),
    );
    let cmd_state = cmd_state
        .with_info_state(info_state)
        .with_trace_state(trace_state);
    let prom = new_promise::<CommandParsedSnapshot>();
    let cancel_tk = slean_init::system::init::system::cancel_token::new();
    process_parse_cmd(
        LOption::none(),
        parser_state,
        cmd_state.clone(),
        prom.clone(),
        true,
        cancel_tk.clone(),
        List::nil(),
        ctx,
    );
    let first_tree = crate::data::data::persistent_array::get_elem_bang(
        crate::lean_globals::lean::elab::info_tree::types::INST_INHABITED_INFO_TREE.get(),
        cmd_state.info_state().trees(),
        &Nat::small(0),
    );
    let meta_snap = finished_typed(
        LOption::some(stx.raw().clone()),
        lean_types::lean::language::basic::SnapshotLeaf::mk(snapshot(
            &PROCESS_HEADER_DESC,
            diagnostics,
            LOption::some(first_tree),
            empty_traces(),
            false,
        )),
    );
    let result = HeaderProcessedState::mk(
        cmd_state,
        snapshot_task(
            LOption::none(),
            crate::elab::language::basic::default_reporting_range(&LOption::none()),
            promise_result(&prom),
            LOption::some(cancel_tk),
        ),
    );
    Ok(HeaderProcessedSnapshot::mk(
        empty_snapshot(&PROCESS_HEADER_DESC),
        meta_snap,
        LOption::some(result),
    ))
}

/// `{ ictx, stx, diagnostics := .empty, metaSnap := .finished stx { diagnostics }, result? }`.
fn header_parsed_snapshot(
    ictx: &InputContext,
    stx: &Syntax,
    meta_diagnostics: lean_types::lean::language::basic::Diagnostics,
    result_q: LOption<HeaderParsedState>,
) -> HeaderParsedSnapshot {
    let is_fatal = result_q.get().is_none();
    let meta = finished_typed(
        some_stx(stx),
        lean_types::lean::language::basic::SnapshotLeaf::mk(snapshot(
            &PARSE_HEADER_DESC,
            meta_diagnostics,
            LOption::none(),
            empty_traces(),
            false,
        )),
    );
    HeaderParsedSnapshot::mk(
        snapshot(
            &PARSE_HEADER_DESC,
            diagnostics_empty(),
            LOption::none(),
            empty_traces(),
            is_fatal,
        ),
        meta,
        ictx.clone(),
        stx.clone(),
        result_q,
    )
}

/// `process.parseHeader.unchanged old newStx newParserState`: the old header's import
/// processing task reused as is (its syntax functionally unchanged), the first command parsed
/// again, synchronously if possible.
fn parse_header_unchanged(
    old: HeaderParsedSnapshot,
    new_stx: Syntax,
    new_parser_state: lean_types::lean::parser::module::ModuleParserState,
    ctx: &LeanProcessingContext,
) -> HeaderParsedSnapshot {
    let Some(old_success) = old.result_q().get().cloned() else {
        return old;
    };
    let ictx = ctx.to_processing_context().to_input_context().clone();
    // make sure to update ranges of all reused tasks
    let progress_range =
        reporting_range_some(new_parser_state.pos().clone(), ictx.end_pos().clone());
    let act = Closure::from_fn_with(
        vec![
            new_stx.clone().into_obj(),
            new_parser_state.clone().into_obj(),
            progress_range.clone().into_obj(),
            ctx.clone().into_obj(),
        ],
        2,
        |caps, args| {
            let old_processed = HeaderProcessedSnapshot::cast_ref(&args[0]).clone();
            let new_stx = Syntax::cast_ref(&caps[0]).clone();
            let Some(old_proc_success) = old_processed.result_q().get().cloned() else {
                return finished(LOption::some(new_stx), old_processed.into_obj()).into_obj();
            };
            // also wait on old command parse snapshot as parsing is cheap and may allow for
            // elaboration reuse
            let act2 = Closure::from_fn_with(
                vec![
                    caps[0].clone(),
                    caps[1].take(),
                    caps[3].take(),
                    old_processed.clone().into_obj(),
                    old_proc_success.clone().into_obj(),
                ],
                2,
                |caps, args| {
                    let parser_state = Value::from_obj(caps[1].take());
                    let old_cmd = CommandParsedSnapshot::cast_ref(&args[0]).clone();
                    let new_stx = Syntax::cast_ref(&caps[0]).clone();
                    let ctx = LeanProcessingContext::cast_ref(&caps[2]);
                    let old_processed = HeaderProcessedSnapshot::cast_ref(&caps[3]);
                    let old_proc_success = HeaderProcessedState::cast_ref(&caps[4]);
                    let prom = new_promise::<CommandParsedSnapshot>();
                    let cancel_tk = slean_init::system::init::system::cancel_token::new();
                    process_parse_cmd(
                        LOption::some(old_cmd),
                        parser_state,
                        old_proc_success.cmd_state().clone(),
                        prom.clone(),
                        true,
                        cancel_tk.clone(),
                        List::nil(),
                        ctx,
                    );
                    let meta = finished_typed(
                        LOption::some(new_stx),
                        lean_types::lean::language::basic::SnapshotLeaf::mk(snapshot(
                            &PARSE_HEADER_DESC,
                            old_processed.to_snapshot().diagnostics().clone(),
                            LOption::none(),
                            empty_traces(),
                            false,
                        )),
                    );
                    let processed = HeaderProcessedSnapshot::mk(
                        empty_snapshot(&PARSE_HEADER_DESC),
                        meta,
                        LOption::some(HeaderProcessedState::mk(
                            old_proc_success.cmd_state().clone(),
                            snapshot_task(
                                LOption::none(),
                                crate::elab::language::basic::default_reporting_range(
                                    &LOption::none(),
                                ),
                                promise_result(&prom),
                                LOption::some(cancel_tk),
                            ),
                        )),
                    );
                    finished(LOption::none(), processed.into_obj()).into_obj()
                },
            );
            let range =
                lean_types::lean::language::basic::ReportingRange::cast_ref(&caps[2]).clone();
            let first = erased(old_proc_success.first_cmd_snap());
            crate::elab::language::basic::bind_io(
                first.clone(),
                act2.into_obj(),
                first.stx_q().clone(),
                range,
                LOption::none(),
                true,
            )
            .into_obj()
        },
    );
    let old_processed_snap = erased(old_success.processed_snap());
    let processed_snap = crate::elab::language::basic::bind_io(
        old_processed_snap.clone(),
        act.into_obj(),
        old_processed_snap.stx_q().clone(),
        progress_range,
        LOption::none(),
        true,
    );
    header_parsed_snapshot(
        &ictx,
        &new_stx,
        old.to_snapshot().diagnostics().clone(),
        LOption::some(HeaderParsedState::mk(
            new_parser_state,
            typed(processed_snap),
        )),
    )
}

/// `process.parseHeader old?` (private): the header parsed (or the old one reused when the edit
/// is after the second command or the header is unchanged), its imports processed in a task.
#[lean_obj::lean_export(
    "_private.Lean.Language.Lean.0.Lean.Language.Lean.process.parseHeader",
    world,
    boxed,
    given(whose = slean_lean::env::fs_view::Whose::Programs)
)]
pub fn process_parse_header(
    setup_imports: Obj,
    old_q: LOption<HeaderParsedSnapshot>,
    ctx: &LeanProcessingContext,
    whose: Whose,
) -> HeaderParsedSnapshot {
    // version-diff 4.35..4.36 (V4_36): v4.36 keeps the earlier commands in a reversed list instead of
    // an array: the same commands.
    let ictx = ctx.to_processing_context().to_input_context().clone();
    let old_q = old_q.get().cloned();
    // fast path: if we have parsed the header successfully...
    if let Some(old) = &old_q
        && let Some(old_success) = old.result_q().get()
        && let Some(Some(processed)) = task_get_q(&crate::elab::language::lean::types::header_parsed_snapshot_processed_result(old.clone()))
            .map(|o: LOption<HeaderProcessedState>| o.get().cloned())
        // ...and the edit is after the second-next command (see note [Incremental Parsing])...
        && let Some(next_com) = task_get_q(processed.first_cmd_snap())
        && let Some(next_next_com) = next_com.next_cmd_snap_q().get().and_then(task_get_q)
        && is_before_edit_pos(next_next_com.parser_state().pos(), ctx)
    {
        // ...go immediately to next snapshot
        let ps = old_success.parser_state().clone();
        return parse_header_unchanged(old.clone(), old.stx().clone(), ps, ctx);
    }
    // `withHeaderExceptions`
    let r: Result<HeaderParsedSnapshot, IoError> = (|| {
        // parsing the header should be cheap enough to do synchronously
        // v4.37's `parseHeader` takes a start position (`0` by default).
        let r = crate::parser::safe::module::parse_header(ictx.clone()).map(
            lean_obj::retype::<
                _,
                lean_types::Prod<
                    lean_types::init::prelude::TSyntax,
                    lean_types::Prod<
                        lean_types::lean::parser::module::ModuleParserState,
                        lean_types::lean::message::MessageLog,
                    >,
                >,
            >,
        )?;
        let stx = r.fst().clone();
        let parser_state = r.snd().fst().clone();
        let msg_log = r.snd().snd().clone();
        if crate::data::vocab::message::has_errors(&msg_log) {
            return Ok(header_parsed_snapshot(
                &ictx,
                stx.raw(),
                crate::elab::language::basic::of_message_log(msg_log),
                LOption::none(),
            ));
        }
        let trimmed_stx =
            slean_init::core_data::init::meta::defs::syntax_unset_trailing(stx.raw().clone());
        // semi-fast path: go to next snapshot if syntax tree is unchanged
        if let Some(old) = &old_q {
            if crate::data::vocab::syntax::eq_with_info(
                &trimmed_stx,
                &slean_init::core_data::init::meta::defs::syntax_unset_trailing(old.stx().clone()),
            ) {
                // Here we must make sure to pass the *new* syntax and parser state
                return Ok(parse_header_unchanged(
                    old.clone(),
                    stx.raw().clone(),
                    parser_state,
                    ctx,
                ));
            }
            // on first change, make sure to cancel old invocation
            if let Some(old_success) = old.result_q().get() {
                crate::elab::language::basic::entry_cancel_rec_full(
                    Value::from_obj(crate::elab::language::lean::types::inst_to_snapshot_tree_header_processed_snapshot()),
                    ::lean_obj::retype(old_success.processed_snap().clone()),
                );
            }
        }
        let processed_snap = process_process_header(
            setup_imports.clone(),
            lean_types::init::prelude::TSyntax::mk(trimmed_stx),
            stx.clone(),
            parser_state.clone(),
            ctx,
            whose,
        );
        Ok(header_parsed_snapshot(
            &ictx,
            stx.raw(),
            crate::elab::language::basic::of_message_log(msg_log),
            LOption::some(HeaderParsedState::mk(parser_state, processed_snap)),
        ))
    })();
    match r {
        Ok(s) => s,
        Err(e) => {
            // `{ · with ictx, stx := .missing, result? := none, metaSnap := default }`
            HeaderParsedSnapshot::mk(
                header_error_snapshot(e.into_obj(), ctx),
                no_leaf(),
                ictx,
                Syntax::missing(),
                LOption::none(),
            )
        }
    }
}

/// `process setupImports old?`: the entry point of the Lean language processor, the header
/// parsed under the context with the old run's input (for reuse analysis). Its import is `whose`.
#[lean_obj::lean_export(
    "Lean.Language.Lean.process",
    world,
    boxed,
    given(whose = slean_lean::env::fs_view::Whose::Programs)
)]
pub fn process(
    setup_imports: Obj,
    old_q: LOption<HeaderParsedSnapshot>,
    ctx: &ProcessingContext,
    whose: Whose,
) -> HeaderParsedSnapshot {
    // version-diff 4.35..4.36 (V4_36): v4.36 keeps the commands in a reversed list and runs the module
    // linters and code-quality tasks itself; do_elab and the snapshots gate those
    // (`if_else_ge_4_36!`).
    // `parseHeader old? |>.run (old?.map (·.ictx))`
    let input = ctx.to_input_context().input_string();
    let first_diff_pos_q = LOption::from_option(old_q.get().map(|old| {
        slean_init::core_data::init::data::string::basic::string_first_diff_pos(
            old.ictx().input_string(),
            input,
        )
    }));
    let lctx = LeanProcessingContext::mk(ctx.clone(), first_diff_pos_q);
    process_parse_header(setup_imports, old_q, &lctx, whose)
}

/// `processCommands inputCtx parserState commandState old?`: the commands processed without a
/// header (for tool uses of the language processor), a task of the first command's snapshot.
#[lean_obj::lean_export("Lean.Language.Lean.processCommands", world, boxed)]
pub fn process_commands(
    input_ctx: &InputContext,
    parser_state: lean_types::lean::parser::module::ModuleParserState,
    command_state: lean_types::lean::elab::command::State,
    old_q: LOption<Prod<InputContext, CommandParsedSnapshot>>,
) -> lean_types::Task<CommandParsedSnapshot> {
    // version-diff 4.35..4.36 (V4_36): v4.36 keeps the earlier commands in a reversed list instead of an
    // array: the same commands.
    let prom = new_promise::<CommandParsedSnapshot>();
    let cancel_tk = slean_init::system::init::system::cancel_token::new();
    let (old_ictx, old_cmd) = match old_q.get() {
        Some(p) => (
            LOption::some(p.fst().clone()),
            LOption::some(p.snd().clone()),
        ),
        None => (LOption::none(), LOption::none()),
    };
    let pctx = ProcessingContext::mk(input_ctx.clone());
    let first_diff_pos_q = LOption::from_option(old_ictx.get().map(|old| {
        slean_init::core_data::init::data::string::basic::string_first_diff_pos(
            old.input_string(),
            input_ctx.input_string(),
        )
    }));
    let lctx = LeanProcessingContext::mk(pctx, first_diff_pos_q);
    process_parse_cmd(
        old_cmd,
        parser_state,
        command_state,
        prom.clone(),
        true,
        cancel_tk,
        List::nil(),
        &lctx,
    );
    promise_result(&prom)
}

/// `instMonadLiftProcessingTLeanProcessingT`'s `monadLift` (its `_lam_0`): the action run under
/// the processing context of the Lean one.
#[lean_obj::lean_export("Lean.Language.Lean.instMonadLiftProcessingTLeanProcessingT._redArg._lam_0", erased = [0])]
pub fn inst_monad_lift_processing_t_lean_processing_t_lam_0(act: Obj, ctx: Obj) -> Obj {
    let lctx = LeanProcessingContext::cast_ref(&ctx);
    Closure::from_obj(act).into_apply1(lctx.to_processing_context().clone().into_obj())
}

mod lift_paps {
    lean_obj::import! {
        pub pap fn lam_0() -> lean_obj::closure::Closure = "l_Lean_Language_Lean_instMonadLiftProcessingTLeanProcessingT___redArg___lam__0" / 3;
    }
}

/// `instMonadLiftProcessingTLeanProcessingT`: `monadLift := fun act ctx => act
/// ctx.toProcessingContext`, for any monad.
#[lean_obj::lean_export("Lean.Language.Lean.instMonadLiftProcessingTLeanProcessingT", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_monad_lift_processing_t_lean_processing_t() -> lean_types::init::prelude::MonadLift<Obj>
{
    Value::from_obj(lift_paps::lam_0().into_obj())
}

mod lift_io_paps {
    lean_obj::import! {
        pub pap fn lam_0() -> lean_obj::closure::Closure = "l_Lean_Language_Lean_instMonadLiftLeanProcessingMLeanProcessingTIO___lam__0___boxed" / 4;
    }
}

/// `instMonadLiftLeanProcessingMLeanProcessingTIO`'s `monadLift` (its `_lam_0`): the `BaseIO`
/// action run under the context, its value as `IO`'s result.
#[lean_obj::lean_export("Lean.Language.Lean.instMonadLiftLeanProcessingMLeanProcessingTIO._lam_0", erased = [0], world, boxed)]
pub fn inst_monad_lift_lean_processing_m_lean_processing_t_io_lam_0(act: Obj, ctx: Obj) -> Obj {
    let v = Closure::from_obj(act).into_apply2(ctx, Obj::boxed(0));
    lean_obj::closure::est_out(Ok(v))
}

/// `instMonadLiftLeanProcessingMLeanProcessingTIO`.
#[lean_obj::lean_export(
    "Lean.Language.Lean.instMonadLiftLeanProcessingMLeanProcessingTIO",
    module = "Lean.Language.Lean"
)]
pub fn inst_monad_lift_lean_processing_m_lean_processing_t_io()
-> lean_types::init::prelude::MonadLift<Obj> {
    Value::from_obj(lift_io_paps::lam_0().into_obj())
}
