//! The command mode of `slean repl` (spec 034 FR1): `runCommand` (REPL/Main.lean) over
//! `IO.processInput` (REPL/Frontend.lean), and the JSON of a command's response and messages
//! (REPL/JSON.lean). Port of the reference REPL's code (Copyright (c) 2023 Scott Morrison,
//! Apache 2.0).

use super::{CommandOptions, State, Uncaught, error_value, jnat, jobj, jstr};
use lean_obj::{LArray, LString, Nat};
use lean_types::derive::Inhabited as _;
use lean_types::init::prelude::PosRaw;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::json::basic::Json;
use lean_types::lean::data::position::Position;
use lean_types::lean::elab::command::State as CommandState;
use lean_types::lean::elab::info_tree::types::InfoTree;
use lean_types::lean::message::MessageSeverity;
use lean_types::prelude::*;
use slean_base::chars::trim_ascii;
use slean_lean::env::add_decl::{AtWork, asks_for_unchecked};
use slean_lean::env::claims::{Claim, Recording};
use slean_lean::env::environment::own_realizations;

type LMessage = lean_types::lean::message::BaseMessage<lean_types::lean::message::MessageData>;
type FirstCommand =
    lean_types::Task<lean_types::lean::language::lean::types::CommandParsedSnapshot>;

/// An environment the REPL hands out (`CommandSnapshot`): the command state after a command.
#[derive(Clone)]
pub struct CommandSnapshot {
    pub cmd_state: CommandState,
    pub cmd_context: lean_types::lean::elab::command::Context,
    /// spec 014 FR103: whether the command that made it asked for constants without a check, or one before it on whose environment
    /// it went on.
    pub unchecked: bool,
}

/// What a header's import gave (`processHeader`), which the commands after it are processed from.
#[derive(Clone)]
pub struct Header {
    pub input_ctx: lean_types::lean::parser::types::InputContext,
    pub parser_state: lean_types::lean::parser::module::ModuleParserState,
    pub state: CommandState,
}

/// Where a request's commands begin.
#[derive(Clone, Copy)]
pub enum Start<'a> {
    /// At its text's beginning, on an earlier environment.
    On(&'a CommandSnapshot),
    /// After its text's header.
    After(&'a Header),
}

/// Held while a request imports ([`one_import`]).
static IMPORTS: slean_base::sync::Mutex<()> = slean_base::sync::Mutex::new(());

/// [`one_import`], unless one runs now: for who doesn't import, and mustn't wait for one that may never end (spec 034 FR9).
fn if_none_imports() -> Option<slean_base::sync::MutexGuard<'static, ()>> {
    match IMPORTS.try_lock() {
        Ok(held) => Some(held),
        Err(std::sync::TryLockError::Poisoned(e)) => Some(e.into_inner()),
        Err(std::sync::TryLockError::WouldBlock) => None,
    }
}

/// Held by an import while it runs, a header's or a pickle's: one at a time in the process (spec 034 FR6, FR8, FR9), as one
/// that a batch left alone may still run. Of two at once, one takes modules for initialized whose initializers the other
/// still runs, and lacks what they register. The search path and the initializer flag are process-wide too.
pub(super) fn one_import() -> slean_base::sync::MutexGuard<'static, ()> {
    IMPORTS.lock().unwrap_or_else(|e| e.into_inner())
}

/// What gets the language processor's first command (`process_input`), through which one that has run for too long is cancelled (spec 034 FR9). A command that has this is one try of several,
/// which may never end (spec 010 FR118): it's elaborated on the calling thread, and in no task of Lean's, whose worker it would hold for good.
pub type Publish<'a> = dyn Fn(&FirstCommand) + 'a;

/// `processCommands inputCtx parserState commandState` on the calling thread, where Lean elaborates in a task: for one try of several, which may never end and would hold a worker for good then
/// (spec 010 FR118). `begins` gets the first command's snapshot, by which [`cancel_commands`] stops them, before anything is elaborated; this returns once all is.
fn process_commands_here(
    input_ctx: &lean_types::lean::parser::types::InputContext,
    parser_state: lean_types::lean::parser::module::ModuleParserState,
    command_state: CommandState,
    begins: &Publish<'_>,
) -> FirstCommand {
    use lean_types::lean::language::basic::ProcessingContext;
    use lean_types::lean::language::lean::{LeanProcessingContext, LeanProcessingContextApi as _};
    let ctx = ProcessingContext::mk(input_ctx.clone());
    let ctx = LeanProcessingContext::mk(ctx, lean_types::Option::none());
    let promise = lean_types::externs::init::system::promise::new();
    let first =
        slean_init::system::init::system::promise::result_bang(lean_obj::retype_ref(&promise));
    let first: FirstCommand = lean_obj::retype(first);
    begins(&first);
    slean_lean::elab::language::lean::main::process_parse_cmd(
        lean_types::Option::none(),
        parser_state,
        command_state,
        promise,
        false,
        slean_init::system::init::system::cancel_token::new(),
        lean_types::List::nil(),
        &ctx,
    );
    first
}

/// Cancels the commands whose first snapshot is `first`: the one that's elaborated now, and those after it (`SnapshotTask.cancelRec`).
pub fn cancel_commands(first: FirstCommand) {
    use slean_lean::elab::language::{basic, lean::types};
    let stx = lean_types::Option::none();
    let range = basic::default_reporting_range(&stx);
    let no_token = lean_types::Option::none();
    let its = lean_types::lean::language::basic::SnapshotTask::mk(stx, range, no_token, first);
    let inst = types::inst_to_snapshot_tree_command_parsed_snapshot();
    basic::entry_cancel_rec_full(lean_types::Value::from_obj(inst), lean_obj::retype(its));
}

/// `IO.processInput`'s results: the command state before the commands (the header's only, for
/// a new environment), the state after them, their messages and info trees.
pub struct Processed {
    /// What the commands declared, when asked for (spec 033 FR12).
    pub claims: Vec<Claim>,
    pub initial: CommandState,
    pub after: CommandState,
    pub messages: Vec<LMessage>,
    pub trees: Vec<InfoTree>,
}

/// `Lean.Elab.IO.processCommandsWithInfoTrees inputCtx parserState commandState`
/// (REPL/Frontend.lean): the commands processed with info trees enabled.
fn process_commands_with_info_trees(
    input_ctx: lean_types::lean::parser::types::InputContext,
    parser_state: lean_types::lean::parser::module::ModuleParserState,
    command_state: CommandState,
    publish: Option<&Publish<'_>>,
) -> Result<(CommandState, Vec<LMessage>, Vec<InfoTree>), IoError> {
    let info = command_state.info_state().clone().with_enabled(true);
    let command_state = command_state.with_info_state(info);
    // `IO.processCommands`: the language processor's first command, then every command waited for.
    let task = match publish {
        None => slean_lean::elab::language::lean::main::process_commands(
            &input_ctx,
            parser_state,
            command_state,
            lean_types::Option::none(),
        ),
        Some(publish) => process_commands_here(&input_ctx, parser_state, command_state, publish),
    };
    let initial = task.get().clone();
    let st = slean_lean::elab::frontend::io_process_commands_incrementally_go(
        input_ctx,
        initial,
        task,
        LArray::new(),
    );
    use lean_types::lean::elab::frontend::{IncrementalStateApi as _, StateApi as _};
    let s = st.to_state().command_state().clone();
    let messages = slean_lean::data::vocab::message::to_array(s.messages())
        .iter()
        .cloned()
        .collect();
    let trees = slean_lean::data::data::persistent_array::to_list(s.info_state().trees())
        .iter()
        .cloned()
        .collect();
    Ok((s, messages, trees))
}

/// The options of `s`'s innermost scope, changed by `f`.
pub fn with_scope_opts(
    s: CommandState,
    f: impl FnOnce(lean_types::lean::data::options::Options) -> lean_types::lean::data::options::Options,
) -> CommandState {
    use lean_types::containers::ListView;
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    let scopes = s.scopes().clone();
    match scopes.view() {
        ListView::Cons { head, tail } => {
            let head = head.clone().with_opts(f(head.opts().clone()));
            s.with_scopes(lean_types::List::cons(head, tail.clone()))
        }
        ListView::Nil => s,
    }
}

/// `mkInputContext input "<input>"`: what a request's text is parsed from.
fn request_s_text(input: &str) -> lean_types::lean::parser::types::InputContext {
    slean_lean::parser::safe::extension::mk_input_context(
        &LString::new(input),
        &LString::new("<input>"),
        true,
        &PosRaw::mk(Nat::small(input.len())),
    )
}

/// The search path is set, and initializers may run.
fn may_import() -> Result<(), IoError> {
    super::init_search_path()?;
    slean_lean::data::util::importing_flag::enable_initializers_execution();
    Ok(())
}

/// The first half of `Lean.Elab.IO.processInput input none opts fileName?` (REPL/Frontend.lean): the new environment of
/// the input's header.
pub fn import_header(input: &str) -> Result<Header, IoError> {
    let _guard = one_import();
    may_import()?;
    let input_ctx = request_s_text(input);
    let opts = slean_lean::lean_globals::lean::data::options::EMPTY
        .get()
        .clone();
    let r = slean_lean::parser::safe::module::parse_header(
        input_ctx.clone(),
        PosRaw::mk(Nat::small(0)),
    )
    .map(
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
    let (header, parser_state) = (r.fst().clone(), r.snd().fst().clone());
    // spec 011 FR32: the header's import through the process's environment loader (its
    // imports' environments kept, `leakEnv`: the same imports again reuse one, with a fresh
    // map of realized constants, and more imports extend one in memory)
    let r = slean_lean::elab::import::process_header(
        header,
        opts.clone(),
        r.snd().snd().clone(),
        input_ctx.clone(),
        0,
        LArray::from_vec(vec![]),
        true,
        lean_types::init::prelude::Name::anonymous(),
        slean_lean::env::fs_view::Whose::Sleans,
    )?;
    let state = slean_lean::elab::command::mk_state(r.fst().clone(), r.snd().clone(), opts);
    Ok(Header {
        input_ctx,
        parser_state,
        state,
    })
}

/// The second half of `processInput`, or all of it on a command state (`input` is then its text), with the
/// default options: the commands processed. The proof-term cache's hits are off
/// when `hits` is false (spec 017 FR48: a command whose answer reads its info trees, `allTactics`,
/// `rootGoals` or `infotree`, elaborates every proof; the option does not stay in the resulting
/// environment). With `cheat`, what the commands declare is noted (`Processed::claims`).
pub fn process_input_from(
    input: &str,
    start: Start<'_>,
    publish: Option<&Publish<'_>>,
    hits: bool,
    cheat: bool,
) -> Result<Processed, IoError> {
    use slean_lean::data::data::options;
    let off = options::marks::NO_PROOF_CACHE_HITS.name();
    let (input_ctx, parser_state, initial, env) = match start {
        Start::After(header) => {
            let Header {
                input_ctx,
                parser_state,
                state,
            } = header.clone();
            let env = state.env().clone();
            (input_ctx, parser_state, state, env)
        }
        Start::On(snapshot) => {
            // (one that runs has said both itself)
            if let Some(_held) = if_none_imports() {
                may_import()?;
            }
            let state = snapshot.cmd_state.clone();
            // spec 034 FR15: no derived fact another command left on this environment is seen
            let env = own_realizations(state.env().clone());
            let parser_state = lean_types::lean::parser::module::ModuleParserState::default_value();
            (request_s_text(input), parser_state, state, env)
        }
    };
    let record = Recording::of(&env, cheat);
    let mut from = initial.clone().with_env(env);
    if !hits {
        from = with_scope_opts(from, |o| options::set_bool(o, off.clone(), true));
    }
    let (mut after, messages, trees) =
        process_commands_with_info_trees(input_ctx, parser_state, from, publish)?;
    // spec 014 FR105: no environment with other imports gets an id, for the commands after it to believe
    slean_lean::env::module_data::check_goes_on(after.env(), initial.env())?;
    if !hits {
        after = with_scope_opts(after, |o| options::erase(o, off));
    }
    Ok(Processed {
        claims: record.finish(),
        initial,
        after,
        messages,
        trees,
    })
}

/// `toJson (⟨line, column⟩ : Pos)`.
fn pos_json(p: &lean_types::lean::data::position::Position) -> Json {
    jobj(vec![
        ("line", jnat(p.line().clone())),
        ("column", jnat(p.column().clone())),
    ])
}

/// `toJson (← Message.of m)` (REPL/JSON.lean): the derived instance, `endPos` `null` when the
/// message has none.
pub fn message_json(m: &LMessage) -> Json {
    let severity = match m.severity() {
        MessageSeverity::Information => "info",
        MessageSeverity::Warning => "warning",
        MessageSeverity::Error => "error",
    };
    let data = slean_lean::data::vocab::message_format::message_to_string(m.data().clone());
    let end_pos = match m.end_pos().get() {
        Some(p) => pos_json(p),
        None => Json::null(),
    };
    jobj(vec![
        ("pos", pos_json(m.pos())),
        ("endPos", end_pos),
        ("severity", jstr(severity)),
        ("data", jstr(trim_ascii(data.as_str()))),
    ])
}

/// `Json.nonemptyList k l`: the field when the list is not empty.
fn nonempty(fields: &mut Vec<(&'static str, Json)>, k: &'static str, l: Vec<Json>) {
    if !l.is_empty() {
        fields.push((k, Json::arr(LArray::from_vec(l))));
    }
}

/// A tactic of `allTactics` with its goals, text, range and used constants, before its proof
/// state gets its id.
pub struct PendingTactic {
    pub pos: Position,
    pub end_pos: Position,
    pub goals: String,
    pub tactic: String,
    pub used: Vec<String>,
    pub local: usize,
}

/// What `runCommand` computes once the input is processed, before ids are assigned: the
/// messages, the `sorry`s (the root goals' after them), the tactics, the environment to record,
/// and the info trees' JSON (or the error exporting them, which ends the session once the
/// environment is recorded, as in the reference).
pub struct CommandData {
    pub messages: Vec<Json>,
    pub sorries: Vec<PendingSorry>,
    pub tactics: Vec<PendingTactic>,
    pub snapshot: CommandSnapshot,
    pub infotree: Result<Option<Vec<Json>>, Uncaught>,
    /// spec 034 FR10: the cheat check, when asked.
    pub cheat: Option<Json>,
}

/// A command's outcome: the answer when processing the input failed (the reference catches
/// that), else the proof states it made in recording order and its data (or the uncaught error
/// that stopped it).
pub enum CommandOutcome {
    Answer(Json),
    Data {
        rec: Vec<super::snapshots::ProofSnapshot>,
        data: Result<CommandData, Uncaught>,
    },
}

/// `runCommand` (REPL/Main.lean) up to the ids, on the given environment's snapshot or a fresh environment
/// from the input's header.
pub fn compute_command(
    start: Start<'_>,
    opts: &CommandOptions,
    cmd: &str,
    publish: Option<&Publish<'_>>,
    cheat: bool,
) -> CommandOutcome {
    // spec 017 FR48: an answer that reads the info trees elaborates every proof.
    let hits =
        opts.all_tactics != Some(true) && opts.root_goals != Some(true) && opts.infotree.is_none();
    let snapshot = match start {
        Start::On(snapshot) => Some(snapshot),
        Start::After(_) => None,
    };
    // spec 014 FR103: what the user asks for in one command stands for those that go on from it
    let given = &slean_lean::data::data::options::empty();
    let asks = snapshot.is_some_and(|s| s.unchecked) || asks_for_unchecked(cmd, given);
    let text = AtWork::command(asks);
    let mut processed = match process_input_from(cmd, start, publish, hits, cheat) {
        Ok(p) => p,
        Err(e) => return CommandOutcome::Answer(error_value(&io_uncaught(e).0)),
    };
    let end = slean_lean::env::module_data::check_unchecked(processed.after.env(), asks);
    processed.messages.extend(end.err().map(error_at_start));
    // (the cheat check has the kernel check everything again: none is an axiom for having got in without a check)
    let _text = (!cheat).then_some(text);
    let mut rec = vec![];
    let data = command_data(&mut rec, snapshot, opts, processed, asks, cheat);
    CommandOutcome::Data { rec, data }
}

/// The message of an error that no place in the text has.
fn error_at_start(e: IoError) -> LMessage {
    use lean_types::init::data::format::basic::FormatApi as _;
    use lean_types::lean::message::BaseMessage;
    let text = slean_init::system::init::system::io_error::to_string(e);
    BaseMessage::mk(
        LString::new("<input>"),
        Position::mk(Nat::small(1), Nat::small(0)),
        lean_types::Option::none(),
        false,
        MessageSeverity::Error,
        false,
        LString::new(""),
        slean_lean::data::vocab::message::of_format(
            lean_types::init::data::format::basic::Format::text(text),
        ),
    )
}

fn command_data(
    rec: &mut Vec<super::snapshots::ProofSnapshot>,
    snapshot: Option<&CommandSnapshot>,
    opts: &CommandOptions,
    processed: Processed,
    asks: bool,
    cheat: bool,
) -> Result<CommandData, Uncaught> {
    let messages: Vec<Json> = processed.messages.iter().map(message_json).collect();
    // spec 034 FR10: the cheat check of the declarations the command added.
    let cheat = cheat.then(|| {
        let errors = processed
            .messages
            .iter()
            .filter(|m| m.severity() == MessageSeverity::Error)
            .count();
        let warned = processed.messages.iter().any(|m| {
            let t = slean_lean::data::vocab::message_format::message_to_string(m.data().clone());
            t.as_str().contains("declaration uses `sorry`")
                || t.as_str().contains("declaration uses 'sorry'")
        });
        super::cheat::report(
            processed.initial.env(),
            processed.after.env(),
            &processed.claims,
            errors,
            warned,
        )
    });
    let env = processed.initial.env().clone();
    let mut sorries = compute_sorries(rec, &processed.trees, Some(env.clone()), None)?;
    if opts.root_goals == Some(true) {
        sorries.extend(compute_root_goal_sorries(
            rec,
            &processed.trees,
            Some(env.clone()),
        )?);
    }
    let tactics = if opts.all_tactics == Some(true) {
        compute_tactics(rec, &processed.trees, Some(env.clone()))?
    } else {
        vec![]
    };
    let json_trees = super::infotree_json::selected(&processed.trees, opts.infotree.as_deref());
    let infotree = if json_trees.is_empty() {
        Ok(None)
    } else {
        json_trees
            .iter()
            .map(|t| super::infotree_json::to_json(t, None))
            .collect::<Result<Vec<_>, _>>()
            .map(Some)
    };
    Ok(CommandData {
        messages,
        sorries,
        tactics,
        snapshot: CommandSnapshot {
            cmd_state: processed.after,
            cmd_context: snapshot
                .map(|s| s.cmd_context.clone())
                .unwrap_or_else(super::pickle::default_command_context),
            unchecked: asks,
        },
        infotree,
        cheat,
    })
}

/// A computed command's proof states and environment recorded, ids from the next free ones in
/// order, and its response (`CommandResponse`'s instance).
pub fn emit_command(state: &mut State, outcome: CommandOutcome) -> Result<Json, Uncaught> {
    let (rec, data) = match outcome {
        CommandOutcome::Answer(j) => return Ok(j),
        CommandOutcome::Data { rec, data } => (rec, data),
    };
    let base = state.proof_states.len();
    state.proof_states.extend(rec);
    let d = data?;
    let id = state.cmd_states.len();
    state.cmd_states.push(d.snapshot);
    let sorries: Vec<Json> = d
        .sorries
        .iter()
        .map(|s| sorry_json(&s.goal, &s.pos, &s.end_pos, Some(base + s.local)))
        .collect();
    let tactics: Vec<Json> = d
        .tactics
        .iter()
        .map(|t| {
            jobj(vec![
                ("pos", pos_json(&t.pos)),
                ("endPos", pos_json(&t.end_pos)),
                ("goals", jstr(&t.goals)),
                ("tactic", jstr(&t.tactic)),
                ("proofState", jnat(Nat::small(base + t.local))),
                (
                    "usedConstants",
                    Json::arr(LArray::from_vec(t.used.iter().map(|u| jstr(u)).collect())),
                ),
            ])
        })
        .collect();
    let mut fields = vec![("env", jnat(Nat::small(id)))];
    nonempty(&mut fields, "messages", d.messages);
    nonempty(&mut fields, "sorries", sorries);
    nonempty(&mut fields, "tactics", tactics);
    if let Some(js) = d.infotree? {
        fields.push(("infotree", Json::arr(LArray::from_vec(js))));
    }
    if let Some(c) = d.cheat {
        fields.push(("slean", c));
    }
    Ok(jobj(fields))
}

/// `runCommand` (REPL/Main.lean) once its environment is known to exist.
pub fn run_command(
    state: &mut State,
    opts: &CommandOptions,
    env: Option<Nat>,
    cmd: &str,
) -> Result<Json, Uncaught> {
    run_command_with(state, opts, env, cmd, false)
}

/// `runCommand`, with the cheat check (spec 034 FR10) when `cheat`.
pub fn run_command_with(
    state: &mut State,
    opts: &CommandOptions,
    env: Option<Nat>,
    cmd: &str,
    cheat: bool,
) -> Result<Json, Uncaught> {
    let i = env
        .as_ref()
        .and_then(|e| super::index(e, state.cmd_states.len()));
    let on = |start: Start<'_>| compute_command(start, opts, cmd, None, cheat);
    let outcome = match i {
        Some(i) => (state.cmd_state(i).cloned()).map(|s| on(Start::On(&s))),
        None => (import_header(cmd).map_err(|e| io_uncaught(e).0)).map(|h| on(Start::After(&h))),
    };
    match outcome {
        Ok(outcome) => emit_command(state, outcome),
        Err(why) => Ok(error_value(&why)),
    }
}

/// `toJson (Sorry.of goal pos endPos proofState)` (REPL/JSON.lean's instance): the goal, the
/// proof state (`null` when none), and the positions unless on line 0.
pub fn sorry_json(
    goal: &str,
    pos: &Position,
    end_pos: &Position,
    proof_state: Option<usize>,
) -> Json {
    let mut fields = vec![
        ("goal", jstr(goal)),
        (
            "proofState",
            match proof_state {
                Some(n) => jnat(Nat::small(n)),
                None => Json::null(),
            },
        ),
    ];
    if !p_line_is_zero(pos) {
        fields.push(("pos", pos_json(pos)));
    }
    if !p_line_is_zero(end_pos) {
        fields.push(("endPos", pos_json(end_pos)));
    }
    jobj(fields)
}

fn p_line_is_zero(p: &Position) -> bool {
    p.line().to_small() == Some(0)
}

/// The `sorry`s of `sorries trees env? rootGoals?` (REPL/Main.lean): each with an expected type or
/// a goal, its goals printed, its proof state pushed on `rec`.
pub fn compute_sorries(
    rec: &mut Vec<super::snapshots::ProofSnapshot>,
    trees: &[InfoTree],
    env: Option<lean_types::lean::environment::LeanEnvironment>,
    root_goals: Option<Vec<lean_types::lean::expr::MVarId>>,
) -> Result<Vec<PendingSorry>, Uncaught> {
    use super::infotree::SorryType;
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfoApi as _, ContextInfoApi as _,
    };
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    let mut out = vec![];
    for t in trees {
        for s in super::infotree::sorries(t) {
            let snapshot = match s.kind {
                SorryType::Term(_, None) => continue,
                SorryType::Tactic(g) => {
                    let cci = s.ctx.to_command_context_info();
                    let lctx =
                        match slean_lean::data::vocab::metavar_context::find_decl_q(cci.mctx(), &g)
                            .get()
                        {
                            Some(decl) => decl.lctx().clone(),
                            None => {
                                return Err(Uncaught(format!(
                                    "unknown metavariable '{}'",
                                    super::infotree::mvar_string(&g)
                                )));
                            }
                        };
                    super::snapshots::ProofSnapshot::create(
                        &s.ctx,
                        Some(lctx),
                        env.clone(),
                        vec![g],
                        root_goals.clone(),
                        vec![],
                    )
                }
                SorryType::Term(lctx, Some(ty)) => super::snapshots::ProofSnapshot::create(
                    &s.ctx,
                    Some(lctx),
                    env.clone(),
                    vec![],
                    root_goals.clone(),
                    vec![ty],
                ),
            }
            .map_err(|e| {
                Uncaught(
                    slean_init::system::init::system::io_error::to_string(e)
                        .as_str()
                        .to_string(),
                )
            })?;
            let goal = snapshot.pp_goals().map_err(Uncaught)?.join("\n");
            rec.push(snapshot);
            out.push(PendingSorry {
                goal,
                pos: s.pos,
                end_pos: s.end_pos,
                local: rec.len() - 1,
            });
        }
    }
    Ok(out)
}

/// A `sorry` with its goal, range and the index of its proof state among those a computation
/// made (`compute_sorries`), before the state gets its id.
pub struct PendingSorry {
    pub goal: String,
    pub pos: Position,
    pub end_pos: Position,
    pub local: usize,
}

fn io_uncaught(e: IoError) -> Uncaught {
    Uncaught(
        slean_init::system::init::system::io_error::to_string(e)
            .as_str()
            .to_string(),
    )
}

/// `collectRootGoalsAsSorries trees env?` (REPL/Main.lean): each outermost tactic's goals as a
/// `sorry` at its start, its proof state pushed on `rec`.
pub fn compute_root_goal_sorries(
    rec: &mut Vec<super::snapshots::ProofSnapshot>,
    trees: &[InfoTree],
    env: Option<lean_types::lean::environment::LeanEnvironment>,
) -> Result<Vec<PendingSorry>, Uncaught> {
    let mut out = vec![];
    for t in trees {
        for (ctx, goals, pos) in super::infotree::root_goals(t) {
            let snapshot = super::snapshots::ProofSnapshot::create(
                &ctx,
                None,
                env.clone(),
                goals.clone(),
                Some(goals.clone()),
                vec![],
            )
            .map_err(io_uncaught)?;
            let goals = super::snapshots::context_pp_goals(&ctx, &goals).map_err(io_uncaught)?;
            rec.push(snapshot);
            out.push(PendingSorry {
                goal: trim_ascii(&goals).to_string(),
                pos: pos.clone(),
                end_pos: pos,
                local: rec.len() - 1,
            });
        }
    }
    Ok(out)
}

/// `tactics trees env?` (REPL/Main.lean): each original substantive tactic with its goals, its
/// text, its range and the constants its proof uses, its proof state pushed on `rec`.
pub fn compute_tactics(
    rec: &mut Vec<super::snapshots::ProofSnapshot>,
    trees: &[InfoTree],
    env: Option<lean_types::lean::environment::LeanEnvironment>,
) -> Result<Vec<PendingTactic>, Uncaught> {
    let mut out = vec![];
    for t in trees {
        for ft in super::infotree::tactics(t) {
            let snapshot = super::snapshots::ProofSnapshot::create(
                &ft.ctx,
                None,
                env.clone(),
                ft.goals.clone(),
                Some(ft.root_goals.clone()),
                vec![],
            )
            .map_err(io_uncaught)?;
            let goals =
                super::snapshots::context_pp_goals(&ft.ctx, &ft.goals).map_err(io_uncaught)?;
            let tactic = super::snapshots::pp_tactic(&ft.ctx, &ft.stx).map_err(io_uncaught)?;
            rec.push(snapshot);
            out.push(PendingTactic {
                pos: ft.pos,
                end_pos: ft.end_pos,
                goals: trim_ascii(&goals).to_string(),
                tactic,
                used: ft
                    .used_constants
                    .iter()
                    .map(|n| {
                        slean_init::core_data::init::data::to_string::name::name_to_string(
                            n.clone(),
                            true,
                        )
                        .as_str()
                        .to_string()
                    })
                    .collect(),
                local: rec.len() - 1,
            });
        }
    }
    Ok(out)
}
