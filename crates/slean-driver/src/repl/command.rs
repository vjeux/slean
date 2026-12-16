//! The command mode of `slean repl` (spec 034 FR1): `runCommand` (REPL/Main.lean) over
//! `IO.processInput` (REPL/Frontend.lean), and the JSON of a command's response and messages
//! (REPL/JSON.lean). Port of the reference REPL's code (Copyright (c) 2023 Scott Morrison,
//! Apache 2.0).

use super::{CommandOptions, State, Uncaught, error_value, jnat, jstr, mk_obj};
use lean_obj::{LArray, LString, Nat};
use lean_types::derive::Inhabited as _;
use lean_types::init::prelude::PosRaw;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::json::basic::{Json, JsonApi};
use lean_types::lean::data::position::{Position, PositionApi as _};
use lean_types::lean::elab::command::{State as CommandState, StateApi as _};
use lean_types::lean::elab::info_tree::types::{InfoStateApi as _, InfoTree};
use lean_types::lean::message::{BaseMessageApi as _, MessageSeverity};
use lean_types::prelude::*;

type LMessage = lean_types::lean::message::BaseMessage<lean_types::lean::message::MessageData>;

/// An environment the REPL hands out (`CommandSnapshot`): the command state after a command.
#[derive(Clone)]
pub struct CommandSnapshot {
    pub cmd_state: CommandState,
    pub cmd_context: lean_types::lean::elab::command::Context,
}

/// Held while a request imports its header (`process_input`).
static IMPORTS: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// A sink for the language processor's first command (`process_input`), which a time limit
/// cancels through (spec 034 FR9).
pub type Publish<'a> =
    dyn Fn(&lean_types::Task<lean_types::lean::language::lean::types::CommandParsedSnapshot>) + 'a;

/// `IO.processInput`'s results: the command state before the commands (the header's only, for
/// a new environment), the state after them, their messages and info trees.
pub struct Processed {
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
    // `IO.processCommands`: the language processor's first command, published (for a time
    // limit, spec 034 FR9), then every command waited for.
    let task = slean_lean::elab::language::lean::main::process_commands(
        &input_ctx,
        parser_state,
        command_state,
        lean_types::Option::none(),
    );
    if let Some(p) = publish {
        p(&task);
    }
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
fn with_scope_opts(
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

/// `Lean.Elab.IO.processInput input cmdState? opts fileName?` (REPL/Frontend.lean), with the
/// default options and file name `<input>`: a new environment from the input's header when
/// there is no command state, else the commands on top of it. The proof-term cache's hits are off
/// when `hits` is false (spec 038 FR6: a command whose answer reads its info trees, `allTactics`,
/// `rootGoals` or `infotree`, elaborates every proof; the option does not stay in the resulting
/// environment).
pub fn process_input_with(
    input: &str,
    cmd_state: Option<&CommandState>,
    publish: Option<&Publish<'_>>,
    hits: bool,
) -> Result<Processed, IoError> {
    let off = slean_lean::elab::proof_cache::hits_option();
    let hits_off = |s: CommandState| {
        if hits {
            s
        } else {
            with_scope_opts(s, |o| {
                slean_lean::data::data::options::set_bool(o, off.clone(), false)
            })
        }
    };
    let restore = |mut p: Processed| {
        if !hits {
            p.after = with_scope_opts(p.after, |o| slean_lean::data::data::options::erase(o, &off));
        }
        p
    };
    process_input_inner(
        input,
        cmd_state.cloned().map(hits_off).as_ref(),
        publish,
        &hits_off,
    )
    .map(restore)
}

fn process_input_inner(
    input: &str,
    cmd_state: Option<&CommandState>,
    publish: Option<&Publish<'_>>,
    hits_off: &dyn Fn(CommandState) -> CommandState,
) -> Result<Processed, IoError> {
    Ok(
        process_input_as(input, cmd_state, publish, HeaderUse::Session, hits_off)?
            .expect("a session's input is processed"),
    )
}

/// What an import of a header is for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum HeaderUse {
    /// A session's request: its commands follow; the imported states are computed in the
    /// background ([`prefetch_lazy_states`]).
    Session,
    /// A forking server's preload (spec 034 FR13): the header only, its imported states computed
    /// now and the environment frozen (spec 010 FR26), so that every forked session shares it.
    Preload,
}

/// spec 034 FR13: imports `input`'s header into the header cache, unless it is there, its lazy
/// imported states computed and the environment frozen, so that the sessions a forking server
/// forks afterwards find it there and share its pages.
pub fn preload_header(input: &str) -> Result<(), IoError> {
    process_input_as(input, None, None, HeaderUse::Preload, &|s| s).map(|_| ())
}

/// [`process_input`], or with [`HeaderUse::Preload`] its header's import only (`None`).
fn process_input_as(
    input: &str,
    cmd_state: Option<&CommandState>,
    publish: Option<&Publish<'_>>,
    header_use: HeaderUse,
    hits_off: &dyn Fn(CommandState) -> CommandState,
) -> Result<Option<Processed>, IoError> {
    // One import at a time in the process (spec 034 FR6, FR8): two imports at once (two
    // requests on no environment checked in parallel) lose each other's modules. The search path
    // and the initializer flag are process-wide too.
    let guard = IMPORTS.lock().unwrap_or_else(|e| e.into_inner());
    let sysroot = super::sysroot()
        .map_err(|e| slean_init::system::init::system::io_error::user_error(LString::new(&e)))?;
    slean_lean::data::util::path::init_search_path(sysroot, lean_types::List::nil())?;
    slean_lean::data::util::importing_flag::enable_initializers_execution();
    let input_ctx = slean_lean::parser::safe::extension::ext_entries3::mk_input_context(
        LString::new(input),
        LString::new("<input>"),
        true,
        PosRaw::mk(Nat::small(input.len())),
    );
    let opts = slean_lean::lean_globals::lean::data::options::EMPTY
        .get()
        .clone();
    match cmd_state {
        None => {
            // v4.37 adds `startPos := 0`.
            let r = slean_version::if_else_ge_4_37!({
                    lean_calls::lean::parser::module::parse_header( // lean-calls: spec 036 FR4 (v4.37 arity)
                        input_ctx.clone(),
                        PosRaw::mk(Nat::small(0)),
                    )
                } else {
                    slean_lean::parser::safe::module::parse_header(input_ctx.clone()).map(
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
            )
                })?;
            let (header, parser_state, messages) = (
                r.fst().clone(),
                r.snd().fst().clone(),
                r.snd().snd().clone(),
            );
            // The header's text: the input up to where its parse stopped.
            use lean_types::init::prelude::PosRawApi as _;
            use lean_types::lean::parser::module::ModuleParserStateApi as _;
            let end = parser_state
                .pos()
                .byte_idx()
                .to_u64()
                .map_or(input.len(), |n| n as usize);
            let header_text = input.get(..end).unwrap_or(input).to_string();
            let cached = slean_lean::data::vocab::message::to_array(&messages)
                .is_empty()
                .then(|| header_cache_get(&header_text))
                .flatten();
            let (env, messages) = match cached {
                Some(env) => (env, messages),
                None => {
                    let r = slean_lean::elab::import::process_header(
                        header,
                        opts.clone(),
                        messages.clone(),
                        input_ctx.clone(),
                        0,
                        LArray::from_vec(vec![]),
                        false,
                        lean_types::init::prelude::Name::anonymous(),
                    )?;
                    let (env, out) = (r.fst().clone(), r.snd().clone());
                    match header_use {
                        HeaderUse::Session => prefetch_lazy_states(&env),
                        HeaderUse::Preload => {
                            // Computed now, on this thread (a forking server runs no other), and
                            // frozen: every forked session then reads them where they are.
                            slean_lean::env::lazy_import::force_all(&env, 0, 1);
                            lean_obj::Value::as_obj(&env).freeze_persistent();
                        }
                    }
                    if slean_lean::data::vocab::message::to_array(&messages).is_empty()
                        && slean_lean::data::vocab::message::to_array(&out).is_empty()
                    {
                        header_cache_put(header_text, &env);
                    }
                    (env, out)
                }
            };
            drop(guard);
            if header_use == HeaderUse::Preload {
                return Ok(None);
            }
            let header_only = slean_lean::elab::command::mk_state(env, messages, opts);
            let (after, messages, trees) = process_commands_with_info_trees(
                input_ctx,
                parser_state,
                hits_off(header_only.clone()),
                publish,
            )?;
            Ok(Some(Processed {
                initial: header_only,
                after,
                messages,
                trees,
            }))
        }
        Some(before) => {
            drop(guard);
            let parser_state = lean_types::lean::parser::module::ModuleParserState::default_value();
            let (after, messages, trees) =
                process_commands_with_info_trees(input_ctx, parser_state, before.clone(), publish)?;
            Ok(Some(Processed {
                initial: before.clone(),
                after,
                messages,
                trees,
            }))
        }
    }
}

/// `toJson (⟨line, column⟩ : Pos)`.
fn pos_json(p: &lean_types::lean::data::position::Position) -> Json {
    mk_obj(vec![("line", jnat(p.line())), ("column", jnat(p.column()))])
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
    mk_obj(vec![
        ("pos", pos_json(m.pos())),
        ("endPos", end_pos),
        ("severity", jstr(severity)),
        ("data", jstr(data.as_str().trim_matches(super::is_ascii_ws))),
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

/// `runCommand` (REPL/Main.lean) up to the ids, on the given environment's snapshot (a fresh
/// environment from the input's header when none).
pub fn compute_command(
    snapshot: Option<&CommandSnapshot>,
    opts: &CommandOptions,
    cmd: &str,
    publish: Option<&Publish<'_>>,
    cheat: bool,
) -> CommandOutcome {
    // spec 038 FR6: an answer that reads the info trees elaborates every proof.
    let hits =
        opts.all_tactics != Some(true) && opts.root_goals != Some(true) && opts.infotree.is_none();
    let processed = match process_input_with(cmd, snapshot.map(|s| &s.cmd_state), publish, hits) {
        Ok(p) => p,
        Err(e) => {
            let msg = slean_init::system::init::system::io_error::to_string(e);
            return CommandOutcome::Answer(error_value(msg.as_str()));
        }
    };
    let mut rec = vec![];
    let data = command_data(&mut rec, snapshot, opts, processed, cheat);
    CommandOutcome::Data { rec, data }
}

fn command_data(
    rec: &mut Vec<super::snapshots::ProofSnapshot>,
    snapshot: Option<&CommandSnapshot>,
    opts: &CommandOptions,
    processed: Processed,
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
            cmd_state: recorded(processed.after),
            cmd_context: snapshot
                .map(|s| s.cmd_context.clone())
                .unwrap_or_else(super::pickle::default_command_context),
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
            mk_obj(vec![
                ("pos", pos_json(&t.pos)),
                ("endPos", pos_json(&t.end_pos)),
                ("goals", jstr(&t.goals)),
                ("tactic", jstr(&t.tactic)),
                ("proofState", jnat(&Nat::small(base + t.local))),
                (
                    "usedConstants",
                    Json::arr(LArray::from_vec(t.used.iter().map(|u| jstr(u)).collect())),
                ),
            ])
        })
        .collect();
    let mut fields = vec![("env", jnat(&Nat::small(id)))];
    nonempty(&mut fields, "messages", d.messages);
    nonempty(&mut fields, "sorries", sorries);
    nonempty(&mut fields, "tactics", tactics);
    if let Some(js) = d.infotree? {
        fields.push(("infotree", Json::arr(LArray::from_vec(js))));
    }
    if let Some(c) = d.cheat {
        fields.push(("slean", c));
    }
    Ok(mk_obj(fields))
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
    let snapshot = env
        .as_ref()
        .and_then(|e| super::index(e, state.cmd_states.len()))
        .map(|i| state.cmd_states[i].clone());
    let outcome = compute_command(snapshot.as_ref(), opts, cmd, None, cheat);
    emit_command(state, outcome)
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
                Some(n) => jnat(&Nat::small(n)),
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
    mk_obj(fields)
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
                goal: goals.trim_matches(super::is_ascii_ws).to_string(),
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
                goals: goals.trim_matches(super::is_ascii_ws).to_string(),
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

/// spec 034 FR6: the import leaves the imported states of pure extensions lazy (spec 017 FR23),
/// computed by the first command that reads each (about 0.5 s of `import Mathlib`'s, under
/// `norm_num`), where the reference REPL computes them during its import. Threads compute them now
/// instead (about 300 states of `import Mathlib` in 0.4 s on 8), while the session answers and
/// waits for its next request; a command that needs one still being computed waits for it, as for
/// any thunk.
fn prefetch_lazy_states(env: &lean_types::lean::environment::LeanEnvironment) {
    let parts = std::thread::available_parallelism()
        .map_or(4, |p| p.get())
        .clamp(1, PREFETCH_THREADS);
    for part in 0..parts {
        let env = lean_obj::Shared::new(env.clone());
        let _ = std::thread::Builder::new()
            .name("slean-repl-prefetch".into())
            .stack_size(256 << 20)
            .spawn(move || slean_lean::env::lazy_import::force_all(env.get(), part, parts));
    }
}

/// The threads [`prefetch_lazy_states`] uses at most.
const PREFETCH_THREADS: usize = 8;

/// Headers imported before, by their text, each with the environment its import gave (spec 034
/// FR6): a request on no environment whose header was imported without a message gets that
/// environment instead of a new import, with a fresh map of realized constants
/// (`fresh_realizations`), the one mutable part a new import makes. The rest is what importing
/// the same modules again would build: the oleans cannot change during a session, and each
/// module's initializers run once a process (`interpretedModInits`) either way.
/// `SLEAN_OFF=repl-header-cache` imports every time.
static HEADER_CACHE: std::sync::Mutex<
    Vec<(
        String,
        lean_obj::Shared<lean_types::lean::environment::LeanEnvironment>,
    )>,
> = std::sync::Mutex::new(Vec::new());

/// How many headers the cache keeps (the oldest goes first).
const HEADER_CACHE_SIZE: usize = 8;

fn header_cache_enabled() -> bool {
    !slean_config::off("repl-header-cache")
}

fn header_cache_get(text: &str) -> Option<lean_types::lean::environment::LeanEnvironment> {
    if !header_cache_enabled() {
        return None;
    }
    let env = HEADER_CACHE
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .iter()
        .find(|(t, _)| t == text)?
        .1
        .get()
        .clone();
    Some(fresh_realizations(env))
}

fn header_cache_put(text: String, env: &lean_types::lean::environment::LeanEnvironment) {
    if !header_cache_enabled() {
        return;
    }
    let mut cache = HEADER_CACHE.lock().unwrap_or_else(|e| e.into_inner());
    if cache.iter().any(|(t, _)| *t == text) {
        return;
    }
    if cache.len() >= HEADER_CACHE_SIZE {
        cache.remove(0);
    }
    cache.push((text, lean_obj::Shared::new(env.clone())));
}

/// `env` as a new import leaves it: its import realization context with a new, empty map of
/// realized constants (`finalizeImport` makes one per import; Lean/Environment.lean), so that no
/// constant one request realized is reused by another.
fn fresh_realizations(
    env: lean_types::lean::environment::LeanEnvironment,
) -> lean_types::lean::environment::LeanEnvironment {
    use lean_types::lean::environment::{
        LeanEnvironmentApi as _, RealizationContext, RealizationContextApi as _,
    };
    let Some(ctx) = env.import_realization_ctx_q().get().cloned() else {
        return env;
    };
    let map = lean_calls::init::system::st::prim_mk_ref::<lean_obj::Obj, _>(
        <lean_types::lean_std::data::tree_map::basic::TreeMap<
            lean_types::init::prelude::Name,
            lean_obj::Obj,
        > as lean_containers::TreeMapExt<lean_types::init::prelude::Name, lean_obj::Obj>>::empty(
        ),
    );
    let ctx = RealizationContext::mk(ctx.env().clone(), ctx.opts().clone(), map.into_obj());
    env.with_import_realization_ctx_q(lean_types::Option::some(ctx))
}

/// spec 034 FR6: the state a request's environment records, without what no later request reads.
/// `doElab` (Lean/Language/Lean.lean) resets a command's messages, trace state, snapshot tasks and
/// code-quality tasks, and its info trees, before elaborating it; the info state's assignments
/// (holes in info trees, and those async elaboration fills) name the command's own metavariables,
/// which no later command creates again; and `pickleTo` writes none of them. Kept, each recorded
/// environment held its command's elaboration (its info trees, the metavariable contexts its
/// messages show) for as long as the session lives.
fn recorded(st: CommandState) -> CommandState {
    use lean_containers::persistent_array::PersistentArrayExt as _;
    use lean_containers::{PersistentHashMapExt as _, TreeSetExt as _};
    use lean_types::lean::data::persistent_array::PersistentArray;
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::message::{MessageLog, MessageLogApi as _};
    let info = st
        .info_state()
        .clone()
        .with_trees(PersistentArray::empty())
        .with_assignment(PersistentHashMap::empty())
        .with_lazy_assignment(PersistentHashMap::empty());
    let messages = MessageLog::mk(
        PersistentArray::empty(),
        PersistentArray::empty(),
        lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
    );
    let st = st
        .with_messages(messages)
        .with_info_state(info)
        .with_snapshot_tasks(LArray::new());
    slean_version::if_else_ge_4_35!({
        st.with_code_quality_entry_tasks(LArray::new())
    } else {
        st
    })
}
