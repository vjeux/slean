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
) -> Result<(CommandState, Vec<LMessage>, Vec<InfoTree>), IoError> {
    let info = command_state.info_state().clone().with_enabled(true);
    let command_state = command_state.with_info_state(info);
    let s = slean_elab::frontend::io_process_commands(input_ctx, parser_state, command_state)?;
    use lean_types::lean::elab::frontend::StateApi as _;
    let s = s.command_state().clone();
    let messages = lean_calls::lean::message::to_array(s.messages())
        .iter()
        .cloned()
        .collect();
    let trees = lean_calls::lean::data::persistent_array::to_list(s.info_state().trees())
        .iter()
        .cloned()
        .collect();
    Ok((s, messages, trees))
}

/// `Lean.Elab.IO.processInput input cmdState? opts fileName?` (REPL/Frontend.lean), with the
/// default options and file name `<input>`: a new environment from the input's header when
/// there is no command state, else the commands on top of it.
pub fn process_input(input: &str, cmd_state: Option<&CommandState>) -> Result<Processed, IoError> {
    let sysroot = super::sysroot()
        .map_err(|e| lean_calls::init::system::io_error::user_error(LString::new(&e)))?;
    lean_calls::lean::util::path::init_search_path(sysroot, lean_types::List::nil())?;
    lean_calls::lean::importing_flag::enable_initializers_execution();
    let input_ctx = lean_calls::lean::parser::extension::mk_input_context(
        LString::new(input),
        LString::new("<input>"),
        true,
        PosRaw::mk(Nat::small(input.len())),
    );
    let opts = lean_calls::lean::data::options::EMPTY.get().clone();
    match cmd_state {
        None => {
            let r = lean_calls::lean::parser::module::parse_header(input_ctx.clone())?;
            let (header, parser_state, messages) = (
                r.fst().clone(),
                r.snd().fst().clone(),
                r.snd().snd().clone(),
            );
            let r = slean_elab::import::process_header(
                header,
                opts.clone(),
                messages,
                input_ctx.clone(),
                0,
                LArray::from_vec(vec![]),
                false,
                lean_types::init::prelude::Name::anonymous(),
            )?;
            let (env, messages) = (r.fst().clone(), r.snd().clone());
            let header_only = lean_calls::lean::elab::command::mk_state(env, messages, opts);
            let (after, messages, trees) =
                process_commands_with_info_trees(input_ctx, parser_state, header_only.clone())?;
            Ok(Processed {
                initial: header_only,
                after,
                messages,
                trees,
            })
        }
        Some(before) => {
            let parser_state = lean_types::lean::parser::module::ModuleParserState::default_value();
            let (after, messages, trees) =
                process_commands_with_info_trees(input_ctx, parser_state, before.clone())?;
            Ok(Processed {
                initial: before.clone(),
                after,
                messages,
                trees,
            })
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
    let data = lean_calls::lean::message::message_data_to_string(m.data().clone());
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

/// `runCommand` (REPL/Main.lean) once its environment is known to exist.
pub fn run_command(
    state: &mut State,
    opts: &CommandOptions,
    env: Option<Nat>,
    cmd: &str,
) -> Result<Json, Uncaught> {
    let snapshot = env
        .as_ref()
        .and_then(|e| super::index(e, state.cmd_states.len()))
        .map(|i| state.cmd_states[i].clone());
    let processed = match process_input(cmd, snapshot.as_ref().map(|s| &s.cmd_state)) {
        Ok(p) => p,
        Err(e) => {
            let msg = lean_calls::init::system::io_error::to_string(e);
            return Ok(error_value(msg.as_str()));
        }
    };
    let messages: Vec<Json> = processed.messages.iter().map(message_json).collect();
    let env = processed.initial.env().clone();
    let mut sorries = sorries_json(state, &processed.trees, Some(env.clone()), None)?;
    if opts.root_goals == Some(true) {
        sorries.extend(root_goals_sorries(
            state,
            &processed.trees,
            Some(env.clone()),
        )?);
    }
    let tactics = if opts.all_tactics == Some(true) {
        tactics_json(state, &processed.trees, Some(env.clone()))?
    } else {
        vec![]
    };
    let id = state.cmd_states.len();
    state.cmd_states.push(CommandSnapshot {
        cmd_state: processed.after,
        cmd_context: snapshot
            .map(|s| s.cmd_context)
            .unwrap_or_else(super::pickle::default_command_context),
    });
    let mut fields = vec![("env", jnat(&Nat::small(id)))];
    nonempty(&mut fields, "messages", messages);
    nonempty(&mut fields, "sorries", sorries);
    nonempty(&mut fields, "tactics", tactics);
    // After the environment is recorded, as in the reference (an export error ends the session).
    let json_trees = super::infotree_json::selected(&processed.trees, opts.infotree.as_deref());
    if !json_trees.is_empty() {
        let mut js = vec![];
        for t in &json_trees {
            js.push(super::infotree_json::to_json(t, None)?);
        }
        fields.push(("infotree", Json::arr(LArray::from_vec(js))));
    }
    Ok(mk_obj(fields))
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
                    let lctx = match lean_calls::lean::metavar_context::find_decl_q(cci.mctx(), &g)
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
                    lean_calls::init::system::io_error::to_string(e)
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

/// `sorries trees env? rootGoals?` (REPL/Main.lean): the `sorry`s' JSON, their proof states
/// recorded in order (those made before an error too, as in the reference).
pub fn sorries_json(
    state: &mut State,
    trees: &[InfoTree],
    env: Option<lean_types::lean::environment::LeanEnvironment>,
    root_goals: Option<Vec<lean_types::lean::expr::MVarId>>,
) -> Result<Vec<Json>, Uncaught> {
    let mut rec = vec![];
    let r = compute_sorries(&mut rec, trees, env, root_goals);
    let base = state.proof_states.len();
    state.proof_states.extend(rec);
    Ok(r?
        .into_iter()
        .map(|s| sorry_json(&s.goal, &s.pos, &s.end_pos, Some(base + s.local)))
        .collect())
}

fn io_uncaught(e: IoError) -> Uncaught {
    Uncaught(
        lean_calls::init::system::io_error::to_string(e)
            .as_str()
            .to_string(),
    )
}

/// `collectRootGoalsAsSorries trees env?` (REPL/Main.lean): each outermost tactic's goals as a
/// `sorry` at its start, with a proof state.
pub fn root_goals_sorries(
    state: &mut State,
    trees: &[InfoTree],
    env: Option<lean_types::lean::environment::LeanEnvironment>,
) -> Result<Vec<Json>, Uncaught> {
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
            let id = state.proof_states.len();
            state.proof_states.push(snapshot);
            out.push(sorry_json(
                goals.trim_matches(super::is_ascii_ws),
                &pos,
                &pos,
                Some(id),
            ));
        }
    }
    Ok(out)
}

/// `tactics trees env?` (REPL/Main.lean): each original substantive tactic with its goals, its
/// text, its range, a proof state and the constants its proof uses (the derived `ToJson`).
pub fn tactics_json(
    state: &mut State,
    trees: &[InfoTree],
    env: Option<lean_types::lean::environment::LeanEnvironment>,
) -> Result<Vec<Json>, Uncaught> {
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
            let id = state.proof_states.len();
            state.proof_states.push(snapshot);
            let used: Vec<Json> = ft
                .used_constants
                .iter()
                .map(|n| {
                    jstr(
                        lean_calls::init::data::to_string::name::to_string(n.clone(), true)
                            .as_str(),
                    )
                })
                .collect();
            out.push(mk_obj(vec![
                ("pos", pos_json(&ft.pos)),
                ("endPos", pos_json(&ft.end_pos)),
                ("goals", jstr(goals.trim_matches(super::is_ascii_ws))),
                ("tactic", jstr(&tactic)),
                ("proofState", jnat(&Nat::small(id))),
                ("usedConstants", Json::arr(LArray::from_vec(used))),
            ]));
        }
    }
    Ok(out)
}
