//! `slean repl` (spec 034): the protocol of leanprover-community/repl (the reference REPL, at its
//! v4.36.0 commit), in Rust: JSON commands on stdin, separated by blank lines, and a JSON response
//! to each on stdout followed by a blank line; commands run on environment ids, `sorry`s come
//! back with their goals as proof states, tactics run on proof-state ids, and environments and
//! proof states pickle to files. Port of the REPL's `REPL/Main.lean` (Copyright (c) 2023 Scott
//! Morrison, Apache 2.0): the input loop, the commands' JSON decoding (the derived `FromJson`
//! instances, field by field, with their error messages) and the responses (printed with Lean's
//! own `Json.pretty`, so that they are byte-identical to the reference REPL's, spec 034 FR1).

#![forbid(unsafe_code)]

mod cheat;
mod command;
mod ext;
mod infotree;
mod infotree_json;
mod pickle;
mod pipeline;
mod serve;
mod share;
mod snapshots;
mod supervise;
mod tactic;

use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Except, ExceptView};
use lean_types::lean::data::json::basic::{Json, JsonApi, JsonView};
use lean_types::prelude::*;
use std::io::{BufRead, Write};

/// The command-mode options (`REPL.CommandOptions`).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct CommandOptions {
    pub all_tactics: Option<bool>,
    pub root_goals: Option<bool>,
    pub infotree: Option<String>,
}

/// The commands the reference REPL accepts (`Input`), in the order `parse` tries them.
#[derive(Clone)]
pub enum Input {
    ProofStep {
        proof_state: Nat,
        tactic: String,
    },
    PickleEnvironment {
        env: Nat,
        pickle_to: String,
    },
    UnpickleEnvironment {
        unpickle_env_from: String,
    },
    PickleProofState {
        proof_state: Nat,
        pickle_to: String,
    },
    UnpickleProofState {
        unpickle_proof_state_from: String,
        env: Option<Nat>,
    },
    Command {
        opts: CommandOptions,
        env: Option<Nat>,
        cmd: String,
    },
    File {
        opts: CommandOptions,
        env: Option<Nat>,
        path: String,
    },
    /// spec 034 FR7: tactics run from one proof state (`slean.tactics`).
    TacticBatch {
        proof_state: Nat,
        tactics: Vec<String>,
        limit_ms: Option<u64>,
    },
    /// spec 034 FR9: a tactic request with a time limit (`slean.timeoutMs`).
    LimitedProofStep {
        proof_state: Nat,
        tactic: String,
        limit_ms: u64,
    },
    /// spec 034 FR8: commands checked together (`slean.commands`), each item a `REPL.Command`.
    CommandBatch {
        items: Vec<Json>,
        limit_ms: Option<u64>,
        cheat: bool,
    },
    /// spec 034 FR9, FR10: a command with a time limit (`slean.timeoutMs`) or the cheat check
    /// (`slean.cheatCheck`).
    ExtCommand {
        opts: CommandOptions,
        env: Option<Nat>,
        cmd: String,
        limit_ms: Option<u64>,
        cheat: bool,
    },
    /// A request whose `slean` object is not one `slean repl` understands.
    ExtError(String),
}

/// An error ending the session the way the reference REPL's does: `uncaught exception: <msg>`
/// on stderr, exit code 1.
#[derive(Debug, PartialEq)]
pub struct Uncaught(pub String);

/// One field of a derived `FromJson` structure: `getObjValAs? j α "field"`, its error prefixed
/// with `<structure>.<field>: `.
struct Fields<'a> {
    j: &'a Json,
    structure: &'static str,
}

impl Fields<'_> {
    fn val(&self, field: &str) -> Json {
        slean_lean::data::data::json::get_obj_val_d(self.j.clone(), &LString::new(field))
    }

    fn err(&self, field: &str, e: &LString) -> String {
        format!("{}.{field}: {}", self.structure, e.as_str())
    }

    fn string(&self, field: &str) -> Result<String, String> {
        except(slean_lean::data::data::json::get_str_q(self.val(field)))
            .map(|s| s.as_str().to_string())
            .map_err(|e| self.err(field, &e))
    }

    fn nat(&self, field: &str) -> Result<Nat, String> {
        except(slean_lean::data::data::json::get_nat_q(self.val(field)))
            .map_err(|e| self.err(field, &e))
    }

    /// `Option α`'s `FromJson`: `null` (or a missing field) is `none`.
    fn opt<T>(
        &self,
        field: &str,
        f: impl Fn(&Self, &str) -> Result<T, String>,
    ) -> Result<Option<T>, String> {
        let v = self.val(field);
        if matches!(v.view(), JsonView::Null) {
            Ok(None)
        } else {
            f(self, field).map(Some)
        }
    }

    fn bool(&self, field: &str) -> Result<bool, String> {
        except(slean_lean::data::data::json::get_bool_q(&self.val(field)))
            .map(|b| b.get())
            .map_err(|e| self.err(field, &e))
    }

    fn options(&self) -> Result<CommandOptions, String> {
        Ok(CommandOptions {
            all_tactics: self.opt("allTactics", Self::bool)?,
            root_goals: self.opt("rootGoals", Self::bool)?,
            infotree: self.opt("infotree", Self::string)?,
        })
    }
}

fn except<T: Value>(r: Except<LString, T>) -> Result<T, LString> {
    match r.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.clone()),
        _ => unreachable!("Except has two constructors"),
    }
}

/// `parse query` (REPL/Main.lean): the JSON, then each command's decoder in the reference
/// REPL's order; the last decoder's error when none applies.
pub fn parse(query: &str) -> Result<Input, Uncaught> {
    let j = match except(slean_lean::data::data::json_parse::parse(LString::new(
        query,
    ))) {
        Ok(j) => j,
        Err(e) => {
            return Err(Uncaught(error_json(&format!(
                "Could not parse JSON:\n{}",
                e.as_str()
            ))));
        }
    };
    // The extensions first (spec 034 FR4): a request with a `slean` object is not a reference
    // request.
    let mut limit: Option<u64> = None;
    let mut cheat = false;
    match ext::parse_ext(&j) {
        Err(e) => return Ok(Input::ExtError(e)),
        Ok(Some(e)) => {
            limit = e.timeout_ms;
            cheat = e.cheat_check;
            if e.tactics.is_some() && e.commands.is_some() {
                return Ok(Input::ExtError(
                    "slean: a request is one batch, of `tactics` or of `commands`".into(),
                ));
            }
            if let Some(items) = e.commands {
                return Ok(Input::CommandBatch {
                    items,
                    limit_ms: e.timeout_ms,
                    cheat: e.cheat_check,
                });
            }
            if let Some(tactics) = e.tactics {
                if e.cheat_check {
                    return Ok(Input::ExtError(
                        "slean: `cheatCheck` applies to commands and command batches".into(),
                    ));
                }
                let s = Fields {
                    j: &j,
                    structure: "slean tactic batch",
                };
                return Ok(match s.nat("proofState") {
                    Ok(proof_state) => Input::TacticBatch {
                        proof_state,
                        tactics,
                        limit_ms: e.timeout_ms,
                    },
                    Err(_) => Input::ExtError(
                        "slean: a tactic batch needs `proofState`, a natural number".into(),
                    ),
                });
            }
        }
        Ok(None) => {}
    }
    let f = |structure| Fields { j: &j, structure };
    let proof_step = || -> Result<Input, String> {
        let s = f("REPL.ProofStep");
        Ok(Input::ProofStep {
            proof_state: s.nat("proofState")?,
            tactic: s.string("tactic")?,
        })
    };
    let pickle_env = || -> Result<Input, String> {
        let s = f("REPL.PickleEnvironment");
        Ok(Input::PickleEnvironment {
            env: s.nat("env")?,
            pickle_to: s.string("pickleTo")?,
        })
    };
    let unpickle_env = || -> Result<Input, String> {
        let s = f("REPL.UnpickleEnvironment");
        Ok(Input::UnpickleEnvironment {
            unpickle_env_from: s.string("unpickleEnvFrom")?,
        })
    };
    let pickle_proof = || -> Result<Input, String> {
        let s = f("REPL.PickleProofState");
        Ok(Input::PickleProofState {
            proof_state: s.nat("proofState")?,
            pickle_to: s.string("pickleTo")?,
        })
    };
    let unpickle_proof = || -> Result<Input, String> {
        let s = f("REPL.UnpickleProofState");
        Ok(Input::UnpickleProofState {
            unpickle_proof_state_from: s.string("unpickleProofStateFrom")?,
            env: s.opt("env", Fields::nat)?,
        })
    };
    let command = || -> Result<Input, String> {
        let s = f("REPL.Command");
        let opts = s.options()?;
        Ok(Input::Command {
            opts,
            env: s.opt("env", Fields::nat)?,
            cmd: s.string("cmd")?,
        })
    };
    let file = || -> Result<Input, String> {
        let s = f("REPL.File");
        let opts = s.options()?;
        Ok(Input::File {
            opts,
            env: s.opt("env", Fields::nat)?,
            path: s.string("path")?,
        })
    };
    let decoders: [&dyn Fn() -> Result<Input, String>; 7] = [
        &proof_step,
        &pickle_env,
        &unpickle_env,
        &pickle_proof,
        &unpickle_proof,
        &command,
        &file,
    ];
    let mut last = String::new();
    for d in decoders {
        match d() {
            Ok(i) => {
                return Ok(match (limit, cheat, i) {
                    (None, false, i) => i,
                    (limit_ms, cheat, Input::Command { opts, env, cmd }) => Input::ExtCommand {
                        opts,
                        env,
                        cmd,
                        limit_ms,
                        cheat,
                    },
                    (
                        Some(limit_ms),
                        false,
                        Input::ProofStep {
                            proof_state,
                            tactic,
                        },
                    ) => Input::LimitedProofStep {
                        proof_state,
                        tactic,
                        limit_ms,
                    },
                    _ => Input::ExtError(
                        "slean: `timeoutMs` applies to commands, tactics and their batches, \
                         `cheatCheck` to commands and command batches"
                            .into(),
                    ),
                });
            }
            Err(e) => last = e,
        }
    }
    Err(Uncaught(error_json(&format!(
        "Could not parse as a valid JSON command:\n{last}"
    ))))
}

/// A JSON string.
pub fn jstr(s: &str) -> Json {
    Json::str(LString::new(s))
}

/// A JSON natural number.
pub fn jnat(n: &Nat) -> Json {
    Json::num(slean_lean::data::data::json::from_nat(n.clone()))
}

/// `Json.mkObj` of the fields, in order.
pub fn mk_obj(fields: Vec<(&str, Json)>) -> Json {
    let list = lean_types::List::from_vec(
        fields
            .into_iter()
            .map(|(k, v)| lean_types::Prod::new(LString::new(k), v))
            .collect(),
    );
    slean_lean::data::data::json::mk_obj(&list)
}

/// `toString (toJson (⟨msg⟩ : Error))`: `{"message": msg}`, as `Json.pretty` prints it.
pub fn error_json(msg: &str) -> String {
    pretty(&mk_obj(vec![("message", jstr(msg))]))
}

/// `toString j`: `Json.pretty j` (line width 80).
pub fn pretty(j: &Json) -> String {
    slean_lean::data::data::json::pretty(j.clone(), &Nat::small(80))
        .as_str()
        .to_string()
}

/// `getLines` (REPL/Main.lean): lines up to a blank one (whitespace only), each but the blank
/// one with its trailing whitespace trimmed; a blank first line is returned as it is, and the
/// end of the input gives `""`.
pub fn get_lines(r: &mut impl BufRead) -> std::io::Result<String> {
    let (lines, end) = get_lines_parts(r)?;
    Ok(lines + &end)
}

/// `getLines` in two parts: the trimmed lines joined, and the line that ended them (blank, or
/// `""` at the end of the input).
pub fn get_lines_parts(r: &mut impl BufRead) -> std::io::Result<(String, String)> {
    let mut out = String::new();
    loop {
        let mut line = String::new();
        r.read_line(&mut line)?;
        if line.trim_matches(is_ascii_ws).is_empty() {
            return Ok((out, line));
        }
        out.push_str(line.trim_end_matches(is_ascii_ws));
    }
}

/// Lean's `Char.isWhitespace` for `trimAscii`: space, tab, line feed, carriage return.
pub(crate) fn is_ascii_ws(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\n' | '\r')
}

/// The REPL's state: environments after commands, and proof states.
#[derive(Default)]
pub struct State {
    pub cmd_states: Vec<command::CommandSnapshot>,
    pub proof_states: Vec<snapshots::ProofSnapshot>,
}

/// The index `n` when it names an element of a table of `len`.
pub(crate) fn index(n: &Nat, len: usize) -> Option<usize> {
    n.to_u64()
        .and_then(|n| usize::try_from(n).ok())
        .filter(|&n| n < len)
}

/// Runs one parsed input: its JSON response, or an uncaught error ending the session. Each
/// command checks what the reference REPL's does, in its order (`runCommand`, `processFile`,
/// `runProofStep`, `pickleCommandSnapshot`, `unpickleCommandSnapshot`, `pickleProofSnapshot`,
/// `unpickleProofSnapshot`), down to the capital `S` of `pickleProofSnapshot`'s unknown state.
pub fn run_input(state: &mut State, input: Input) -> Result<Json, Uncaught> {
    let unknown_env = |state: &State, env: &Option<Nat>| {
        env.as_ref()
            .is_some_and(|e| index(e, state.cmd_states.len()).is_none())
    };
    match input {
        Input::TacticBatch {
            proof_state,
            tactics,
            limit_ms,
        } => match index(&proof_state, state.proof_states.len()) {
            None => Ok(error_value("Unknown proof state.")),
            Some(i) => Ok(ext::run_tactic_batch(state, i, &tactics, limit_ms)),
        },
        Input::LimitedProofStep {
            proof_state,
            tactic,
            limit_ms,
        } => match index(&proof_state, state.proof_states.len()) {
            None => Ok(error_value("Unknown proof state.")),
            Some(i) => Ok(
                ext::tactic_batch_results(state, i, &[tactic], Some(limit_ms))
                    .pop()
                    .expect("one result"),
            ),
        },
        Input::ExtError(e) => Ok(error_value(&e)),
        Input::CommandBatch {
            items,
            limit_ms,
            cheat,
        } => Ok(ext::run_command_batch(state, &items, limit_ms, cheat)),
        Input::ExtCommand {
            opts,
            env,
            cmd,
            limit_ms,
            cheat,
        } => {
            if unknown_env(state, &env) {
                return Ok(error_value("Unknown environment."));
            }
            match limit_ms {
                // Without a time limit, on this thread as a reference command.
                None => command::run_command_with(state, &opts, env, &cmd, cheat),
                Some(ms) => Ok(ext::command_batch_results(
                    state,
                    vec![Ok((opts, env, cmd))],
                    Some(ms),
                    cheat,
                )
                .pop()
                .expect("one result")),
            }
        }
        Input::Command { opts, env, cmd } => {
            if unknown_env(state, &env) {
                return Ok(error_value("Unknown environment."));
            }
            run_command(state, &opts, env, &cmd)
        }
        Input::File { opts, env, path } => {
            // `processFile`: the file is read before the environment is looked up.
            let at = client_path(&path);
            let file = lean_types::init::system::file_path::FilePath::mk(LString::new(&at));
            let cmd = match slean_init::system::init::system::io::read_file(&file) {
                Ok(s) => s.as_str().to_string(),
                Err(e) => {
                    let msg = slean_init::system::init::system::io_error::to_string(e);
                    return Ok(error_value(&msg.as_str().replace(&at, &path)));
                }
            };
            if unknown_env(state, &env) {
                return Ok(error_value("Unknown environment."));
            }
            run_command(state, &opts, env, &cmd)
        }
        Input::ProofStep {
            proof_state,
            tactic,
        } => match index(&proof_state, state.proof_states.len()) {
            None => Ok(error_value("Unknown proof state.")),
            Some(i) => tactic::run_proof_step(state, i, &tactic),
        },
        Input::PickleEnvironment { env, pickle_to } => {
            if index(&env, state.cmd_states.len()).is_none() {
                return Ok(error_value("Unknown environment."));
            }
            let at = client_path(&pickle_to);
            pickle::pickle_command(&state.cmd_states[i_env(&env, state)], &at)
                .map_err(|e| client_uncaught(e, &at, &pickle_to))?;
            Ok(mk_obj(vec![("env", jnat(&env))]))
        }
        Input::UnpickleEnvironment { unpickle_env_from } => {
            let at = client_path(&unpickle_env_from);
            let s = pickle::unpickle_command(&at)
                .map_err(|e| client_uncaught(e, &at, &unpickle_env_from))?;
            let id = state.cmd_states.len();
            state.cmd_states.push(s);
            Ok(mk_obj(vec![("env", jnat(&Nat::small(id)))]))
        }
        Input::PickleProofState {
            proof_state,
            pickle_to,
        } => {
            if index(&proof_state, state.proof_states.len()).is_none() {
                return Ok(error_value("Unknown proof State."));
            }
            let i = index(&proof_state, state.proof_states.len()).expect("known");
            let p = state.proof_states[i].clone();
            let at = client_path(&pickle_to);
            pickle::pickle_proof(&p, &at).map_err(|e| client_uncaught(e, &at, &pickle_to))?;
            tactic::create_proof_step_response(state, p, None)
        }
        Input::UnpickleProofState {
            unpickle_proof_state_from,
            env,
        } => {
            if unknown_env(state, &env) {
                return Ok(error_value("Unknown environment."));
            }
            let cmd = env
                .as_ref()
                .map(|e| state.cmd_states[i_env(e, state)].clone());
            let at = client_path(&unpickle_proof_state_from);
            let p = pickle::unpickle_proof(&at, cmd.as_ref())
                .map_err(|e| client_uncaught(e, &at, &unpickle_proof_state_from))?;
            tactic::create_proof_step_response(state, p, None)
        }
    }
}

/// `runCommand` once the environment is known to exist.
fn run_command(
    state: &mut State,
    opts: &CommandOptions,
    env: Option<Nat>,
    cmd: &str,
) -> Result<Json, Uncaught> {
    command::run_command(state, opts, env, cmd)
}

/// `{"message": msg}` as a JSON value.
pub fn error_value(msg: &str) -> Json {
    mk_obj(vec![("message", jstr(msg))])
}

/// `slean repl`: Lean's runtime initialized as `lean`'s is, then the reference REPL's `main`.
pub fn main(args: &[String]) -> i32 {
    // spec 011 FR32: a session imports a header per request on no environment; the server, every
    // session's (the same files read once, and a kept import extended in memory).
    slean_olean_abi::reader::share_regions();
    // spec 011 FR32: a session's scope is the session, as in the reference REPL's single process:
    // what its earlier commands' imports registered stays seen by its later environments. A
    // worker serves one session; a server, the sessions of one header (the clients' `--serve`
    // sockets are one per header: supervise.rs), each moving to a worker of its own on another.
    slean_lean::env::environment::set_process_scope();
    // spec 034 FR6: one process serving many clients' sessions.
    if let Some(i) = args.iter().position(|a| a == "--serve") {
        let Some(path) = args.get(i + 1) else {
            eprintln!("usage: slean repl --serve SOCKET");
            return 2;
        };
        let _ = SERVE_PATH.set(std::path::PathBuf::from(path));
        slean_frontend::set_up();
        read_proof_cache();
        crate::aot::load_from_env();
        slean_olean_abi::externs::set_module_read_hook(crate::aot::note_import);
        let cargs = vec![std::ffi::CString::new("slean").expect("no NUL")];
        return lean_obj::lean_main::run_lean_main_with_args(
            cargs,
            crate::verify_batch::init,
            serve_main,
        );
    }
    // spec 034 FR11: the requests are checked in a worker process (`--worker`) behind a process
    // that runs no Lean code, so that an isolated request can crash its checker.
    if !args.iter().any(|a| a == "--worker") {
        return supervise::main(args);
    }
    slean_frontend::set_up();
    read_proof_cache();
    // Native code of the packages, as the frontend loads it (spec 015 FR4).
    crate::aot::load_from_env();
    slean_olean_abi::externs::set_module_read_hook(crate::aot::note_import);
    let cargs = vec![std::ffi::CString::new("slean").expect("no NUL")];
    lean_obj::lean_main::run_lean_main_with_args(cargs, crate::verify_batch::init, repl_main)
}

/// spec 017 FR48: the REPL reads the proof-term cache (a theorem whose entry the kernel accepts is not
/// elaborated; nothing is written).
fn read_proof_cache() {
    slean_lean::elab::proof_cache::set_read_only();
}

/// The reference REPL's `main`: `initSearchPath (← Lean.findSysroot)`, then the loop. An
/// uncaught error is an `IO.userError`, which the runtime reports as `uncaught exception: …`
/// with exit code 1, as for the reference REPL.
fn repl_main(_args: Obj) -> Result<Obj, Obj> {
    let sysroot = sysroot().map_err(|e| {
        slean_init::system::init::system::io_error::user_error(LString::new(&e)).into_obj()
    })?;
    slean_lean::data::util::path::init_search_path(sysroot, lean_types::List::nil())
        .map_err(|e| e.into_obj())?;
    let mut state = State::default();
    // spec 034 FR6: requests read ahead, independent ones checked in parallel.
    match pipeline::repl_loop(&mut state) {
        Ok(()) if ext::abandoned() => {
            // A computation stopped at its time limit that never stopped is still running; the
            // runtime would wait for it at exit (spec 034 FR9).
            let _ = std::io::stdout().flush();
            std::process::exit(0)
        }
        Ok(()) => Ok(Obj::boxed(0)),
        Err(Uncaught(msg)) => {
            let _ = std::io::stdout().flush();
            if ext::abandoned() {
                // As the runtime reports it, without waiting for the abandoned computations.
                eprintln!("uncaught exception: {msg}");
                std::process::exit(1)
            }
            Err(
                slean_init::system::init::system::io_error::user_error(LString::new(&msg))
                    .into_obj(),
            )
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 034 FR1: queries run to a blank line, trailing whitespace trimmed; a blank first line
    /// is a query of its own; the end of the input is the empty query.
    #[test]
    fn repl_get_lines_reads_queries_as_the_reference() {
        let mut r = std::io::Cursor::new("{\"cmd\":\n  \"x\"  \n\n\n");
        assert_eq!(get_lines(&mut r).unwrap(), "{\"cmd\":  \"x\"\n");
        assert_eq!(get_lines(&mut r).unwrap(), "\n");
        assert_eq!(get_lines(&mut r).unwrap(), "");
        let mut r = std::io::Cursor::new("a\r\n\r\nb");
        assert_eq!(get_lines(&mut r).unwrap(), "a\r\n");
        assert_eq!(get_lines(&mut r).unwrap(), "b");
    }
}

/// The index of an environment id known to exist.
fn i_env(env: &Nat, state: &State) -> usize {
    index(env, state.cmd_states.len()).expect("a known environment")
}

/// An `IO` error escaping a command, as the session's uncaught error.
pub(crate) fn io_uncaught(e: lean_types::init::system::io_error::Error) -> Uncaught {
    Uncaught(
        slean_init::system::init::system::io_error::to_string(e)
            .as_str()
            .to_string(),
    )
}

/// `Lean.findSysroot` as `slean repl` answers it: `LEAN_SYSROOT` when set, else the prefix
/// `lean --print-prefix` prints for this binary (the directory above its `bin`), computed here
/// instead of spawning that process, which the reference REPL does before every command
/// (spec 034 FR6: 30 chained commands retired 12.6 G instructions with the spawns, 11 G of them
/// in the spawned processes).
pub(crate) fn sysroot() -> Result<lean_types::init::system::file_path::FilePath, String> {
    use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
    if let Some(root) = std::env::var_os("LEAN_SYSROOT") {
        return Ok(FilePath::mk(LString::new(&root.to_string_lossy())));
    }
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let prefix = exe
        .parent()
        .and_then(|bin| bin.parent())
        .ok_or_else(|| format!("{}: no prefix above its directory", exe.display()))?;
    Ok(FilePath::mk(LString::new(&prefix.to_string_lossy())))
}

/// A JSON object as a `REPL.Command` (its derived `FromJson`): options, environment, command.
pub(crate) fn decode_command(j: &Json) -> Result<(CommandOptions, Option<Nat>, String), String> {
    let s = Fields {
        j,
        structure: "REPL.Command",
    };
    let opts = s.options()?;
    Ok((opts, s.opt("env", Fields::nat)?, s.string("cmd")?))
}

/// The socket of `slean repl --serve`.
static SERVE_PATH: slean_base::sync::OnceLock<std::path::PathBuf> =
    slean_base::sync::OnceLock::new();

/// `slean repl --serve SOCKET`'s `main`: the search path, then the sessions (spec 034 FR6).
fn serve_main(_args: Obj) -> Result<Obj, Obj> {
    let sysroot = sysroot().map_err(|e| {
        slean_init::system::init::system::io_error::user_error(LString::new(&e)).into_obj()
    })?;
    slean_lean::data::util::path::init_search_path(sysroot, lean_types::List::nil())
        .map_err(|e| e.into_obj())?;
    let path = SERVE_PATH.get().cloned().unwrap_or_default();
    match serve::serve(&path) {
        Ok(()) => Ok(Obj::boxed(0)),
        Err(Uncaught(msg)) => Err(slean_init::system::init::system::io_error::user_error(
            LString::new(&msg),
        )
        .into_obj()),
    }
}

thread_local! {
    /// The directory of a shared server session's client (`slean repl --serve`), against which
    /// the files its requests name are found; none for a session of the process's own.
    static CLIENT_DIR: std::cell::RefCell<Option<std::path::PathBuf>> =
        const { std::cell::RefCell::new(None) };
}

/// Sets this thread's session's client directory (repl/serve.rs).
pub(crate) fn set_client_dir(dir: Option<std::path::PathBuf>) {
    CLIENT_DIR.with(|d| *d.borrow_mut() = dir);
}

/// A file a request names, as its client means it: a relative one against the client's
/// directory in a shared server session (spec 034 FR6), else as it is.
fn client_path(p: &str) -> String {
    CLIENT_DIR.with(|d| match d.borrow().as_ref() {
        Some(dir) if std::path::Path::new(p).is_relative() => dir.join(p).display().to_string(),
        _ => p.to_string(),
    })
}

/// An IO error about the file `at` as an uncaught exception, naming the file as the request did.
fn client_uncaught(
    e: lean_types::init::system::io_error::Error,
    at: &str,
    named: &str,
) -> Uncaught {
    let Uncaught(m) = io_uncaught(e);
    Uncaught(if at == named { m } else { m.replace(at, named) })
}
