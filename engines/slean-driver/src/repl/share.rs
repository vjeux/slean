//! Moving `slean repl`'s computed outcomes between threads (spec 034 FR7, FR8): the outcome's
//! Lean values packed in one array, marked multi-threaded as a whole (`Shared`), and unpacked
//! on the thread that records them; the rest of the outcome is plain Rust data that names them by
//! index.

use super::Uncaught;
use super::command::{
    CommandData, CommandOutcome, CommandSnapshot, Header, PendingSorry, PendingTactic, Start,
};
use super::snapshots::ProofSnapshot;
use lean_obj::{LArray, Obj, Shared, Value};
use lean_types::lean::elab::command::{State as CommandState, StateApi as _};
use lean_types::lean::parser::{module::ModuleParserState, types::InputContext};
use slean_lean::env::environment::states_since;

/// The Lean values of an outcome, collected for packing.
#[derive(Default)]
pub struct Pack(Vec<Obj>);

impl Pack {
    /// Adds a value; its index.
    pub fn put<T: Value>(&mut self, v: T) -> usize {
        self.0.push(v.into_obj());
        self.0.len() - 1
    }

    /// The values marked for other threads.
    pub fn done(self) -> Shared<LArray<Obj>> {
        Shared::new(LArray::from_vec(self.0))
    }
}

/// Packed values, read back by index.
pub struct Unpack(Vec<Obj>);

impl Unpack {
    pub fn new(s: Shared<LArray<Obj>>) -> Self {
        Unpack(s.into_inner().iter().cloned().collect())
    }

    pub fn get<T: Value>(&self, i: usize) -> T {
        T::from_obj(self.0[i].clone())
    }
}

/// A proof state by index.
pub struct SnapIdx {
    core_state: usize,
    core_context: usize,
    meta_state: usize,
    meta_context: usize,
    term_state: usize,
    goals: Vec<usize>,
    root_goals: Vec<usize>,
}

pub fn pack_snapshot(p: &ProofSnapshot, pk: &mut Pack) -> SnapIdx {
    SnapIdx {
        core_state: pk.put(p.core_state.clone()),
        core_context: pk.put(p.core_context.clone()),
        meta_state: pk.put(p.meta_state.clone()),
        meta_context: pk.put(p.meta_context.clone()),
        term_state: pk.put(p.term_state.clone()),
        goals: p.goals.iter().map(|g| pk.put(g.clone())).collect(),
        root_goals: p.root_goals.iter().map(|g| pk.put(g.clone())).collect(),
    }
}

pub fn unpack_snapshot(i: &SnapIdx, u: &Unpack) -> ProofSnapshot {
    ProofSnapshot {
        core_state: u.get(i.core_state),
        core_context: u.get(i.core_context),
        meta_state: u.get(i.meta_state),
        meta_context: u.get(i.meta_context),
        term_state: u.get(i.term_state),
        goals: i.goals.iter().map(|&g| u.get(g)).collect(),
        root_goals: i.root_goals.iter().map(|&g| u.get(g)).collect(),
    }
}

/// An environment snapshot by index; and whether it's one with constants that the user wants no check of.
pub struct CmdSnapIdx(usize, usize, bool);

pub fn pack_cmd_snapshot(s: &CommandSnapshot, pk: &mut Pack) -> CmdSnapIdx {
    let (state, context) = (s.cmd_state.clone(), s.cmd_context.clone());
    CmdSnapIdx(pk.put(state), pk.put(context), s.unchecked)
}

pub fn unpack_cmd_snapshot(i: &CmdSnapIdx, u: &Unpack) -> CommandSnapshot {
    CommandSnapshot {
        cmd_state: u.get(i.0),
        cmd_context: u.get(i.1),
        unchecked: i.2,
    }
}

/// A command's outcome by index.
enum CmdMeta {
    Answer(usize),
    Data {
        rec: Vec<SnapIdx>,
        data: Result<DataMeta, String>,
    },
}

struct DataMeta {
    messages: Vec<usize>,
    sorries: Vec<(String, usize, usize, usize)>,
    tactics: Vec<(usize, usize, String, String, Vec<String>, usize)>,
    snapshot: CmdSnapIdx,
    infotree: Result<Option<Vec<usize>>, String>,
    cheat: Option<usize>,
}

/// A command's outcome, ready to cross threads.
pub struct SharedCommand {
    objs: Shared<LArray<Obj>>,
    meta: CmdMeta,
}

impl SharedCommand {
    pub fn new(o: CommandOutcome) -> Self {
        let mut pk = Pack::default();
        let meta = match o {
            CommandOutcome::Answer(j) => CmdMeta::Answer(pk.put(j)),
            CommandOutcome::Data { rec, data } => CmdMeta::Data {
                rec: rec.iter().map(|p| pack_snapshot(p, &mut pk)).collect(),
                data: match data {
                    Ok(d) => Ok(DataMeta {
                        messages: d.messages.into_iter().map(|m| pk.put(m)).collect(),
                        sorries: d
                            .sorries
                            .into_iter()
                            .map(|s| (s.goal, pk.put(s.pos), pk.put(s.end_pos), s.local))
                            .collect(),
                        tactics: d
                            .tactics
                            .into_iter()
                            .map(|t| {
                                (
                                    pk.put(t.pos),
                                    pk.put(t.end_pos),
                                    t.goals,
                                    t.tactic,
                                    t.used,
                                    t.local,
                                )
                            })
                            .collect(),
                        snapshot: pack_cmd_snapshot(&d.snapshot, &mut pk),
                        infotree: match d.infotree {
                            Ok(None) => Ok(None),
                            Ok(Some(js)) => Ok(Some(js.into_iter().map(|j| pk.put(j)).collect())),
                            Err(Uncaught(e)) => Err(e),
                        },
                        cheat: d.cheat.map(|c| pk.put(c)),
                    }),
                    Err(Uncaught(e)) => Err(e),
                },
            },
        };
        SharedCommand {
            objs: pk.done(),
            meta,
        }
    }

    pub fn get(self) -> CommandOutcome {
        let u = Unpack::new(self.objs);
        match self.meta {
            CmdMeta::Answer(i) => CommandOutcome::Answer(u.get(i)),
            CmdMeta::Data { rec, data } => CommandOutcome::Data {
                rec: rec.iter().map(|i| unpack_snapshot(i, &u)).collect(),
                data: match data {
                    Ok(d) => Ok(CommandData {
                        messages: d.messages.iter().map(|&i| u.get(i)).collect(),
                        sorries: d
                            .sorries
                            .into_iter()
                            .map(|(goal, pos, end_pos, local)| PendingSorry {
                                goal,
                                pos: u.get(pos),
                                end_pos: u.get(end_pos),
                                local,
                            })
                            .collect(),
                        tactics: d
                            .tactics
                            .into_iter()
                            .map(|(pos, end_pos, goals, tactic, used, local)| PendingTactic {
                                pos: u.get(pos),
                                end_pos: u.get(end_pos),
                                goals,
                                tactic,
                                used,
                                local,
                            })
                            .collect(),
                        snapshot: unpack_cmd_snapshot(&d.snapshot, &u),
                        infotree: match d.infotree {
                            Ok(None) => Ok(None),
                            Ok(Some(is)) => Ok(Some(is.iter().map(|&i| u.get(i)).collect())),
                            Err(e) => Err(Uncaught(e)),
                        },
                        cheat: d.cheat.map(|i| u.get(i)),
                    }),
                    Err(e) => Err(Uncaught(e)),
                },
            },
        }
    }
}

/// Where a command begins ([`Start`]), marked for other threads.
pub enum SharedStart {
    On(Shared<LArray<Obj>>, CmdSnapIdx),
    After(
        Shared<InputContext>,
        Shared<ModuleParserState>,
        Shared<CommandState>,
    ),
}

/// The same on one of them.
pub enum OwnStart {
    On(CommandSnapshot),
    After(Header),
}

impl SharedStart {
    pub fn on(s: &CommandSnapshot) -> Self {
        let mut pk = Pack::default();
        let idx = pack_cmd_snapshot(s, &mut pk);
        SharedStart::On(pk.done(), idx)
    }

    pub fn after(h: &Header) -> Self {
        SharedStart::After(
            Shared::new(h.input_ctx.clone()),
            Shared::new(h.parser_state.clone()),
            Shared::new(h.state.clone()),
        )
    }

    /// A header's environment with a state for every extension registered since its import (spec 034 FR17).
    pub fn filled(self) -> Result<Self, String> {
        let SharedStart::After(input_ctx, parser_state, state) = self else {
            return Ok(self);
        };
        let state = state.get().clone();
        let env = states_since(state.env().clone()).map_err(|e| super::io_uncaught(e).0)?;
        let state = Shared::new(state.with_env(env));
        Ok(SharedStart::After(input_ctx, parser_state, state))
    }

    pub fn get(&self) -> OwnStart {
        match self {
            SharedStart::On(objs, idx) => {
                OwnStart::On(unpack_cmd_snapshot(idx, &Unpack::new(objs.clone())))
            }
            SharedStart::After(input_ctx, parser_state, state) => OwnStart::After(Header {
                input_ctx: input_ctx.get().clone(),
                parser_state: parser_state.get().clone(),
                state: state.get().clone(),
            }),
        }
    }
}

impl OwnStart {
    pub fn at(&self) -> Start<'_> {
        match self {
            OwnStart::On(snapshot) => Start::On(snapshot),
            OwnStart::After(header) => Start::After(header),
        }
    }
}
