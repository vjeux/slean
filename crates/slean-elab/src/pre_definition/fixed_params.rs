//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/FixedParams.lean` (Copyright Lean FRO,
//! LLC, Apache 2.0): the fixed-parameter analysis' bookkeeping (`FixedParams.Info`) and
//! `FixedParamPerm` queries. The `MetaM` analysis and telescopes, `Info.format`, `pickFixed`,
//! `buildArgs` (with their assertions) and `FixedParamPerms` stay compiled.

use lean_obj::{LArray, Nat, Obj};
use lean_types::lean::elab::pre_definition::fixed_params::{Info, InfoApi};
use lean_types::{Option as LOption, OptionApi};

/// `graph[callee][arg]`: `None` when varying, else the caller parameter each function passes.
type Graph = Vec<Vec<Option<Vec<Option<u64>>>>>;

fn nat(n: &Nat) -> u64 {
    n.to_u64().expect("a parameter index")
}

fn graph_of(info: &Info) -> Graph {
    info.graph()
        .iter()
        .map(|params| {
            params
                .iter()
                .map(|p| {
                    p.get()
                        .map(|callers| callers.iter().map(|c| c.get().map(nat)).collect())
                })
                .collect()
        })
        .collect()
}

fn graph_to(g: &Graph) -> LArray<LArray<LOption<LArray<LOption<Nat>>>>> {
    LArray::from_vec(
        g.iter()
            .map(|params| {
                LArray::from_vec(
                    params
                        .iter()
                        .map(|p| {
                            LOption::from_option(p.as_ref().map(|callers| {
                                LArray::from_vec(
                                    callers
                                        .iter()
                                        .map(|c| LOption::from_option(c.map(Nat::from_u64)))
                                        .collect(),
                                )
                            }))
                        })
                        .collect(),
                )
            })
            .collect(),
    )
}

/// The analysis state in Rust: the graph and the parameters' reverse dependencies.
struct State {
    graph: Graph,
    rev_deps: Vec<Vec<Vec<u64>>>,
}

impl State {
    fn of(info: &Info) -> State {
        State {
            graph: graph_of(info),
            rev_deps: info
                .rev_deps()
                .iter()
                .map(|f| f.iter().map(|p| p.iter().map(nat).collect()).collect())
                .collect(),
        }
    }

    fn into_info(self, info: Info) -> Info {
        info.with_graph(graph_to(&self.graph))
    }

    /// `graph[f]![p]!`.
    fn entry(&self, f: u64, p: u64) -> Option<&Vec<Option<u64>>> {
        self.graph
            .get(f as usize)
            .and_then(|ps| ps.get(p as usize))
            .and_then(|e| e.as_ref())
    }

    fn may_be_fixed(&self, f: u64, p: u64) -> bool {
        self.entry(f, p).is_some()
    }

    fn get_caller_param(&self, callee: u64, arg: u64, caller: u64) -> Option<u64> {
        self.entry(callee, arg)
            .and_then(|callers| callers.get(caller as usize).copied().flatten())
    }

    fn set_varying(&mut self, f: u64, p: u64) {
        if !self.may_be_fixed(f, p) {
            return;
        }
        self.graph[f as usize][p as usize] = None;
        for other_f in 0..self.graph.len() as u64 {
            for other_p in 0..self.graph[other_f as usize].len() as u64 {
                if let Some(info) = self.entry(other_f, other_p) {
                    if info.get(f as usize).copied().flatten() == Some(p) {
                        self.set_varying(other_f, other_p);
                    }
                }
            }
        }
        let deps = self.rev_deps[f as usize][p as usize].clone();
        for dep in deps {
            self.set_varying(f, dep);
        }
    }

    fn set_caller_param(&mut self, callee: u64, arg: u64, caller: u64, param: u64) {
        if !self.may_be_fixed(callee, arg) {
            return;
        }
        if !self.may_be_fixed(caller, param) {
            self.set_varying(callee, arg);
            return;
        }
        if let Some(param2) = self.get_caller_param(callee, arg, caller) {
            if param != param2 {
                self.set_varying(callee, arg);
            }
            return;
        }
        if let Some(callers) = self.graph[callee as usize][arg as usize].as_mut() {
            if let Some(slot) = callers.get_mut(caller as usize) {
                *slot = Some(param);
            }
        }
        if let Some(caller_info) = self.entry(caller, param).cloned() {
            for (other_f, other_p) in caller_info.iter().enumerate() {
                if let Some(other_p) = other_p {
                    self.set_caller_param(callee, arg, other_f as u64, *other_p);
                }
            }
        }
        for other_f in 0..self.graph.len() as u64 {
            for other_arg in 0..self.graph[other_f as usize].len() as u64 {
                let hit = self
                    .entry(other_f, other_arg)
                    .is_some_and(|args| args.get(callee as usize).copied().flatten() == Some(arg));
                if hit {
                    self.set_caller_param(other_f, other_arg, caller, param);
                }
            }
        }
    }
}

/// `Info.init revDeps`: every parameter plausibly fixed, no edges yet.
pub fn info_init(rev_deps: LArray<LArray<LArray<Nat>>>) -> Info {
    let n = rev_deps.len();
    let graph: Graph = rev_deps
        .iter()
        .map(|deps| vec![Some(vec![None; n]); deps.len()])
        .collect();
    Info::mk(graph_to(&graph), rev_deps)
}

/// `Info.addSelfCalls info`: each parameter related to itself.
pub fn info_add_self_calls(info: Info) -> Info {
    let mut s = State::of(&info);
    for (f, params) in s.graph.iter_mut().enumerate() {
        for (p, entry) in params.iter_mut().enumerate() {
            if let Some(callers) = entry
                && let Some(slot) = callers.get_mut(f)
            {
                *slot = Some(p as u64);
            }
        }
    }
    s.into_info(info)
}

/// `Info.mayBeFixed callerIdx paramIdx info`.
pub fn info_may_be_fixed(caller_idx: &Nat, param_idx: &Nat, info: &Info) -> bool {
    State::of(info).may_be_fixed(nat(caller_idx), nat(param_idx))
}

/// `Info.setVarying funIdx paramIdx info`: the parameter varying, propagated.
pub fn info_set_varying(fun_idx: &Nat, param_idx: Nat, info: Info) -> Info {
    let mut s = State::of(&info);
    s.set_varying(nat(fun_idx), nat(&param_idx));
    s.into_info(info)
}

/// `Info.getCallerParam? calleeIdx argIdx callerIdx info`.
pub fn info_get_caller_param_q(
    callee_idx: &Nat,
    arg_idx: &Nat,
    caller_idx: &Nat,
    info: &Info,
) -> LOption<Nat> {
    let s = State::of(info);
    LOption::from_option(
        s.get_caller_param(nat(callee_idx), nat(arg_idx), nat(caller_idx))
            .map(Nat::from_u64),
    )
}

/// `Info.setCallerParam calleeIdx argIdx callerIdx paramIdx info`: an observed edge, propagated.
pub fn info_set_caller_param(
    callee_idx: &Nat,
    arg_idx: Nat,
    caller_idx: &Nat,
    param_idx: Nat,
    info: Info,
) -> Info {
    let mut s = State::of(&info);
    s.set_caller_param(
        nat(callee_idx),
        nat(&arg_idx),
        nat(caller_idx),
        nat(&param_idx),
    );
    s.into_info(info)
}

/// `FixedParamPerm.numFixed perm`.
pub fn perm_num_fixed(perm: &LArray<LOption<Nat>>) -> Nat {
    Nat::from_u64(perm.iter().filter(|p| p.get().is_some()).count() as u64)
}

/// `FixedParamPerm.isFixed perm i`.
pub fn perm_is_fixed(perm: &LArray<LOption<Nat>>, i: &Nat) -> bool {
    i.to_u64()
        .and_then(|i| perm.get(i as usize))
        .is_some_and(|p| p.get().is_some())
}

/// `FixedParamPerm.pickVarying perm xs`: the arguments at varying positions (over- or
/// under-application allowed).
pub fn perm_pick_varying(perm: &LArray<LOption<Nat>>, xs: &LArray<Obj>) -> LArray<Obj> {
    LArray::from_vec(
        xs.iter()
            .enumerate()
            .filter(|(i, _)| perm.get(*i).is_none_or(|p| p.get().is_none()))
            .map(|(_, x)| x.clone())
            .collect(),
    )
}
