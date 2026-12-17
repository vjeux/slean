//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/FixedParams.lean` (Copyright Lean FRO,
//! LLC, Apache 2.0): the fixed-parameter analysis (`getFixedParamsInfo`, `getFixedParamPerms`),
//! its bookkeeping (`FixedParams.Info`) and the `FixedParamPerm(s)` operations, assertions with
//! Lean's panic messages. The `[MonadControlT MetaM n]`-generic `forallTelescope` stays compiled.
//! In the Meta crate (it was slean-elab's `pre_definition::fixed_params`, which re-exports it), below
//! every crate that calls it: slean-sym's WF and structural recursion, slean-tactic-meta's
//! functional induction (spec 016 FR58).

use crate::core::rt::names::name as name_of;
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
#[lean_obj::lean_export("Lean.Elab.FixedParams.Info.init")]
pub fn info_init(rev_deps: LArray<LArray<LArray<Nat>>>) -> Info {
    let n = rev_deps.len();
    let graph: Graph = rev_deps
        .iter()
        .map(|deps| vec![Some(vec![None; n]); deps.len()])
        .collect();
    Info::mk(graph_to(&graph), rev_deps)
}

/// `Info.addSelfCalls info`: each parameter related to itself.
#[lean_obj::lean_export("Lean.Elab.FixedParams.Info.addSelfCalls")]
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
#[lean_obj::lean_export("Lean.Elab.FixedParams.Info.mayBeFixed", boxed)]
pub fn info_may_be_fixed(caller_idx: &Nat, param_idx: &Nat, info: &Info) -> bool {
    State::of(info).may_be_fixed(nat(caller_idx), nat(param_idx))
}

/// `Info.setVarying funIdx paramIdx info`: the parameter varying, propagated.
#[lean_obj::lean_export("Lean.Elab.FixedParams.Info.setVarying", boxed)]
pub fn info_set_varying(fun_idx: &Nat, param_idx: Nat, info: Info) -> Info {
    let mut s = State::of(&info);
    s.set_varying(nat(fun_idx), nat(&param_idx));
    s.into_info(info)
}

/// `Info.getCallerParam? calleeIdx argIdx callerIdx info`.
#[lean_obj::lean_export("Lean.Elab.FixedParams.Info.getCallerParam?", boxed)]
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
#[lean_obj::lean_export("Lean.Elab.FixedParams.Info.setCallerParam", boxed)]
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
#[lean_obj::lean_export("Lean.Elab.FixedParamPerm.numFixed", boxed)]
pub fn perm_num_fixed(perm: &LArray<LOption<Nat>>) -> Nat {
    Nat::from_u64(perm.iter().filter(|p| p.get().is_some()).count() as u64)
}

/// `FixedParamPerm.isFixed perm i`.
#[lean_obj::lean_export("Lean.Elab.FixedParamPerm.isFixed", boxed)]
pub fn perm_is_fixed(perm: &LArray<LOption<Nat>>, i: &Nat) -> bool {
    i.to_u64()
        .and_then(|i| perm.get(i as usize))
        .is_some_and(|p| p.get().is_some())
}

/// `FixedParamPerm.pickVarying perm xs`: the arguments at varying positions (over- or
/// under-application allowed).
#[lean_obj::lean_export("Lean.Elab.FixedParamPerm.pickVarying", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn perm_pick_varying(perm: &LArray<LOption<Nat>>, xs: &LArray<Obj>) -> LArray<Obj> {
    LArray::from_vec(
        xs.iter()
            .enumerate()
            .filter(|(i, _)| perm.get(*i).is_none_or(|p| p.get().is_none()))
            .map(|(_, x)| x.clone())
            .collect(),
    )
}

// ------------------------------------------------------------------ assertions and panics

const MODULE: &str = "Lean.Elab.PreDefinition.FixedParams";

/// `panic! msg` (an `assert!` failure too) at `line:col` of `decl`, with the default `d`.
fn panic_at<T: lean_obj::Value>(decl: &str, line: u64, col: u64, msg: &str, d: T) -> T {
    use lean_obj::LString;
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new(MODULE),
        &LString::new(decl),
        Nat::from_u64(line),
        Nat::from_u64(col),
        &LString::new(msg),
    );
    use lean_types::init::prelude::InhabitedApi;
    lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::mk(d),
        msg,
    )
}

const GO_PICK_FIXED: &str =
    "_private.Lean.Elab.PreDefinition.FixedParams.0.Lean.Elab.FixedParamPerm.pickFixed.go";
const GO_BUILD_ARGS: &str =
    "_private.Lean.Elab.PreDefinition.FixedParams.0.Lean.Elab.FixedParamPerm.buildArgs.go";

/// `FixedParamPerm.pickFixed perm xs`: the arguments at fixed positions, in the fixed
/// parameters' order (`xs` matching the arity).
#[lean_obj::lean_export("Lean.Elab.FixedParamPerm.pickFixed", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn perm_pick_fixed(perm: &LArray<LOption<Nat>>, xs: &LArray<Obj>) -> LArray<Obj> {
    if xs.len() != perm.len() {
        return panic_at(
            "Lean.Elab.FixedParamPerm.pickFixed",
            384,
            2,
            "assertion violation: xs.size = perm.size\n  ",
            LArray::new(),
        );
    }
    let Some(dummy) = xs.get(0).cloned() else {
        return LArray::new();
    };
    use lean_obj::Value;
    use lean_types::{ListApi, Prod, ProdApi};
    let ys = LArray::from_vec(vec![dummy; nat(&perm_num_fixed(perm)) as usize]);
    let zipped: Vec<Prod<LOption<Nat>, Obj>> = perm
        .iter()
        .zip(xs.iter())
        .map(|(p, x)| Prod::new(p.clone(), x.clone()))
        .collect();
    LArray::from_obj(perm_pick_fixed_go(lean_types::List::from_vec(zipped), ys))
}

/// `FixedParamPerm.buildArgs perm fixedArgs varyingArgs`: the arguments in the original
/// parameter order (missing or extra varying arguments allowed).
#[lean_obj::lean_export("Lean.Elab.FixedParamPerm.buildArgs", erased = [0], boxed, red_arg(x1, x2 borrowed, x3), red_arg_boxed)]
pub fn perm_build_args(
    perm: LArray<LOption<Nat>>,
    fixed_args: &LArray<Obj>,
    varying_args: LArray<Obj>,
) -> LArray<Obj> {
    if fixed_args.len() as u64 != nat(&perm_num_fixed(&perm)) {
        return panic_at(
            "Lean.Elab.FixedParamPerm.buildArgs",
            416,
            2,
            "assertion violation: fixedArgs.size = perm.numFixed\n  ",
            LArray::new(),
        );
    }
    perm_build_args_go(
        perm,
        fixed_args,
        varying_args,
        Nat::from_u64(0),
        Nat::from_u64(0),
        LArray::new(),
    )
}

/// `FixedParamPerms.fixedArePrefix perms`: the fixed parameters are a non-reordered prefix of
/// every function's.
#[lean_obj::lean_export("Lean.Elab.FixedParamPerms.fixedArePrefix", boxed)]
pub fn perms_fixed_are_prefix(
    perms: lean_types::lean::elab::pre_definition::fixed_params::FixedParamPerms,
) -> bool {
    use lean_types::lean::elab::pre_definition::fixed_params::FixedParamPermsApi;
    let n = nat(perms.num_fixed()) as usize;
    perms.perms().iter().all(|infos| {
        infos.len() >= n
            && infos.iter().enumerate().all(|(i, p)| match p.get() {
                Some(k) => i < n && nat(k) == i as u64,
                None => i >= n,
            })
    })
}

/// `FixedParamPerms.erase perms xs toErase`: the fixed parameters `toErase` names (and those
/// depending on them) made varying; the fixed parameters kept, and the free variables of those
/// erased.
#[lean_obj::lean_export("Lean.Elab.FixedParamPerms.erase")]
pub fn perms_erase(
    perms: lean_types::lean::elab::pre_definition::fixed_params::FixedParamPerms,
    xs: LArray<lean_types::lean::expr::Expr>,
    to_erase: LArray<LArray<Nat>>,
) -> lean_types::Prod<
    lean_types::lean::elab::pre_definition::fixed_params::FixedParamPerms,
    lean_types::Prod<LArray<lean_types::lean::expr::Expr>, LArray<lean_types::lean::expr::FVarId>>,
> {
    use lean_types::lean::elab::pre_definition::fixed_params::{
        FixedParamPerms, FixedParamPermsApi,
    };
    use lean_types::lean::expr::{ExprView, FVarId};
    use lean_types::{Prod, ProdApi};
    const ERASE: &str = "Lean.Elab.FixedParamPerms.erase";
    let default = || {
        Prod::new(
            FixedParamPerms::mk(Nat::from_u64(0), LArray::new(), LArray::new()),
            Prod::new(LArray::new(), LArray::new()),
        )
    };
    if !xs.iter().all(|x| matches!(x.view(), ExprView::Fvar { .. })) {
        return panic_at(
            ERASE,
            456,
            2,
            "assertion violation: xs.all (·.isFVar)\n  ",
            default(),
        );
    }
    let num_fixed = nat(perms.num_fixed()) as usize;
    if num_fixed != xs.len() {
        return panic_at(
            ERASE,
            457,
            2,
            "assertion violation: fixedParamPerms.numFixed  = xs.size\n  ",
            default(),
        );
    }
    let maps: Vec<Vec<Option<usize>>> = perms
        .perms()
        .iter()
        .map(|m| m.iter().map(|p| p.get().map(|k| nat(k) as usize)).collect())
        .collect();
    if to_erase.len() != maps.len() {
        return panic_at(
            ERASE,
            458,
            2,
            "assertion violation: toErase.size = fixedParamPerms.perms.size\n  -- Calculate a mask on the fixed parameters of variables to erase\n  ",
            default(),
        );
    }
    // the mask of the fixed parameters to erase
    let mut mask = vec![false; num_fixed];
    for (param_idxs, mapping) in to_erase.iter().zip(maps.iter()) {
        for param_idx in param_idxs.iter() {
            let param_idx = nat(param_idx) as usize;
            if param_idx >= mapping.len() {
                return panic_at(
                    "_private.Init.Data.Array.Basic.0.Array.forIn'Unsafe.loop._at_.Lean.Elab.FixedParamPerms.erase.spec_4",
                    463,
                    6,
                    "assertion violation: paramIdx < mapping.size\n      ",
                    default(),
                );
            }
            if let Some(fixed) = mapping[param_idx] {
                if fixed < mask.len() {
                    mask[fixed] = true;
                }
            }
        }
    }
    // its closure under `revDeps`
    let rev_deps: Vec<Vec<Vec<usize>>> = perms
        .rev_deps()
        .iter()
        .map(|f| {
            f.iter()
                .map(|ds| ds.iter().map(|d| nat(d) as usize).collect())
                .collect()
        })
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        for (fun_idx, mapping) in maps.iter().enumerate() {
            for (p1, fixed1) in mapping.iter().enumerate() {
                let Some(f1) = *fixed1 else {
                    continue;
                };
                if !mask.get(f1).copied().unwrap_or(false) {
                    continue;
                }
                let deps = rev_deps
                    .get(fun_idx)
                    .and_then(|f| f.get(p1))
                    .cloned()
                    .unwrap_or_default();
                for p2 in deps {
                    if let Some(Some(f2)) = mapping.get(p2) {
                        if !mask.get(*f2).copied().unwrap_or(false) {
                            if *f2 < mask.len() {
                                mask[*f2] = true;
                            }
                            changed = true;
                        }
                    }
                }
            }
        }
    }
    // the reindexing, the variables kept and those erased
    let mut reindex: Vec<Option<usize>> = Vec::new();
    let mut to_keep: Vec<lean_types::lean::expr::Expr> = Vec::new();
    let mut fvars_to_erase: Vec<FVarId> = Vec::new();
    for (erase, x) in mask.iter().zip(xs.iter()) {
        if *erase {
            reindex.push(None);
            if let ExprView::Fvar { fvar_id } = x.view() {
                fvars_to_erase.push(fvar_id.clone());
            }
        } else {
            reindex.push(Some(to_keep.len()));
            to_keep.push(x.clone());
        }
    }
    let new_perms: Vec<LArray<LOption<Nat>>> = maps
        .iter()
        .map(|m| {
            LArray::from_vec(
                m.iter()
                    .map(|p| {
                        LOption::from_option(
                            p.and_then(|k| reindex.get(k).copied().flatten())
                                .map(|k| Nat::from_u64(k as u64)),
                        )
                    })
                    .collect(),
            )
        })
        .collect();
    Prod::new(
        FixedParamPerms::mk(
            Nat::from_u64(to_keep.len() as u64),
            LArray::from_vec(new_perms),
            perms.rev_deps().clone(),
        ),
        Prod::new(LArray::from_vec(to_keep), LArray::from_vec(fvars_to_erase)),
    )
}

// ------------------------------------------------------------------ the `MetaM` analysis

/// `getParamRevDeps value`: for each parameter, the later parameters whose types depend on it.
#[lean_obj::lean_export("Lean.Elab.getParamRevDeps", boxed)]
pub fn get_param_rev_deps(
    m: &mut lean_types::monad::MetaM<'_>,
    value: lean_types::lean::expr::Expr,
) -> Result<LArray<LArray<Nat>>, lean_types::lean::exception::Exception> {
    use lean_types::lean::expr::ExprView;
    let (ctx, xs, _) = telescopes::lambda_telescope_ctx(m, value, true)?;
    m.with_ctx(&ctx, |m| {
        let mut rev_deps = Vec::with_capacity(xs.len());
        for i in 0..xs.len() {
            let mut deps = Vec::new();
            let fvar_id = match xs.get(i).map(|x| x.view()) {
                Some(ExprView::Fvar { fvar_id }) => fvar_id.clone(),
                _ => unreachable!("a telescope's variables are free variables"),
            };
            for j in i + 1..xs.len() {
                let ty = crate::meta::infer_type::exports::infer_type_imp(
                    m,
                    xs.get(j).cloned().expect("in range"),
                )?;
                if crate::meta::expr_def_eq::expr_depends_on(m, &ty, &fvar_id)? {
                    deps.push(Nat::from_u64(j as u64));
                }
            }
            rev_deps.push(LArray::from_vec(deps));
        }
        Ok(LArray::from_vec(rev_deps))
    })
}

/// `getFixedParamPerms preDefs`: the fixed parameters of a clique, numbered in the first
/// function's order, and each function's permutation.
#[lean_obj::lean_export("Lean.Elab.getFixedParamPerms", boxed)]
pub fn get_fixed_param_perms(
    m: &mut lean_types::monad::MetaM<'_>,
    pre_defs: LArray<lean_types::lean::elab::pre_definition::basic::PreDefinition>,
) -> Result<
    lean_types::lean::elab::pre_definition::fixed_params::FixedParamPerms,
    lean_types::lean::exception::Exception,
> {
    use lean_types::lean::elab::pre_definition::basic::PreDefinitionApi;
    use lean_types::lean::elab::pre_definition::fixed_params::{
        FixedParamPerms, FixedParamPermsApi,
    };
    const DECL: &str = "Lean.Elab.getFixedParamPerms";
    let panic_m = |m: &mut lean_types::monad::MetaM<'_>, line: u64, col: u64, msg: &str| {
        crate::meta::imports::panic_meta(m, DECL, MODULE, line as usize, col as usize, msg)
    };
    let info = crate::meta::fixed_params::get_fixed_params_info(m, pre_defs.clone())?;
    let first = match pre_defs.get(0) {
        Some(p) => p.clone(),
        None => {
            use lean_types::init::prelude::InhabitedApi;
            lean_types::externs::init::prelude::panic_core(
                &lean_types::init::prelude::Inhabited::mk(
                    crate::lean_globals::lean::elab::pre_definition::basic::DEFAULT // lean-calls: the PreDefinition default is Elab's global (a panic's value only)
                        .get()
                        .clone(),
                ),
                lean_obj::LString::new("Error: index out of bounds"),
            )
        }
    };
    let (ctx, xs, _) = telescopes::lambda_telescope_ctx(m, first.value().clone(), false)?;
    m.with_ctx(&ctx, |m| {
        let graph = graph_of(&info);
        let param_infos = graph.first().cloned().unwrap_or_default();
        if xs.len() != param_infos.len() {
            return panic_m(m, 275, 4, "assertion violation: xs.size = paramInfos.size\n\n    ");
        }
        let mut first_perm: Vec<Option<u64>> = Vec::with_capacity(xs.len());
        let mut num_fixed = 0u64;
        for (param_idx, info_q) in param_infos.iter().enumerate() {
            match info_q {
                Some(callers) => {
                    if callers.first().copied().flatten() != Some(param_idx as u64) {
                        return panic_m(m, 281, 8, "assertion violation: paramInfo[0]! = some paramIdx\n        ");
                    }
                    first_perm.push(Some(num_fixed));
                    num_fixed += 1;
                }
                None => first_perm.push(None),
            }
        }
        let mut perms: Vec<Vec<Option<u64>>> = vec![first_perm.clone()];
        for param_infos in graph.iter().skip(1) {
            let mut perm = Vec::with_capacity(param_infos.len());
            for info_q in param_infos {
                match info_q {
                    Some(callers) => match callers.first().copied().flatten() {
                        Some(first_idx) => {
                            let p = first_perm.get(first_idx as usize).copied().flatten();
                            if p.is_none() {
                                return panic_m(
                                    m,
                                    294,
                                    12,
                                    "assertion violation: firstPerm[firstParamIdx]!.isSome\n            ",
                                );
                            }
                            perm.push(p);
                        }
                        None => return panic_m(m, 297, 12, "Incomplete paramInfo"),
                    },
                    None => perm.push(None),
                }
            }
            perms.push(perm);
        }
        let perms = LArray::from_vec(
            perms
                .iter()
                .map(|p| LArray::from_vec(p.iter().map(|k| LOption::from_option(k.map(Nat::from_u64))).collect()))
                .collect(),
        );
        Ok(FixedParamPerms::mk(Nat::from_u64(num_fixed), perms, info.rev_deps().clone()))
    })
}

/// `panic! msg` in `MetaM` (an `assert!` failure): the message, then `MetaM`'s default action.
fn panic_meta<T>(
    m: &mut lean_types::monad::MetaM<'_>,
    decl: &str,
    line: u64,
    col: u64,
    msg: &str,
) -> Result<T, lean_types::lean::exception::Exception> {
    crate::meta::imports::panic_meta(m, decl, MODULE, line as usize, col as usize, msg)
}

fn perm_mask(perm: &LArray<LOption<Nat>>) -> Vec<Option<usize>> {
    perm.iter()
        .map(|p| p.get().map(|k| nat(k) as usize))
        .collect()
}

const GO_INST_FORALL: &str =
    "_private.Lean.Elab.PreDefinition.FixedParams.0.Lean.Elab.FixedParamPerm.instantiateForall.go";
const GO_INST_LAMBDA: &str =
    "_private.Lean.Elab.PreDefinition.FixedParams.0.Lean.Elab.FixedParamPerm.instantiateLambda.go";

/// `FixedParamPerm.instantiateForall perm type xs`: the fixed parameters of a function's type
/// instantiated with `xs`.
#[lean_obj::lean_export("Lean.Elab.FixedParamPerm.instantiateForall", boxed)]
pub fn perm_instantiate_forall(
    m: &mut lean_types::monad::MetaM<'_>,
    perm: LArray<LOption<Nat>>,
    ty: lean_types::lean::expr::Expr,
    xs: LArray<lean_types::lean::expr::Expr>,
) -> Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> {
    if xs.len() as u64 != nat(&perm_num_fixed(&perm)) {
        return panic_meta(
            m,
            "Lean.Elab.FixedParamPerm.instantiateForall",
            343,
            2,
            "assertion violation: xs.size = perm.numFixed\n  ",
        );
    }
    instantiate_forall_go(m, &perm_mask(&perm), ty, &xs)
}

fn instantiate_forall_go(
    m: &mut lean_types::monad::MetaM<'_>,
    mask: &[Option<usize>],
    ty: lean_types::lean::expr::Expr,
    xs: &LArray<lean_types::lean::expr::Expr>,
) -> Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> {
    match mask.split_first() {
        None => Ok(ty),
        Some((Some(idx), rest)) => {
            let Some(x) = xs.get(*idx).cloned() else {
                return panic_meta(
                    m,
                    GO_INST_FORALL,
                    349,
                    8,
                    "assertion violation: fixedParamIdx < xs.size\n        ",
                );
            };
            let ty = crate::meta::basic_misc::exports::instantiate_forall(
                m,
                ty,
                &LArray::from_vec(vec![x]),
            )?;
            instantiate_forall_go(m, rest, ty, xs)
        }
        Some((None, rest)) => {
            let (ctx, ys, body) =
                telescopes::forall_bounded_telescope_ctx(m, ty, Some(1), false, false)?;
            m.with_ctx(&ctx, |m| {
                if ys.len() != 1 {
                    return panic_meta(
                        m,
                        GO_INST_FORALL,
                        353,
                        10,
                        "assertion violation: ys.size = 1\n          ",
                    );
                }
                let inner = instantiate_forall_go(m, rest, body, xs)?;
                crate::meta::binding::exports::mk_forall_fvars(
                    m,
                    &ys,
                    inner,
                    false,
                    true,
                    true,
                    lean_types::lean::expr::BinderInfo::from_repr(1),
                )
            })
        }
    }
}

/// `FixedParamPerm.instantiateLambda perm value xs`: the fixed parameters of a function's body
/// instantiated with `xs` (an eta-contracted rest allowed).
#[lean_obj::lean_export("Lean.Elab.FixedParamPerm.instantiateLambda", boxed)]
pub fn perm_instantiate_lambda(
    m: &mut lean_types::monad::MetaM<'_>,
    perm: LArray<LOption<Nat>>,
    value: lean_types::lean::expr::Expr,
    xs: LArray<lean_types::lean::expr::Expr>,
) -> Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> {
    if xs.len() as u64 != nat(&perm_num_fixed(&perm)) {
        return panic_meta(
            m,
            "Lean.Elab.FixedParamPerm.instantiateLambda",
            362,
            2,
            "assertion violation: xs.size = perm.numFixed\n  ",
        );
    }
    instantiate_lambda_go(m, &perm_mask(&perm), value, &xs)
}

fn instantiate_lambda_go(
    m: &mut lean_types::monad::MetaM<'_>,
    mask: &[Option<usize>],
    value: lean_types::lean::expr::Expr,
    xs: &LArray<lean_types::lean::expr::Expr>,
) -> Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> {
    match mask.split_first() {
        None => Ok(value),
        Some((Some(idx), rest)) => {
            let Some(x) = xs.get(*idx).cloned() else {
                return panic_meta(
                    m,
                    GO_INST_LAMBDA,
                    368,
                    8,
                    "assertion violation: fixedParamIdx < xs.size\n        ",
                );
            };
            let value = crate::meta::basic_misc::exports::instantiate_lambda(
                m,
                value,
                &LArray::from_vec(vec![x]),
            )?;
            instantiate_lambda_go(m, rest, value, xs)
        }
        Some((None, rest)) => {
            if rest.iter().all(Option::is_none) {
                // nothing left to instantiate (also for an eta-contracted value)
                return Ok(value);
            }
            let (ctx, ys, body) =
                telescopes::lambda_bounded_telescope_ctx(m, value, Some(1), false)?;
            m.with_ctx(&ctx, |m| {
                if ys.len() != 1 {
                    return panic_meta(
                        m,
                        GO_INST_LAMBDA,
                        376,
                        12,
                        "assertion violation: ys.size = 1\n            ",
                    );
                }
                let inner = instantiate_lambda_go(m, rest, body, xs)?;
                crate::meta::binding::exports::mk_lambda_fvars(
                    m,
                    &ys,
                    inner,
                    false,
                    true,
                    false,
                    true,
                    lean_types::lean::expr::BinderInfo::from_repr(1),
                )
            })
        }
    }
}

/// `Info.format info`: one line per function, `• ` then each parameter's callers (`❌` when
/// varying, `[#i ?..]` otherwise).
#[lean_obj::lean_export("Lean.Elab.FixedParams.Info.format")]
pub fn info_format(info: Info) -> lean_types::init::data::format::basic::Format {
    use lean_types::init::data::format::basic::{FlattenBehavior, Format, FormatApi};
    let text = |s: &str| Format::text(lean_obj::LString::new(s));
    // `Format.joinSep`: `a ++ sep ++ b ++ sep ++ c`, left-nested
    let join_sep = |xs: Vec<Format>, sep: Format| -> Format {
        let mut it = xs.into_iter();
        match it.next() {
            None => Format::nil(),
            Some(first) => it.fold(first, |acc, x| {
                Format::append(Format::append(acc, sep.clone()), x)
            }),
        }
    };
    let lines: Vec<Format> = graph_of(&info)
        .iter()
        .map(|params| {
            let entries: Vec<Format> = params
                .iter()
                .map(|p| match p {
                    None => text("❌"),
                    Some(callers) => {
                        let cs: Vec<Format> = callers
                            .iter()
                            .map(|c| match c {
                                None => text("?"),
                                Some(idx) => {
                                    Format::append(text("#"), text(&(idx + 1).to_string()))
                                }
                            })
                            .collect();
                        // `.sbracket`: `group (nest 1 ("[" ++ f ++ "]"))`
                        Format::group(
                            Format::nest(
                                lean_obj::Int::from_i64(1),
                                Format::append(
                                    Format::append(text("["), join_sep(cs, text(" "))),
                                    text("]"),
                                ),
                            ),
                            FlattenBehavior::AllOrNone,
                        )
                    }
                })
                .collect();
            Format::append(text("• "), join_sep(entries, text(" ")))
        })
        .collect();
    join_sep(lines, Format::line())
}

/// `withoutProofIrrelevance <| withReducible <| isDefEq a b`.
fn is_def_eq_reducible_no_pi(
    m: &mut lean_types::monad::MetaM<'_>,
    a: lean_types::lean::expr::Expr,
    b: lean_types::lean::expr::Expr,
) -> Result<bool, lean_types::lean::exception::Exception> {
    use lean_types::init::meta_types::TransparencyMode;
    use lean_types::lean::meta::basic::{
        ConfigApi as _, ConfigWithKey, ConfigWithKeyApi as _, ContextApi as _,
    };
    // `withoutProofIrrelevance`: the configuration with `proofIrrelevance := false`, its key
    // recomputed
    let ctx = m.ctx().clone();
    let config = ctx
        .keyed_config()
        .config()
        .clone()
        .with_proof_irrelevance(false);
    let key = crate::meta::basic_state::exports::config_to_key(&config);
    let ctx = ctx.with_keyed_config(ConfigWithKey::mk(config, key));
    m.with_ctx(&ctx, |m| {
        // `withReducible` (a new context unless already reducible)
        let ctx = m.ctx().clone();
        let ctx2 = if ctx.keyed_config().config().transparency() == TransparencyMode::Reducible {
            ctx
        } else {
            let kc = crate::meta::basic_state::exports::config_with_key_set_transparency(
                TransparencyMode::Reducible,
                ctx.keyed_config().clone(),
            );
            ctx.with_keyed_config(kc)
        };
        m.with_ctx(&ctx2, |m| {
            crate::meta::meta_basic::exports::is_expr_def_eq(m, a, b)
        })
    })
}

/// `trace[Elab.definition.fixedParams] msg`.
fn trace_fixed_params(
    m: &mut lean_types::monad::MetaM<'_>,
    msg: impl FnOnce() -> lean_types::lean::message::MessageData,
) -> Result<(), lean_types::lean::exception::Exception> {
    use crate::core::rt::trace::TraceM;
    let cls = name_of(&["Elab", "definition", "fixedParams"]);
    if crate::core::rt::trace::is_tracing_enabled_for(m.trace_core(), &cls) {
        crate::core::rt::trace::add_trace(m, &cls, msg())?;
    }
    Ok(())
}

/// An `m!` literal chunk: `stringToMessageData s`.
fn msg_text(s: &str) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(s))
}

/// `toMessageData n` for a natural number: its decimal text.
fn msg_nat(n: usize) -> lean_types::lean::message::MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    crate::data::vocab::message::message_of_format(Format::text(lean_obj::LString::new(
        &n.to_string(),
    )))
}

fn msg_cat(
    parts: Vec<lean_types::lean::message::MessageData>,
) -> lean_types::lean::message::MessageData {
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let mut it = parts.into_iter();
    let first = it.next().unwrap_or_else(|| msg_text(""));
    it.fold(first, MessageData::compose)
}

/// `getFixedParamsInfo preDefs`: which parameters every recursive call of the clique passes
/// unchanged (and to which parameter of the callee).
#[lean_obj::lean_export("Lean.Elab.getFixedParamsInfo", boxed)]
pub fn get_fixed_params_info(
    m: &mut lean_types::monad::MetaM<'_>,
    pre_defs: LArray<lean_types::lean::elab::pre_definition::basic::PreDefinition>,
) -> Result<Info, lean_types::lean::exception::Exception> {
    use lean_types::lean::elab::pre_definition::basic::PreDefinitionApi;
    use lean_types::lean::expr::{Expr, ExprView};
    use lean_types::monad::MetaM;
    use std::cell::RefCell;
    use std::rc::Rc;
    let mut rev_deps = Vec::with_capacity(pre_defs.len());
    for p in pre_defs.iter() {
        rev_deps.push(get_param_rev_deps(m, p.value().clone())?);
    }
    let arities: Rc<Vec<usize>> = Rc::new(rev_deps.iter().map(|d| d.len()).collect());
    let info = Rc::new(RefCell::new(info_add_self_calls(info_init(
        LArray::from_vec(rev_deps),
    ))));
    let names: Rc<Vec<lean_types::init::prelude::Name>> =
        Rc::new(pre_defs.iter().map(|p| p.decl_name().clone()).collect());
    for caller_idx in 0..pre_defs.len() {
        let pre_def = pre_defs.get(caller_idx).cloned().expect("in range");
        let (ctx, params, body) =
            telescopes::lambda_telescope_ctx(m, pre_def.value().clone(), false)?;
        m.with_ctx(&ctx, |m| -> Result<(), lean_types::lean::exception::Exception> {
            if params.len() != arities.get(caller_idx).copied().unwrap_or(0) {
                return panic_meta(
                    m,
                    "Lean.Elab.getFixedParamsInfo",
                    201,
                    6,
                    "assertion violation: params.size = arities[callerIdx]!\n\n      -- TODO: transform is overkill, a simple visit-all-subexpression that takes applications\n      -- as whole suffices\n      ",
                );
            }
            let (info, arities, names, params) = (info.clone(), arities.clone(), names.clone(), params.clone());
            let mut pre = move |m: &mut MetaM<'_>, e: &Expr| {
                let e = e.clone();
                let r = (|| -> Result<(), lean_types::lean::exception::Exception> {
                    let f = crate::data::vocab::expr::get_app_fn(&e);
                    let ExprView::Const { decl_name: n, .. } = f.view() else {
                        return Ok(());
                    };
                    let Some(callee_idx) = names.iter().position(|d| {
                        lean_types::externs::init::prelude::name_beq(d, n)
                    }) else {
                        return Ok(());
                    };
                    let args = crate::data::vocab::expr::get_app_args(e.clone());
                    let nat_u = |i: usize| Nat::from_u64(i as u64);
                    let callee_arity = arities.get(callee_idx).copied().unwrap_or(0);
                    for arg_idx in 0..callee_arity {
                        let may = info_may_be_fixed(&nat_u(callee_idx), &nat_u(arg_idx), &info.borrow());
                        if !may {
                            continue;
                        }
                        let Some(arg) = args.get(arg_idx).cloned() else {
                            // under-application
                            trace_fixed_params(m, || {
                                msg_cat(vec![
                                    msg_text("getFixedParams: notFixed "),
                                    msg_nat(callee_idx),
                                    msg_text(" "),
                                    msg_nat(arg_idx),
                                    msg_text(":\nIn "),
                                    crate::data::vocab::message_format::of_expr_port(e.clone()),
                                    msg_text("\ntoo few arguments for "),
                                    msg_nat(arg_idx),
                                ])
                            })?;
                            let i = info.borrow().clone();
                            *info.borrow_mut() = info_set_varying(&nat_u(callee_idx), nat_u(arg_idx), i);
                            continue;
                        };
                        let caller_param = info_get_caller_param_q(
                            &nat_u(callee_idx),
                            &nat_u(arg_idx),
                            &nat_u(caller_idx),
                            &info.borrow(),
                        );
                        if let Some(param_idx) = caller_param.get().cloned() {
                            let param = match params.get(nat(&param_idx) as usize) {
                                Some(p) => p.clone(),
                                None => lean_types::externs::init::prelude::panic_core(
                                    &<lean_types::init::prelude::Inhabited<Expr> as lean_types::init::prelude::InhabitedApi<Expr>>::mk(
                                        <lean_types::init::prelude::Inhabited<Expr> as lean_types::init::prelude::InhabitedApi<Expr>>::default(
                                            crate::lean_globals::lean::expr::INST_INHABITED_EXPR.get(),
                                        )
                                        .clone(),
                                    ),
                                    lean_obj::LString::new("Error: index out of bounds"),
                                ),
                            };
                            if !is_def_eq_reducible_no_pi(m, param.clone(), arg.clone())? {
                                trace_fixed_params(m, || {
                                    msg_cat(vec![
                                        msg_text("getFixedParams: notFixed "),
                                    msg_nat(callee_idx),
                                    msg_text(" "),
                                    msg_nat(arg_idx),
                                    msg_text(":\nIn "),
                                        crate::data::vocab::message_format::of_expr_port(e.clone()),
                                        msg_text("\n"),
                                        crate::data::vocab::message_format::of_expr_port(param.clone()),
                                        msg_text(" =/= "),
                                        crate::data::vocab::message_format::of_expr_port(arg.clone()),
                                    ])
                                })?;
                                let i = info.borrow().clone();
                                *info.borrow_mut() = info_set_varying(&nat_u(callee_idx), nat_u(arg_idx), i);
                            }
                        } else {
                            let mut any = false;
                            for param_idx in 0..params.len() {
                                let may = info_may_be_fixed(&nat_u(caller_idx), &nat_u(param_idx), &info.borrow());
                                if !may {
                                    continue;
                                }
                                let param = params.get(param_idx).cloned().expect("in range");
                                if is_def_eq_reducible_no_pi(m, param, arg.clone())? {
                                    let i = info.borrow().clone();
                                    *info.borrow_mut() = info_set_caller_param(
                                        &nat_u(callee_idx),
                                        nat_u(arg_idx),
                                        &nat_u(caller_idx),
                                        nat_u(param_idx),
                                        i,
                                    );
                                    any = true;
                                }
                            }
                            if !any {
                                trace_fixed_params(m, || {
                                    msg_cat(vec![
                                        msg_text("getFixedParams: notFixed "),
                                    msg_nat(callee_idx),
                                    msg_text(" "),
                                    msg_nat(arg_idx),
                                    msg_text(":\nIn "),
                                        crate::data::vocab::message_format::of_expr_port(e.clone()),
                                        msg_text("\n"),
                                        crate::data::vocab::message_format::of_expr_port(arg.clone()),
                                        msg_text(" not matched"),
                                    ])
                                })?;
                                let i = info.borrow().clone();
                                *info.borrow_mut() = info_set_varying(&nat_u(callee_idx), nat_u(arg_idx), i);
                            }
                        }
                    }
                    Ok(())
                })();
                r.map(|()| crate::meta::transform::Step::Continue(None))
            };
            let mut post = |_m: &mut MetaM<'_>, e: &Expr| Ok(crate::meta::transform::Step::Done(e.clone()));
            crate::meta::transform::transform(m, &body, &mut pre, &mut post, false, true)?;
            Ok(())
        })?;
    }
    let info = info.borrow().clone();
    trace_fixed_params(m, || {
        use lean_types::init::data::format::basic::{Format, FormatApi};
        // `info.format.indentD`: `nestD (Format.line ++ f)`
        let f = Format::nest(
            lean_obj::Int::from_i64(2),
            Format::append(Format::line(), info_format(info.clone())),
        );
        msg_cat(vec![
            msg_text("getFixedParams:"),
            crate::data::vocab::message::message_of_format(f),
        ])
    })?;
    Ok(info)
}

// ------------------------------------------------------------------ the `where` helpers

/// `FixedParamPerm.pickFixed.go`: each fixed argument stored at its fixed parameter's index.
#[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.FixedParams.0.Lean.Elab.FixedParamPerm.pickFixed.go", erased = [0], red_arg(x1, x2))]
pub fn perm_pick_fixed_go(
    perm_xs: lean_types::List<lean_types::Prod<LOption<Nat>, Obj>>,
    ys: LArray<Obj>,
) -> Obj {
    use lean_obj::Value;
    use lean_types::{ListApi, ProdApi};
    let mut ys: Vec<Obj> = ys.iter().cloned().collect();
    for px in perm_xs.iter() {
        if let Some(idx) = px.fst().get() {
            let idx = nat(idx) as usize;
            if idx >= ys.len() {
                return panic_at(
                    GO_PICK_FIXED,
                    394,
                    8,
                    "assertion violation: fixedParamIdx < ys.size\n        ",
                    LArray::<Obj>::new(),
                )
                .into_obj();
            }
            ys[idx] = px.snd().clone();
        }
    }
    LArray::from_vec(ys).into_obj()
}

/// `FixedParamPerm.buildArgs.go perm fixedArgs varyingArgs i j xs`.
#[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.FixedParams.0.Lean.Elab.FixedParamPerm.buildArgs.go", erased = [0], boxed, red_arg(x1, x2 borrowed, x3, x4, x5, x6), red_arg_boxed)]
pub fn perm_build_args_go(
    perm: LArray<LOption<Nat>>,
    fixed_args: &LArray<Obj>,
    varying_args: LArray<Obj>,
    i: Nat,
    j: Nat,
    xs: LArray<Obj>,
) -> LArray<Obj> {
    let mut xs: Vec<Obj> = xs.iter().cloned().collect();
    let mut i = nat(&i) as usize;
    let mut j = nat(&j) as usize;
    while i < perm.len() {
        match perm.get(i).and_then(|p| p.get().cloned()) {
            Some(idx) => match fixed_args.get(nat(&idx) as usize) {
                Some(a) => xs.push(a.clone()),
                None => {
                    return panic_at(
                        GO_BUILD_ARGS,
                        425,
                        10,
                        "FixedParams.buildArgs: too few fixed args",
                        LArray::new(),
                    );
                }
            },
            None => match varying_args.get(j) {
                Some(a) => {
                    xs.push(a.clone());
                    j += 1;
                }
                None => {
                    if perm.iter().skip(i).all(|p| p.get().is_none()) {
                        // under-application
                        return LArray::from_vec(xs);
                    }
                    return panic_at(
                        GO_BUILD_ARGS,
                        433,
                        12,
                        "FixedParams.buildArgs: too few varying args",
                        LArray::new(),
                    );
                }
            },
        }
        i += 1;
    }
    // (possibly) over-application
    xs.extend(varying_args.iter().skip(j).cloned());
    LArray::from_vec(xs)
}

fn list_mask(mask: &lean_types::List<LOption<Nat>>) -> Vec<Option<usize>> {
    use lean_types::ListApi;
    mask.iter()
        .map(|p| p.get().map(|k| nat(k) as usize))
        .collect()
}

/// `FixedParamPerm.instantiateForall.go xs mask type`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.FixedParams.0.Lean.Elab.FixedParamPerm.instantiateForall.go",
    boxed
)]
pub fn perm_instantiate_forall_go(
    m: &mut lean_types::monad::MetaM<'_>,
    xs: LArray<lean_types::lean::expr::Expr>,
    mask: lean_types::List<LOption<Nat>>,
    ty: lean_types::lean::expr::Expr,
) -> Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> {
    instantiate_forall_go(m, &list_mask(&mask), ty, &xs)
}

/// `FixedParamPerm.instantiateLambda.go xs mask value`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.FixedParams.0.Lean.Elab.FixedParamPerm.instantiateLambda.go",
    boxed
)]
pub fn perm_instantiate_lambda_go(
    m: &mut lean_types::monad::MetaM<'_>,
    xs: LArray<lean_types::lean::expr::Expr>,
    mask: lean_types::List<LOption<Nat>>,
    value: lean_types::lean::expr::Expr,
) -> Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> {
    instantiate_lambda_go(m, &list_mask(&mask), value, &xs)
}

lean_obj::import! {
    pap fn info_format_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_FixedParams_Info_format" / 1;
}

static INST_TO_FORMAT_INFO: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(info_format_pap()));

/// `instToFormatInfo`: `Info.format` as a closure.
#[lean_obj::lean_export(
    "Lean.Elab.FixedParams.instToFormatInfo",
    module = "Lean.Elab.PreDefinition.FixedParams"
)]
pub fn inst_to_format_info() -> lean_obj::Obj {
    INST_TO_FORMAT_INFO.get().clone()
}

// ------------------------------------------------------------------ the fixed-parameter telescope

const GO_FORALL_TELESCOPE_IMPL: &str = "_private.Lean.Elab.PreDefinition.FixedParams.0.Lean.Elab.FixedParamPerm.forallTelescopeImpl.go";

/// `panic! msg` (an `assert!` failure) at `line:col` of `forallTelescopeImpl.go`, in `MetaM`
/// (whose default throws).
fn panic_forall_telescope_impl(
    m: &mut lean_types::monad::MetaM<'_>,
    line: u64,
    col: u64,
    msg: &str,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    crate::meta::imports::panic_meta(
        m,
        GO_FORALL_TELESCOPE_IMPL,
        MODULE,
        line as usize,
        col as usize,
        msg,
    )
}

/// `FixedParamPerm.forallTelescopeImpl.go perm k i type xs`.
fn forall_telescope_impl_go(
    m: &mut lean_types::monad::MetaM<'_>,
    perm: &LArray<LOption<Nat>>,
    k: &Obj,
    i: usize,
    ty: lean_types::lean::expr::Expr,
    xs: Vec<lean_types::lean::expr::Expr>,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use crate::meta::basic::MetaOps;
    use lean_obj::Value;
    let Some(p) = perm.get(i) else {
        return lean_obj::closure::Closure::cast_ref(k)
            .call(m, vec![LArray::from_vec(xs).into_obj()])
            .map_err(lean_types::lean::exception::Exception::from_obj);
    };
    match p.get().cloned() {
        None => {
            let ty = crate::meta::whnf::exports::whnf_imp(m, ty)?;
            if !crate::data::vocab::expr::is_forall(&ty) {
                return panic_forall_telescope_impl(m, 329, 6, "assertion violation: type.isForall\n      ");
            }
            let body = crate::data::vocab::expr::binding_body_bang(&ty);
            forall_telescope_impl_go(m, perm, k, i + 1, body, xs)
        }
        Some(fixed_param_idx) => {
            m.forall_telescope_reducing_aux(ty, Some(1), true, false, move |m, xs2, ty| {
                if xs2.len() != 1 {
                    return panic_forall_telescope_impl(m, 322, 8, "assertion violation: xs'.size = 1\n        ");
                }
                let x = xs2[0].clone();
                let t = m.infer_type(x.clone())?;
                if crate::data::vocab::expr::has_loose_bvars(&t) {
                    return panic_forall_telescope_impl(
                        m,
                        324,
                        8,
                        "assertion violation: !( __do_lift._@.Lean.Elab.PreDefinition.FixedParams.75993854._hygCtx._hyg.102.0 ).hasLooseBVars\n        ",
                    );
                }
                let idx = nat(&fixed_param_idx) as usize;
                if idx >= xs.len() {
                    return panic_forall_telescope_impl(
                        m,
                        325,
                        8,
                        "assertion violation: fixedParamIdx < xs.size\n        ",
                    );
                }
                let mut xs = xs;
                xs[idx] = x;
                forall_telescope_impl_go(m, perm, k, i + 1, ty, xs)
            })
        }
    }
}

/// `FixedParamPerm.forallTelescopeImpl perm type k`: the fixed parameters of `type` in scope (in
/// the fixed parameters' order; the varying ones instantiated away), `k` run on them.
#[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.FixedParams.0.Lean.Elab.FixedParamPerm.forallTelescopeImpl", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn perm_forall_telescope_impl(
    m: &mut lean_types::monad::MetaM<'_>,
    perm: LArray<LOption<Nat>>,
    ty: lean_types::lean::expr::Expr,
    k: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    let n = nat(&perm_num_fixed(&perm)) as usize;
    use lean_types::lean::expr::ExprApi;
    use lean_types::lean::level::LevelApi;
    let sort0 = lean_types::lean::expr::Expr::sort(lean_types::lean::level::Level::zero());
    forall_telescope_impl_go(m, &perm, &k, 0, ty, vec![sort0; n])
}

/// `FixedParamPerm.forallTelescope perm type k` in any `[MonadControlT MetaM n] [Monad n]`:
/// `map1MetaM (fun k => perm.forallTelescopeImpl type k) k`, the `MetaM` action capturing the
/// permutation and the type (spec 003 FR13).
#[lean_obj::lean_export("Lean.Elab.FixedParamPerm.forallTelescope", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn perm_forall_telescope_generic(
    inst_control: lean_types::init::control::basic::MonadControlT<Obj, Obj>,
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    perm: LArray<LOption<Nat>>,
    ty: lean_types::lean::expr::Expr,
    k: Obj,
) -> Obj {
    use lean_obj::Value as _;
    // `fun {α} k => perm.forallTelescopeImpl type k`: the erased `α`, then `k`
    let f = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        vec![perm.into_obj(), ty.into_obj()],
        2,
        |m, caps, args| {
            let perm = LArray::<LOption<Nat>>::cast_ref(&caps[0]).clone();
            let ty = lean_types::lean::expr::Expr::cast_ref(&caps[1]).clone();
            let k = args[1].clone();
            perm_forall_telescope_impl(m, perm, ty, k).map_err(|e| e.into_obj())
        },
    );
    crate::meta::generic::map1_meta_m_e(inst_control, inst_monad, f.into_obj(), k)
}

/// `builtin_initialize registerTraceClass `Elab.definition.fixedParams``: the module's `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.FixedParams.0.initFn._@.Lean.Elab.PreDefinition.FixedParams.791000795._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_fixed_params_791000795()
-> Result<Obj, lean_types::init::system::io_error::Error> {
    crate::core::rt::trace::register_trace_classes(
        &[("Elab.definition.fixedParams", false)],
        crate::core::rt::names::hygienic_private_name(
            &["Lean", "Elab", "PreDefinition", "FixedParams"],
            &["initFn"],
            791000795,
            2,
        ),
    )
}

/// The telescopes' context, variables and body (slean-elab's `port_util` forms, which came with the
/// module): the compiled telescope runs a continuation that returns them.
mod telescopes {
    use lean_obj::{LArray, Nat, Obj, Value};
    use lean_types::OptionApi as _;
    use lean_types::lean::exception::Exception;
    use lean_types::lean::expr::Expr;
    use lean_types::lean::meta::basic::Context as MetaContext;
    use lean_types::monad::{MetaFamily, MetaM};
    use lean_types::{Prod, ProdApi};

    type R<T> = core::result::Result<T, Exception>;

    /// The Meta context, free variables and body a compiled telescope gives its continuation:
    /// `run` calls the telescope with the continuation (one capturing nothing).
    fn telescope_ctx(
        m: &mut MetaM<'_>,
        run: impl FnOnce(&mut MetaM<'_>, Obj) -> R<Obj>,
    ) -> R<(MetaContext, LArray<Expr>, Expr)> {
        let k = lean_obj::closure::Closure::from_monadic_fn::<MetaFamily>(2, |mm, args| {
            let mut it = args.into_iter();
            let xs = it.next().expect("a telescope's free variables");
            let body = it.next().expect("a telescope's body");
            let r = Prod::new(
                mm.ctx().clone(),
                Prod::new(LArray::<Expr>::from_obj(xs), Expr::from_obj(body)),
            );
            Ok(r.into_obj())
        });
        let r = run(m, k.into_obj())?;
        let p = Prod::<MetaContext, Prod<LArray<Expr>, Expr>>::from_obj(r);
        Ok((
            p.fst().clone(),
            p.snd().fst().clone(),
            p.snd().snd().clone(),
        ))
    }

    fn bound(max_fvars: Option<usize>) -> lean_types::Option<Nat> {
        match max_fvars {
            Some(n) => lean_types::Option::some(Nat::from_u64(n as u64)),
            None => lean_types::Option::none(),
        }
    }

    /// `forallBoundedTelescope type maxFVars? k cleanupAnnotations whnfType`'s context, variables
    /// and body.
    pub(super) fn forall_bounded_telescope_ctx(
        m: &mut MetaM<'_>,
        ty: Expr,
        max_fvars: Option<usize>,
        cleanup: bool,
        whnf_type: bool,
    ) -> R<(MetaContext, LArray<Expr>, Expr)> {
        let max = bound(max_fvars);
        telescope_ctx(m, |m, k| {
            crate::meta::scoped::exports::forall_bounded_telescope_imp(
                m, ty, max, k, cleanup, whnf_type,
            )
        })
    }

    /// `lambdaTelescope e k cleanupAnnotations`'s context, variables and body.
    pub(super) fn lambda_telescope_ctx(
        m: &mut MetaM<'_>,
        e: Expr,
        cleanup: bool,
    ) -> R<(MetaContext, LArray<Expr>, Expr)> {
        lambda_bounded_telescope_ctx(m, e, None, cleanup)
    }

    /// `lambdaBoundedTelescope e maxFVars k cleanupAnnotations`'s context, variables and body.
    pub(super) fn lambda_bounded_telescope_ctx(
        m: &mut MetaM<'_>,
        e: Expr,
        max_fvars: Option<usize>,
        cleanup: bool,
    ) -> R<(MetaContext, LArray<Expr>, Expr)> {
        let max = bound(max_fvars);
        telescope_ctx(m, |m, k| {
            crate::meta::scoped::exports::lambda_telescope_imp(
                m, e, true, false, true, false, &max, k, cleanup,
            )
        })
    }
}

/// [`perm_build_args`] over the caller's element type (lean-calls' signature, for Rust callers;
/// spec 016 FR54).
pub fn perm_build_args_as<T: lean_obj::Value>(
    perm: LArray<LOption<Nat>>,
    fixed_args: &LArray<T>,
    varying_args: LArray<T>,
) -> LArray<T> {
    lean_obj::retype(perm_build_args(
        perm,
        lean_obj::retype_ref(fixed_args),
        lean_obj::retype(varying_args),
    ))
}

/// [`perm_pick_varying`] over the caller's element type (spec 016 FR54).
pub fn perm_pick_varying_as<T: lean_obj::Value>(
    perm: &LArray<LOption<Nat>>,
    xs: &LArray<T>,
) -> LArray<T> {
    lean_obj::retype(perm_pick_varying(perm, lean_obj::retype_ref(xs)))
}

/// [`perm_pick_fixed`] over the caller's element type (spec 016 FR54).
pub fn perm_pick_fixed_as<T: lean_obj::Value>(
    perm: &LArray<LOption<Nat>>,
    xs: &LArray<T>,
) -> LArray<T> {
    lean_obj::retype(perm_pick_fixed(perm, lean_obj::retype_ref(xs)))
}

/// [`perm_forall_telescope_impl`] with the continuation's result type (spec 016 FR54).
pub fn perm_forall_telescope_impl_as<T: lean_obj::Value>(
    m: &mut lean_types::monad::MetaM<'_>,
    perm: LArray<LOption<Nat>>,
    ty: lean_types::lean::expr::Expr,
    k: Obj,
) -> Result<T, lean_types::lean::exception::Exception> {
    perm_forall_telescope_impl(m, perm, ty, k).map(T::from_obj)
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "fixed_params/derived.rs"]
pub mod derived;
