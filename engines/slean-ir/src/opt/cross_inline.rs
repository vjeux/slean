//! Whole-module & cross-module small-callee inlining, constant-argument monomorphic cloning, and
//! self-tail-recursive loop-carried state unpacking (`Prod`/`Ctor`/`Box` -> flat scalar registers).
//!
//! Runs BEFORE `opt::rc_opt` (and before `opt::flat_layout`) on executable AOT modules so that
//! inlined callees, folded `ForInStep`/`Option` cases, and unpacked loop bodies receive full RC
//! elimination and branchless reuse optimization.

#![forbid(unsafe_code)]

use crate::code::{FxMap, FxSet};
use std::collections::{BTreeMap, VecDeque};
use std::sync::Arc;

use crate::name::Name;
use crate::types::{
    Alt, Arg, CtorInfo, Decl, Expr, FnBody, Instr, IrType, JoinPointId, LitObj, LitVal, Nat, Param,
    Terminal, VarId,
};

use super::{alpha_rename_body, clone_decl, recompute_max_ids, subst_vars};

/// Output of module-level cross-module inlining, constant-arg cloning, and tail-loop unpacking.
#[derive(Default)]
pub struct CrossInlinePlan {
    /// Original functions whose bodies were rewritten (inlining, clone redirection, or loop entry
    /// wrapper).
    pub rewritten: FxMap<Name, Decl>,
    /// Newly generated `Linkage::Local` clones (`<f>._slean_loop`, `<f>._slean_mono_N`).
    pub clones: Vec<Arc<Decl>>,
}

/// Runs all Deliverable-2 IR optimizations over one executable AOT module:
/// 1. Whole-module & cross-module `.slean` IR small-callee inlining (`inline_small_callees`).
/// 2. Known-constructor `Case` folding & tiny join-point specialization (e.g. `ForInStep.yield`).
/// 3. Self-tail-recursive loop-carried `Prod`/`Ctor`/`Box` state unpacking (`<f>._slean_loop`).
/// 4. Constant-constructor / scalar-flag monomorphic cloning (`<f>._slean_mono_N`).
pub fn optimize_module(
    funcs: &[Arc<Decl>],
    local_const_names: &FxSet<Name>,
    lookup: &dyn Fn(&Name) -> Option<Arc<Decl>>,
    facts: &dyn Fn(&Name) -> Option<Arc<crate::facts::DeclFacts>>,
) -> CrossInlinePlan {
    let mut local_map: FxMap<Name, Arc<Decl>> = funcs
        .iter()
        .map(|d| (d.name().clone(), d.clone()))
        .collect();
    let mut local_names: FxSet<Name> = local_map.keys().cloned().collect();
    let mut all_local_names = local_names.clone();
    all_local_names.extend(local_const_names.iter().cloned());

    let mut rewritten: FxMap<Name, Decl> = FxMap::default();
    let mut clones: Vec<Arc<Decl>> = Vec::new();

    // Pass 1: Whole-module & cross-module small-callee inlining + known-ctor Case folding.
    // Two rounds so an inlined helper calling another tiny helper (or exposing a known-ctor
    // `ForInStep.yield` jump into `block_1`) collapses completely.
    for d in funcs {
        let Decl::Fdecl {
            name,
            params,
            ty,
            body,
            info,
        } = &**d
        else {
            continue;
        };
        if should_skip_caller(name) {
            continue;
        }
        let mut cur_body = body.clone();
        let (mut next_var, mut next_jp) = recompute_max_ids(params, &cur_body);
        let mut changed = false;
        let mut budget: usize = 320;
        for _round in 0..3 {
            let get_decl = |f: &Name| -> Option<Arc<Decl>> {
                if let Some(ld) = local_map.get(f) {
                    return Some(ld.clone());
                }
                lookup(f)
            };
            let (b1, c1) = inline_in_body(
                name,
                cur_body,
                &local_names,
                &get_decl,
                &mut next_var,
                &mut next_jp,
                &mut budget,
            );
            let (b1b, c1b) = beta_reduce_known_paps(b1, &all_local_names, &get_decl, &mut next_var);
            let (b2, c2) = fold_known_ctor_cases(b1b, &mut next_var, &mut next_jp);
            cur_body = b2;
            changed |= c1 || c1b || c2;
            if !c1 && !c1b && !c2 {
                break;
            }
        }
        if changed {
            let (mv, mj) = recompute_max_ids(params, &cur_body);
            let mut new_info = info.clone();
            new_info.max_var = mv;
            new_info.max_jp = mj;
            let nd = Decl::Fdecl {
                name: name.clone(),
                params: params.clone(),
                ty: ty.clone(),
                body: cur_body,
                info: new_info,
            };
            local_map.insert(name.clone(), Arc::new(nd.clone()));
            rewritten.insert(name.clone(), nd);
        }
    }

    // Pass 1b: Higher-order known-closure specialization (`<f>._slean_cspec_N`).
    // When a caller invokes a local function (or mutually-recursive SCC of `<= 6` local functions,
    // e.g. `PersistentHashMap.foldlMAux` <-> `Array.foldlMUnsafe.fold` <-> `foldlMAux.traverse`)
    // passing a known `Pap(g, caps)` or nullary persistent `ConstPap` into an owned closure
    // parameter that is strictly forwarded and invoked via `Expr::Ap`, clone the SCC with the
    // closure eliminated/devirtualized into direct `Expr::Fap` calls, then inline the exposed
    // lambda body straight into the inner loop! Two rounds handle nested `forIn` wrappers
    // (`forIn._lam_0` wrapping the user's loop body lambda!).
    let mut cspec_counter: usize = 0;
    let mut cspec_cache: FxMap<(Name, usize, ClosureSpecKey), Name> = FxMap::default();
    for _cspec_round in 0..2 {
        let new_clones = specialize_known_closures_round(
            &mut local_map,
            &mut local_names,
            &mut all_local_names,
            &mut rewritten,
            &mut clones,
            &mut cspec_counter,
            &mut cspec_cache,
            lookup,
        );
        if new_clones.is_empty() {
            break;
        }
        // Immediately run Pass 1 inlining + beta-reduction + known-ctor folding on each new clone
        // (two outer passes so a devirtualized helper lambda like `forIn._lam_0._slean_cspec_1`
        // simplifies first and then inlines straight into its specialized `foldlMUnsafe` loop!).
        for _pass in 0..2 {
            for cname in &new_clones {
                let Some(cur) = local_map.get(cname).cloned() else {
                    continue;
                };
                let Decl::Fdecl {
                    name,
                    params,
                    ty,
                    body,
                    info,
                } = &*cur
                else {
                    continue;
                };
                let mut cur_body = body.clone();
                let (mut next_var, mut next_jp) = recompute_max_ids(params, &cur_body);
                let mut changed = false;
                let mut budget: usize = 420;
                for _round in 0..3 {
                    let get_decl = |f: &Name| -> Option<Arc<Decl>> {
                        if let Some(ld) = local_map.get(f) {
                            return Some(ld.clone());
                        }
                        lookup(f)
                    };
                    let (b1, c1) = inline_in_body(
                        name,
                        cur_body,
                        &local_names,
                        &get_decl,
                        &mut next_var,
                        &mut next_jp,
                        &mut budget,
                    );
                    let (b1b, c1b) =
                        beta_reduce_known_paps(b1, &all_local_names, &get_decl, &mut next_var);
                    let (b2, c2) = fold_known_ctor_cases(b1b, &mut next_var, &mut next_jp);
                    cur_body = b2;
                    changed |= c1 || c1b || c2;
                    if !c1 && !c1b && !c2 {
                        break;
                    }
                }
                if changed {
                    let (mv, mj) = recompute_max_ids(params, &cur_body);
                    let mut new_info = info.clone();
                    new_info.max_var = mv;
                    new_info.max_jp = mj;
                    let nd = Arc::new(Decl::Fdecl {
                        name: name.clone(),
                        params: params.clone(),
                        ty: ty.clone(),
                        body: cur_body,
                        info: new_info,
                    });
                    local_map.insert(name.clone(), nd.clone());
                    if let Some(slot) = clones.iter_mut().find(|c| c.name() == name) {
                        *slot = nd;
                    }
                }
            }
        }
    }

    // Pass 2: Self-tail-recursive loop-carried `Prod`/`Ctor`/`Box` state unpacking!
    // Transforms `F(fixed..., state : Prod(...))` into a thin entry wrapper + `Linkage::Local`
    // `F._slean_loop(fixed..., flat_0, ..., flat_{L-1})` with zero per-iteration heap allocations!
    let mut loop_clones: Vec<Arc<Decl>> = Vec::new();
    let mut loop_targets: Vec<Name> = funcs.iter().map(|d| d.name().clone()).collect();
    loop_targets.extend(clones.iter().map(|c| c.name().clone()));
    for name in &loop_targets {
        if should_skip_caller(name) {
            continue;
        }
        let Some(cur) = local_map.get(name).cloned() else {
            continue;
        };
        if let Some((wrapper, worker)) = try_unpack_tail_loop(&cur) {
            slean_base::logln!(
                "jit",
                "cross-inline loop-unpack: {} -> {}",
                name,
                worker.name()
            );
            let worker_arc = Arc::new(worker);
            local_map.insert(worker_arc.name().clone(), worker_arc.clone());
            local_map.insert(name.clone(), Arc::new(wrapper.clone()));
            if let Some(slot) = clones.iter_mut().find(|c| c.name() == name) {
                *slot = Arc::new(wrapper);
            } else {
                rewritten.insert(name.clone(), wrapper);
            }
            loop_clones.push(worker_arc);
        }
    }
    clones.extend(loop_clones);

    // Pass 2b: Loop-invariant pure-call hoisting (LICM) backed by spec 047 FR10 (`DeclFacts::pure`,
    // proof-free & total). Hoists loop-invariant pure unboxed-scalar calls (e.g. `Float.ofScientific`
    // inside `Float` physics/math loops) out of self-tail-recursive loops (including `._slean_loop`
    // workers!) into a thin entry wrapper + `Linkage::Local` `<f>._slean_licm` worker.
    let mut licm_targets: Vec<Name> = funcs.iter().map(|d| d.name().clone()).collect();
    licm_targets.extend(clones.iter().map(|c| c.name().clone()));
    let mut licm_clones: Vec<Arc<Decl>> = Vec::new();
    for target in licm_targets {
        if should_skip_caller(&target) {
            continue;
        }
        let Some(cur) = local_map.get(&target).cloned() else {
            continue;
        };
        if let Some((wrapper, worker)) = try_hoist_pure_loop_calls(&cur, facts) {
            slean_base::logln!("jit", "cross-inline licm: {} -> {}", target, worker.name());
            let worker_arc = Arc::new(worker);
            let wrapper_arc = Arc::new(wrapper.clone());
            local_map.insert(worker_arc.name().clone(), worker_arc.clone());
            local_map.insert(target.clone(), wrapper_arc.clone());
            if let Some(slot) = clones.iter_mut().find(|c| *c.name() == target) {
                *slot = wrapper_arc;
            } else if local_names.contains(&target) {
                rewritten.insert(target, wrapper);
            }
            licm_clones.push(worker_arc);
        }
    }
    clones.extend(licm_clones);

    // Pass 3: Whole-module constant-constructor / scalar-flag monomorphic cloning.
    let (mono_rewritten, mono_clones) = specialize_const_args(funcs, &local_map, &local_names);
    for (n, nd) in mono_rewritten {
        local_map.insert(n.clone(), Arc::new(nd.clone()));
        rewritten.insert(n, nd);
    }
    clones.extend(mono_clones);

    CrossInlinePlan { rewritten, clones }
}

fn should_skip_caller(name: &Name) -> bool {
    matches!(
        name.last_str(),
        Some("_boxed") | Some("_closed_0") | Some("_closed_1")
    ) || name.last_str().is_some_and(|s| s.starts_with("_closed_"))
}

// =================================================================================================
// Pass 1: Whole-module & cross-module `.slean` IR small-callee inlining
// =================================================================================================

fn count_body_instrs(b: &FnBody) -> usize {
    let mut n = b.instrs.len();
    for i in &b.instrs {
        if let Instr::Jdecl(_, _, jb) = i {
            n += count_body_instrs(jb);
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            n += 1 + count_body_instrs(a.body());
        }
    }
    n
}

fn body_case_count(b: &FnBody) -> usize {
    let mut n = 0;
    for i in &b.instrs {
        if let Instr::Jdecl(_, _, jb) = i {
            n += body_case_count(jb);
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        n += 1;
        for a in alts {
            n += body_case_count(a.body());
        }
    }
    n
}

fn body_calls_name(b: &FnBody, target: &Name) -> bool {
    for i in &b.instrs {
        match i {
            Instr::Vdecl(_, _, Expr::Fap(f, _) | Expr::Pap(f, _)) if f == target => return true,
            Instr::Jdecl(_, _, jb) if body_calls_name(jb, target) => return true,
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        return alts.iter().any(|a| body_calls_name(a.body(), target));
    }
    false
}

/// Decides whether `callee` is a profitable small callee to inline at IR level.
/// Works identically for both same-module and cross-module `.slean` declarations!
fn is_small_inlinable_callee(
    caller: &Name,
    callee_decl: &Decl,
    args: &[Arg],
    budget: usize,
) -> Option<usize> {
    let Decl::Fdecl {
        name, params, body, ..
    } = callee_decl
    else {
        return None;
    };
    if name == caller || params.is_empty() || params.len() != args.len() {
        return None;
    }
    // Never inline `._boxed` wrappers, `_closed_*` globals, `main`, `Array.*` primitives
    // (which Cranelift & `opt::flat_layout` lower directly), or self-recursive callees.
    if should_skip_caller(name)
        || name.last_str() == Some("main")
        || matches!(
            name.to_string().as_str(),
            "Array.emptyWithCapacity"
                | "Array.mkEmpty"
                | "Array.size"
                | "Array.push"
                | "Array.get!Internal"
                | "Array.get!InternalBorrowed"
                | "Array.getInternal"
                | "Array.getInternalBorrowed"
                | "Array.uget"
                | "Array.ugetBorrowed"
                | "Array.fget"
                | "Array.set!"
                | "Array.uset"
                | "Array.fset"
                | "Array.swap"
                | "Array.fswap"
                | "Array.swapIfInBounds"
        )
    {
        return None;
    }
    if body_calls_name(body, name) {
        return None;
    }
    // Skip if any argument is `Erased` and its param is used as an object (keep exact IR invariants).
    let cases = body_case_count(body);
    let size = count_body_instrs(body);
    if size > budget {
        return None;
    }
    if cases == 0 && size <= 28 {
        return Some(size);
    }
    if cases <= 3 && size <= 42 {
        return Some(size);
    }
    // Higher-order wrapper callee (e.g. `timeS`, `withFile`, `StateT.run`) whose body directly
    // applies (`Expr::Ap`) one of its parameters: inlining it exposes `Pap`+`Ap` beta-reduction!
    if cases <= 6 && size <= 65 && body_applies_param(body, params) {
        return Some(size);
    }
    // Devirtualized closure lambda (`_lam_*` or `_slean_cspec_*`): inlining it into its enclosing
    // specialized `forIn`/`foldl` loop collapses intermediate `Prod`/`ForInStep`/`EST.Out` boxes!
    let is_devirt_lambda = name.to_string().contains("._lam_");
    if is_devirt_lambda && cases <= 12 && size <= 140 {
        return Some(size);
    }
    None
}

fn body_applies_param(b: &FnBody, params: &[Param]) -> bool {
    let pset: FxSet<VarId> = params.iter().map(|p| p.x).collect();
    fn go(b: &FnBody, pset: &FxSet<VarId>) -> bool {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(_, _, Expr::Ap(f, _)) if pset.contains(f) => return true,
                Instr::Jdecl(_, _, jb) if go(jb, pset) => return true,
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            return alts.iter().any(|a| go(a.body(), pset));
        }
        false
    }
    go(b, &pset)
}

/// Checks whether a callee's `Fap`/`Pap` targets are all linkable from the current module:
/// - a same-module callee (`local_names.contains(callee)`) can always reference anything in its
///   own module (including module-local `._closed_*` constants!),
/// - every cross-module callee target must exist in `lookup` and must not reference another
///   module's `Linkage::Local` closed term (`._closed_*`).
fn callee_refs_resolvable(
    callee: &Name,
    b: &FnBody,
    local_names: &FxSet<Name>,
    lookup: &dyn Fn(&Name) -> Option<Arc<Decl>>,
) -> bool {
    if local_names.contains(callee) {
        return true;
    }
    let mut callees = Vec::new();
    b.callees(&mut callees);
    for c in &callees {
        let Some(d) = lookup(c) else {
            return false;
        };
        if !local_names.contains(c)
            && (c.last_str().is_some_and(|s| s.starts_with("_closed_"))
                || c.to_string().contains("._closed_"))
        {
            return false;
        }
        let _ = d;
    }
    true
}

/// Replaces every `Terminal::Ret(a)` inside `b` with `Terminal::Jmp(cont_jp, vec![a])`.
fn replace_ret_with_jmp(b: FnBody, cont_jp: JoinPointId) -> FnBody {
    let instrs = b
        .instrs
        .into_iter()
        .map(|i| match i {
            Instr::Jdecl(j, ps, jb) => Instr::Jdecl(j, ps, replace_ret_with_jmp(jb, cont_jp)),
            other => other,
        })
        .collect();
    let term = match b.term {
        Terminal::Ret(a) => Terminal::Jmp(cont_jp, vec![a]),
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid,
            x,
            x_ty,
            alts: alts
                .into_iter()
                .map(|a| match a {
                    Alt::Ctor(c, ab) => Alt::Ctor(c, replace_ret_with_jmp(ab, cont_jp)),
                    Alt::Default(ab) => Alt::Default(replace_ret_with_jmp(ab, cont_jp)),
                })
                .collect(),
        },
        other => other,
    };
    FnBody { instrs, term }
}

/// If `cd` is a 0-arity `Decl::Fdecl` whose body computes a pure unboxed or small-boxed tagged
/// scalar (never allocating a heap object, never calling any extern/function, never holding a
/// persistent heap address), emits the 1–2 inline scalar instructions writing `dest` into `out`
/// and returns `true`. This eliminates 3 GOT loads + `_slean_once` flag checks + register spills
/// for Lean's `._boxed__const_*` and scalar `._closed_*` globals inside hot loops (such as `qsort`).
fn inline_pure_scalar_const(
    dest: VarId,
    dest_ty: &IrType,
    cd: &Decl,
    next_var: &mut u32,
    out: &mut Vec<Instr>,
) -> bool {
    let Decl::Fdecl { params, body, .. } = cd else {
        return false;
    };
    if !params.is_empty() {
        return false;
    }
    let Terminal::Ret(Arg::Var(rv)) = body.term else {
        return false;
    };
    match body.instrs.as_slice() {
        [Instr::Vdecl(v, _, Expr::Lit(LitVal::Num(Nat::Small(n)), o))] if *v == rv => {
            out.push(Instr::Vdecl(
                dest,
                dest_ty.clone(),
                Expr::Lit(LitVal::Num(Nat::Small(*n)), *o),
            ));
            true
        }
        [Instr::Vdecl(v, _, Expr::Ctor(ci, cargs))]
            if *v == rv && !ci.is_ref() && cargs.is_empty() =>
        {
            out.push(Instr::Vdecl(
                dest,
                dest_ty.clone(),
                Expr::Ctor(ci.clone(), Vec::new()),
            ));
            true
        }
        [
            Instr::Vdecl(v1, t1, Expr::Lit(LitVal::Num(Nat::Small(n)), o)),
            Instr::Vdecl(v2, _, Expr::Box(bt, p)),
        ] if *p == *v1
            && *v2 == rv
            && matches!(bt, IrType::UInt8 | IrType::UInt16 | IrType::UInt32) =>
        {
            *next_var += 1;
            let tmp = *next_var;
            out.push(Instr::Vdecl(
                tmp,
                t1.clone(),
                Expr::Lit(LitVal::Num(Nat::Small(*n)), *o),
            ));
            out.push(Instr::Vdecl(
                dest,
                dest_ty.clone(),
                Expr::Box(bt.clone(), tmp),
            ));
            true
        }
        _ => false,
    }
}

fn inline_in_body(
    caller: &Name,
    b: FnBody,
    local_names: &FxSet<Name>,
    lookup: &dyn Fn(&Name) -> Option<Arc<Decl>>,
    next_var: &mut u32,
    next_jp: &mut u32,
    budget: &mut usize,
) -> (FnBody, bool) {
    let mut out = Vec::with_capacity(b.instrs.len());
    let mut changed = false;
    let mut it = b.instrs.into_iter();
    while let Some(i) = it.next() {
        match i {
            Instr::Vdecl(dest, dest_ty, Expr::Fap(f, args)) => {
                if args.is_empty()
                    && let Some(cd) = lookup(&f)
                    && inline_pure_scalar_const(dest, &dest_ty, &cd, next_var, &mut out)
                {
                    changed = true;
                    continue;
                }
                if let Some(cd) = lookup(&f)
                    && let Some(cost) = is_small_inlinable_callee(caller, &cd, &args, *budget)
                    && let Decl::Fdecl { params, body, .. } = &*cd
                    && callee_refs_resolvable(&f, body, local_names, lookup)
                {
                    *budget = budget.saturating_sub(cost);
                    // Alpha-rename callee's params and locally bound vars to fresh IDs, then
                    // substitute callee params -> call `args`.
                    let mut pmap: FxMap<VarId, Arg> =
                        FxMap::with_capacity_and_hasher(params.len(), Default::default());
                    for (p, a) in params.iter().zip(args.iter()) {
                        pmap.insert(p.x, a.clone());
                    }
                    let renamed = alpha_rename_body(body, next_var, next_jp);
                    let inlined = subst_vars(&renamed, &pmap);

                    // Straight-line fast path: splice `inlined.instrs` and substitute `dest -> ret`!
                    if let Terminal::Ret(ret_arg) = inlined.term {
                        out.extend(inlined.instrs);
                        let mut rest = FnBody {
                            instrs: it.collect(),
                            term: b.term,
                        };
                        let mut dmap = FxMap::with_capacity_and_hasher(1, Default::default());
                        dmap.insert(dest, ret_arg);
                        rest = subst_vars(&rest, &dmap);
                        let (rest2, _) = inline_in_body(
                            caller,
                            rest,
                            local_names,
                            lookup,
                            next_var,
                            next_jp,
                            budget,
                        );
                        out.extend(rest2.instrs);
                        return (
                            FnBody {
                                instrs: out,
                                term: rest2.term,
                            },
                            true,
                        );
                    }

                    // Branching callee path: lift continuation into a fresh `Jdecl` and rewrite
                    // callee `Ret(a)` -> `Jmp(cont_jp, [a])`!
                    let rest = FnBody {
                        instrs: it.collect(),
                        term: b.term,
                    };
                    let (rest2, _) = inline_in_body(
                        caller,
                        rest,
                        local_names,
                        lookup,
                        next_var,
                        next_jp,
                        budget,
                    );
                    // If `rest2` is literally `ret dest`, splice `inlined` in tail position directly!
                    if rest2.instrs.is_empty() && rest2.term == Terminal::Ret(Arg::Var(dest)) {
                        out.extend(inlined.instrs);
                        return (
                            FnBody {
                                instrs: out,
                                term: inlined.term,
                            },
                            true,
                        );
                    }
                    *next_jp += 1;
                    let cont_jp = *next_jp;
                    out.push(Instr::Jdecl(
                        cont_jp,
                        vec![Param {
                            x: dest,
                            borrow: false,
                            ty: dest_ty,
                        }],
                        rest2,
                    ));
                    let jmp_body = replace_ret_with_jmp(inlined, cont_jp);
                    out.extend(jmp_body.instrs);
                    return (
                        FnBody {
                            instrs: out,
                            term: jmp_body.term,
                        },
                        true,
                    );
                }
                out.push(Instr::Vdecl(dest, dest_ty, Expr::Fap(f, args)));
            }
            Instr::Jdecl(j, ps, jb) => {
                let (jb2, c) =
                    inline_in_body(caller, jb, local_names, lookup, next_var, next_jp, budget);
                changed |= c;
                out.push(Instr::Jdecl(j, ps, jb2));
            }
            other => out.push(other),
        }
    }

    let term = match b.term {
        Terminal::Case { tid, x, x_ty, alts } => {
            let mut new_alts = Vec::with_capacity(alts.len());
            for a in alts {
                match a {
                    Alt::Ctor(c, ab) => {
                        let (ab2, ac) = inline_in_body(
                            caller,
                            ab,
                            local_names,
                            lookup,
                            next_var,
                            next_jp,
                            budget,
                        );
                        changed |= ac;
                        new_alts.push(Alt::Ctor(c, ab2));
                    }
                    Alt::Default(ab) => {
                        let (ab2, ac) = inline_in_body(
                            caller,
                            ab,
                            local_names,
                            lookup,
                            next_var,
                            next_jp,
                            budget,
                        );
                        changed |= ac;
                        new_alts.push(Alt::Default(ab2));
                    }
                }
            }
            Terminal::Case {
                tid,
                x,
                x_ty,
                alts: new_alts,
            }
        }
        t => t,
    };

    (FnBody { instrs: out, term }, changed)
}

// =================================================================================================
// Pass 1b: Known-Ctor Case Folding & Tiny Discriminating JP Specialization (e.g. `ForInStep.yield`)
// =================================================================================================

#[derive(Clone)]
struct KnownCtorVal {
    cidx: u32,
    is_ref: bool,
    fields: Vec<Arg>,
}

/// Folds `Case` on a known freshly constructed `Ctor`, specializes tiny discriminating join points
/// (like `ForInStep` dispatch `block_1` in `repeatM` loops) when jumped to with a known `Ctor`,
/// folds `Proj(k, known_ctor) -> fields[k]`, and eliminates the dead wrapper `Ctor` + `inc`/`dec`
/// pair (`let y := Ctor(x); inc x; dec y` -> nothing!).
fn count_jp_jmps(b: &FnBody, counts: &mut FxMap<JoinPointId, usize>) {
    for i in &b.instrs {
        if let Instr::Jdecl(_, _, jb) = i {
            count_jp_jmps(jb, counts);
        }
    }
    match &b.term {
        Terminal::Jmp(j, _) => *counts.entry(*j).or_insert(0) += 1,
        Terminal::Case { alts, .. } => {
            for a in alts {
                count_jp_jmps(a.body(), counts);
            }
        }
        Terminal::Ret(_) | Terminal::Unreachable => {}
    }
}

fn body_contains_jp_jmp(b: &FnBody, target: JoinPointId) -> bool {
    for i in &b.instrs {
        if let Instr::Jdecl(_, _, jb) = i
            && body_contains_jp_jmp(jb, target)
        {
            return true;
        }
    }
    match &b.term {
        Terminal::Jmp(j, _) => *j == target,
        Terminal::Case { alts, .. } => alts.iter().any(|a| body_contains_jp_jmp(a.body(), target)),
        Terminal::Ret(_) | Terminal::Unreachable => false,
    }
}

type JpEntry = Arc<(Vec<Param>, FnBody)>;

/// Lexically-scoped undo guard over a `FxMap<JoinPointId, JpEntry>` so `fold_kc_go` preserves
/// exact `Jdecl` / `Case`-arm shadowing isolation (`R6-4a`) in O(1) time and zero `FnBody` clones
/// (preventing exponential `Vec<Instr>::to_vec` blowups on deep macro-generated `Init`/`Std` match
/// trees such as `Init.Simproc` / `Init.CbvSimproc` / `Init.Grind.Propagator`).
struct ScopedJpMap<'a> {
    map: &'a mut FxMap<JoinPointId, JpEntry>,
    undo: Vec<(JoinPointId, Option<JpEntry>)>,
}

impl<'a> ScopedJpMap<'a> {
    fn new(map: &'a mut FxMap<JoinPointId, JpEntry>) -> Self {
        Self {
            map,
            undo: Vec::new(),
        }
    }

    fn get(&self, j: &JoinPointId) -> Option<JpEntry> {
        self.map.get(j).cloned()
    }

    fn insert(&mut self, j: JoinPointId, val: JpEntry) {
        let prev = self.map.insert(j, val);
        self.undo.push((j, prev));
    }

    fn remove(&mut self, j: &JoinPointId) {
        if let Some(prev) = self.map.remove(j) {
            self.undo.push((*j, Some(prev)));
        }
    }

    fn child(&mut self) -> ScopedJpMap<'_> {
        ScopedJpMap::new(self.map)
    }
}

impl Drop for ScopedJpMap<'_> {
    fn drop(&mut self) {
        for (j, prev) in self.undo.drain(..).rev() {
            match prev {
                Some(v) => {
                    self.map.insert(j, v);
                }
                None => {
                    self.map.remove(&j);
                }
            }
        }
    }
}

fn fold_known_ctor_cases(b: FnBody, next_var: &mut u32, next_jp: &mut u32) -> (FnBody, bool) {
    const MAX_FOLD_KC_BODY_INSTRS: usize = 8_000;
    const MAX_FOLD_KC_BUDGET: usize = 128;
    let mut changed = false;
    let mut cur = b;
    let mut fold_budget = MAX_FOLD_KC_BUDGET;
    for _ in 0..10 {
        if count_body_instrs(&cur) > MAX_FOLD_KC_BODY_INSTRS {
            break;
        }
        let mut iter_changed = false;
        let mut jp_counts = FxMap::default();
        count_jp_jmps(&cur, &mut jp_counts);
        let mut known: FxMap<VarId, KnownCtorVal> = FxMap::default();
        let mut fresh_unique: FxSet<VarId> = FxSet::default();
        let mut owned_children: FxMap<VarId, Vec<VarId>> = FxMap::default();
        let mut already_stored: FxSet<VarId> = FxSet::default();
        let mut jps_backing: FxMap<JoinPointId, JpEntry> = FxMap::default();
        let mut su_backing: FxMap<JoinPointId, JpEntry> = FxMap::default();
        let mut jps = ScopedJpMap::new(&mut jps_backing);
        let mut single_use_jps = ScopedJpMap::new(&mut su_backing);
        cur = fold_kc_go(
            cur,
            &jp_counts,
            &mut known,
            &mut fresh_unique,
            &mut owned_children,
            &mut already_stored,
            &mut jps,
            &mut single_use_jps,
            next_var,
            next_jp,
            &mut fold_budget,
            0,
            &mut iter_changed,
        );
        drop(single_use_jps);
        drop(jps);
        if !iter_changed {
            break;
        }
        changed = true;
        // Prune any JPs whose jumps were all specialized away, then eliminate dead single-use
        // `let x := Ctor(ci, args); ...; dec x` wrappers (`Prod.mk`, `ForInStep.yield`,
        // `EST.Out.ok`) by replacing `dec x` with `dec arg_k` at the exact `dec x` site!
        cur = prune_dead_jps(cur);
        let (cur2, dc) = elim_dead_ctor_decs(cur);
        cur = cur2;
        if dc {
            // Re-run one more fold pass in case dropping dead wrappers unlocked more folding.
            continue;
        }
    }
    (cur, changed)
}

/// Replaces any fresh heap `Instr::Vdecl(x, _, Expr::Ctor(ci, args))` (`ci.is_ref()`) whose
/// EVERY use in the entire function body is `Instr::Dec { x, n: 1, .. }` (never read, `Inc`'d,
/// mutated, escaped, or passed to any call/jump) with nothing at the `Vdecl` site and
/// `Instr::Dec { x: arg_k, n: 1, check: true, persistent: true }` at every `Dec(x, 1)` site!
/// Preserves exact lifetimes and RC parity across branches (e.g. `Prod.mk` dropped in both arms
/// of `if sum == 0`), eliminating dead `Prod.mk`, `ForInStep.yield`, and `EST.Out.ok` wrappers.
fn elim_dead_ctor_decs(b: FnBody) -> (FnBody, bool) {
    let mut non_dec_uses: FxSet<VarId> = FxSet::default();
    let mut dec1_counts: FxMap<VarId, usize> = FxMap::default();
    collect_ctor_dec_use_kinds(&b, &mut non_dec_uses, &mut dec1_counts);
    let mut to_drop: FxMap<VarId, Vec<VarId>> = FxMap::default();
    collect_dead_ctors(&b, &non_dec_uses, &dec1_counts, &mut to_drop);
    if to_drop.is_empty() {
        return (b, false);
    }
    let out = apply_dead_ctor_decs(b, &to_drop);
    (out, true)
}

fn collect_ctor_dec_use_kinds(
    b: &FnBody,
    non_dec: &mut FxSet<VarId>,
    dec1_counts: &mut FxMap<VarId, usize>,
) {
    fn mark_args(non_dec: &mut FxSet<VarId>, args: &[Arg]) {
        for a in args {
            if let Arg::Var(v) = a {
                non_dec.insert(*v);
            }
        }
    }
    for i in &b.instrs {
        match i {
            Instr::Jdecl(_, ps, jb) => {
                for p in ps {
                    non_dec.insert(p.x);
                }
                collect_ctor_dec_use_kinds(jb, non_dec, dec1_counts);
            }
            Instr::Dec { x, n: 1, .. } => {
                *dec1_counts.entry(*x).or_insert(0) += 1;
            }
            Instr::Dec { x, .. } | Instr::Inc { x, .. } | Instr::Del(x) | Instr::SetTag(x, _) => {
                non_dec.insert(*x);
            }
            Instr::Set(v, _, a) => {
                non_dec.insert(*v);
                if let Arg::Var(av) = a {
                    non_dec.insert(*av);
                }
            }
            Instr::USet(v, _, w) | Instr::SSet(v, _, _, w, _) => {
                non_dec.insert(*v);
                non_dec.insert(*w);
            }
            Instr::Vdecl(_, _, e) => match e {
                Expr::Ctor(_, a) | Expr::Fap(_, a) | Expr::Pap(_, a) => mark_args(non_dec, a),
                Expr::Reuse(v, _, _, a) | Expr::Ap(v, a) => {
                    non_dec.insert(*v);
                    mark_args(non_dec, a);
                }
                Expr::Reset(_, v)
                | Expr::Proj(_, v)
                | Expr::UProj(_, v)
                | Expr::SProj(_, _, v)
                | Expr::Box(_, v)
                | Expr::Unbox(v)
                | Expr::IsShared(v) => {
                    non_dec.insert(*v);
                }
                Expr::Lit(..) => {}
            },
        }
    }
    match &b.term {
        Terminal::Ret(Arg::Var(v)) => {
            non_dec.insert(*v);
        }
        Terminal::Jmp(_, a) => mark_args(non_dec, a),
        Terminal::Case { x, alts, .. } => {
            non_dec.insert(*x);
            for a in alts {
                collect_ctor_dec_use_kinds(a.body(), non_dec, dec1_counts);
            }
        }
        Terminal::Ret(Arg::Erased) | Terminal::Unreachable => {}
    }
}

fn collect_dead_ctors(
    b: &FnBody,
    non_dec: &FxSet<VarId>,
    dec1_counts: &FxMap<VarId, usize>,
    to_drop: &mut FxMap<VarId, Vec<VarId>>,
) {
    for i in &b.instrs {
        match i {
            Instr::Jdecl(_, _, jb) => collect_dead_ctors(jb, non_dec, dec1_counts, to_drop),
            Instr::Vdecl(x, _, Expr::Ctor(ci, args))
                if ci.is_ref()
                    && !non_dec.contains(x)
                    && dec1_counts.get(x).copied().unwrap_or(0) >= 1 =>
            {
                let fields: Vec<VarId> = args
                    .iter()
                    .filter_map(|a| match a {
                        Arg::Var(v) => Some(*v),
                        Arg::Erased => None,
                    })
                    .collect();
                to_drop.insert(*x, fields);
            }
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            collect_dead_ctors(a.body(), non_dec, dec1_counts, to_drop);
        }
    }
}

fn apply_dead_ctor_decs(b: FnBody, to_drop: &FxMap<VarId, Vec<VarId>>) -> FnBody {
    let mut out = Vec::with_capacity(b.instrs.len());
    for i in b.instrs {
        match i {
            Instr::Jdecl(j, ps, jb) => {
                out.push(Instr::Jdecl(j, ps, apply_dead_ctor_decs(jb, to_drop)));
            }
            Instr::Vdecl(x, _, Expr::Ctor(..)) if to_drop.contains_key(&x) => {}
            Instr::Dec { x, n: 1, .. } if to_drop.contains_key(&x) => {
                for &fv in &to_drop[&x] {
                    out.push(Instr::Dec {
                        x: fv,
                        n: 1,
                        check: true,
                        persistent: true,
                    });
                }
            }
            other => out.push(other),
        }
    }
    let term = match b.term {
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid,
            x,
            x_ty,
            alts: alts
                .into_iter()
                .map(|a| match a {
                    Alt::Ctor(ci, ab) => Alt::Ctor(ci, apply_dead_ctor_decs(ab, to_drop)),
                    Alt::Default(ab) => Alt::Default(apply_dead_ctor_decs(ab, to_drop)),
                })
                .collect(),
        },
        t => t,
    };
    FnBody { instrs: out, term }
}

/// Beta-reduces single-use `let pv := Pap(g, cap_args); ...; let r := Ap(pv, call_args)` in the
/// same straight-line block into direct `let r := Fap(g, cap_args ++ call_args)` (eliminating
/// closure allocation and indirect `lean_apply_N` dispatch, and exposing direct calls to
/// downstream `flat_layout` and `rc_opt` passes!).
///
/// Ownership parity: `Pap` and `Ap` consume all arguments owned; for any `g` parameter marked
/// `borrow` (or `IrType::Erased`), an explicit `Dec` is emitted immediately after `Fap` so
/// refcounts match `Pap`/`Ap` at every program point.
fn beta_reduce_known_paps(
    b: FnBody,
    local_names: &FxSet<Name>,
    lookup: &dyn Fn(&Name) -> Option<Arc<Decl>>,
    next_var: &mut u32,
) -> (FnBody, bool) {
    let mut bad_local_vars: FxSet<VarId> = FxSet::default();
    let mut bad_const_vars: FxSet<VarId> = FxSet::default();
    let mut ap_arities: FxMap<VarId, Vec<usize>> = FxMap::default();
    collect_pap_use_kinds(
        &b,
        &mut bad_local_vars,
        &mut bad_const_vars,
        &mut ap_arities,
    );
    // For local `Pap` vars: require ZERO non-(Ap|Dec) uses AND exactly ONE `Ap` site whose
    // `call_args.len()` is recorded up-front so we only admit `pv` into `local_paps` when
    // `cap_args.len() + call_args.len() == target.params.len()` is guaranteed!
    let eligible_local_paps: FxMap<VarId, usize> = ap_arities
        .iter()
        .filter(|(v, arities)| arities.len() == 1 && !bad_local_vars.contains(*v))
        .map(|(&v, arities)| (v, arities[0]))
        .collect();
    // For persistent nullary const `Fap(c, [])` returning `Pap`: allow `Inc` as well as `Dec`,
    // and require ZERO other uses + every `Ap` site having the same exact call arity!
    let eligible_const_paps: FxMap<VarId, usize> = ap_arities
        .iter()
        .filter(|(v, arities)| {
            !arities.is_empty()
                && arities.iter().all(|&a| a == arities[0])
                && !bad_const_vars.contains(*v)
        })
        .map(|(&v, arities)| (v, arities[0]))
        .collect();
    if eligible_local_paps.is_empty() && eligible_const_paps.is_empty() {
        return (b, false);
    }
    let mut changed = false;
    let mut consumed_paps: FxSet<VarId> = FxSet::default();
    let out = beta_reduce_paps_go(
        b,
        local_names,
        &eligible_local_paps,
        &eligible_const_paps,
        &FxMap::default(),
        &FxMap::default(),
        &mut consumed_paps,
        lookup,
        next_var,
        &mut changed,
    );
    (out, changed)
}

/// Records variables that have non-(Ap|Dec) uses (`bad_local`) or non-(Ap|Inc|Dec) uses
/// (`bad_const`), plus the `call_args.len()` at every `Expr::Ap(v, args)` site.
fn collect_pap_use_kinds(
    b: &FnBody,
    bad_local: &mut FxSet<VarId>,
    bad_const: &mut FxSet<VarId>,
    ap_arities: &mut FxMap<VarId, Vec<usize>>,
) {
    let mark_both = |v: VarId, l: &mut FxSet<VarId>, c: &mut FxSet<VarId>| {
        l.insert(v);
        c.insert(v);
    };
    let mark_args = |args: &[Arg], l: &mut FxSet<VarId>, c: &mut FxSet<VarId>| {
        for a in args {
            if let Arg::Var(v) = a {
                mark_both(*v, l, c);
            }
        }
    };
    for i in &b.instrs {
        match i {
            Instr::Vdecl(_, _, Expr::Ap(p, args)) => {
                ap_arities.entry(*p).or_default().push(args.len());
                mark_args(args, bad_local, bad_const);
            }
            Instr::Vdecl(_, _, e) => match e {
                Expr::Ctor(_, a) | Expr::Fap(_, a) | Expr::Pap(_, a) => {
                    mark_args(a, bad_local, bad_const);
                }
                Expr::Reuse(p, _, _, a) => {
                    mark_both(*p, bad_local, bad_const);
                    mark_args(a, bad_local, bad_const);
                }
                Expr::Reset(_, p)
                | Expr::Proj(_, p)
                | Expr::UProj(_, p)
                | Expr::SProj(_, _, p)
                | Expr::Box(_, p)
                | Expr::Unbox(p)
                | Expr::IsShared(p) => {
                    mark_both(*p, bad_local, bad_const);
                }
                Expr::Lit(..) | Expr::Ap(..) => {}
            },
            Instr::Jdecl(_, _, jb) => collect_pap_use_kinds(jb, bad_local, bad_const, ap_arities),
            Instr::Dec { n: 1, .. } => {}
            Instr::Dec { x, .. } => {
                bad_local.insert(*x);
            }
            Instr::Inc { x, .. } => {
                bad_local.insert(*x);
            }
            Instr::Set(x, _, a) => {
                mark_both(*x, bad_local, bad_const);
                if let Arg::Var(v) = a {
                    mark_both(*v, bad_local, bad_const);
                }
            }
            Instr::SetTag(x, _) | Instr::Del(x) => {
                mark_both(*x, bad_local, bad_const);
            }
            Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => {
                mark_both(*x, bad_local, bad_const);
                mark_both(*y, bad_local, bad_const);
            }
        }
    }
    match &b.term {
        Terminal::Ret(Arg::Var(v)) => {
            mark_both(*v, bad_local, bad_const);
        }
        Terminal::Jmp(_, a) => mark_args(a, bad_local, bad_const),
        Terminal::Case { x, alts, .. } => {
            mark_both(*x, bad_local, bad_const);
            for a in alts {
                collect_pap_use_kinds(a.body(), bad_local, bad_const, ap_arities);
            }
        }
        _ => {}
    }
}

fn is_unboxed_scalar_ty(t: &IrType) -> bool {
    matches!(
        t,
        IrType::UInt8
            | IrType::UInt16
            | IrType::UInt32
            | IrType::UInt64
            | IrType::USize
            | IrType::Float
            | IrType::Float32
    )
}

/// Resolves a `Pap` callee `g`, stripping a `._boxed` suffix to call the unboxed base function
/// directly whenever the base function exists with matching parameter count, object return, and
/// object / erased / unboxed-scalar parameters (e.g. `benchInsertHit._lam_0._boxed` ->
/// `benchInsertHit._lam_0`, unboxing scalar args at the call site just like `._boxed` does!), so
/// downstream passes like `rc_opt` and `flat_layout` see straight into the body instead of
/// stopping at the `._boxed` trampoline!
fn resolve_unboxed_pap_target(
    g: &Name,
    lookup: &dyn Fn(&Name) -> Option<Arc<Decl>>,
) -> Option<(Name, Arc<Decl>)> {
    if g.last_str() == Some("_boxed") {
        let base = g.prefix();
        if let Some(gd) = lookup(g)
            && let Some(bd) = lookup(&base)
            && let (
                Decl::Fdecl {
                    params: g_params, ..
                },
                Decl::Fdecl { params, ty, .. },
            ) = (&*gd, &*bd)
            && g_params.len() == params.len()
            && ty.is_obj()
            && params
                .iter()
                .all(|p| p.ty.is_obj() || p.ty == IrType::Erased || is_unboxed_scalar_ty(&p.ty))
        {
            return Some((base, bd));
        }
    }
    let d = lookup(g)?;
    if let Decl::Fdecl { params, ty, .. } = &*d
        && ty.is_obj()
        && params
            .iter()
            .all(|p| p.ty.is_obj() || p.ty == IrType::Erased)
    {
        return Some((g.clone(), d));
    }
    None
}

/// Checks if a 0-arity constant `cd` purely constructs and returns a `Pap(g, cap_args)` from
/// straight-line nullary constant fetches / literals (e.g. `main._closed_2 = Pap(main._lam_0, ...)`).
/// Restricting to nullary `Fap(_, [])` + `Lit(..)` guarantees every captured arg is persistent or
/// scalar (zero fresh heap allocations to leak on non-`Ap` paths).
fn extract_const_pap(cd: &Decl) -> Option<(Vec<Instr>, Name, Vec<Arg>)> {
    let Decl::Fdecl { params, body, .. } = cd else {
        return None;
    };
    if !params.is_empty() {
        return None;
    }
    let Terminal::Ret(Arg::Var(rv)) = body.term else {
        return None;
    };
    let mut prefix = Vec::new();
    let mut pap_found = None;
    for i in &body.instrs {
        match i {
            Instr::Vdecl(x, _, Expr::Pap(g, caps)) if *x == rv => {
                pap_found = Some((g.clone(), caps.clone()));
            }
            Instr::Vdecl(_, _, Expr::Fap(_, args)) if args.is_empty() => {
                prefix.push(i.clone());
            }
            Instr::Vdecl(_, _, Expr::Lit(..)) => {
                prefix.push(i.clone());
            }
            Instr::Inc { .. } => {}
            _ => return None,
        }
    }
    let (g, caps) = pap_found?;
    Some((prefix, g, caps))
}

#[allow(clippy::too_many_arguments)]
fn beta_reduce_paps_go(
    b: FnBody,
    local_names: &FxSet<Name>,
    eligible_local_paps: &FxMap<VarId, usize>,
    eligible_const_paps: &FxMap<VarId, usize>,
    outer_local_paps: &FxMap<VarId, (Name, Vec<Arg>)>,
    outer_const_paps: &FxMap<VarId, Name>,
    consumed_paps: &mut FxSet<VarId>,
    lookup: &dyn Fn(&Name) -> Option<Arc<Decl>>,
    next_var: &mut u32,
    changed: &mut bool,
) -> FnBody {
    let mut local_paps = outer_local_paps.clone();
    let mut const_paps = outer_const_paps.clone();
    let mut declared_here: FxSet<VarId> = FxSet::default();
    let mut out: Vec<Instr> = Vec::with_capacity(b.instrs.len());

    for i in b.instrs {
        match i {
            Instr::Jdecl(j, ps, jb) => {
                let mut inner_local = local_paps.clone();
                let mut inner_const = const_paps.clone();
                for p in &ps {
                    inner_local.remove(&p.x);
                    inner_const.remove(&p.x);
                }
                let jb2 = beta_reduce_paps_go(
                    jb,
                    local_names,
                    eligible_local_paps,
                    eligible_const_paps,
                    &inner_local,
                    &inner_const,
                    consumed_paps,
                    lookup,
                    next_var,
                    changed,
                );
                out.push(Instr::Jdecl(j, ps, jb2));
            }
            Instr::Vdecl(x, ty, Expr::Pap(g, cap_args)) => {
                if let Some(&call_arity) = eligible_local_paps.get(&x)
                    && let Some((_, decl)) = resolve_unboxed_pap_target(&g, lookup)
                    && let Decl::Fdecl { params, .. } = &*decl
                    && params.len() == cap_args.len() + call_arity
                {
                    local_paps.insert(x, (g.clone(), cap_args.clone()));
                    declared_here.insert(x);
                }
                out.push(Instr::Vdecl(x, ty, Expr::Pap(g, cap_args)));
            }
            Instr::Vdecl(x, ty, Expr::Fap(c, args)) if args.is_empty() => {
                // A nullary constant returning `Pap(g, caps)` is persistent (`m_rc == 0`), so
                // `Inc`/`Dec` on `x` are no-ops and any `Ap(x, call_args)` with exact full arity
                // can beta-reduce directly when `x` has no other uses AND every symbol referenced
                // by `c`'s body is linkable from this module (`callee_refs_resolvable`)!
                if let Some(&call_arity) = eligible_const_paps.get(&x)
                    && let Some(cd) = lookup(&c)
                    && let Decl::Fdecl { body: cbody, .. } = &*cd
                    && callee_refs_resolvable(&c, cbody, local_names, lookup)
                    && let Some((_, g, caps)) = extract_const_pap(&cd)
                    && let Some((target_name, decl)) = resolve_unboxed_pap_target(&g, lookup)
                    && (local_names.contains(&target_name)
                        || !target_name.to_string().contains("._closed_"))
                    && let Decl::Fdecl { params, .. } = &*decl
                    && params.len() == caps.len() + call_arity
                {
                    const_paps.insert(x, c.clone());
                    declared_here.insert(x);
                }
                out.push(Instr::Vdecl(x, ty, Expr::Fap(c, args)));
            }
            Instr::Vdecl(r, rty, Expr::Ap(pv, call_args)) => {
                if let Some((g, cap_args)) = local_paps.get(&pv)
                    && let Some((target_name, decl)) = resolve_unboxed_pap_target(g, lookup)
                    && let Decl::Fdecl {
                        params, ty: gty, ..
                    } = &*decl
                    && params.len() == cap_args.len() + call_args.len()
                    && params
                        .iter()
                        .zip(cap_args.iter().chain(call_args.iter()))
                        .all(|(p, a)| !is_unboxed_scalar_ty(&p.ty) || matches!(a, Arg::Var(_)))
                {
                    let mut all_args = Vec::with_capacity(params.len());
                    let mut post_decs: Vec<VarId> = Vec::new();
                    for (p, a) in params.iter().zip(cap_args.iter().chain(call_args.iter())) {
                        if p.ty == IrType::Erased {
                            all_args.push(Arg::Erased);
                            if let Arg::Var(v) = a {
                                post_decs.push(*v);
                            }
                        } else if is_unboxed_scalar_ty(&p.ty)
                            && let Arg::Var(v) = a
                        {
                            *next_var += 1;
                            let uv = *next_var;
                            out.push(Instr::Vdecl(uv, p.ty.clone(), Expr::Unbox(*v)));
                            // `Pap`/`Ap` passed boxed `v` owned; match `._boxed` by dropping `v`
                            // right after unboxing it!
                            out.push(Instr::Dec {
                                x: *v,
                                n: 1,
                                check: true,
                                persistent: true,
                            });
                            all_args.push(Arg::Var(uv));
                        } else {
                            all_args.push(a.clone());
                            if p.borrow
                                && let Arg::Var(v) = a
                            {
                                post_decs.push(*v);
                            }
                        }
                    }
                    consumed_paps.insert(pv);
                    *changed = true;
                    slean_base::logln!("jit", "cross-inline pap-beta: local -> {}", target_name);
                    out.push(Instr::Vdecl(
                        r,
                        gty.clone(),
                        Expr::Fap(target_name, all_args),
                    ));
                    for v in post_decs {
                        out.push(Instr::Dec {
                            x: v,
                            n: 1,
                            check: true,
                            persistent: true,
                        });
                    }
                    continue;
                }
                if let Some(cname) = const_paps.get(&pv)
                    && let Some(cd) = lookup(cname)
                    && let Some((prefix, g, cap_args)) = extract_const_pap(&cd)
                    && let Some((target_name, decl)) = resolve_unboxed_pap_target(&g, lookup)
                    && let Decl::Fdecl {
                        params, ty: gty, ..
                    } = &*decl
                    && params.len() == cap_args.len() + call_args.len()
                {
                    let mut vmap: FxMap<VarId, Arg> = FxMap::default();
                    let dummy_body = FnBody {
                        instrs: prefix,
                        term: Terminal::Unreachable,
                    };
                    let mut dummy_jp = 0;
                    let renamed_prefix = alpha_rename_body(&dummy_body, next_var, &mut dummy_jp);
                    for (oi, ni) in dummy_body.instrs.iter().zip(renamed_prefix.instrs.iter()) {
                        if let (Instr::Vdecl(ox, _, _), Instr::Vdecl(nx, _, _)) = (oi, ni) {
                            vmap.insert(*ox, Arg::Var(*nx));
                        }
                    }
                    let mapped_caps: Vec<Arg> = cap_args
                        .iter()
                        .map(|a| match a {
                            Arg::Var(v) => vmap.get(v).cloned().unwrap_or(Arg::Var(*v)),
                            Arg::Erased => Arg::Erased,
                        })
                        .collect();
                    if !params
                        .iter()
                        .zip(mapped_caps.iter().chain(call_args.iter()))
                        .all(|(p, a)| !is_unboxed_scalar_ty(&p.ty) || matches!(a, Arg::Var(_)))
                    {
                        out.push(Instr::Vdecl(r, rty, Expr::Ap(pv, call_args)));
                        continue;
                    }
                    out.extend(renamed_prefix.instrs);
                    let mut all_args = Vec::with_capacity(params.len());
                    let mut post_decs: Vec<VarId> = Vec::new();
                    let n_caps = mapped_caps.len();
                    for (idx, (p, a)) in params
                        .iter()
                        .zip(mapped_caps.iter().chain(call_args.iter()))
                        .enumerate()
                    {
                        let is_cap = idx < n_caps;
                        if p.ty == IrType::Erased {
                            all_args.push(Arg::Erased);
                            if !is_cap && let Arg::Var(v) = a {
                                post_decs.push(*v);
                            }
                        } else if is_unboxed_scalar_ty(&p.ty)
                            && let Arg::Var(v) = a
                        {
                            *next_var += 1;
                            let uv = *next_var;
                            out.push(Instr::Vdecl(uv, p.ty.clone(), Expr::Unbox(*v)));
                            if !is_cap {
                                out.push(Instr::Dec {
                                    x: *v,
                                    n: 1,
                                    check: true,
                                    persistent: true,
                                });
                            }
                            all_args.push(Arg::Var(uv));
                        } else {
                            if is_cap
                                && !p.borrow
                                && let Arg::Var(v) = a
                            {
                                out.push(Instr::Inc {
                                    x: *v,
                                    n: 1,
                                    check: true,
                                    persistent: true,
                                });
                            }
                            all_args.push(a.clone());
                            if !is_cap
                                && p.borrow
                                && let Arg::Var(v) = a
                            {
                                post_decs.push(*v);
                            }
                        }
                    }
                    consumed_paps.insert(pv);
                    *changed = true;
                    slean_base::logln!(
                        "jit",
                        "cross-inline pap-beta: const {} -> {}",
                        cname,
                        target_name
                    );
                    out.push(Instr::Vdecl(
                        r,
                        gty.clone(),
                        Expr::Fap(target_name, all_args),
                    ));
                    for v in post_decs {
                        out.push(Instr::Dec {
                            x: v,
                            n: 1,
                            check: true,
                            persistent: true,
                        });
                    }
                    continue;
                }
                out.push(Instr::Vdecl(r, rty, Expr::Ap(pv, call_args)));
            }
            Instr::Dec { x, n: 1, .. } if local_paps.contains_key(&x) => {
                // Non-`Ap` error/early-exit path dropping `pv`: drop each captured arg instead!
                let (_, cap_args) = &local_paps[&x];
                for a in cap_args {
                    if let Arg::Var(v) = a {
                        out.push(Instr::Dec {
                            x: *v,
                            n: 1,
                            check: true,
                            persistent: true,
                        });
                    }
                }
                consumed_paps.insert(x);
                *changed = true;
            }
            Instr::Dec { x, .. } if const_paps.contains_key(&x) => {
                // Persistent constant closure `Dec` is a no-op!
                consumed_paps.insert(x);
                *changed = true;
            }
            Instr::Inc { x, .. } if const_paps.contains_key(&x) => {
                // Persistent constant closure `Inc` is a no-op!
                *changed = true;
            }
            other => out.push(other),
        }
    }

    let term = match b.term {
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid,
            x,
            x_ty,
            alts: alts
                .into_iter()
                .map(|a| match a {
                    Alt::Ctor(ci, ab) => Alt::Ctor(
                        ci,
                        beta_reduce_paps_go(
                            ab,
                            local_names,
                            eligible_local_paps,
                            eligible_const_paps,
                            &local_paps,
                            &const_paps,
                            consumed_paps,
                            lookup,
                            next_var,
                            changed,
                        ),
                    ),
                    Alt::Default(ab) => Alt::Default(beta_reduce_paps_go(
                        ab,
                        local_names,
                        eligible_local_paps,
                        eligible_const_paps,
                        &local_paps,
                        &const_paps,
                        consumed_paps,
                        lookup,
                        next_var,
                        changed,
                    )),
                })
                .collect(),
        },
        t => t,
    };

    if !declared_here.is_empty() {
        out.retain(|i| {
            !matches!(
                i,
                Instr::Vdecl(x, _, Expr::Pap(..) | Expr::Fap(..))
                    if declared_here.contains(x) && consumed_paps.contains(x)
            )
        });
    }

    FnBody { instrs: out, term }
}

/// Key identifying a higher-order specialization of an SCC's closure parameter.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum ClosureSpecKey {
    /// Local `Expr::Pap(g, cap_args)` with `cap_count` owned `Object` capture arguments (`<= 2`).
    LocalPap { g: Name, cap_count: usize },
    /// Nullary persistent constant `Expr::Fap(const_name, [])` returning a `Pap`.
    ConstPap { const_name: Name },
}

fn count_all_var_uses_in_body(b: &FnBody, counts: &mut FxMap<VarId, usize>) {
    fn bump(counts: &mut FxMap<VarId, usize>, v: VarId) {
        *counts.entry(v).or_insert(0) += 1;
    }
    fn bump_args(counts: &mut FxMap<VarId, usize>, args: &[Arg]) {
        for a in args {
            if let Arg::Var(v) = a {
                bump(counts, *v);
            }
        }
    }
    for i in &b.instrs {
        match i {
            Instr::Jdecl(_, _, jb) => count_all_var_uses_in_body(jb, counts),
            Instr::Vdecl(_, _, e) => match e {
                Expr::Ctor(_, a) | Expr::Fap(_, a) | Expr::Pap(_, a) => bump_args(counts, a),
                Expr::Reuse(v, _, _, a) | Expr::Ap(v, a) => {
                    bump(counts, *v);
                    bump_args(counts, a);
                }
                Expr::Reset(_, v)
                | Expr::Proj(_, v)
                | Expr::UProj(_, v)
                | Expr::SProj(_, _, v)
                | Expr::Box(_, v)
                | Expr::Unbox(v)
                | Expr::IsShared(v) => bump(counts, *v),
                Expr::Lit(..) => {}
            },
            Instr::Set(v, _, a) => {
                bump(counts, *v);
                if let Arg::Var(av) = a {
                    bump(counts, *av);
                }
            }
            Instr::SetTag(v, _)
            | Instr::Del(v)
            | Instr::Inc { x: v, .. }
            | Instr::Dec { x: v, .. } => bump(counts, *v),
            Instr::USet(v, _, w) | Instr::SSet(v, _, _, w, _) => {
                bump(counts, *v);
                bump(counts, *w);
            }
        }
    }
    match &b.term {
        Terminal::Ret(Arg::Var(v)) => bump(counts, *v),
        Terminal::Jmp(_, a) => bump_args(counts, a),
        Terminal::Case { x, alts, .. } => {
            bump(counts, *x);
            for a in alts {
                count_all_var_uses_in_body(a.body(), counts);
            }
        }
        Terminal::Ret(Arg::Erased) | Terminal::Unreachable => {}
    }
}

/// Discovers the minimal closed local SCC (size `1..=6`) starting from `(entry_fn, entry_p_idx)`
/// where the owned closure parameter `p_var` is only ever forwarded unchanged to peers in the SCC,
/// `Inc`/`Dec`'d, or invoked via `Expr::Ap(p_var, call_args)` at exact target arity!
fn discover_and_verify_ho_scc(
    entry_fn: &Name,
    entry_p_idx: usize,
    cap_count: usize,
    target_params: &[Param],
    local_map: &FxMap<Name, Arc<Decl>>,
) -> Option<BTreeMap<Name, usize>> {
    const MAX_SCC_FNS: usize = 6;
    const MAX_SCC_INSTRS: usize = 600;

    let mut scc: BTreeMap<Name, usize> = BTreeMap::new();
    let mut queue: VecDeque<Name> = VecDeque::new();
    scc.insert(entry_fn.clone(), entry_p_idx);
    queue.push_back(entry_fn.clone());

    let mut total_instrs = 0usize;
    let mut has_any_ap = false;

    while let Some(cur) = queue.pop_front() {
        let p_idx = scc[&cur];
        if should_skip_caller(&cur) || cur.last_str() == Some("_boxed") {
            return None;
        }
        let decl = local_map.get(&cur)?;
        let Decl::Fdecl { params, body, .. } = &**decl else {
            return None;
        };
        let p = params.get(p_idx)?;
        if p.borrow || !p.ty.is_obj() {
            return None;
        }
        total_instrs += count_body_instrs(body);
        if total_instrs > MAX_SCC_INSTRS {
            return None;
        }
        let p_var = p.x;

        // Walk `body`, discovering forwarded SCC peers and verifying every single use of `p_var`!
        let mut discovered: Vec<(Name, usize)> = Vec::new();
        let ok = verify_and_collect_ho_uses(
            body,
            p_var,
            cap_count,
            target_params,
            &mut discovered,
            &mut has_any_ap,
        );
        if !ok {
            return None;
        }
        for (peer, peer_idx) in discovered {
            if !local_map.contains_key(&peer) {
                return None;
            }
            if let Some(&prev_idx) = scc.get(&peer) {
                if prev_idx != peer_idx {
                    return None;
                }
            } else {
                if scc.len() >= MAX_SCC_FNS {
                    return None;
                }
                scc.insert(peer.clone(), peer_idx);
                queue.push_back(peer);
            }
        }
    }

    if !has_any_ap {
        return None;
    }
    Some(scc)
}

fn verify_and_collect_ho_uses(
    b: &FnBody,
    p_var: VarId,
    cap_count: usize,
    target_params: &[Param],
    discovered: &mut Vec<(Name, usize)>,
    has_any_ap: &mut bool,
) -> bool {
    let has_p = |args: &[Arg]| args.iter().any(|a| *a == Arg::Var(p_var));
    for i in &b.instrs {
        match i {
            Instr::Jdecl(_, ps, jb) => {
                if ps.iter().any(|p| p.x == p_var) {
                    return false;
                }
                if !verify_and_collect_ho_uses(
                    jb,
                    p_var,
                    cap_count,
                    target_params,
                    discovered,
                    has_any_ap,
                ) {
                    return false;
                }
            }
            Instr::Inc { .. } | Instr::Dec { .. } => {}
            Instr::Vdecl(x, _, e) => {
                if *x == p_var {
                    return false;
                }
                match e {
                    Expr::Ap(fv, call_args) if *fv == p_var => {
                        if has_p(call_args)
                            || cap_count + call_args.len() != target_params.len()
                            || !target_params[cap_count..].iter().zip(call_args.iter()).all(
                                |(tp, a)| !is_unboxed_scalar_ty(&tp.ty) || matches!(a, Arg::Var(_)),
                            )
                        {
                            return false;
                        }
                        *has_any_ap = true;
                    }
                    Expr::Fap(h2, args) if has_p(args) => {
                        let positions: Vec<usize> = args
                            .iter()
                            .enumerate()
                            .filter_map(|(idx, a)| (*a == Arg::Var(p_var)).then_some(idx))
                            .collect();
                        if positions.len() != 1 {
                            return false;
                        }
                        discovered.push((h2.clone(), positions[0]));
                    }
                    Expr::Ctor(_, a) | Expr::Fap(_, a) | Expr::Pap(_, a) => {
                        if has_p(a) {
                            return false;
                        }
                    }
                    Expr::Reuse(v, _, _, a) | Expr::Ap(v, a) => {
                        if *v == p_var || has_p(a) {
                            return false;
                        }
                    }
                    Expr::Reset(_, v)
                    | Expr::Proj(_, v)
                    | Expr::UProj(_, v)
                    | Expr::SProj(_, _, v)
                    | Expr::Box(_, v)
                    | Expr::Unbox(v)
                    | Expr::IsShared(v) => {
                        if *v == p_var {
                            return false;
                        }
                    }
                    Expr::Lit(..) => {}
                }
            }
            Instr::Set(v, _, a) => {
                if *v == p_var || *a == Arg::Var(p_var) {
                    return false;
                }
            }
            Instr::SetTag(v, _) | Instr::Del(v) => {
                if *v == p_var {
                    return false;
                }
            }
            Instr::USet(v, _, w) | Instr::SSet(v, _, _, w, _) => {
                if *v == p_var || *w == p_var {
                    return false;
                }
            }
        }
    }
    match &b.term {
        Terminal::Ret(Arg::Var(v)) => *v != p_var,
        Terminal::Jmp(_, a) => !has_p(a),
        Terminal::Case { x, alts, .. } => {
            *x != p_var
                && alts.iter().all(|a| {
                    verify_and_collect_ho_uses(
                        a.body(),
                        p_var,
                        cap_count,
                        target_params,
                        discovered,
                        has_any_ap,
                    )
                })
        }
        Terminal::Ret(Arg::Erased) | Terminal::Unreachable => true,
    }
}

#[allow(clippy::too_many_arguments)]
fn rewrite_ho_clone_body(
    b: FnBody,
    p_var: VarId,
    cap_vars: &[VarId],
    spec: &ClosureSpecKey,
    target_name: &Name,
    target_params: &[Param],
    target_ty: &IrType,
    scc: &BTreeMap<Name, usize>,
    clone_names: &FxMap<Name, Name>,
    get_decl: &dyn Fn(&Name) -> Option<Arc<Decl>>,
    next_var: &mut u32,
) -> FnBody {
    let mut out = Vec::with_capacity(b.instrs.len());
    for i in b.instrs {
        match i {
            Instr::Jdecl(j, ps, jb) => {
                let jb2 = rewrite_ho_clone_body(
                    jb,
                    p_var,
                    cap_vars,
                    spec,
                    target_name,
                    target_params,
                    target_ty,
                    scc,
                    clone_names,
                    get_decl,
                    next_var,
                );
                out.push(Instr::Jdecl(j, ps, jb2));
            }
            Instr::Inc { x, n, .. } if x == p_var => {
                for &cv in cap_vars {
                    out.push(Instr::Inc {
                        x: cv,
                        n,
                        check: true,
                        persistent: true,
                    });
                }
            }
            Instr::Dec { x, n, .. } if x == p_var => {
                for &cv in cap_vars {
                    out.push(Instr::Dec {
                        x: cv,
                        n,
                        check: true,
                        persistent: true,
                    });
                }
            }
            Instr::Vdecl(r, rty, Expr::Fap(h2, args))
                if scc.contains_key(&h2) && args.get(scc[&h2]) == Some(&Arg::Var(p_var)) =>
            {
                let p2 = scc[&h2];
                let mut new_args = Vec::with_capacity(args.len() - 1 + cap_vars.len());
                new_args.extend_from_slice(&args[..p2]);
                for &cv in cap_vars {
                    new_args.push(Arg::Var(cv));
                }
                new_args.extend_from_slice(&args[p2 + 1..]);
                out.push(Instr::Vdecl(
                    r,
                    rty,
                    Expr::Fap(clone_names[&h2].clone(), new_args),
                ));
            }
            Instr::Vdecl(r, _, Expr::Ap(fv, call_args)) if fv == p_var => match spec {
                ClosureSpecKey::LocalPap { .. } => {
                    let mut all_args = Vec::with_capacity(target_params.len());
                    let mut post_decs: Vec<VarId> = Vec::new();
                    let cap_args_iter = cap_vars.iter().map(|&cv| Arg::Var(cv));
                    for (tp, a) in target_params.iter().zip(cap_args_iter.chain(call_args)) {
                        if tp.ty == IrType::Erased {
                            all_args.push(Arg::Erased);
                            if let Arg::Var(v) = a {
                                post_decs.push(v);
                            }
                        } else if is_unboxed_scalar_ty(&tp.ty)
                            && let Arg::Var(v) = a
                        {
                            *next_var += 1;
                            let uv = *next_var;
                            out.push(Instr::Vdecl(uv, tp.ty.clone(), Expr::Unbox(v)));
                            out.push(Instr::Dec {
                                x: v,
                                n: 1,
                                check: true,
                                persistent: true,
                            });
                            all_args.push(Arg::Var(uv));
                        } else {
                            if tp.borrow
                                && let Arg::Var(v) = a
                            {
                                post_decs.push(v);
                            }
                            all_args.push(a);
                        }
                    }
                    out.push(Instr::Vdecl(
                        r,
                        target_ty.clone(),
                        Expr::Fap(target_name.clone(), all_args),
                    ));
                    for v in post_decs {
                        out.push(Instr::Dec {
                            x: v,
                            n: 1,
                            check: true,
                            persistent: true,
                        });
                    }
                }
                ClosureSpecKey::ConstPap { const_name } => {
                    let cd = get_decl(const_name).expect("verified const pap");
                    let (prefix, _, cap_args) = extract_const_pap(&cd).expect("verified const pap");
                    let mut vmap: FxMap<VarId, Arg> = FxMap::default();
                    let dummy_body = FnBody {
                        instrs: prefix,
                        term: Terminal::Unreachable,
                    };
                    let mut dummy_jp = 0;
                    let renamed_prefix = alpha_rename_body(&dummy_body, next_var, &mut dummy_jp);
                    for (oi, ni) in dummy_body.instrs.iter().zip(renamed_prefix.instrs.iter()) {
                        if let (Instr::Vdecl(ox, _, _), Instr::Vdecl(nx, _, _)) = (oi, ni) {
                            vmap.insert(*ox, Arg::Var(*nx));
                        }
                    }
                    let mapped_caps: Vec<Arg> = cap_args
                        .iter()
                        .map(|a| match a {
                            Arg::Var(v) => vmap.get(v).cloned().unwrap_or(Arg::Var(*v)),
                            Arg::Erased => Arg::Erased,
                        })
                        .collect();
                    out.extend(renamed_prefix.instrs);
                    let mut all_args = Vec::with_capacity(target_params.len());
                    let mut post_decs: Vec<VarId> = Vec::new();
                    let n_caps = mapped_caps.len();
                    for (idx, (tp, a)) in target_params
                        .iter()
                        .zip(mapped_caps.into_iter().chain(call_args))
                        .enumerate()
                    {
                        let is_cap = idx < n_caps;
                        if tp.ty == IrType::Erased {
                            all_args.push(Arg::Erased);
                            if !is_cap && let Arg::Var(v) = a {
                                post_decs.push(v);
                            }
                        } else if is_unboxed_scalar_ty(&tp.ty)
                            && let Arg::Var(v) = a
                        {
                            *next_var += 1;
                            let uv = *next_var;
                            out.push(Instr::Vdecl(uv, tp.ty.clone(), Expr::Unbox(v)));
                            if !is_cap {
                                out.push(Instr::Dec {
                                    x: v,
                                    n: 1,
                                    check: true,
                                    persistent: true,
                                });
                            }
                            all_args.push(Arg::Var(uv));
                        } else {
                            if is_cap
                                && !tp.borrow
                                && let Arg::Var(v) = a
                            {
                                out.push(Instr::Inc {
                                    x: v,
                                    n: 1,
                                    check: true,
                                    persistent: true,
                                });
                            }
                            if !is_cap
                                && tp.borrow
                                && let Arg::Var(v) = a
                            {
                                post_decs.push(v);
                            }
                            all_args.push(a);
                        }
                    }
                    out.push(Instr::Vdecl(
                        r,
                        target_ty.clone(),
                        Expr::Fap(target_name.clone(), all_args),
                    ));
                    for v in post_decs {
                        out.push(Instr::Dec {
                            x: v,
                            n: 1,
                            check: true,
                            persistent: true,
                        });
                    }
                }
            },
            other => out.push(other),
        }
    }
    let term = match b.term {
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid,
            x,
            x_ty,
            alts: alts
                .into_iter()
                .map(|a| match a {
                    Alt::Ctor(ci, ab) => Alt::Ctor(
                        ci,
                        rewrite_ho_clone_body(
                            ab,
                            p_var,
                            cap_vars,
                            spec,
                            target_name,
                            target_params,
                            target_ty,
                            scc,
                            clone_names,
                            get_decl,
                            next_var,
                        ),
                    ),
                    Alt::Default(ab) => Alt::Default(rewrite_ho_clone_body(
                        ab,
                        p_var,
                        cap_vars,
                        spec,
                        target_name,
                        target_params,
                        target_ty,
                        scc,
                        clone_names,
                        get_decl,
                        next_var,
                    )),
                })
                .collect(),
        },
        t => t,
    };
    FnBody { instrs: out, term }
}

#[allow(clippy::too_many_arguments)]
fn specialize_known_closures_round(
    local_map: &mut FxMap<Name, Arc<Decl>>,
    local_names: &mut FxSet<Name>,
    all_local_names: &mut FxSet<Name>,
    rewritten: &mut FxMap<Name, Decl>,
    clones: &mut Vec<Arc<Decl>>,
    cspec_counter: &mut usize,
    cspec_cache: &mut FxMap<(Name, usize, ClosureSpecKey), Name>,
    lookup: &dyn Fn(&Name) -> Option<Arc<Decl>>,
) -> Vec<Name> {
    let mut created_clones: Vec<Name> = Vec::new();
    let caller_names: Vec<Name> = local_map.keys().cloned().collect();

    for caller_name in caller_names {
        if should_skip_caller(&caller_name) {
            continue;
        }
        let Some(caller_decl) = local_map.get(&caller_name).cloned() else {
            continue;
        };
        let Decl::Fdecl {
            name,
            params,
            ty,
            body,
            info,
        } = &*caller_decl
        else {
            continue;
        };

        let mut use_counts = FxMap::default();
        count_all_var_uses_in_body(body, &mut use_counts);

        // Scan caller body for `Fap(callee, args)` where an owned closure argument is a known
        // single-use `LocalPap(g, cap_args)` or persistent `ConstPap(c)`!
        let mut removed_paps: FxSet<VarId> = FxSet::default();
        let mut changed = false;
        let new_body = rewrite_caller_ho_calls(
            body.clone(),
            &use_counts,
            &FxMap::default(),
            &FxMap::default(),
            local_map,
            local_names,
            all_local_names,
            clones,
            &mut created_clones,
            cspec_counter,
            cspec_cache,
            lookup,
            &mut removed_paps,
            &mut changed,
        );
        if changed {
            let (mv, mj) = recompute_max_ids(params, &new_body);
            let mut new_info = info.clone();
            new_info.max_var = mv;
            new_info.max_jp = mj;
            let nd = Decl::Fdecl {
                name: name.clone(),
                params: params.clone(),
                ty: ty.clone(),
                body: new_body,
                info: new_info,
            };
            let nd_arc = Arc::new(nd.clone());
            local_map.insert(name.clone(), nd_arc.clone());
            if let Some(slot) = clones.iter_mut().find(|c| c.name() == name) {
                *slot = nd_arc;
            } else {
                rewritten.insert(name.clone(), nd);
            }
        }
    }

    created_clones
}

#[allow(clippy::too_many_arguments)]
fn rewrite_caller_ho_calls(
    b: FnBody,
    use_counts: &FxMap<VarId, usize>,
    outer_local_paps: &FxMap<VarId, (Name, Vec<VarId>)>,
    outer_const_paps: &FxMap<VarId, Name>,
    local_map: &mut FxMap<Name, Arc<Decl>>,
    local_names: &mut FxSet<Name>,
    all_local_names: &mut FxSet<Name>,
    clones: &mut Vec<Arc<Decl>>,
    created_clones: &mut Vec<Name>,
    cspec_counter: &mut usize,
    cspec_cache: &mut FxMap<(Name, usize, ClosureSpecKey), Name>,
    lookup: &dyn Fn(&Name) -> Option<Arc<Decl>>,
    removed_paps: &mut FxSet<VarId>,
    changed: &mut bool,
) -> FnBody {
    let mut local_paps = outer_local_paps.clone();
    let mut const_paps = outer_const_paps.clone();
    let mut declared_here: FxSet<VarId> = FxSet::default();
    let mut out = Vec::with_capacity(b.instrs.len());

    for i in b.instrs {
        match i {
            Instr::Jdecl(j, ps, jb) => {
                let mut inner_local = local_paps.clone();
                let mut inner_const = const_paps.clone();
                for p in &ps {
                    inner_local.remove(&p.x);
                    inner_const.remove(&p.x);
                }
                let jb2 = rewrite_caller_ho_calls(
                    jb,
                    use_counts,
                    &inner_local,
                    &inner_const,
                    local_map,
                    local_names,
                    all_local_names,
                    clones,
                    created_clones,
                    cspec_counter,
                    cspec_cache,
                    lookup,
                    removed_paps,
                    changed,
                );
                out.push(Instr::Jdecl(j, ps, jb2));
            }
            Instr::Vdecl(x, ty, Expr::Pap(g, cap_args)) => {
                if use_counts.get(&x).copied().unwrap_or(0) == 1
                    && cap_args.len() <= 2
                    && cap_args.iter().all(|a| matches!(a, Arg::Var(_)))
                {
                    let caps: Vec<VarId> = cap_args
                        .iter()
                        .filter_map(|a| match a {
                            Arg::Var(v) => Some(*v),
                            Arg::Erased => None,
                        })
                        .collect();
                    local_paps.insert(x, (g.clone(), caps));
                    declared_here.insert(x);
                }
                out.push(Instr::Vdecl(x, ty, Expr::Pap(g, cap_args)));
            }
            Instr::Vdecl(x, ty, Expr::Fap(c, args)) if args.is_empty() => {
                let get_decl = |f: &Name| local_map.get(f).cloned().or_else(|| lookup(f));
                if let Some(cd) = get_decl(&c)
                    && let Decl::Fdecl { body: cbody, .. } = &*cd
                    && callee_refs_resolvable(&c, cbody, all_local_names, &get_decl)
                    && extract_const_pap(&cd).is_some()
                {
                    const_paps.insert(x, c.clone());
                }
                out.push(Instr::Vdecl(x, ty, Expr::Fap(c, args)));
            }
            Instr::Vdecl(r, rty, Expr::Fap(callee, args)) if local_map.contains_key(&callee) => {
                // Find the first argument position carrying a known `LocalPap` or `ConstPap`
                // that triggers a valid HO specialization!
                let mut specialized: Option<(Name, Vec<Arg>, Option<VarId>)> = None;
                for (p_idx, arg) in args.iter().enumerate() {
                    let Arg::Var(v) = arg else { continue };
                    let (spec, cap_count, splice_caps, consumed_local_pap, target_info) =
                        if let Some((g, caps)) = local_paps.get(v) {
                            let get_decl =
                                |f: &Name| local_map.get(f).cloned().or_else(|| lookup(f));
                            let Some((tname, tdecl)) = resolve_unboxed_pap_target(g, &get_decl)
                            else {
                                continue;
                            };
                            if !all_local_names.contains(&tname)
                                && tname.to_string().contains("._closed_")
                            {
                                continue;
                            }
                            let Decl::Fdecl {
                                params: tparams,
                                ty: tty,
                                ..
                            } = &*tdecl
                            else {
                                continue;
                            };
                            (
                                ClosureSpecKey::LocalPap {
                                    g: g.clone(),
                                    cap_count: caps.len(),
                                },
                                caps.len(),
                                caps.iter().map(|&cv| Arg::Var(cv)).collect::<Vec<_>>(),
                                Some(*v),
                                (tname, tparams.clone(), tty.clone()),
                            )
                        } else if let Some(cname) = const_paps.get(v) {
                            let get_decl =
                                |f: &Name| local_map.get(f).cloned().or_else(|| lookup(f));
                            let Some(cd) = get_decl(cname) else { continue };
                            let Some((_, g, ccaps)) = extract_const_pap(&cd) else {
                                continue;
                            };
                            let Some((tname, tdecl)) = resolve_unboxed_pap_target(&g, &get_decl)
                            else {
                                continue;
                            };
                            if !all_local_names.contains(&tname)
                                && tname.to_string().contains("._closed_")
                            {
                                continue;
                            }
                            let Decl::Fdecl {
                                params: tparams,
                                ty: tty,
                                ..
                            } = &*tdecl
                            else {
                                continue;
                            };
                            if !tparams.iter().zip(ccaps.iter()).all(|(tp, a)| {
                                !is_unboxed_scalar_ty(&tp.ty) || matches!(a, Arg::Var(_))
                            }) {
                                continue;
                            }
                            (
                                ClosureSpecKey::ConstPap {
                                    const_name: cname.clone(),
                                },
                                ccaps.len(),
                                Vec::new(),
                                None,
                                (tname, tparams.clone(), tty.clone()),
                            )
                        } else {
                            continue;
                        };

                    let cache_key = (callee.clone(), p_idx, spec.clone());
                    let target_clone = if let Some(existing) = cspec_cache.get(&cache_key) {
                        existing.clone()
                    } else {
                        let (tname, tparams, tty) = &target_info;
                        let Some(scc) = discover_and_verify_ho_scc(
                            &callee, p_idx, cap_count, tparams, local_map,
                        ) else {
                            continue;
                        };
                        let id = *cspec_counter;
                        *cspec_counter += 1;
                        let suffix = format!("_slean_cspec_{id}");
                        let mut clone_names: FxMap<Name, Name> = FxMap::default();
                        for h in scc.keys() {
                            clone_names.insert(h.clone(), h.str(&suffix));
                        }
                        let new_decls: Vec<Arc<Decl>> = {
                            let get_decl =
                                |f: &Name| local_map.get(f).cloned().or_else(|| lookup(f));
                            scc.iter()
                                .map(|(h, &hp_idx)| {
                                    let orig = local_map[h].clone();
                                    let Decl::Fdecl {
                                        params: hparams,
                                        ty: hty,
                                        body: hbody,
                                        info: hinfo,
                                        ..
                                    } = &*orig
                                    else {
                                        unreachable!()
                                    };
                                    let p_var = hparams[hp_idx].x;
                                    let (mut next_v, _) = recompute_max_ids(hparams, hbody);
                                    let mut cap_vars = Vec::new();
                                    let mut new_params =
                                        Vec::with_capacity(hparams.len() - 1 + splice_caps.len());
                                    new_params.extend_from_slice(&hparams[..hp_idx]);
                                    if matches!(spec, ClosureSpecKey::LocalPap { .. }) {
                                        for _ in 0..cap_count {
                                            next_v += 1;
                                            cap_vars.push(next_v);
                                            new_params.push(Param {
                                                x: next_v,
                                                borrow: false,
                                                ty: IrType::Object,
                                            });
                                        }
                                    }
                                    new_params.extend_from_slice(&hparams[hp_idx + 1..]);
                                    let new_b = rewrite_ho_clone_body(
                                        hbody.clone(),
                                        p_var,
                                        &cap_vars,
                                        &spec,
                                        tname,
                                        tparams,
                                        tty,
                                        &scc,
                                        &clone_names,
                                        &get_decl,
                                        &mut next_v,
                                    );
                                    let (mv, mj) = recompute_max_ids(&new_params, &new_b);
                                    let mut ni = hinfo.clone();
                                    ni.max_var = mv;
                                    ni.max_jp = mj;
                                    Arc::new(Decl::Fdecl {
                                        name: clone_names[h].clone(),
                                        params: new_params,
                                        ty: hty.clone(),
                                        body: new_b,
                                        info: ni,
                                    })
                                })
                                .collect()
                        };
                        for (h, &hp_idx) in &scc {
                            cspec_cache
                                .insert((h.clone(), hp_idx, spec.clone()), clone_names[h].clone());
                        }
                        slean_base::logln!(
                            "jit",
                            "cross-inline cspec: {} (scc={} fns) -> {} via {}",
                            callee,
                            scc.len(),
                            clone_names[&callee],
                            tname
                        );
                        for nd in new_decls {
                            let cname = nd.name().clone();
                            local_map.insert(cname.clone(), nd.clone());
                            local_names.insert(cname.clone());
                            all_local_names.insert(cname.clone());
                            clones.push(nd);
                            created_clones.push(cname);
                        }
                        clone_names[&callee].clone()
                    };

                    let mut new_args = Vec::with_capacity(args.len() - 1 + splice_caps.len());
                    new_args.extend_from_slice(&args[..p_idx]);
                    new_args.extend(splice_caps);
                    new_args.extend_from_slice(&args[p_idx + 1..]);
                    specialized = Some((target_clone, new_args, consumed_local_pap));
                    break;
                }

                if let Some((target_clone, new_args, consumed_pap)) = specialized {
                    if let Some(pv) = consumed_pap {
                        removed_paps.insert(pv);
                    }
                    *changed = true;
                    out.push(Instr::Vdecl(r, rty, Expr::Fap(target_clone, new_args)));
                } else {
                    out.push(Instr::Vdecl(r, rty, Expr::Fap(callee, args)));
                }
            }
            other => out.push(other),
        }
    }

    let term = match b.term {
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid,
            x,
            x_ty,
            alts: alts
                .into_iter()
                .map(|a| match a {
                    Alt::Ctor(ci, ab) => Alt::Ctor(
                        ci,
                        rewrite_caller_ho_calls(
                            ab,
                            use_counts,
                            &local_paps,
                            &const_paps,
                            local_map,
                            local_names,
                            all_local_names,
                            clones,
                            created_clones,
                            cspec_counter,
                            cspec_cache,
                            lookup,
                            removed_paps,
                            changed,
                        ),
                    ),
                    Alt::Default(ab) => Alt::Default(rewrite_caller_ho_calls(
                        ab,
                        use_counts,
                        &local_paps,
                        &const_paps,
                        local_map,
                        local_names,
                        all_local_names,
                        clones,
                        created_clones,
                        cspec_counter,
                        cspec_cache,
                        lookup,
                        removed_paps,
                        changed,
                    )),
                })
                .collect(),
        },
        t => t,
    };

    if !declared_here.is_empty() {
        out.retain(|i| {
            !matches!(
                i,
                Instr::Vdecl(x, _, Expr::Pap(..))
                    if declared_here.contains(x) && removed_paps.contains(x)
            )
        });
    }

    FnBody { instrs: out, term }
}

fn jp_discriminates_param(ps: &[Param], jb: &FnBody) -> Option<usize> {
    if let Terminal::Case { x, .. } = &jb.term
        && jb.instrs.len() <= 4
        && jb.instrs.iter().all(|i| match i {
            Instr::Dec { x: dx, .. } | Instr::Inc { x: dx, .. } | Instr::Del(dx) => *dx != *x,
            _ => false,
        })
    {
        return ps.iter().position(|p| p.x == *x);
    }
    None
}

fn kill_fresh_recursive(
    v: VarId,
    fu: &mut FxSet<VarId>,
    owned_children: &mut FxMap<VarId, Vec<VarId>>,
) {
    fu.remove(&v);
    if let Some(children) = owned_children.remove(&v) {
        for c in children {
            kill_fresh_recursive(c, fu, owned_children);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn fold_kc_go(
    b: FnBody,
    jp_counts: &FxMap<JoinPointId, usize>,
    known: &mut FxMap<VarId, KnownCtorVal>,
    fresh_unique: &mut FxSet<VarId>,
    owned_children: &mut FxMap<VarId, Vec<VarId>>,
    already_stored: &mut FxSet<VarId>,
    jps: &mut ScopedJpMap<'_>,
    single_use_jps: &mut ScopedJpMap<'_>,
    next_var: &mut u32,
    next_jp: &mut u32,
    fold_budget: &mut usize,
    inline_depth: usize,
    changed: &mut bool,
) -> FnBody {
    const MAX_SINGLE_USE_JP_INSTRS: usize = 320;
    const MAX_DISC_JP_INSTRS: usize = 600;
    const MAX_INLINE_DEPTH: usize = 16;

    let mut out = Vec::with_capacity(b.instrs.len());
    let mut aliases: FxMap<VarId, Arg> = FxMap::default();
    let mut pending_inc_from_ctor: FxMap<VarId, (VarId, usize)> = FxMap::default();

    let kill_args = |fu: &mut FxSet<VarId>, oc: &mut FxMap<VarId, Vec<VarId>>, args: &[Arg]| {
        for a in args {
            if let Arg::Var(v) = a {
                kill_fresh_recursive(*v, fu, oc);
            }
        }
    };

    for i in b.instrs {
        let i = if aliases.is_empty() {
            i
        } else {
            let tmp = FnBody {
                instrs: vec![i],
                term: Terminal::Unreachable,
            };
            subst_vars(&tmp, &aliases)
                .instrs
                .into_iter()
                .next()
                .unwrap()
        };
        match i {
            Instr::Jdecl(j, ps, jb) => {
                let mut inner_known = known.clone();
                let mut inner_fu = FxSet::default();
                let mut inner_oc = FxMap::default();
                let mut inner_as = FxSet::default();
                for p in &ps {
                    inner_known.remove(&p.x);
                }
                let jb2 = {
                    let mut inner_jps = jps.child();
                    let mut inner_single_jps = single_use_jps.child();
                    fold_kc_go(
                        jb,
                        jp_counts,
                        &mut inner_known,
                        &mut inner_fu,
                        &mut inner_oc,
                        &mut inner_as,
                        &mut inner_jps,
                        &mut inner_single_jps,
                        next_var,
                        next_jp,
                        fold_budget,
                        inline_depth,
                        changed,
                    )
                };
                // R6-4a: always clear any outer shadowed entry for `j` before deciding whether
                // this `Jdecl(j)` enters `single_use_jps` or `jps`.
                single_use_jps.remove(&j);
                jps.remove(&j);
                let is_trivial_fwd = jb2.instrs.is_empty()
                    && matches!(jb2.term, Terminal::Jmp(..) | Terminal::Ret(..));
                if (is_trivial_fwd
                    || (jp_counts.get(&j).copied().unwrap_or(0) == 1
                        && count_body_instrs(&jb2) <= MAX_SINGLE_USE_JP_INSTRS))
                    && !body_contains_jp_jmp(&jb2, j)
                {
                    single_use_jps.insert(j, Arc::new((ps.clone(), jb2.clone())));
                } else if jp_discriminates_param(&ps, &jb2).is_some()
                    && count_body_instrs(&jb2) <= MAX_DISC_JP_INSTRS
                {
                    jps.insert(j, Arc::new((ps.clone(), jb2.clone())));
                }
                out.push(Instr::Jdecl(j, ps, jb2));
            }
            Instr::Vdecl(x, ty, Expr::Ctor(ci, args)) => {
                // Moving a fresh-unique child `v` into a fresh `Ctor` `x` preserves `m_rc(v) == 1`
                // as long as `v` is stored AT MOST ONCE and neither `x` nor `v` is incremented or
                // escaped (tracked transitively via `owned_children[x]`).
                let mut moved_children = Vec::new();
                for a in &args {
                    if let Arg::Var(v) = a {
                        if fresh_unique.contains(v) && already_stored.insert(*v) {
                            moved_children.push(*v);
                        } else {
                            kill_fresh_recursive(*v, fresh_unique, owned_children);
                        }
                    }
                }
                if ci.is_ref() {
                    fresh_unique.insert(x);
                    if !moved_children.is_empty() {
                        owned_children.insert(x, moved_children);
                    }
                } else {
                    for c in moved_children {
                        kill_fresh_recursive(c, fresh_unique, owned_children);
                    }
                }
                known.insert(
                    x,
                    KnownCtorVal {
                        cidx: ci.cidx,
                        is_ref: ci.is_ref(),
                        fields: args.clone(),
                    },
                );
                out.push(Instr::Vdecl(x, ty, Expr::Ctor(ci, args)));
            }
            Instr::Vdecl(x, ty, Expr::Lit(LitVal::Num(Nat::Small(n)), o)) => {
                if ty == IrType::UInt8 && n <= 1 {
                    known.insert(
                        x,
                        KnownCtorVal {
                            cidx: n as u32,
                            is_ref: false,
                            fields: Vec::new(),
                        },
                    );
                }
                out.push(Instr::Vdecl(
                    x,
                    ty,
                    Expr::Lit(LitVal::Num(Nat::Small(n)), o),
                ));
            }
            Instr::Vdecl(x, ty, Expr::IsShared(p)) => {
                if fresh_unique.contains(&p) {
                    known.insert(
                        x,
                        KnownCtorVal {
                            cidx: 0,
                            is_ref: false,
                            fields: Vec::new(),
                        },
                    );
                    out.push(Instr::Vdecl(
                        x,
                        ty,
                        Expr::Lit(LitVal::Num(Nat::Small(0)), LitObj(0)),
                    ));
                    *changed = true;
                } else {
                    out.push(Instr::Vdecl(x, ty, Expr::IsShared(p)));
                }
            }
            Instr::Vdecl(x, ty, Expr::Proj(k, p)) => {
                if let Some(kc) = known.get(&p)
                    && let Some(arg) = kc.fields.get(k as usize)
                {
                    aliases.insert(x, arg.clone());
                    if let Arg::Var(fv) = arg {
                        pending_inc_from_ctor.insert(*fv, (p, k as usize));
                    }
                    *changed = true;
                    continue;
                }
                out.push(Instr::Vdecl(x, ty, Expr::Proj(k, p)));
            }
            Instr::Vdecl(x, ty, e) => {
                match &e {
                    Expr::Fap(_, a) | Expr::Pap(_, a) => kill_args(fresh_unique, owned_children, a),
                    Expr::Reuse(v, _, _, a) => {
                        kill_fresh_recursive(*v, fresh_unique, owned_children);
                        known.remove(v);
                        kill_args(fresh_unique, owned_children, a);
                    }
                    Expr::Ap(v, a) => {
                        kill_fresh_recursive(*v, fresh_unique, owned_children);
                        kill_args(fresh_unique, owned_children, a);
                    }
                    Expr::Reset(_, v) => {
                        kill_fresh_recursive(*v, fresh_unique, owned_children);
                        known.remove(v);
                    }
                    _ => {}
                }
                out.push(Instr::Vdecl(x, ty, e));
            }
            Instr::Inc {
                x,
                n,
                check,
                persistent,
            } => {
                kill_fresh_recursive(x, fresh_unique, owned_children);
                out.push(Instr::Inc {
                    x,
                    n,
                    check,
                    persistent,
                });
            }
            Instr::Dec {
                x,
                n: 1,
                check,
                persistent,
            } => {
                kill_fresh_recursive(x, fresh_unique, owned_children);
                // Pattern: `let x := Ctor(f0); inc f0; dec x` -> eliminate `inc f0`, `dec x`,
                // AND the now-dead `let x := Ctor(f0)` if `x` has no other uses!
                if let Some(kc) = known.get(&x)
                    && kc.is_ref
                    && kc.fields.len() == 1
                    && let Arg::Var(fv) = kc.fields[0]
                    && let Some(Instr::Inc { x: ix, n: 1, .. }) = out.last()
                    && *ix == fv
                {
                    let inc_idx = out.len() - 1;
                    if inc_idx >= 1
                        && let Instr::Vdecl(vx, _, Expr::Ctor(..)) = &out[inc_idx - 1]
                        && *vx == x
                    {
                        out.pop();
                        out.pop();
                        known.remove(&x);
                        *changed = true;
                        continue;
                    }
                }
                known.remove(&x);
                out.push(Instr::Dec {
                    x,
                    n: 1,
                    check,
                    persistent,
                });
            }
            Instr::Dec {
                x,
                n,
                check,
                persistent,
            } => {
                kill_fresh_recursive(x, fresh_unique, owned_children);
                known.remove(&x);
                out.push(Instr::Dec {
                    x,
                    n,
                    check,
                    persistent,
                });
            }
            Instr::Set(x, k, a) => {
                if fresh_unique.contains(&x)
                    && known.get(&x).and_then(|kc| kc.fields.get(k as usize)) == Some(&a)
                {
                    // `x` is an unescaped fresh `Ctor` whose slot `k` ALREADY holds the exact
                    // bit-identical value `a`: `lean_ctor_set(x, k, a)` is a pure no-op store!
                    *changed = true;
                    continue;
                }
                if let Arg::Var(v) = &a {
                    kill_fresh_recursive(*v, fresh_unique, owned_children);
                }
                if let Some(kc) = known.get_mut(&x)
                    && (k as usize) < kc.fields.len()
                {
                    kc.fields[k as usize] = a.clone();
                }
                out.push(Instr::Set(x, k, a));
            }
            Instr::SetTag(x, tag) => {
                // R6-2: keep `known[x].cidx` synchronized with in-place tag mutation!
                if let Some(kc) = known.get_mut(&x) {
                    kc.cidx = tag;
                }
                out.push(Instr::SetTag(x, tag));
            }
            Instr::Del(x) => {
                kill_fresh_recursive(x, fresh_unique, owned_children);
                known.remove(&x);
                out.push(Instr::Del(x));
            }
            other => out.push(other),
        }
    }

    let term = if aliases.is_empty() {
        b.term
    } else {
        let tmp = FnBody {
            instrs: Vec::new(),
            term: b.term,
        };
        subst_vars(&tmp, &aliases).term
    };

    match term {
        Terminal::Jmp(j, args) => {
            if *fold_budget > 0
                && inline_depth < MAX_INLINE_DEPTH
                && let Some(entry) = single_use_jps.get(&j)
                && entry
                    .0
                    .iter()
                    .zip(args.iter())
                    .all(|(p, a)| !matches!(a, Arg::Erased) || p.ty == IrType::Erased)
                && args.iter().any(|a| {
                    matches!(a, Arg::Var(v) if known.contains_key(v) || fresh_unique.contains(v))
                })
            {
                let (ps, jb) = (&entry.0, &entry.1);
                *fold_budget -= 1;
                *changed = true;
                let jb_fresh = alpha_rename_body(jb, next_var, next_jp);
                let map: FxMap<VarId, Arg> = ps.iter().map(|p| p.x).zip(args).collect();
                let jb_sub = subst_vars(&jb_fresh, &map);
                let jb_folded = fold_kc_go(
                    jb_sub,
                    jp_counts,
                    known,
                    fresh_unique,
                    owned_children,
                    already_stored,
                    jps,
                    single_use_jps,
                    next_var,
                    next_jp,
                    fold_budget,
                    inline_depth + 1,
                    changed,
                );
                let combined = FnBody {
                    instrs: out.into_iter().chain(jb_folded.instrs).collect(),
                    term: jb_folded.term,
                };
                return cleanup_single_field_ctor_dec(combined);
            }
            if *fold_budget > 0
                && inline_depth < MAX_INLINE_DEPTH
                && let Some(entry) = jps.get(&j)
                && let Some(pidx) = jp_discriminates_param(&entry.0, &entry.1)
                && let Some(Arg::Var(av)) = args.get(pidx)
                && let Some(kc) = known.get(av)
                && entry
                    .0
                    .iter()
                    .zip(args.iter())
                    .all(|(p, a)| !matches!(a, Arg::Erased) || p.ty == IrType::Erased)
                && let Terminal::Case { alts, .. } = &entry.1.term
                && let Some(chosen) = alts
                    .iter()
                    .find(|a| matches!(a, Alt::Ctor(ci, _) if ci.cidx == kc.cidx))
                    .or_else(|| alts.iter().find(|a| matches!(a, Alt::Default(_))))
                && count_body_instrs(chosen.body())
                    <= if jp_counts.get(&j).copied().unwrap_or(0) <= 2 {
                        180
                    } else {
                        56
                    }
            {
                let (ps, jb) = (&entry.0, &entry.1);
                *fold_budget -= 1;
                *changed = true;
                let mut combined_arm = chosen.body().clone();
                if !jb.instrs.is_empty() {
                    let mut pre = jb.instrs.clone();
                    pre.append(&mut combined_arm.instrs);
                    combined_arm.instrs = pre;
                }
                let arm_fresh = alpha_rename_body(&combined_arm, next_var, next_jp);
                let map: FxMap<VarId, Arg> = ps.iter().map(|p| p.x).zip(args).collect();
                let arm_sub = subst_vars(&arm_fresh, &map);
                let arm_folded = fold_kc_go(
                    arm_sub,
                    jp_counts,
                    known,
                    fresh_unique,
                    owned_children,
                    already_stored,
                    jps,
                    single_use_jps,
                    next_var,
                    next_jp,
                    fold_budget,
                    inline_depth + 1,
                    changed,
                );
                let combined = FnBody {
                    instrs: out.into_iter().chain(arm_folded.instrs).collect(),
                    term: arm_folded.term,
                };
                return cleanup_single_field_ctor_dec(combined);
            }
            FnBody {
                instrs: out,
                term: Terminal::Jmp(j, args),
            }
        }
        Terminal::Case { tid, x, x_ty, alts } => {
            if let Some(kc) = known.get(&x) {
                let chosen = alts
                    .iter()
                    .find(|a| matches!(a, Alt::Ctor(ci, _) if ci.cidx == kc.cidx))
                    .or_else(|| alts.iter().find(|a| matches!(a, Alt::Default(_))));
                if let Some(alt) = chosen {
                    *changed = true;
                    let ab = fold_kc_go(
                        alt.body().clone(),
                        jp_counts,
                        known,
                        fresh_unique,
                        owned_children,
                        already_stored,
                        jps,
                        single_use_jps,
                        next_var,
                        next_jp,
                        fold_budget,
                        inline_depth,
                        changed,
                    );
                    out.extend(ab.instrs);
                    return cleanup_single_field_ctor_dec(FnBody {
                        instrs: out,
                        term: ab.term,
                    });
                }
            }
            let new_alts = alts
                .into_iter()
                .map(|a| {
                    let mut child_known = known.clone();
                    let mut child_fu = fresh_unique.clone();
                    let mut child_oc = owned_children.clone();
                    let mut child_as = already_stored.clone();
                    let mut child_jps = jps.child();
                    let mut child_single_jps = single_use_jps.child();
                    match a {
                        Alt::Ctor(c, ab) => Alt::Ctor(
                            c,
                            fold_kc_go(
                                ab,
                                jp_counts,
                                &mut child_known,
                                &mut child_fu,
                                &mut child_oc,
                                &mut child_as,
                                &mut child_jps,
                                &mut child_single_jps,
                                next_var,
                                next_jp,
                                fold_budget,
                                inline_depth,
                                changed,
                            ),
                        ),
                        Alt::Default(ab) => Alt::Default(fold_kc_go(
                            ab,
                            jp_counts,
                            &mut child_known,
                            &mut child_fu,
                            &mut child_oc,
                            &mut child_as,
                            &mut child_jps,
                            &mut child_single_jps,
                            next_var,
                            next_jp,
                            fold_budget,
                            inline_depth,
                            changed,
                        )),
                    }
                })
                .collect();
            FnBody {
                instrs: out,
                term: Terminal::Case {
                    tid,
                    x,
                    x_ty,
                    alts: new_alts,
                },
            }
        }
        t => FnBody {
            instrs: out,
            term: t,
        },
    }
}

/// Eliminates adjacent `let w := Ctor(f); inc f; dec w` (left behind when `ForInStep.yield` is
/// folded across a join-point boundary) when `w` is dead after `dec w`.
fn cleanup_single_field_ctor_dec(b: FnBody) -> FnBody {
    let mut out: Vec<Instr> = Vec::with_capacity(b.instrs.len());
    let mut ctors: FxMap<VarId, (usize, VarId)> = FxMap::default();
    for i in b.instrs {
        match i {
            Instr::Vdecl(x, ty, Expr::Ctor(ci, args))
                if ci.is_ref()
                    && ci.size == 1
                    && ci.usize == 0
                    && ci.ssize == 0
                    && args.len() == 1 =>
            {
                if let Arg::Var(fv) = args[0] {
                    ctors.insert(x, (out.len(), fv));
                }
                out.push(Instr::Vdecl(x, ty, Expr::Ctor(ci, args)));
            }
            Instr::Dec { x, n: 1, .. } => {
                if let Some(&(cidx_pos, fv)) = ctors.get(&x)
                    && let Some(Instr::Inc { x: ix, n: 1, .. }) = out.last()
                    && *ix == fv
                    && out[cidx_pos + 1..out.len() - 1]
                        .iter()
                        .all(|mid| !instr_mentions_var(mid, x))
                {
                    out.pop(); // remove `inc fv`
                    out.remove(cidx_pos); // remove `let x := Ctor(fv)`
                    ctors.clear(); // positions shifted; safe to clear
                    continue;
                }
                out.push(Instr::Dec {
                    x,
                    n: 1,
                    check: true,
                    persistent: true,
                });
            }
            other => out.push(other),
        }
    }
    FnBody {
        instrs: out,
        term: b.term,
    }
}

fn instr_mentions_var(i: &Instr, v: VarId) -> bool {
    let has = |args: &[Arg]| args.iter().any(|a| *a == Arg::Var(v));
    match i {
        Instr::Vdecl(_, _, e) => match e {
            Expr::Ctor(_, a) | Expr::Fap(_, a) | Expr::Pap(_, a) => has(a),
            Expr::Reuse(x, _, _, a) | Expr::Ap(x, a) => *x == v || has(a),
            Expr::Reset(_, x)
            | Expr::Proj(_, x)
            | Expr::UProj(_, x)
            | Expr::SProj(_, _, x)
            | Expr::Box(_, x)
            | Expr::Unbox(x)
            | Expr::IsShared(x) => *x == v,
            Expr::Lit(..) => false,
        },
        Instr::Jdecl(_, _, jb) => body_mentions_var(jb, v),
        Instr::Set(x, _, a) => *x == v || *a == Arg::Var(v),
        Instr::SetTag(x, _) | Instr::Del(x) => *x == v,
        Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => *x == v || *y == v,
        Instr::Inc { x, .. } | Instr::Dec { x, .. } => *x == v,
    }
}

fn body_mentions_var(b: &FnBody, v: VarId) -> bool {
    if b.instrs.iter().any(|i| instr_mentions_var(i, v)) {
        return true;
    }
    match &b.term {
        Terminal::Ret(a) => *a == Arg::Var(v),
        Terminal::Jmp(_, a) => a.iter().any(|x| *x == Arg::Var(v)),
        Terminal::Case { x, alts, .. } => {
            *x == v || alts.iter().any(|a| body_mentions_var(a.body(), v))
        }
        Terminal::Unreachable => false,
    }
}

fn prune_dead_jps(b: FnBody) -> FnBody {
    let mut counts: FxMap<JoinPointId, usize> = FxMap::default();
    count_jmps(&b, &mut counts);
    prune_jps_go(b, &counts)
}

fn count_jmps(b: &FnBody, counts: &mut FxMap<JoinPointId, usize>) {
    for i in &b.instrs {
        if let Instr::Jdecl(_, _, jb) = i {
            count_jmps(jb, counts);
        }
    }
    match &b.term {
        Terminal::Jmp(j, _) => *counts.entry(*j).or_insert(0) += 1,
        Terminal::Case { alts, .. } => {
            for a in alts {
                count_jmps(a.body(), counts);
            }
        }
        _ => {}
    }
}

fn prune_jps_go(b: FnBody, counts: &FxMap<JoinPointId, usize>) -> FnBody {
    let instrs = b
        .instrs
        .into_iter()
        .filter_map(|i| match i {
            Instr::Jdecl(j, _, _) if counts.get(&j).copied().unwrap_or(0) == 0 => None,
            Instr::Jdecl(j, ps, jb) => Some(Instr::Jdecl(j, ps, prune_jps_go(jb, counts))),
            other => Some(other),
        })
        .collect();
    let term = match b.term {
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid,
            x,
            x_ty,
            alts: alts
                .into_iter()
                .map(|a| match a {
                    Alt::Ctor(c, ab) => Alt::Ctor(c, prune_jps_go(ab, counts)),
                    Alt::Default(ab) => Alt::Default(prune_jps_go(ab, counts)),
                })
                .collect(),
        },
        t => t,
    };
    FnBody { instrs, term }
}

// =================================================================================================
// Pass 2: Self-Tail-Recursive Loop-Carried State Unpacking (`Prod`/`Ctor`/`Box` -> flat registers!)
// =================================================================================================

/// Inferred monomorphic shape of a loop-carried state parameter (`Prod` trees + `Box` scalars).
#[derive(Clone, Debug, PartialEq, Eq)]
enum StateTree {
    /// An object/tagged leaf carried as-is across iterations (e.g. `Nat : tobj`).
    Leaf(IrType),
    /// A heap-boxed scalar leaf (`UInt64`, `UInt8`, `UInt32`, `Float`, ...) carried UNBOXED!
    Boxed(IrType),
    /// A single-constructor heap product (`ci.usize == 0 && ci.ssize == 0`, e.g. `Prod.mk`).
    Ctor {
        info: CtorInfo,
        fields: Vec<StateTree>,
    },
}

impl StateTree {
    fn leaf_count(&self) -> usize {
        match self {
            StateTree::Leaf(_) | StateTree::Boxed(_) => 1,
            StateTree::Ctor { fields, .. } => fields.iter().map(Self::leaf_count).sum(),
        }
    }

    fn has_unpackable_shell(&self) -> bool {
        matches!(self, StateTree::Ctor { .. } | StateTree::Boxed(_))
    }

    fn collect_leaf_types(&self, out: &mut Vec<IrType>) {
        match self {
            StateTree::Leaf(t) | StateTree::Boxed(t) => out.push(t.clone()),
            StateTree::Ctor { fields, .. } => {
                for f in fields {
                    f.collect_leaf_types(out);
                }
            }
        }
    }
}

/// Checks if `F` is strictly self-tail-recursive (at least one tail self-call, zero non-tail
/// self-calls).
fn check_strict_tail_rec(b: &FnBody, me: &Name) -> (usize, bool) {
    let mut tail_calls = 0usize;
    let mut ok = true;
    fn walk(b: &FnBody, me: &Name, tail_calls: &mut usize, ok: &mut bool) {
        let len = b.instrs.len();
        for (idx, i) in b.instrs.iter().enumerate() {
            match i {
                Instr::Vdecl(x, _, Expr::Fap(f, _)) if f == me => {
                    if idx + 1 == len && b.term == Terminal::Ret(Arg::Var(*x)) {
                        *tail_calls += 1;
                    } else {
                        *ok = false;
                    }
                }
                Instr::Vdecl(_, _, Expr::Pap(f, _)) if f == me => {
                    *ok = false;
                }
                Instr::Jdecl(_, _, jb) => walk(jb, me, tail_calls, ok),
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            for a in alts {
                walk(a.body(), me, tail_calls, ok);
            }
        }
    }
    walk(b, me, &mut tail_calls, &mut ok);
    (tail_calls, ok)
}

/// Infers the `StateTree` of `root_var` by examining every `Proj` / `Unbox` / `Ctor` rebuild of
/// `root_var` inside `body`. Returns `None` if `root_var` has no unpackable `Ctor`/`Box` shape.
fn infer_state_tree(body: &FnBody, root_var: VarId, root_ty: &IrType) -> Option<StateTree> {
    // Collect `proj_kids[v][k] = proj_var` and `unbox_ty[v] = scalar_ty` and `ctor_info_for_size`.
    let mut proj_kids: FxMap<VarId, FxMap<u32, (VarId, IrType)>> = FxMap::default();
    let mut unbox_tys: FxMap<VarId, FxSet<IrType>> = FxMap::default();
    let mut ctor_by_arity: FxMap<u32, CtorInfo> = FxMap::default();
    let mut prod_ctor: Option<CtorInfo> = None;

    fn scan(
        b: &FnBody,
        proj_kids: &mut FxMap<VarId, FxMap<u32, (VarId, IrType)>>,
        unbox_tys: &mut FxMap<VarId, FxSet<IrType>>,
        ctor_by_arity: &mut FxMap<u32, CtorInfo>,
        prod_ctor: &mut Option<CtorInfo>,
    ) {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(x, ty, Expr::Proj(k, p)) => {
                    proj_kids
                        .entry(*p)
                        .or_default()
                        .entry(*k)
                        .or_insert((*x, ty.clone()));
                }
                Instr::Vdecl(_, ty, Expr::Unbox(p)) => {
                    unbox_tys.entry(*p).or_default().insert(ty.clone());
                }
                Instr::Vdecl(_, _, Expr::Ctor(ci, _))
                    if ci.is_ref() && ci.cidx == 0 && ci.usize == 0 && ci.ssize == 0 =>
                {
                    if ci.size == 2 && ci.name.to_string().ends_with("Prod.mk") {
                        *prod_ctor = Some(ci.clone());
                    }
                    ctor_by_arity.entry(ci.size).or_insert_with(|| ci.clone());
                }
                Instr::Jdecl(_, _, jb) => scan(jb, proj_kids, unbox_tys, ctor_by_arity, prod_ctor),
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            for a in alts {
                scan(a.body(), proj_kids, unbox_tys, ctor_by_arity, prod_ctor);
            }
        }
    }
    scan(
        body,
        &mut proj_kids,
        &mut unbox_tys,
        &mut ctor_by_arity,
        &mut prod_ctor,
    );

    fn build(
        v: VarId,
        ty: &IrType,
        depth: usize,
        proj_kids: &FxMap<VarId, FxMap<u32, (VarId, IrType)>>,
        unbox_tys: &FxMap<VarId, FxSet<IrType>>,
        ctor_by_arity: &FxMap<u32, CtorInfo>,
        prod_ctor: &Option<CtorInfo>,
    ) -> StateTree {
        if depth >= 8 {
            return StateTree::Leaf(ty.clone());
        }
        if let Some(kids) = proj_kids.get(&v) {
            let max_k = kids.keys().copied().max().unwrap_or(0);
            let arity = max_k + 1;
            // Require every slot `0..arity` to be projected and match a known 0-tag single-ctor
            // layout (like `Prod.mk`).
            let ci = if arity == 2 && prod_ctor.is_some() {
                prod_ctor.clone()
            } else {
                ctor_by_arity.get(&arity).cloned()
            };
            if let Some(ci) = ci
                && (0..arity).all(|k| kids.contains_key(&k))
            {
                let mut fields = Vec::with_capacity(arity as usize);
                for k in 0..arity {
                    let (kv, kty) = &kids[&k];
                    fields.push(build(
                        *kv,
                        kty,
                        depth + 1,
                        proj_kids,
                        unbox_tys,
                        ctor_by_arity,
                        prod_ctor,
                    ));
                }
                return StateTree::Ctor { info: ci, fields };
            }
        }
        if let Some(uts) = unbox_tys.get(&v)
            && uts.len() == 1
        {
            let ut = uts.iter().next().unwrap().clone();
            if ut.is_scalar() {
                return StateTree::Boxed(ut);
            }
        }
        StateTree::Leaf(ty.clone())
    }

    let tree = build(
        root_var,
        root_ty,
        0,
        &proj_kids,
        &unbox_tys,
        &ctor_by_arity,
        &prod_ctor,
    );
    if tree.has_unpackable_shell() && (2..=12).contains(&tree.leaf_count()) {
        Some(tree)
    } else if matches!(tree, StateTree::Boxed(_)) {
        Some(tree)
    } else {
        None
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum VObj {
    Ctor {
        info: CtorInfo,
        fields: Vec<Arg>,
        rc: u32,
    },
    Boxed {
        ty: IrType,
        raw: VarId,
        rc: u32,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct VState {
    heap: FxMap<VarId, VObj>,
    aliases: FxMap<VarId, Arg>,
    const_u8: FxMap<VarId, u8>,
}

impl VState {
    /// What `a` stands for, its aliases followed to the end: a name part of the way there may be
    /// one the lowered code does not define. An alias is added already resolved, to a name defined
    /// before it, so a chain has no cycle and is no longer than there are aliases.
    fn resolve_arg(&self, a: &Arg) -> Arg {
        let mut cur = a.clone();
        for _ in 0..=self.aliases.len() {
            let Arg::Var(v) = cur else { return cur };
            match self.aliases.get(&v) {
                Some(next) => cur = next.clone(),
                None => return cur,
            }
        }
        unreachable!("a cycle in the aliases of {a:?}")
    }

    fn resolve_var(&self, v: VarId) -> VarId {
        match self.resolve_arg(&Arg::Var(v)) {
            Arg::Var(y) => y,
            Arg::Erased => v,
        }
    }

    /// Decrements a virtual object by `n` (cascading to fields when `rc` reaches 0), emitting
    /// real `Dec` only for non-virtual object leaves!
    fn dec_virtual(&mut self, v: VarId, n: u32, out: &mut Vec<Instr>) -> bool {
        let v = self.resolve_var(v);
        let Some(obj) = self.heap.get_mut(&v) else {
            return false;
        };
        let rc = match obj {
            VObj::Ctor { rc, .. } | VObj::Boxed { rc, .. } => rc,
        };
        if *rc > n {
            *rc -= n;
            return true;
        }
        // `rc` drops to 0: free virtual shell and cascade to children!
        let dropped = self.heap.remove(&v).unwrap();
        if let VObj::Ctor { fields, .. } = dropped {
            for f in fields {
                if let Arg::Var(fv) = self.resolve_arg(&f)
                    && !self.dec_virtual(fv, 1, out)
                {
                    out.push(Instr::Dec {
                        x: fv,
                        n: 1,
                        check: true,
                        persistent: true,
                    });
                }
            }
        }
        true
    }

    /// Materializes a virtual object `v` (and recursively any virtual children) into real IR
    /// `Box`/`Ctor` instructions in `out` when `v` must escape (e.g. at loop exit `Ret`).
    fn materialize(&mut self, v: VarId, out: &mut Vec<Instr>) -> VarId {
        let v = self.resolve_var(v);
        let Some(obj) = self.heap.remove(&v) else {
            return v;
        };
        match obj {
            VObj::Boxed { ty, raw, rc } => {
                let raw = self.resolve_var(raw);
                out.push(Instr::Vdecl(v, IrType::TObject, Expr::Box(ty, raw)));
                if rc > 1 {
                    out.push(Instr::Inc {
                        x: v,
                        n: rc - 1,
                        check: true,
                        persistent: true,
                    });
                }
                v
            }
            VObj::Ctor { info, fields, rc } => {
                let mut real_fields = Vec::with_capacity(fields.len());
                for f in fields {
                    match self.resolve_arg(&f) {
                        Arg::Var(fv) => real_fields.push(Arg::Var(self.materialize(fv, out))),
                        Arg::Erased => real_fields.push(Arg::Erased),
                    }
                }
                out.push(Instr::Vdecl(
                    v,
                    IrType::Object,
                    Expr::Ctor(info, real_fields),
                ));
                if rc > 1 {
                    out.push(Instr::Inc {
                        x: v,
                        n: rc - 1,
                        check: true,
                        persistent: true,
                    });
                }
                v
            }
        }
    }

    /// Extracts flat leaf arguments matching `tree` from virtual `root`, removing `root`'s
    /// virtual shells (requiring `rc == 1` at every shell so zero live aliases are broken!).
    fn extract_tree(&mut self, tree: &StateTree, root: &Arg, out_leaves: &mut Vec<Arg>) -> bool {
        let r = self.resolve_arg(root);
        match tree {
            StateTree::Leaf(_) => {
                // Must NOT still be a virtual object; if it is, fail (let outer caller abort).
                if let Arg::Var(v) = r
                    && self.heap.contains_key(&v)
                {
                    return false;
                }
                out_leaves.push(r);
                true
            }
            StateTree::Boxed(bt) => {
                let Arg::Var(v) = r else { return false };
                let Some(VObj::Boxed { ty, raw, rc }) = self.heap.get(&v) else {
                    return false;
                };
                if ty != bt || *rc != 1 {
                    return false;
                }
                let raw = self.resolve_var(*raw);
                self.heap.remove(&v);
                out_leaves.push(Arg::Var(raw));
                true
            }
            StateTree::Ctor { info, fields } => {
                let Arg::Var(v) = r else { return false };
                let Some(VObj::Ctor {
                    info: vci,
                    fields: vfields,
                    rc,
                }) = self.heap.get(&v)
                else {
                    return false;
                };
                if vci.cidx != info.cidx
                    || vci.size != info.size
                    || vci.usize != info.usize
                    || vci.ssize != info.ssize
                    || *rc != 1
                    || vfields.len() != fields.len()
                {
                    return false;
                }
                let vfields = vfields.clone();
                self.heap.remove(&v);
                for (sub_tree, sub_arg) in fields.iter().zip(vfields.iter()) {
                    if !self.extract_tree(sub_tree, sub_arg, out_leaves) {
                        return false;
                    }
                }
                true
            }
        }
    }
}

/// Inserts virtual shells for `tree` backed by `leaf_vars` into `vstate`, returning the root
/// virtual `VarId`.
fn build_virtual_tree(
    tree: &StateTree,
    leaf_vars: &[VarId],
    leaf_cursor: &mut usize,
    next_var: &mut u32,
    vstate: &mut VState,
) -> VarId {
    match tree {
        StateTree::Leaf(_) => {
            let v = leaf_vars[*leaf_cursor];
            *leaf_cursor += 1;
            v
        }
        StateTree::Boxed(ty) => {
            let raw = leaf_vars[*leaf_cursor];
            *leaf_cursor += 1;
            *next_var += 1;
            let bv = *next_var;
            vstate.heap.insert(
                bv,
                VObj::Boxed {
                    ty: ty.clone(),
                    raw,
                    rc: 1,
                },
            );
            bv
        }
        StateTree::Ctor { info, fields } => {
            let mut fargs = Vec::with_capacity(fields.len());
            for f in fields {
                let fv = build_virtual_tree(f, leaf_vars, leaf_cursor, next_var, vstate);
                fargs.push(Arg::Var(fv));
            }
            *next_var += 1;
            let cv = *next_var;
            vstate.heap.insert(
                cv,
                VObj::Ctor {
                    info: info.clone(),
                    fields: fargs,
                    rc: 1,
                },
            );
            cv
        }
    }
}

/// Emits the entry-wrapper unpacking code for `tree` starting from owned `root_var`:
/// projects all leaves, `unbox`es `Boxed` leaves, `inc`s `Leaf` object leaves, and emits a single
/// `dec root_var` at the end (100% sound for BOTH unique and shared callers!).
fn emit_wrapper_unpack(
    tree: &StateTree,
    root_var: VarId,
    next_var: &mut u32,
    out: &mut Vec<Instr>,
    leaf_args: &mut Vec<Arg>,
) {
    match tree {
        StateTree::Leaf(ty) => {
            if ty.is_obj() {
                out.push(Instr::Inc {
                    x: root_var,
                    n: 1,
                    check: true,
                    persistent: true,
                });
            }
            leaf_args.push(Arg::Var(root_var));
        }
        StateTree::Boxed(ty) => {
            *next_var += 1;
            let u = *next_var;
            out.push(Instr::Vdecl(u, ty.clone(), Expr::Unbox(root_var)));
            leaf_args.push(Arg::Var(u));
        }
        StateTree::Ctor { fields, .. } => {
            for (k, sub) in fields.iter().enumerate() {
                *next_var += 1;
                let pv = *next_var;
                out.push(Instr::Vdecl(
                    pv,
                    IrType::TObject,
                    Expr::Proj(k as u32, root_var),
                ));
                emit_wrapper_unpack(sub, pv, next_var, out, leaf_args);
            }
        }
    }
}

struct LoopLowerCx<'a> {
    orig_name: &'a Name,
    worker_name: &'a Name,
    state_idx: usize,
    tree: &'a StateTree,
    virtual_ctors: FxSet<(u32, u32)>, // `(cidx, size)` layouts safe to virtualize (from `tree`)
    jp_defs: FxMap<JoinPointId, (Vec<Param>, FnBody)>,
    /// Shared (non-inlined) JPs already lowered under a recorded `VState` snapshot.
    shared_jp_states: FxMap<JoinPointId, VState>,
    next_var: u32,
    next_jp: u32,
    tail_rewrites: usize,
    steps: usize,
    failed: bool,
}

fn collect_tree_ctors(tree: &StateTree, set: &mut FxSet<(u32, u32)>) {
    if let StateTree::Ctor { info, fields } = tree {
        set.insert((info.cidx, info.size));
        for f in fields {
            collect_tree_ctors(f, set);
        }
    }
}

impl<'a> LoopLowerCx<'a> {
    fn materialize_args(&self, args: &[Arg], st: &mut VState, out: &mut Vec<Instr>) -> Vec<Arg> {
        args.iter()
            .map(|a| match st.resolve_arg(a) {
                Arg::Var(v) => Arg::Var(st.materialize(v, out)),
                Arg::Erased => Arg::Erased,
            })
            .collect()
    }

    fn lower_body(&mut self, b: &FnBody, st: &mut VState) -> FnBody {
        const MAX_LOWER_STEPS: usize = 512;
        self.steps += 1;
        if self.steps > MAX_LOWER_STEPS || self.failed {
            self.failed = true;
            return FnBody {
                instrs: Vec::new(),
                term: Terminal::Unreachable,
            };
        }
        let mut out = Vec::with_capacity(b.instrs.len());
        let len = b.instrs.len();
        for (idx, instr) in b.instrs.iter().enumerate() {
            if self.failed {
                return FnBody {
                    instrs: Vec::new(),
                    term: Terminal::Unreachable,
                };
            }
            match instr {
                Instr::Jdecl(j, ps, jb) => {
                    // Count jumps to `j` in the rest of `b`: if `j` is single-use OR takes a
                    // virtual param OR discriminates a virtual param, store it in `jp_defs` to
                    // inline at `Jmp`; otherwise lower it ONCE under the current `st` snapshot!
                    let rest = FnBody {
                        instrs: b.instrs[idx + 1..].to_vec(),
                        term: b.term.clone(),
                    };
                    let mut jc = FxMap::default();
                    count_jmps(&rest, &mut jc);
                    let uses = jc.get(j).copied().unwrap_or(0);
                    if uses == 0 {
                        continue;
                    }
                    // Inline single-use JPs AND parameterized JPs (such as Lean's `isShared` reuse
                    // join points `block_1 (slot, shared)` which syntactically have 2 jumps, one of
                    // which is dead once `isShared` folds to 0!).
                    if uses == 1 || !ps.is_empty() {
                        self.jp_defs.insert(*j, (ps.clone(), jb.clone()));
                        continue;
                    }
                    // Zero-param multi-use JP (e.g. `block_7`, `block_8` in `scanRun`!): lower once
                    // under `st.clone()` and remember the snapshot so every `Jmp` verifies state match!
                    let snap = st.clone();
                    let mut jst = st.clone();
                    for p in ps {
                        jst.aliases.remove(&p.x);
                        jst.const_u8.remove(&p.x);
                        jst.heap.remove(&p.x);
                    }
                    let lowered_jb = self.lower_body(jb, &mut jst);
                    self.shared_jp_states.insert(*j, snap);
                    out.push(Instr::Jdecl(*j, ps.clone(), lowered_jb));
                }
                Instr::Vdecl(x, ty, Expr::Fap(f, args))
                    if f == self.orig_name
                        && idx + 1 == len
                        && b.term == Terminal::Ret(Arg::Var(*x)) =>
                {
                    // SELF-TAIL-CALL! Extract flat leaves directly from `st`!
                    let mut new_args = Vec::with_capacity(args.len() + self.tree.leaf_count());
                    for (ai, a) in args.iter().enumerate() {
                        if ai == self.state_idx {
                            let mut leaves = Vec::new();
                            if !st.extract_tree(self.tree, a, &mut leaves) {
                                self.failed = true;
                                return FnBody {
                                    instrs: Vec::new(),
                                    term: Terminal::Unreachable,
                                };
                            }
                            new_args.extend(leaves);
                        } else {
                            match st.resolve_arg(a) {
                                Arg::Var(v) => new_args.push(Arg::Var(st.materialize(v, &mut out))),
                                Arg::Erased => new_args.push(Arg::Erased),
                            }
                        }
                    }
                    // Safety: no leftover virtual allocations may leak across the tail call!
                    if !st.heap.is_empty() {
                        self.failed = true;
                        return FnBody {
                            instrs: Vec::new(),
                            term: Terminal::Unreachable,
                        };
                    }
                    self.tail_rewrites += 1;
                    out.push(Instr::Vdecl(
                        *x,
                        ty.clone(),
                        Expr::Fap(self.worker_name.clone(), new_args),
                    ));
                    return FnBody {
                        instrs: out,
                        term: Terminal::Ret(Arg::Var(*x)),
                    };
                }
                Instr::Vdecl(x, ty, Expr::Ctor(ci, args))
                    if ci.is_ref()
                        && ci.usize == 0
                        && ci.ssize == 0
                        && self.virtual_ctors.contains(&(ci.cidx, ci.size)) =>
                {
                    let rargs = args.iter().map(|a| st.resolve_arg(a)).collect();
                    st.heap.insert(
                        *x,
                        VObj::Ctor {
                            info: ci.clone(),
                            fields: rargs,
                            rc: 1,
                        },
                    );
                    let _ = ty;
                }
                Instr::Vdecl(x, _, Expr::Box(bt, raw)) if bt.is_scalar() => {
                    let rraw = st.resolve_var(*raw);
                    st.heap.insert(
                        *x,
                        VObj::Boxed {
                            ty: bt.clone(),
                            raw: rraw,
                            rc: 1,
                        },
                    );
                }
                Instr::Vdecl(x, ty, Expr::Proj(k, p)) => {
                    let Arg::Var(rp) = st.resolve_arg(&Arg::Var(*p)) else {
                        self.failed = true;
                        return FnBody {
                            instrs: Vec::new(),
                            term: Terminal::Unreachable,
                        };
                    };
                    if let Some(VObj::Ctor { fields, .. }) = st.heap.get(&rp)
                        && let Some(fa) = fields.get(*k as usize)
                    {
                        let rfa = st.resolve_arg(fa);
                        st.aliases.insert(*x, rfa);
                        continue;
                    }
                    if st.heap.contains_key(&rp) {
                        self.failed = true;
                        return FnBody {
                            instrs: Vec::new(),
                            term: Terminal::Unreachable,
                        };
                    }
                    out.push(Instr::Vdecl(*x, ty.clone(), Expr::Proj(*k, rp)));
                }
                Instr::Vdecl(x, ty, Expr::Unbox(p)) => {
                    let Arg::Var(rp) = st.resolve_arg(&Arg::Var(*p)) else {
                        self.failed = true;
                        return FnBody {
                            instrs: Vec::new(),
                            term: Terminal::Unreachable,
                        };
                    };
                    if let Some(VObj::Boxed { raw, .. }) = st.heap.get(&rp) {
                        let rraw = st.resolve_var(*raw);
                        st.aliases.insert(*x, Arg::Var(rraw));
                        continue;
                    }
                    if st.heap.contains_key(&rp) {
                        self.failed = true;
                        return FnBody {
                            instrs: Vec::new(),
                            term: Terminal::Unreachable,
                        };
                    }
                    out.push(Instr::Vdecl(*x, ty.clone(), Expr::Unbox(rp)));
                }
                Instr::Vdecl(x, ty, Expr::IsShared(p)) => {
                    let Arg::Var(rp) = st.resolve_arg(&Arg::Var(*p)) else {
                        self.failed = true;
                        return FnBody {
                            instrs: Vec::new(),
                            term: Terminal::Unreachable,
                        };
                    };
                    if let Some(obj) = st.heap.get(&rp) {
                        let rc = match obj {
                            VObj::Ctor { rc, .. } | VObj::Boxed { rc, .. } => *rc,
                        };
                        let c = u8::from(rc > 1);
                        st.const_u8.insert(*x, c);
                        out.push(Instr::Vdecl(
                            *x,
                            ty.clone(),
                            Expr::Lit(LitVal::Num(Nat::Small(u64::from(c))), LitObj(0)),
                        ));
                        continue;
                    }
                    out.push(Instr::Vdecl(*x, ty.clone(), Expr::IsShared(rp)));
                }
                Instr::Vdecl(x, ty, e) => {
                    let e2 = match e {
                        Expr::Ctor(ci, args) => {
                            Expr::Ctor(ci.clone(), self.materialize_args(args, st, &mut out))
                        }
                        Expr::Fap(f, args) => {
                            Expr::Fap(f.clone(), self.materialize_args(args, st, &mut out))
                        }
                        Expr::Pap(f, args) => {
                            Expr::Pap(f.clone(), self.materialize_args(args, st, &mut out))
                        }
                        Expr::Ap(f, args) => {
                            let rf = st.materialize(*f, &mut out);
                            Expr::Ap(rf, self.materialize_args(args, st, &mut out))
                        }
                        Expr::Reset(n, p) => {
                            let rp = st.materialize(*p, &mut out);
                            Expr::Reset(*n, rp)
                        }
                        Expr::Reuse(p, ci, upd, args) => {
                            let rp = st.materialize(*p, &mut out);
                            Expr::Reuse(
                                rp,
                                ci.clone(),
                                *upd,
                                self.materialize_args(args, st, &mut out),
                            )
                        }
                        Expr::UProj(k, p) => Expr::UProj(*k, st.materialize(*p, &mut out)),
                        Expr::SProj(n, o, p) => Expr::SProj(*n, *o, st.materialize(*p, &mut out)),
                        Expr::Box(bt, p) => Expr::Box(bt.clone(), st.resolve_var(*p)),
                        Expr::Lit(v, o) => Expr::Lit(v.clone(), *o),
                        Expr::Proj(..) | Expr::Unbox(_) | Expr::IsShared(_) => unreachable!(),
                    };
                    out.push(Instr::Vdecl(*x, ty.clone(), e2));
                }
                Instr::Inc {
                    x,
                    n,
                    check,
                    persistent,
                } => {
                    let Arg::Var(rx) = st.resolve_arg(&Arg::Var(*x)) else {
                        continue;
                    };
                    if let Some(obj) = st.heap.get_mut(&rx) {
                        match obj {
                            VObj::Ctor { rc, .. } | VObj::Boxed { rc, .. } => *rc += *n,
                        }
                        continue;
                    }
                    out.push(Instr::Inc {
                        x: rx,
                        n: *n,
                        check: *check,
                        persistent: *persistent,
                    });
                }
                Instr::Dec {
                    x,
                    n,
                    check,
                    persistent,
                } => {
                    let Arg::Var(rx) = st.resolve_arg(&Arg::Var(*x)) else {
                        continue;
                    };
                    if st.dec_virtual(rx, *n, &mut out) {
                        continue;
                    }
                    out.push(Instr::Dec {
                        x: rx,
                        n: *n,
                        check: *check,
                        persistent: *persistent,
                    });
                }
                Instr::Del(x) => {
                    let Arg::Var(rx) = st.resolve_arg(&Arg::Var(*x)) else {
                        continue;
                    };
                    if let Some(obj) = st.heap.get(&rx) {
                        let rc = match obj {
                            VObj::Ctor { rc, .. } | VObj::Boxed { rc, .. } => *rc,
                        };
                        if rc == 1 {
                            st.heap.remove(&rx);
                            continue;
                        }
                        self.failed = true;
                        return FnBody {
                            instrs: Vec::new(),
                            term: Terminal::Unreachable,
                        };
                    }
                    out.push(Instr::Del(rx));
                }
                Instr::Set(x, k, a) => {
                    let rx = st.resolve_var(*x);
                    let ra = st.resolve_arg(a);
                    if let Some(VObj::Ctor { fields, rc, .. }) = st.heap.get_mut(&rx) {
                        if *rc == 1 && (*k as usize) < fields.len() {
                            fields[*k as usize] = ra;
                            continue;
                        }
                        // Shared virtual ctor mutated via `Set` — materialize first!
                        let mx = st.materialize(rx, &mut out);
                        let ma = match ra {
                            Arg::Var(v) => Arg::Var(st.materialize(v, &mut out)),
                            Arg::Erased => Arg::Erased,
                        };
                        out.push(Instr::Set(mx, *k, ma));
                        continue;
                    }
                    let ma = match ra {
                        Arg::Var(v) => Arg::Var(st.materialize(v, &mut out)),
                        Arg::Erased => Arg::Erased,
                    };
                    out.push(Instr::Set(rx, *k, ma));
                }
                Instr::SetTag(x, c) => {
                    let rx = st.materialize(*x, &mut out);
                    out.push(Instr::SetTag(rx, *c));
                }
                Instr::USet(x, k, y) => {
                    let rx = st.materialize(*x, &mut out);
                    let ry = st.resolve_var(*y);
                    out.push(Instr::USet(rx, *k, ry));
                }
                Instr::SSet(x, n, o, y, ty) => {
                    let rx = st.materialize(*x, &mut out);
                    let ry = st.resolve_var(*y);
                    out.push(Instr::SSet(rx, *n, *o, ry, ty.clone()));
                }
            }
        }

        let term = match &b.term {
            Terminal::Ret(a) => {
                let ra = match st.resolve_arg(a) {
                    Arg::Var(v) => Arg::Var(st.materialize(v, &mut out)),
                    Arg::Erased => Arg::Erased,
                };
                if !st.heap.is_empty() {
                    self.failed = true;
                    return FnBody {
                        instrs: Vec::new(),
                        term: Terminal::Unreachable,
                    };
                }
                Terminal::Ret(ra)
            }
            Terminal::Jmp(j, args) => {
                if let Some((ps, jb)) = self.jp_defs.get(j).cloned() {
                    let jb_fresh = alpha_rename_body(&jb, &mut self.next_var, &mut self.next_jp);
                    for (p, a) in ps.iter().zip(args.iter()) {
                        let ra = st.resolve_arg(a);
                        if let Arg::Var(av) = ra
                            && let Some(&c) = st.const_u8.get(&av)
                        {
                            st.const_u8.insert(p.x, c);
                        }
                        st.aliases.insert(p.x, ra);
                    }
                    let jb2 = self.lower_body(&jb_fresh, st);
                    out.extend(jb2.instrs);
                    return FnBody {
                        instrs: out,
                        term: jb2.term,
                    };
                }
                if let Some(snap) = self.shared_jp_states.get(j) {
                    // Verify `st.heap` matches the snapshot under which `j` was lowered, AND no
                    // virtual object is passed as a JP arg (only materialized/real args).
                    if st.heap != snap.heap {
                        self.failed = true;
                        return FnBody {
                            instrs: Vec::new(),
                            term: Terminal::Unreachable,
                        };
                    }
                    let rargs: Vec<Arg> = args.iter().map(|a| st.resolve_arg(a)).collect();
                    if rargs
                        .iter()
                        .any(|a| matches!(a, Arg::Var(v) if st.heap.contains_key(v)))
                    {
                        self.failed = true;
                        return FnBody {
                            instrs: Vec::new(),
                            term: Terminal::Unreachable,
                        };
                    }
                    Terminal::Jmp(*j, rargs)
                } else {
                    self.failed = true;
                    return FnBody {
                        instrs: Vec::new(),
                        term: Terminal::Unreachable,
                    };
                }
            }
            Terminal::Case { tid, x, x_ty, alts } => {
                let rx = st.resolve_var(*x);
                if let Some(&c) = st.const_u8.get(&rx) {
                    let chosen = alts
                        .iter()
                        .find(|a| matches!(a, Alt::Ctor(ci, _) if ci.cidx == u32::from(c)))
                        .or_else(|| alts.iter().find(|a| matches!(a, Alt::Default(_))));
                    if let Some(alt) = chosen {
                        let ab = self.lower_body(alt.body(), st);
                        out.extend(ab.instrs);
                        return FnBody {
                            instrs: out,
                            term: ab.term,
                        };
                    }
                }
                let rx = st.materialize(rx, &mut out);
                let mut new_alts = Vec::with_capacity(alts.len());
                for a in alts {
                    let mut child_st = st.clone();
                    if let Alt::Ctor(c, _) = a
                        && !c.is_ref()
                        && c.cidx <= 255
                    {
                        child_st.const_u8.insert(rx, c.cidx as u8);
                    }
                    let ab = self.lower_body(a.body(), &mut child_st);
                    new_alts.push(match a {
                        Alt::Ctor(c, _) => Alt::Ctor(c.clone(), ab),
                        Alt::Default(_) => Alt::Default(ab),
                    });
                }
                Terminal::Case {
                    tid: tid.clone(),
                    x: rx,
                    x_ty: x_ty.clone(),
                    alts: new_alts,
                }
            }
            Terminal::Unreachable => Terminal::Unreachable,
        };

        FnBody { instrs: out, term }
    }
}

/// Attempts to split a self-tail-recursive function `d` whose loop-carried state parameter has a
/// `Prod`/`Ctor`/`Box` shape into `(entry_wrapper, Linkage::Local worker)`.
fn try_unpack_tail_loop(d: &Decl) -> Option<(Decl, Decl)> {
    let Decl::Fdecl {
        name,
        params,
        ty,
        body,
        info,
    } = d
    else {
        return None;
    };
    let (tail_calls, strict) = check_strict_tail_rec(body, name);
    if !strict || tail_calls == 0 {
        return None;
    }

    // Find the first owned object parameter with a non-trivial `StateTree`.
    let (state_idx, tree) = params.iter().enumerate().find_map(|(idx, p)| {
        if p.borrow || !p.ty.is_obj() {
            return None;
        }
        let t = infer_state_tree(body, p.x, &p.ty)?;
        Some((idx, t))
    })?;

    let worker_name = name.str("_slean_loop");
    let (mut next_var, next_jp) = recompute_max_ids(params, body);

    // Build flattened worker params: keep all other params, replace `params[state_idx]` with the
    // unpacked scalar/leaf parameters!
    let mut leaf_types = Vec::new();
    tree.collect_leaf_types(&mut leaf_types);
    let mut worker_params = Vec::with_capacity(params.len() - 1 + leaf_types.len());
    let mut leaf_vars = Vec::with_capacity(leaf_types.len());
    for (idx, p) in params.iter().enumerate() {
        if idx == state_idx {
            for lt in &leaf_types {
                next_var += 1;
                leaf_vars.push(next_var);
                worker_params.push(Param {
                    x: next_var,
                    borrow: false,
                    ty: lt.clone(),
                });
            }
        } else {
            worker_params.push(p.clone());
        }
    }

    // Initialize `VState` with virtual `tree` rooted at `params[state_idx].x`.
    let mut vstate = VState {
        heap: FxMap::default(),
        aliases: FxMap::default(),
        const_u8: FxMap::default(),
    };
    let mut cursor = 0usize;
    let root_virt = build_virtual_tree(&tree, &leaf_vars, &mut cursor, &mut next_var, &mut vstate);
    vstate
        .aliases
        .insert(params[state_idx].x, Arg::Var(root_virt));

    let mut virtual_ctors = FxSet::default();
    collect_tree_ctors(&tree, &mut virtual_ctors);

    let mut cx = LoopLowerCx {
        orig_name: name,
        worker_name: &worker_name,
        state_idx,
        tree: &tree,
        virtual_ctors,
        jp_defs: FxMap::default(),
        shared_jp_states: FxMap::default(),
        next_var,
        next_jp,
        tail_rewrites: 0,
        steps: 0,
        failed: false,
    };

    let worker_body = cx.lower_body(body, &mut vstate);
    if cx.failed || cx.tail_rewrites == 0 {
        return None;
    }
    if let Err(bad_v) = super::verify_vars_defined(&worker_params, &worker_body) {
        slean_base::logln!(
            "jit",
            "cross-inline loop-unpack skipped {name}: undefined var/jp {bad_v}"
        );
        return None;
    }

    let (w_mv, w_mj) = recompute_max_ids(&worker_params, &worker_body);
    let mut worker_info = info.clone();
    worker_info.max_var = w_mv;
    worker_info.max_jp = w_mj;
    let worker = Decl::Fdecl {
        name: worker_name.clone(),
        params: worker_params,
        ty: ty.clone(),
        body: worker_body,
        info: worker_info,
    };

    // Build thin entry wrapper preserving the exact external ABI of `name`:
    let mut wrap_next_var = params.iter().map(|p| p.x).max().unwrap_or(0);
    let mut wrap_instrs = Vec::new();
    let mut call_args = Vec::with_capacity(params.len() - 1 + leaf_types.len());
    for (idx, p) in params.iter().enumerate() {
        if idx == state_idx {
            emit_wrapper_unpack(
                &tree,
                p.x,
                &mut wrap_next_var,
                &mut wrap_instrs,
                &mut call_args,
            );
            wrap_instrs.push(Instr::Dec {
                x: p.x,
                n: 1,
                check: true,
                persistent: true,
            });
        } else {
            call_args.push(Arg::Var(p.x));
        }
    }
    wrap_next_var += 1;
    let res_var = wrap_next_var;
    wrap_instrs.push(Instr::Vdecl(
        res_var,
        ty.clone(),
        Expr::Fap(worker_name, call_args),
    ));
    let wrap_body = FnBody {
        instrs: wrap_instrs,
        term: Terminal::Ret(Arg::Var(res_var)),
    };
    let (r_mv, r_mj) = recompute_max_ids(params, &wrap_body);
    let mut wrap_info = info.clone();
    wrap_info.max_var = r_mv;
    wrap_info.max_jp = r_mj;
    let wrapper = Decl::Fdecl {
        name: name.clone(),
        params: params.clone(),
        ty: ty.clone(),
        body: wrap_body,
        info: wrap_info,
    };

    Some((wrapper, worker))
}

// =================================================================================================
// =================================================================================================
// Pass 2b: Loop-invariant pure-call hoisting (LICM via spec 047 FR10 `DeclFacts::pure`)
// =================================================================================================

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum PureScalarLit {
    Small(u64, LitObj, IrType),
    NullaryCtor(Name, u32, IrType),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum LicmArg {
    Erased,
    InvParam(VarId),
    Lit(PureScalarLit),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct LicmCallKey {
    callee: Name,
    ty: IrType,
    args: Vec<LicmArg>,
}

/// Checks self-calls in `b`: returns `(tail_calls, non_tail_calls)` and intersects invariant
/// unboxed-scalar params (parameters passed unchanged at every self-tail-call).
fn analyze_self_tail_calls(
    name: &Name,
    b: &FnBody,
    params: &[Param],
    inv_mask: &mut Vec<bool>,
) -> (usize, usize) {
    let mut tail = 0usize;
    let mut non_tail = 0usize;
    let len = b.instrs.len();
    for (idx, instr) in b.instrs.iter().enumerate() {
        match instr {
            Instr::Jdecl(_, _, jb) => {
                let (t, nt) = analyze_self_tail_calls(name, jb, params, inv_mask);
                tail += t;
                non_tail += nt;
            }
            Instr::Vdecl(x, _, Expr::Fap(f, args)) if f == name => {
                if idx + 1 == len && b.term == Terminal::Ret(Arg::Var(*x)) {
                    tail += 1;
                    for (i, (p, inv)) in params.iter().zip(inv_mask.iter_mut()).enumerate() {
                        if *inv && args.get(i) != Some(&Arg::Var(p.x)) {
                            *inv = false;
                        }
                    }
                } else {
                    non_tail += 1;
                }
            }
            Instr::Vdecl(_, _, Expr::Pap(f, _)) if f == name => {
                non_tail += 1;
            }
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            let (t, nt) = analyze_self_tail_calls(name, a.body(), params, inv_mask);
            tail += t;
            non_tail += nt;
        }
    }
    (tail, non_tail)
}

fn collect_scalar_lits(b: &FnBody, lits: &mut FxMap<VarId, PureScalarLit>) {
    for instr in &b.instrs {
        match instr {
            Instr::Jdecl(_, _, jb) => collect_scalar_lits(jb, lits),
            Instr::Vdecl(x, ty, Expr::Lit(LitVal::Num(Nat::Small(n)), obj)) => {
                lits.insert(*x, PureScalarLit::Small(*n, *obj, ty.clone()));
            }
            Instr::Vdecl(x, ty, Expr::Ctor(ci, args)) if !ci.is_ref() && args.is_empty() => {
                lits.insert(
                    *x,
                    PureScalarLit::NullaryCtor(ci.name.clone(), ci.cidx, ty.clone()),
                );
            }
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            collect_scalar_lits(a.body(), lits);
        }
    }
}

fn collect_hoistable_pure_calls(
    self_name: &Name,
    b: &FnBody,
    inv_params: &FxSet<VarId>,
    lits: &FxMap<VarId, PureScalarLit>,
    facts: &dyn Fn(&Name) -> Option<Arc<crate::facts::DeclFacts>>,
    out: &mut Vec<LicmCallKey>,
    seen: &mut FxSet<LicmCallKey>,
) {
    const MAX_HOISTED: usize = 8;
    for instr in &b.instrs {
        match instr {
            Instr::Jdecl(_, _, jb) => {
                collect_hoistable_pure_calls(self_name, jb, inv_params, lits, facts, out, seen);
            }
            Instr::Vdecl(_, ty, Expr::Fap(f, args))
                if !args.is_empty()
                    && f != self_name
                    && !ty.is_obj()
                    && !matches!(ty, IrType::Erased)
                    && facts(f).is_some_and(|df| df.pure) =>
            {
                let mut largs = Vec::with_capacity(args.len());
                let mut ok = true;
                for a in args {
                    match a {
                        Arg::Erased => largs.push(LicmArg::Erased),
                        Arg::Var(v) if inv_params.contains(v) => largs.push(LicmArg::InvParam(*v)),
                        Arg::Var(v) => {
                            if let Some(lit) = lits.get(v) {
                                largs.push(LicmArg::Lit(lit.clone()));
                            } else {
                                ok = false;
                                break;
                            }
                        }
                    }
                }
                if ok && out.len() < MAX_HOISTED {
                    let key = LicmCallKey {
                        callee: f.clone(),
                        ty: ty.clone(),
                        args: largs,
                    };
                    if seen.insert(key.clone()) {
                        out.push(key);
                    }
                }
            }
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            collect_hoistable_pure_calls(self_name, a.body(), inv_params, lits, facts, out, seen);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn rewrite_licm_worker_body(
    self_name: &Name,
    worker_name: &Name,
    b: &FnBody,
    inv_params: &FxSet<VarId>,
    lits: &FxMap<VarId, PureScalarLit>,
    key_to_param: &FxMap<LicmCallKey, VarId>,
    hoisted_params: &[VarId],
    var_map: &mut FxMap<VarId, Arg>,
) -> FnBody {
    let mut instrs = Vec::with_capacity(b.instrs.len());
    let len = b.instrs.len();
    for (idx, instr) in b.instrs.iter().enumerate() {
        match instr {
            Instr::Jdecl(j, ps, jb) => {
                let jb2 = rewrite_licm_worker_body(
                    self_name,
                    worker_name,
                    jb,
                    inv_params,
                    lits,
                    key_to_param,
                    hoisted_params,
                    var_map,
                );
                instrs.push(Instr::Jdecl(*j, ps.clone(), jb2));
            }
            Instr::Vdecl(x, ty, Expr::Fap(f, args))
                if f == self_name && idx + 1 == len && b.term == Terminal::Ret(Arg::Var(*x)) =>
            {
                let mut new_args = args.clone();
                for &hp in hoisted_params {
                    new_args.push(Arg::Var(hp));
                }
                instrs.push(Instr::Vdecl(
                    *x,
                    ty.clone(),
                    Expr::Fap(worker_name.clone(), new_args),
                ));
            }
            Instr::Vdecl(x, ty, Expr::Fap(f, args))
                if !args.is_empty() && f != self_name && !ty.is_obj() =>
            {
                let mut largs = Vec::with_capacity(args.len());
                let mut ok = true;
                for a in args {
                    match a {
                        Arg::Erased => largs.push(LicmArg::Erased),
                        Arg::Var(v) if inv_params.contains(v) => largs.push(LicmArg::InvParam(*v)),
                        Arg::Var(v) => {
                            if let Some(lit) = lits.get(v) {
                                largs.push(LicmArg::Lit(lit.clone()));
                            } else {
                                ok = false;
                                break;
                            }
                        }
                    }
                }
                if ok {
                    let key = LicmCallKey {
                        callee: f.clone(),
                        ty: ty.clone(),
                        args: largs,
                    };
                    if let Some(&hp) = key_to_param.get(&key) {
                        var_map.insert(*x, Arg::Var(hp));
                        continue;
                    }
                }
                instrs.push(instr.clone());
            }
            other => instrs.push(other.clone()),
        }
    }
    let term = match &b.term {
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid: tid.clone(),
            x: *x,
            x_ty: x_ty.clone(),
            alts: alts
                .iter()
                .map(|a| match a {
                    Alt::Ctor(ci, ab) => Alt::Ctor(
                        ci.clone(),
                        rewrite_licm_worker_body(
                            self_name,
                            worker_name,
                            ab,
                            inv_params,
                            lits,
                            key_to_param,
                            hoisted_params,
                            var_map,
                        ),
                    ),
                    Alt::Default(ab) => Alt::Default(rewrite_licm_worker_body(
                        self_name,
                        worker_name,
                        ab,
                        inv_params,
                        lits,
                        key_to_param,
                        hoisted_params,
                        var_map,
                    )),
                })
                .collect(),
        },
        other => other.clone(),
    };
    FnBody { instrs, term }
}

/// Hoists loop-invariant proof-free pure unboxed-scalar calls (`DeclFacts::pure`, spec 047 FR10)
/// out of a strict self-tail-recursive loop `decl` into a thin entry wrapper + `Linkage::Local`
/// `<name>._slean_licm` worker.
fn try_hoist_pure_loop_calls(
    decl: &Decl,
    facts: &dyn Fn(&Name) -> Option<Arc<crate::facts::DeclFacts>>,
) -> Option<(Decl, Decl)> {
    let Decl::Fdecl {
        name,
        params,
        ty,
        body,
        info,
    } = decl
    else {
        return None;
    };
    let mut inv_mask: Vec<bool> = params
        .iter()
        .map(|p| !p.ty.is_obj() && !matches!(p.ty, IrType::Erased))
        .collect();
    let (tail, non_tail) = analyze_self_tail_calls(name, body, params, &mut inv_mask);
    if tail == 0 || non_tail > 0 {
        return None;
    }
    let inv_params: FxSet<VarId> = params
        .iter()
        .zip(&inv_mask)
        .filter_map(|(p, &inv)| inv.then_some(p.x))
        .collect();
    let mut lits = FxMap::default();
    collect_scalar_lits(body, &mut lits);
    let mut hoisted = Vec::new();
    let mut seen = FxSet::default();
    collect_hoistable_pure_calls(
        name,
        body,
        &inv_params,
        &lits,
        facts,
        &mut hoisted,
        &mut seen,
    );
    if hoisted.is_empty() {
        return None;
    }

    let worker_name = name.str("_slean_licm");
    let (mut next_var, _) = recompute_max_ids(params, body);
    let mut worker_params = params.clone();
    let mut hoisted_param_ids = Vec::with_capacity(hoisted.len());
    let mut key_to_param = FxMap::with_capacity_and_hasher(hoisted.len(), Default::default());
    for key in &hoisted {
        next_var += 1;
        let hp = next_var;
        worker_params.push(Param {
            x: hp,
            borrow: false,
            ty: key.ty.clone(),
        });
        hoisted_param_ids.push(hp);
        key_to_param.insert(key.clone(), hp);
    }

    let mut var_map = FxMap::default();
    let raw_worker_body = rewrite_licm_worker_body(
        name,
        &worker_name,
        body,
        &inv_params,
        &lits,
        &key_to_param,
        &hoisted_param_ids,
        &mut var_map,
    );
    if var_map.is_empty() {
        return None;
    }
    let worker_body = subst_vars(&raw_worker_body, &var_map);
    if crate::opt::verify_vars_defined(&worker_params, &worker_body).is_err() {
        return None;
    }

    let mut w_next_var = params.iter().map(|p| p.x).max().unwrap_or(0);
    let mut w_instrs = Vec::new();
    let mut w_hoisted_vars = Vec::with_capacity(hoisted.len());
    for key in &hoisted {
        let mut call_args = Vec::with_capacity(key.args.len());
        for a in &key.args {
            match a {
                LicmArg::Erased => call_args.push(Arg::Erased),
                LicmArg::InvParam(pv) => call_args.push(Arg::Var(*pv)),
                LicmArg::Lit(PureScalarLit::Small(n, obj, lty)) => {
                    w_next_var += 1;
                    let lv = w_next_var;
                    w_instrs.push(Instr::Vdecl(
                        lv,
                        lty.clone(),
                        Expr::Lit(LitVal::Num(Nat::Small(*n)), *obj),
                    ));
                    call_args.push(Arg::Var(lv));
                }
                LicmArg::Lit(PureScalarLit::NullaryCtor(cname, cidx, lty)) => {
                    w_next_var += 1;
                    let lv = w_next_var;
                    w_instrs.push(Instr::Vdecl(
                        lv,
                        lty.clone(),
                        Expr::Ctor(
                            CtorInfo {
                                name: cname.clone(),
                                cidx: *cidx,
                                size: 0,
                                usize: 0,
                                ssize: 0,
                            },
                            Vec::new(),
                        ),
                    ));
                    call_args.push(Arg::Var(lv));
                }
            }
        }
        w_next_var += 1;
        let hv = w_next_var;
        w_instrs.push(Instr::Vdecl(
            hv,
            key.ty.clone(),
            Expr::Fap(key.callee.clone(), call_args),
        ));
        w_hoisted_vars.push(hv);
    }
    let mut tail_args: Vec<Arg> = params.iter().map(|p| Arg::Var(p.x)).collect();
    for hv in w_hoisted_vars {
        tail_args.push(Arg::Var(hv));
    }
    w_next_var += 1;
    let res_v = w_next_var;
    w_instrs.push(Instr::Vdecl(
        res_v,
        ty.clone(),
        Expr::Fap(worker_name.clone(), tail_args),
    ));
    let wrapper_body = FnBody {
        instrs: w_instrs,
        term: Terminal::Ret(Arg::Var(res_v)),
    };
    if crate::opt::verify_vars_defined(params, &wrapper_body).is_err() {
        return None;
    }

    let (wmv, wmj) = recompute_max_ids(&worker_params, &worker_body);
    let mut worker_info = info.clone();
    worker_info.max_var = wmv;
    worker_info.max_jp = wmj;
    let worker = Decl::Fdecl {
        name: worker_name,
        params: worker_params,
        ty: ty.clone(),
        body: worker_body,
        info: worker_info,
    };

    let (mv, mj) = recompute_max_ids(params, &wrapper_body);
    let mut wrapper_info = info.clone();
    wrapper_info.max_var = mv;
    wrapper_info.max_jp = mj;
    let wrapper = Decl::Fdecl {
        name: name.clone(),
        params: params.clone(),
        ty: ty.clone(),
        body: wrapper_body,
        info: wrapper_info,
    };
    Some((wrapper, worker))
}

// =================================================================================================
// Pass 3: Monomorphic Constant-Ctor / Scalar-Flag Cloning (`<f>._slean_mono_N`)
// =================================================================================================

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct ConstSpecKey {
    callee: Name,
    param_idx: usize,
    cidx: u8,
}

/// Finds functions in this module that branch (`Case`) directly on a scalar/nullary-ctor parameter
/// `p_k`, and clones `<f>._slean_mono_N` for call sites passing a compile-time constant `u8` /
/// nullary `Ctor` for `p_k` (folding the dead branch away).
fn specialize_const_args(
    funcs: &[Arc<Decl>],
    local_map: &FxMap<Name, Arc<Decl>>,
    local_names: &FxSet<Name>,
) -> (FxMap<Name, Decl>, Vec<Arc<Decl>>) {
    // Step 1: Identify candidate `(callee, param_idx)` where `callee` is medium-sized (<= 120
    // instrs, not tiny enough to already inline, not `_boxed`) and branches directly on `param`.
    let mut branch_params: FxMap<Name, FxSet<usize>> = FxMap::default();
    for name in local_names {
        if should_skip_caller(name) {
            continue;
        }
        let Some(d) = local_map.get(name) else {
            continue;
        };
        let Decl::Fdecl { params, body, .. } = &**d else {
            continue;
        };
        let sz = count_body_instrs(body);
        if sz == 0 || sz > 120 {
            continue;
        }
        let mut set = FxSet::default();
        collect_cased_params(body, params, &mut set);
        if !set.is_empty() {
            branch_params.insert(name.clone(), set);
        }
    }
    if branch_params.is_empty() {
        return (FxMap::default(), Vec::new());
    }

    // Step 2: Scan call sites across the module for constant `u8`/nullary-ctor args hitting a
    // `branch_params` slot.
    let mut specs: FxMap<ConstSpecKey, Name> = FxMap::default();
    let mut clones_per_fn: FxMap<Name, usize> = FxMap::default();
    for d in funcs {
        let name = d.name();
        if should_skip_caller(name) {
            continue;
        }
        let cur = local_map.get(name).unwrap_or(d);
        let Decl::Fdecl { body, .. } = &**cur else {
            continue;
        };
        let mut consts = FxMap::default();
        find_const_calls(
            body,
            &mut consts,
            &branch_params,
            &mut specs,
            &mut clones_per_fn,
        );
    }
    if specs.is_empty() {
        return (FxMap::default(), Vec::new());
    }

    // Step 3: Materialize each specialized clone (folding the constant `Case`!).
    let mut clones = Vec::new();
    for (key, clone_name) in &specs {
        let Some(d) = local_map.get(&key.callee) else {
            continue;
        };
        let Some(mut cloned) = clone_decl(d, clone_name.clone(), &FxMap::default()) else {
            continue;
        };
        if let Decl::Fdecl {
            params, body, info, ..
        } = &mut cloned
        {
            let pvar = params[key.param_idx].x;
            let folded = fold_const_case_on_var(body, pvar, key.cidx);
            let (mv, mj) = recompute_max_ids(params, &folded);
            *body = folded;
            info.max_var = mv;
            info.max_jp = mj;
            clones.push(Arc::new(cloned));
        }
    }

    // Step 4: Redirect matching call sites in module functions.
    let mut rewritten = FxMap::default();
    for d in funcs {
        let name = d.name();
        if should_skip_caller(name) {
            continue;
        }
        let cur = local_map.get(name).unwrap_or(d);
        let Decl::Fdecl {
            params,
            ty,
            body,
            info,
            ..
        } = &**cur
        else {
            continue;
        };
        let mut consts = FxMap::default();
        let (nb, ch) = redirect_const_calls(body, &mut consts, &specs);
        if ch {
            rewritten.insert(
                name.clone(),
                Decl::Fdecl {
                    name: name.clone(),
                    params: params.clone(),
                    ty: ty.clone(),
                    body: nb,
                    info: info.clone(),
                },
            );
        }
    }

    (rewritten, clones)
}

fn collect_cased_params(b: &FnBody, params: &[Param], out: &mut FxSet<usize>) {
    for i in &b.instrs {
        if let Instr::Jdecl(_, _, jb) = i {
            collect_cased_params(jb, params, out);
        }
    }
    if let Terminal::Case { x, alts, .. } = &b.term {
        if let Some(idx) = params.iter().position(|p| p.x == *x) {
            out.insert(idx);
        }
        for a in alts {
            collect_cased_params(a.body(), params, out);
        }
    }
}

fn record_const_vdecl(x: VarId, e: &Expr, consts: &mut FxMap<VarId, u8>) {
    match e {
        Expr::Lit(LitVal::Num(Nat::Small(n)), _) if *n <= 255 => {
            consts.insert(x, *n as u8);
        }
        Expr::Ctor(ci, _) if !ci.is_ref() && ci.cidx <= 255 => {
            consts.insert(x, ci.cidx as u8);
        }
        _ => {
            consts.remove(&x);
        }
    }
}

fn find_const_calls(
    b: &FnBody,
    consts: &mut FxMap<VarId, u8>,
    branch_params: &FxMap<Name, FxSet<usize>>,
    specs: &mut FxMap<ConstSpecKey, Name>,
    clones_per_fn: &mut FxMap<Name, usize>,
) {
    for i in &b.instrs {
        match i {
            Instr::Vdecl(x, _, e) => {
                if let Expr::Fap(f, args) = e
                    && let Some(bps) = branch_params.get(f)
                {
                    for (idx, a) in args.iter().enumerate() {
                        if bps.contains(&idx)
                            && let Arg::Var(v) = a
                            && let Some(&cidx) = consts.get(v)
                        {
                            let key = ConstSpecKey {
                                callee: f.clone(),
                                param_idx: idx,
                                cidx,
                            };
                            if !specs.contains_key(&key) {
                                let cnt = clones_per_fn.entry(f.clone()).or_insert(0);
                                if *cnt < 2 {
                                    let cname = f.str(&format!("_slean_mono_{}", *cnt));
                                    *cnt += 1;
                                    specs.insert(key, cname);
                                }
                            }
                            break;
                        }
                    }
                }
                record_const_vdecl(*x, e, consts);
            }
            Instr::Jdecl(_, ps, jb) => {
                let mut jc = consts.clone();
                for p in ps {
                    jc.remove(&p.x);
                }
                find_const_calls(jb, &mut jc, branch_params, specs, clones_per_fn);
            }
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            let mut ac = consts.clone();
            find_const_calls(a.body(), &mut ac, branch_params, specs, clones_per_fn);
        }
    }
}

fn redirect_const_calls(
    b: &FnBody,
    consts: &mut FxMap<VarId, u8>,
    specs: &FxMap<ConstSpecKey, Name>,
) -> (FnBody, bool) {
    let mut out = Vec::with_capacity(b.instrs.len());
    let mut changed = false;
    for i in &b.instrs {
        match i {
            Instr::Vdecl(x, ty, Expr::Fap(f, args)) => {
                let mut target = f.clone();
                for (idx, a) in args.iter().enumerate() {
                    if let Arg::Var(v) = a
                        && let Some(&cidx) = consts.get(v)
                    {
                        let key = ConstSpecKey {
                            callee: f.clone(),
                            param_idx: idx,
                            cidx,
                        };
                        if let Some(cn) = specs.get(&key) {
                            target = cn.clone();
                            changed = true;
                            break;
                        }
                    }
                }
                consts.remove(x);
                out.push(Instr::Vdecl(
                    *x,
                    ty.clone(),
                    Expr::Fap(target, args.clone()),
                ));
            }
            Instr::Vdecl(x, ty, e) => {
                record_const_vdecl(*x, e, consts);
                out.push(Instr::Vdecl(*x, ty.clone(), e.clone()));
            }
            Instr::Jdecl(j, ps, jb) => {
                let mut jc = consts.clone();
                for p in ps {
                    jc.remove(&p.x);
                }
                let (jb2, c) = redirect_const_calls(jb, &mut jc, specs);
                changed |= c;
                out.push(Instr::Jdecl(*j, ps.clone(), jb2));
            }
            other => out.push(other.clone()),
        }
    }
    let term = match &b.term {
        Terminal::Case { tid, x, x_ty, alts } => {
            let mut new_alts = Vec::with_capacity(alts.len());
            for a in alts {
                let mut ac = consts.clone();
                let (ab2, c) = redirect_const_calls(a.body(), &mut ac, specs);
                changed |= c;
                new_alts.push(match a {
                    Alt::Ctor(ci, _) => Alt::Ctor(ci.clone(), ab2),
                    Alt::Default(_) => Alt::Default(ab2),
                });
            }
            Terminal::Case {
                tid: tid.clone(),
                x: *x,
                x_ty: x_ty.clone(),
                alts: new_alts,
            }
        }
        t => t.clone(),
    };
    (FnBody { instrs: out, term }, changed)
}

fn fold_const_case_on_var(b: &FnBody, target: VarId, cidx: u8) -> FnBody {
    let mut instrs: Vec<Instr> = b
        .instrs
        .iter()
        .map(|i| match i {
            Instr::Jdecl(j, ps, jb) => {
                Instr::Jdecl(*j, ps.clone(), fold_const_case_on_var(jb, target, cidx))
            }
            other => other.clone(),
        })
        .collect();
    match &b.term {
        Terminal::Case { tid, x, x_ty, alts } if *x == target => {
            let chosen = alts
                .iter()
                .find(|a| matches!(a, Alt::Ctor(ci, _) if ci.cidx == u32::from(cidx)))
                .or_else(|| alts.iter().find(|a| matches!(a, Alt::Default(_))));
            if let Some(alt) = chosen {
                let ab = fold_const_case_on_var(alt.body(), target, cidx);
                instrs.extend(ab.instrs);
                return FnBody {
                    instrs,
                    term: ab.term,
                };
            }
            FnBody {
                instrs,
                term: Terminal::Case {
                    tid: tid.clone(),
                    x: *x,
                    x_ty: x_ty.clone(),
                    alts: alts.clone(),
                },
            }
        }
        Terminal::Case { tid, x, x_ty, alts } => FnBody {
            instrs,
            term: Terminal::Case {
                tid: tid.clone(),
                x: *x,
                x_ty: x_ty.clone(),
                alts: alts
                    .iter()
                    .map(|a| match a {
                        Alt::Ctor(ci, ab) => {
                            Alt::Ctor(ci.clone(), fold_const_case_on_var(ab, target, cidx))
                        }
                        Alt::Default(ab) => Alt::Default(fold_const_case_on_var(ab, target, cidx)),
                    })
                    .collect(),
            },
        },
        t => FnBody {
            instrs,
            term: t.clone(),
        },
    }
}

// =================================================================================================
// Unit tests (positive + negative controls!)
// =================================================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::DeclInfo;

    fn mk_ctor(name: &str, cidx: u32, size: u32) -> CtorInfo {
        CtorInfo {
            name: Name::from_dotted(name),
            cidx,
            size,
            usize: 0,
            ssize: 0,
        }
    }

    fn mk_fdecl(name: &str, params: Vec<Param>, ty: IrType, body: FnBody) -> Arc<Decl> {
        let (mv, mj) = recompute_max_ids(&params, &body);
        Arc::new(Decl::Fdecl {
            name: Name::from_dotted(name),
            params,
            ty,
            body,
            info: DeclInfo {
                max_var: mv,
                max_jp: mj,
                ..DeclInfo::default()
            },
        })
    }

    #[test]
    fn cross_module_small_callee_inlines_and_folds_for_in_step() {
        // Imported module's helper `OtherMod.step(i : tobj, c : u64) : obj` packs
        // `ForInStep.yield (Prod.mk (box c) i)`.
        let helper = mk_fdecl(
            "OtherMod.step",
            vec![
                Param {
                    x: 1,
                    borrow: false,
                    ty: IrType::TObject,
                },
                Param {
                    x: 2,
                    borrow: false,
                    ty: IrType::UInt64,
                },
            ],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(3, IrType::TObject, Expr::Box(IrType::UInt64, 2)),
                    Instr::Vdecl(
                        4,
                        IrType::Object,
                        Expr::Ctor(mk_ctor("Prod.mk", 0, 2), vec![Arg::Var(3), Arg::Var(1)]),
                    ),
                    Instr::Vdecl(
                        5,
                        IrType::Object,
                        Expr::Ctor(mk_ctor("ForInStep.yield", 1, 1), vec![Arg::Var(4)]),
                    ),
                ],
                term: Terminal::Ret(Arg::Var(5)),
            },
        );

        // Local module caller invokes `OtherMod.step` (NOT in `funcs` — cross-module!) and
        // immediately dispatches `ForInStep` via a join point.
        let caller = mk_fdecl(
            "MyMod.callStep",
            vec![
                Param {
                    x: 1,
                    borrow: false,
                    ty: IrType::TObject,
                },
                Param {
                    x: 2,
                    borrow: false,
                    ty: IrType::UInt64,
                },
            ],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Jdecl(
                        1,
                        vec![Param {
                            x: 3,
                            borrow: false,
                            ty: IrType::Object,
                        }],
                        FnBody {
                            instrs: Vec::new(),
                            term: Terminal::Case {
                                tid: Name::from_dotted("ForInStep"),
                                x: 3,
                                x_ty: IrType::Object,
                                alts: vec![
                                    Alt::Ctor(
                                        mk_ctor("ForInStep.done", 0, 1),
                                        FnBody {
                                            instrs: vec![Instr::Vdecl(
                                                4,
                                                IrType::Object,
                                                Expr::Proj(0, 3),
                                            )],
                                            term: Terminal::Ret(Arg::Var(4)),
                                        },
                                    ),
                                    Alt::Ctor(
                                        mk_ctor("ForInStep.yield", 1, 1),
                                        FnBody {
                                            instrs: vec![
                                                Instr::Vdecl(5, IrType::Object, Expr::Proj(0, 3)),
                                                Instr::Inc {
                                                    x: 5,
                                                    n: 1,
                                                    check: true,
                                                    persistent: true,
                                                },
                                                Instr::Dec {
                                                    x: 3,
                                                    n: 1,
                                                    check: true,
                                                    persistent: true,
                                                },
                                            ],
                                            term: Terminal::Ret(Arg::Var(5)),
                                        },
                                    ),
                                ],
                            },
                        },
                    ),
                    Instr::Vdecl(
                        6,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("OtherMod.step"),
                            vec![Arg::Var(1), Arg::Var(2)],
                        ),
                    ),
                ],
                term: Terminal::Jmp(1, vec![Arg::Var(6)]),
            },
        );

        let funcs = vec![caller];
        let helper_map: FxMap<Name, Arc<Decl>> =
            FxMap::from_iter([(helper.name().clone(), helper)]);
        let plan = optimize_module(
            &funcs,
            &FxSet::default(),
            &|n| helper_map.get(n).cloned(),
            &|_| None,
        );

        let rw = plan
            .rewritten
            .get(&Name::from_dotted("MyMod.callStep"))
            .expect("cross-module small callee should inline and fold ForInStep");
        let Decl::Fdecl { body, .. } = rw else {
            panic!();
        };
        // Both the cross-module call AND the `ForInStep.yield` wrapper allocation must be gone!
        let mut callees = Vec::new();
        body.callees(&mut callees);
        assert!(callees.is_empty(), "call should be inlined: {callees:?}");
        assert!(
            !matches!(body.term, Terminal::Case { .. }),
            "ForInStep Case should have folded away"
        );
        assert!(
            !body.instrs.iter().any(|i| matches!(
                i,
                Instr::Vdecl(_, _, Expr::Ctor(ci, _)) if ci.name.to_string().contains("ForInStep")
            )),
            "dead ForInStep.yield allocation should be eliminated: {body:?}"
        );
    }

    #[test]
    fn tail_loop_unpacks_prod_and_boxed_u64_into_flat_register_worker() {
        // Tail-recursive loop `Loop.go(n : @& tobj, state : Prod (Box u64) tobj) : obj`:
        // checks `isShared state`, exits on `i >= n`, otherwise unboxes `u64`, bumps it, repacks,
        // and tail-calls `Loop.go`.
        let prod = mk_ctor("Prod.mk", 0, 2);
        let loop_fn = mk_fdecl(
            "Loop.go",
            vec![
                Param {
                    x: 1,
                    borrow: true,
                    ty: IrType::TObject,
                },
                Param {
                    x: 2,
                    borrow: false,
                    ty: IrType::Object,
                },
            ],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(3, IrType::TObject, Expr::Proj(0, 2)), // boxed u64
                    Instr::Vdecl(4, IrType::TObject, Expr::Proj(1, 2)), // i : Nat
                    Instr::Vdecl(5, IrType::UInt8, Expr::IsShared(2)),
                    Instr::Jdecl(
                        1,
                        vec![
                            Param {
                                x: 6,
                                borrow: false,
                                ty: IrType::TObject,
                            },
                            Param {
                                x: 7,
                                borrow: false,
                                ty: IrType::UInt8,
                            },
                        ],
                        FnBody {
                            instrs: vec![Instr::Vdecl(
                                8,
                                IrType::UInt8,
                                Expr::Fap(
                                    Name::from_dotted("Nat.decLt"),
                                    vec![Arg::Var(4), Arg::Var(1)],
                                ),
                            )],
                            term: Terminal::Case {
                                tid: Name::from_dotted("Bool"),
                                x: 8,
                                x_ty: IrType::UInt8,
                                alts: vec![
                                    Alt::Ctor(
                                        mk_ctor("Bool.false", 0, 0),
                                        FnBody {
                                            instrs: Vec::new(),
                                            term: Terminal::Case {
                                                tid: Name::from_dotted("Bool"),
                                                x: 7,
                                                x_ty: IrType::UInt8,
                                                alts: vec![
                                                    Alt::Ctor(
                                                        mk_ctor("Bool.false", 0, 0),
                                                        FnBody {
                                                            instrs: Vec::new(),
                                                            term: Terminal::Ret(Arg::Var(6)),
                                                        },
                                                    ),
                                                    Alt::Ctor(
                                                        mk_ctor("Bool.true", 1, 0),
                                                        FnBody {
                                                            instrs: vec![Instr::Vdecl(
                                                                9,
                                                                IrType::Object,
                                                                Expr::Ctor(
                                                                    prod.clone(),
                                                                    vec![Arg::Var(3), Arg::Var(4)],
                                                                ),
                                                            )],
                                                            term: Terminal::Ret(Arg::Var(9)),
                                                        },
                                                    ),
                                                ],
                                            },
                                        },
                                    ),
                                    Alt::Ctor(
                                        mk_ctor("Bool.true", 1, 0),
                                        FnBody {
                                            instrs: vec![
                                                Instr::Del(6),
                                                Instr::Vdecl(10, IrType::UInt64, Expr::Unbox(3)),
                                                Instr::Dec {
                                                    x: 3,
                                                    n: 1,
                                                    check: true,
                                                    persistent: true,
                                                },
                                                Instr::Vdecl(
                                                    11,
                                                    IrType::UInt64,
                                                    Expr::Lit(
                                                        LitVal::Num(Nat::Small(1)),
                                                        LitObj(0),
                                                    ),
                                                ),
                                                Instr::Vdecl(
                                                    12,
                                                    IrType::UInt64,
                                                    Expr::Fap(
                                                        Name::from_dotted("UInt64.add"),
                                                        vec![Arg::Var(10), Arg::Var(11)],
                                                    ),
                                                ),
                                                Instr::Vdecl(
                                                    13,
                                                    IrType::TObject,
                                                    Expr::Box(IrType::UInt64, 12),
                                                ),
                                                Instr::Vdecl(
                                                    14,
                                                    IrType::Object,
                                                    Expr::Ctor(
                                                        prod.clone(),
                                                        vec![Arg::Var(13), Arg::Var(4)],
                                                    ),
                                                ),
                                                Instr::Vdecl(
                                                    15,
                                                    IrType::Object,
                                                    Expr::Fap(
                                                        Name::from_dotted("Loop.go"),
                                                        vec![Arg::Var(1), Arg::Var(14)],
                                                    ),
                                                ),
                                            ],
                                            term: Terminal::Ret(Arg::Var(15)),
                                        },
                                    ),
                                ],
                            },
                        },
                    ),
                ],
                term: Terminal::Case {
                    tid: Name::from_dotted("Bool"),
                    x: 5,
                    x_ty: IrType::UInt8,
                    alts: vec![
                        Alt::Ctor(
                            mk_ctor("Bool.false", 0, 0),
                            FnBody {
                                instrs: Vec::new(),
                                term: Terminal::Jmp(1, vec![Arg::Var(2), Arg::Var(5)]),
                            },
                        ),
                        Alt::Ctor(
                            mk_ctor("Bool.true", 1, 0),
                            FnBody {
                                instrs: vec![
                                    Instr::Inc {
                                        x: 3,
                                        n: 1,
                                        check: true,
                                        persistent: true,
                                    },
                                    Instr::Inc {
                                        x: 4,
                                        n: 1,
                                        check: true,
                                        persistent: true,
                                    },
                                    Instr::Dec {
                                        x: 2,
                                        n: 1,
                                        check: true,
                                        persistent: true,
                                    },
                                ],
                                term: Terminal::Jmp(1, vec![Arg::Erased, Arg::Var(5)]),
                            },
                        ),
                    ],
                },
            },
        );

        let funcs = vec![loop_fn];
        let plan = optimize_module(&funcs, &FxSet::default(), &|_| None, &|_| None);

        let worker = plan
            .clones
            .iter()
            .find(|c| *c.name() == Name::from_dotted("Loop.go._slean_loop"))
            .expect("should produce flat Loop.go._slean_loop worker");
        let Decl::Fdecl { params, body, .. } = &**worker else {
            panic!();
        };
        assert_eq!(params.len(), 3, "n : @& tobj, acc : u64, i : tobj");
        assert_eq!(params[1].ty, IrType::UInt64);
        assert_eq!(params[2].ty, IrType::TObject);

        // Hot branch (`Bool.true`) must contain ZERO `Box`, ZERO `Ctor`, ZERO `Del`, ZERO `IsShared`!
        let Terminal::Case { alts, .. } = &body.term else {
            panic!("expected loop condition Case, got {body:?}");
        };
        let hot = alts[1].body();
        assert!(
            !hot.instrs.iter().any(|i| matches!(
                i,
                Instr::Vdecl(_, _, Expr::Box(..) | Expr::Ctor(..) | Expr::IsShared(_))
                    | Instr::Del(_)
            )),
            "hot loop branch must have zero heap allocations or RC ops: {hot:?}"
        );
    }

    #[test]
    fn non_tail_recursive_function_is_not_loop_unpacked() {
        let non_tail = mk_fdecl(
            "Rec.bad",
            vec![Param {
                x: 1,
                borrow: false,
                ty: IrType::Object,
            }],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(2, IrType::TObject, Expr::Proj(0, 1)),
                    Instr::Vdecl(3, IrType::TObject, Expr::Proj(1, 1)),
                    Instr::Vdecl(4, IrType::UInt64, Expr::Unbox(2)),
                    Instr::Vdecl(
                        5,
                        IrType::Object,
                        Expr::Fap(Name::from_dotted("Rec.bad"), vec![Arg::Var(3)]),
                    ),
                    Instr::Vdecl(6, IrType::TObject, Expr::Box(IrType::UInt64, 4)),
                    Instr::Vdecl(
                        7,
                        IrType::Object,
                        Expr::Ctor(mk_ctor("Prod.mk", 0, 2), vec![Arg::Var(6), Arg::Var(5)]),
                    ),
                ],
                term: Terminal::Ret(Arg::Var(7)),
            },
        );
        let funcs = vec![non_tail];
        let plan = optimize_module(&funcs, &FxSet::default(), &|_| None, &|_| None);
        assert!(
            plan.clones.is_empty(),
            "negative control: non-tail recursion must NOT produce _slean_loop"
        );
    }

    #[test]
    fn licm_hoists_pure_scalar_call_out_of_tail_loop_and_skips_impure_call() {
        // Loop calling `Float.ofScientific(1, 1, 2)` (pure = true) AND `Impure.read(1)` (pure = false).
        let loop_fn = mk_fdecl(
            "Physics.step",
            vec![
                Param {
                    x: 1,
                    borrow: false,
                    ty: IrType::UInt64,
                },
                Param {
                    x: 2,
                    borrow: false,
                    ty: IrType::Float,
                },
            ],
            IrType::Float,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        3,
                        IrType::Tagged,
                        Expr::Lit(LitVal::Num(Nat::Small(1)), LitObj(3)),
                    ),
                    Instr::Vdecl(
                        4,
                        IrType::UInt8,
                        Expr::Lit(LitVal::Num(Nat::Small(1)), LitObj(1)),
                    ),
                    Instr::Vdecl(
                        5,
                        IrType::Tagged,
                        Expr::Lit(LitVal::Num(Nat::Small(2)), LitObj(5)),
                    ),
                    Instr::Vdecl(
                        6,
                        IrType::Float,
                        Expr::Fap(
                            Name::from_dotted("Float.ofScientific"),
                            vec![Arg::Var(3), Arg::Var(4), Arg::Var(5)],
                        ),
                    ),
                    Instr::Vdecl(
                        7,
                        IrType::Float,
                        Expr::Fap(Name::from_dotted("Impure.read"), vec![Arg::Var(4)]),
                    ),
                ],
                term: Terminal::Case {
                    tid: Name::from_dotted("Bool"),
                    x: 4,
                    x_ty: IrType::UInt8,
                    alts: vec![
                        Alt::Ctor(
                            mk_ctor("Bool.false", 0, 0),
                            FnBody {
                                instrs: Vec::new(),
                                term: Terminal::Ret(Arg::Var(6)),
                            },
                        ),
                        Alt::Ctor(
                            mk_ctor("Bool.true", 1, 0),
                            FnBody {
                                instrs: vec![Instr::Vdecl(
                                    8,
                                    IrType::Float,
                                    Expr::Fap(
                                        Name::from_dotted("Physics.step"),
                                        vec![Arg::Var(1), Arg::Var(7)],
                                    ),
                                )],
                                term: Terminal::Ret(Arg::Var(8)),
                            },
                        ),
                    ],
                },
            },
        );
        let mut pure_f = crate::facts::DeclFacts::none(3);
        pure_f.pure = true;
        let pure_arc = Arc::new(pure_f);
        let impure_arc = Arc::new(crate::facts::DeclFacts::none(1));
        let facts = |n: &Name| -> Option<Arc<crate::facts::DeclFacts>> {
            if *n == Name::from_dotted("Float.ofScientific") {
                Some(pure_arc.clone())
            } else if *n == Name::from_dotted("Impure.read") {
                Some(impure_arc.clone())
            } else {
                None
            }
        };
        let plan = optimize_module(&[loop_fn], &FxSet::default(), &|_| None, &facts);
        let worker = plan
            .clones
            .iter()
            .find(|c| *c.name() == Name::from_dotted("Physics.step._slean_licm"))
            .expect("pure Float.ofScientific call must hoist into Physics.step._slean_licm");
        let Decl::Fdecl { params, body, .. } = &**worker else {
            panic!("expected Fdecl");
        };
        assert_eq!(params.len(), 3, "1 hoisted Float param added to worker");
        let mut worker_callees = Vec::new();
        body.callees(&mut worker_callees);
        assert!(
            !worker_callees.contains(&Name::from_dotted("Float.ofScientific")),
            "hoisted pure call must no longer appear inside worker loop body"
        );
        assert!(
            worker_callees.contains(&Name::from_dotted("Impure.read")),
            "non-pure call must remain inside worker loop body"
        );
    }

    /// spec 015 FR23: Single-use `Pap(g._boxed, caps)` + `Ap(pv, args)` beta-reduces directly to
    /// `Fap(g, caps ++ args)` with exact borrowed-param `Dec` parity — and skips partial-arity
    /// applications so `Dec(pv)` on another arm never deletes a live `Pap`.
    #[test]
    fn pap_ap_beta_reduction_folds_full_arity_and_skips_partial_arity() {
        let lam_base = mk_fdecl(
            "Test.lam",
            vec![
                Param {
                    x: 1,
                    borrow: true,
                    ty: IrType::Object,
                },
                Param {
                    x: 2,
                    borrow: false,
                    ty: IrType::Erased,
                },
            ],
            IrType::Object,
            FnBody {
                instrs: vec![],
                term: Terminal::Ret(Arg::Var(1)),
            },
        );
        let lam_boxed = mk_fdecl(
            "Test.lam._boxed",
            vec![
                Param {
                    x: 1,
                    borrow: false,
                    ty: IrType::Object,
                },
                Param {
                    x: 2,
                    borrow: false,
                    ty: IrType::Object,
                },
            ],
            IrType::Object,
            FnBody {
                instrs: vec![Instr::Vdecl(
                    3,
                    IrType::Object,
                    Expr::Fap(
                        Name::from_dotted("Test.lam"),
                        vec![Arg::Var(1), Arg::Erased],
                    ),
                )],
                term: Terminal::Ret(Arg::Var(3)),
            },
        );
        let caller_full = mk_fdecl(
            "Test.callerFull",
            vec![
                Param {
                    x: 1,
                    borrow: false,
                    ty: IrType::Object,
                },
                Param {
                    x: 2,
                    borrow: false,
                    ty: IrType::Object,
                },
            ],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        3,
                        IrType::Object,
                        Expr::Pap(Name::from_dotted("Test.lam._boxed"), vec![Arg::Var(1)]),
                    ),
                    Instr::Vdecl(4, IrType::Object, Expr::Ap(3, vec![Arg::Var(2)])),
                ],
                term: Terminal::Ret(Arg::Var(4)),
            },
        );
        // Partial arity (only 1 total arg for 2-param `Test.lam._boxed`), with `Dec(3)` in other arm:
        // must NOT strip `Pap` or rewrite `Dec(3)`!
        let caller_partial = mk_fdecl(
            "Test.callerPartial",
            vec![
                Param {
                    x: 1,
                    borrow: false,
                    ty: IrType::Object,
                },
                Param {
                    x: 2,
                    borrow: false,
                    ty: IrType::UInt8,
                },
            ],
            IrType::Object,
            FnBody {
                instrs: vec![Instr::Vdecl(
                    3,
                    IrType::Object,
                    Expr::Pap(Name::from_dotted("Test.lam._boxed"), vec![]),
                )],
                term: Terminal::Case {
                    tid: Name::from_dotted("Bool"),
                    x: 2,
                    x_ty: IrType::UInt8,
                    alts: vec![
                        Alt::Ctor(
                            mk_ctor("Bool.false", 0, 0),
                            FnBody {
                                instrs: vec![Instr::Vdecl(
                                    4,
                                    IrType::Object,
                                    Expr::Ap(3, vec![Arg::Var(1)]),
                                )],
                                term: Terminal::Ret(Arg::Var(4)),
                            },
                        ),
                        Alt::Ctor(
                            mk_ctor("Bool.true", 1, 0),
                            FnBody {
                                instrs: vec![Instr::Dec {
                                    x: 3,
                                    n: 1,
                                    check: true,
                                    persistent: true,
                                }],
                                term: Terminal::Ret(Arg::Var(1)),
                            },
                        ),
                    ],
                },
            },
        );
        let all = vec![
            lam_base.clone(),
            lam_boxed.clone(),
            caller_full,
            caller_partial,
        ];
        let lookup =
            |n: &Name| -> Option<Arc<Decl>> { all.iter().find(|d| d.name() == n).cloned() };
        let plan = optimize_module(&all, &FxSet::default(), &lookup, &|_| None);
        let rw_full = plan
            .rewritten
            .get(&Name::from_dotted("Test.callerFull"))
            .expect("full-arity Pap+Ap must beta-reduce");
        let Decl::Fdecl {
            body: full_body, ..
        } = rw_full
        else {
            panic!("expected Fdecl");
        };
        assert!(
            !full_body
                .instrs
                .iter()
                .any(|i| matches!(i, Instr::Vdecl(_, _, Expr::Pap(..) | Expr::Ap(..)))),
            "Pap and Ap must both be eliminated"
        );
        assert!(
            full_body
                .instrs
                .iter()
                .any(|i| matches!(i, Instr::Dec { x: 1, .. })),
            "borrowed param 1 must receive post-Fap Dec for exact Pap/Ap ownership parity"
        );
        assert!(
            !plan
                .rewritten
                .contains_key(&Name::from_dotted("Test.callerPartial")),
            "partial-arity Ap must NOT beta-reduce or delete Pap"
        );

        // R5-3: Cross-module nullary const Pap referencing another module's Linkage::Local
        // `._closed_*` constant must NOT beta-reduce into the caller!
        let foreign_closed = mk_fdecl(
            "OtherMod.foo._closed_0",
            vec![],
            IrType::Object,
            FnBody {
                instrs: vec![],
                term: Terminal::Ret(Arg::Erased),
            },
        );
        let foreign_const_pap = mk_fdecl(
            "OtherMod.constPap",
            vec![],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        1,
                        IrType::Object,
                        Expr::Fap(Name::from_dotted("OtherMod.foo._closed_0"), vec![]),
                    ),
                    Instr::Vdecl(
                        2,
                        IrType::Object,
                        Expr::Pap(Name::from_dotted("Test.lam._boxed"), vec![Arg::Var(1)]),
                    ),
                ],
                term: Terminal::Ret(Arg::Var(2)),
            },
        );
        let caller_foreign = mk_fdecl(
            "Test.callerForeignConst",
            vec![Param {
                x: 1,
                borrow: false,
                ty: IrType::Object,
            }],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        2,
                        IrType::Object,
                        Expr::Fap(Name::from_dotted("OtherMod.constPap"), vec![]),
                    ),
                    Instr::Vdecl(3, IrType::Object, Expr::Ap(2, vec![Arg::Var(1)])),
                ],
                term: Terminal::Ret(Arg::Var(3)),
            },
        );
        let local_only = vec![lam_base, lam_boxed, caller_foreign];
        let ext_lookup = |n: &Name| -> Option<Arc<Decl>> {
            local_only
                .iter()
                .find(|d| d.name() == n)
                .cloned()
                .or_else(|| {
                    [&foreign_closed, &foreign_const_pap]
                        .into_iter()
                        .find(|d| d.name() == n)
                        .cloned()
                })
        };
        let plan_r53 = optimize_module(&local_only, &FxSet::default(), &ext_lookup, &|_| None);
        assert!(
            !plan_r53
                .rewritten
                .contains_key(&Name::from_dotted("Test.callerForeignConst")),
            "R5-3: cross-module const Pap referencing foreign ._closed_* must NOT beta-reduce"
        );
    }

    /// Round 6 (spec 015 FR23): higher-order known-closure specialization clones a mutually
    /// recursive SCC (`loopA` <-> `loopB`) on a known `LocalPap`, unboxes scalar params when
    /// stripping `._boxed`, folds fresh `IsShared` + no-op `Set` + leading-`Dec` `Jdecl`, and
    /// eliminates dead `Prod.mk` / `ForInStep.yield` / `EST.Out.ok` wrappers; escaping closure
    /// params are rejected (negative control).
    #[test]
    fn ho_closure_specialization_devirtualizes_mutual_scc_and_rejects_escape() {
        let obj_p = |x| Param {
            x,
            borrow: false,
            ty: IrType::Object,
        };
        let u64_p = |x| Param {
            x,
            borrow: false,
            ty: IrType::UInt64,
        };
        let prod_mk = CtorInfo {
            name: Name::from_dotted("Prod.mk"),
            cidx: 0,
            size: 2,
            usize: 0,
            ssize: 0,
        };
        let est_ok = CtorInfo {
            name: Name::from_dotted("EST.Out.ok"),
            cidx: 0,
            size: 1,
            usize: 0,
            ssize: 0,
        };
        let bf = CtorInfo {
            name: Name::from_dotted("Bool.false"),
            cidx: 0,
            size: 0,
            usize: 0,
            ssize: 0,
        };
        let bt = CtorInfo {
            name: Name::from_dotted("Bool.true"),
            cidx: 1,
            size: 0,
            usize: 0,
            ssize: 0,
        };

        // Lambda with unboxed UInt64 param: builds `Prod.mk(cap, Box(u))`, immediately wraps
        // `EST.Out.ok(cap)` and drops `Prod.mk`, returning through a `Jdecl` with leading `Dec`!
        let lam_base = mk_fdecl(
            "Test.ho._lam_0",
            vec![obj_p(1), u64_p(2)],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(3, IrType::Object, Expr::Box(IrType::UInt64, 2)),
                    Instr::Vdecl(
                        4,
                        IrType::Object,
                        Expr::Ctor(prod_mk.clone(), vec![Arg::Var(1), Arg::Var(3)]),
                    ),
                    Instr::Vdecl(5, IrType::Object, Expr::Proj(0, 4)),
                    Instr::Inc {
                        x: 5,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                    Instr::Vdecl(
                        6,
                        IrType::Object,
                        Expr::Ctor(est_ok.clone(), vec![Arg::Var(5)]),
                    ),
                    Instr::Vdecl(7, IrType::UInt8, Expr::IsShared(6)),
                    Instr::Dec {
                        x: 4,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                ],
                term: Terminal::Case {
                    tid: Name::from_dotted("Bool"),
                    x: 7,
                    x_ty: IrType::UInt8,
                    alts: vec![
                        Alt::Ctor(
                            bf.clone(),
                            FnBody {
                                instrs: vec![Instr::Set(6, 0, Arg::Var(5))],
                                term: Terminal::Ret(Arg::Var(6)),
                            },
                        ),
                        Alt::Ctor(
                            bt.clone(),
                            FnBody {
                                instrs: vec![],
                                term: Terminal::Ret(Arg::Var(6)),
                            },
                        ),
                    ],
                },
            },
        );
        let lam_boxed = mk_fdecl(
            "Test.ho._lam_0._boxed",
            vec![obj_p(1), obj_p(2)],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(3, IrType::UInt64, Expr::Unbox(2)),
                    Instr::Dec {
                        x: 2,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                    Instr::Vdecl(
                        4,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Test.ho._lam_0"),
                            vec![Arg::Var(1), Arg::Var(3)],
                        ),
                    ),
                ],
                term: Terminal::Ret(Arg::Var(4)),
            },
        );
        // 2-function mutually recursive SCC: `loopA(f, x)` calls `loopB(x, f)` (with a branch back
        // to `loopA` so Pass 1 never inlines `loopA` away), and `loopB` invokes `Ap(f, [x])` and
        // recurses back to `loopA(f, r)` (exercising Pass 1b multi-fn SCC `_slean_cspec`!).
        let loop_a = mk_fdecl(
            "Test.loopA",
            vec![obj_p(1), obj_p(2)],
            IrType::Object,
            FnBody {
                instrs: vec![],
                term: Terminal::Case {
                    tid: Name::from_dotted("Obj"),
                    x: 2,
                    x_ty: IrType::Object,
                    alts: vec![
                        Alt::Ctor(
                            est_ok.clone(),
                            FnBody {
                                instrs: vec![Instr::Vdecl(
                                    3,
                                    IrType::Object,
                                    Expr::Fap(
                                        Name::from_dotted("Test.loopB"),
                                        vec![Arg::Var(2), Arg::Var(1)],
                                    ),
                                )],
                                term: Terminal::Ret(Arg::Var(3)),
                            },
                        ),
                        Alt::Default(FnBody {
                            instrs: vec![Instr::Vdecl(
                                4,
                                IrType::Object,
                                Expr::Fap(
                                    Name::from_dotted("Test.loopA"),
                                    vec![Arg::Var(1), Arg::Var(2)],
                                ),
                            )],
                            term: Terminal::Ret(Arg::Var(4)),
                        }),
                    ],
                },
            },
        );
        let loop_b = mk_fdecl(
            "Test.loopB",
            vec![obj_p(1), obj_p(2)],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Inc {
                        x: 2,
                        n: 1,
                        check: true,
                        persistent: false,
                    },
                    Instr::Vdecl(3, IrType::Object, Expr::Ap(2, vec![Arg::Var(1)])),
                    Instr::Vdecl(4, IrType::Object, Expr::Proj(0, 3)),
                    Instr::Inc {
                        x: 4,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                    Instr::Dec {
                        x: 3,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                ],
                term: Terminal::Case {
                    tid: Name::from_dotted("Obj"),
                    x: 4,
                    x_ty: IrType::Object,
                    alts: vec![
                        Alt::Ctor(
                            est_ok,
                            FnBody {
                                instrs: vec![Instr::Vdecl(
                                    5,
                                    IrType::Object,
                                    Expr::Fap(
                                        Name::from_dotted("Test.loopA"),
                                        vec![Arg::Var(2), Arg::Var(4)],
                                    ),
                                )],
                                term: Terminal::Ret(Arg::Var(5)),
                            },
                        ),
                        Alt::Ctor(
                            bf,
                            FnBody {
                                instrs: vec![Instr::Vdecl(
                                    6,
                                    IrType::Object,
                                    Expr::Fap(
                                        Name::from_dotted("Test.loopB"),
                                        vec![Arg::Var(4), Arg::Var(2)],
                                    ),
                                )],
                                term: Terminal::Ret(Arg::Var(6)),
                            },
                        ),
                        Alt::Default(FnBody {
                            instrs: vec![Instr::Dec {
                                x: 2,
                                n: 1,
                                check: true,
                                persistent: false,
                            }],
                            term: Terminal::Ret(Arg::Var(4)),
                        }),
                    ],
                },
            },
        );
        // Negative control SCC: recursive `escLoop(f, x)` returns `f` (escapes!) -> must NOT specialize!
        let esc_loop = mk_fdecl(
            "Test.escLoop",
            vec![obj_p(1), obj_p(2)],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Inc {
                        x: 1,
                        n: 1,
                        check: true,
                        persistent: false,
                    },
                    Instr::Vdecl(3, IrType::Object, Expr::Ap(1, vec![Arg::Var(2)])),
                    Instr::Dec {
                        x: 3,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                ],
                term: Terminal::Case {
                    tid: Name::from_dotted("Obj"),
                    x: 2,
                    x_ty: IrType::Object,
                    alts: vec![
                        Alt::Ctor(
                            bt,
                            FnBody {
                                instrs: vec![Instr::Vdecl(
                                    4,
                                    IrType::Object,
                                    Expr::Fap(
                                        Name::from_dotted("Test.escLoop"),
                                        vec![Arg::Var(1), Arg::Var(2)],
                                    ),
                                )],
                                term: Terminal::Ret(Arg::Var(4)),
                            },
                        ),
                        Alt::Default(FnBody {
                            instrs: vec![],
                            term: Terminal::Ret(Arg::Var(1)),
                        }),
                    ],
                },
            },
        );
        let caller = mk_fdecl(
            "Test.callerHO",
            vec![obj_p(1), obj_p(2)],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        3,
                        IrType::Object,
                        Expr::Pap(
                            Name::from_dotted("Test.ho._lam_0._boxed"),
                            vec![Arg::Var(1)],
                        ),
                    ),
                    Instr::Vdecl(
                        4,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Test.loopA"),
                            vec![Arg::Var(3), Arg::Var(2)],
                        ),
                    ),
                    Instr::Vdecl(
                        5,
                        IrType::Object,
                        Expr::Pap(
                            Name::from_dotted("Test.ho._lam_0._boxed"),
                            vec![Arg::Var(4)],
                        ),
                    ),
                    Instr::Vdecl(
                        6,
                        IrType::Object,
                        Expr::Fap(
                            Name::from_dotted("Test.escLoop"),
                            vec![Arg::Var(5), Arg::Var(2)],
                        ),
                    ),
                ],
                term: Terminal::Ret(Arg::Var(6)),
            },
        );
        let all = vec![lam_base, lam_boxed, loop_a, loop_b, esc_loop, caller];
        let lookup = |n: &Name| all.iter().find(|d| d.name() == n).cloned();
        let plan = optimize_module(&all, &FxSet::default(), &lookup, &|_| None);

        let b_clone = plan
            .clones
            .iter()
            .find(|c| c.name().to_string().starts_with("Test.loopB._slean_cspec_"))
            .expect("expected Test.loopB._slean_cspec_* clone");
        let Decl::Fdecl { body: b_body, .. } = &**b_clone else {
            panic!();
        };
        let b_dbg = format!("{b_body:?}");
        assert!(
            !b_dbg.contains("Ap(") && !b_dbg.contains("IsShared(") && !b_dbg.contains("Prod"),
            "expected Ap, IsShared, and dead Prod.mk to fold completely in cspec clone: {b_dbg}"
        );
        assert!(
            !plan.clones.iter().any(|c| c
                .name()
                .to_string()
                .starts_with("Test.escLoop._slean_cspec_")),
            "negative control: escaping closure param must NOT trigger _slean_cspec"
        );
    }

    /// Round 6 soundness regressions (`R6-2`, `R6-4a`, `R6-4b`):
    /// - `R6-2`: `SetTag(x, 1)` on a known `Ctor(tag=0)` must update `known[x].cidx` so `Case x`
    ///   folds to arm 1 (never arm 0).
    /// - `R6-4a`: shadowing `Jdecl(1, ..)` inside a `Case` arm or inner block must never leak arm
    ///   1's JP into arm 2 or inline an outer `Jdecl(1)` when shadowed by an inner `Jdecl(1)`.
    /// - `R6-4b`: a `Jdecl` parameter with the same `VarId` as an outer `LocalPap` must shadow it
    ///   so `rewrite_caller_ho_calls` / `beta_reduce_paps_go` never specialize on the outer Pap.
    #[test]
    fn r6_2_and_r6_4_set_tag_and_jdecl_shadowing_soundness() {
        let obj_p = |x| Param {
            x,
            borrow: false,
            ty: IrType::Object,
        };
        let c0 = CtorInfo {
            name: Name::from_dotted("Sum.inl"),
            cidx: 0,
            size: 1,
            usize: 0,
            ssize: 0,
        };
        let c1 = CtorInfo {
            name: Name::from_dotted("Sum.inr"),
            cidx: 1,
            size: 1,
            usize: 0,
            ssize: 0,
        };
        // R6-2: `x := Ctor(c0, [a]); SetTag(x, 1); Case x { 0 => Ret(lit 10) | 1 => Ret(lit 20) }`
        let b_r62 = FnBody {
            instrs: vec![
                Instr::Vdecl(2, IrType::Object, Expr::Ctor(c0.clone(), vec![Arg::Var(1)])),
                Instr::SetTag(2, 1),
            ],
            term: Terminal::Case {
                tid: Name::from_dotted("Sum"),
                x: 2,
                x_ty: IrType::Object,
                alts: vec![
                    Alt::Ctor(
                        c0.clone(),
                        FnBody {
                            instrs: vec![Instr::Vdecl(
                                3,
                                IrType::Object,
                                Expr::Lit(LitVal::Num(Nat::Small(10)), LitObj(0)),
                            )],
                            term: Terminal::Ret(Arg::Var(3)),
                        },
                    ),
                    Alt::Ctor(
                        c1,
                        FnBody {
                            instrs: vec![Instr::Vdecl(
                                4,
                                IrType::Object,
                                Expr::Lit(LitVal::Num(Nat::Small(20)), LitObj(0)),
                            )],
                            term: Terminal::Ret(Arg::Var(4)),
                        },
                    ),
                ],
            },
        };
        let (mut nv, mut nj) = (100u32, 100u32);
        let (f_r62, _) = fold_known_ctor_cases(b_r62, &mut nv, &mut nj);
        let dbg_r62 = format!("{f_r62:?}");
        assert!(
            dbg_r62.contains("Small(20)") && !dbg_r62.contains("Small(10)"),
            "R6-2: SetTag(x, 1) must fold Case x to arm 1 (20), NOT arm 0 (10): {dbg_r62}"
        );

        // R6-4a: outer `Jdecl(1, [p], Ret(1))` (trivial Ret forwarder) shadowed by inner
        // `Jdecl(1, [p], Fap(Opaque.fn, [p]))` -> `Jmp(1, [x])` MUST NOT inline outer `Ret(1)`!
        let b_r64a = FnBody {
            instrs: vec![
                Instr::Jdecl(
                    1,
                    vec![obj_p(10)],
                    FnBody {
                        instrs: vec![],
                        term: Terminal::Ret(Arg::Var(1)),
                    },
                ),
                Instr::Jdecl(
                    1,
                    vec![obj_p(11)],
                    FnBody {
                        instrs: vec![
                            Instr::Vdecl(
                                12,
                                IrType::Object,
                                Expr::Fap(Name::from_dotted("Opaque.fn"), vec![Arg::Var(11)]),
                            ),
                            Instr::Vdecl(
                                13,
                                IrType::Object,
                                Expr::Fap(Name::from_dotted("Opaque.fn2"), vec![Arg::Var(12)]),
                            ),
                        ],
                        term: Terminal::Ret(Arg::Var(13)),
                    },
                ),
                Instr::Vdecl(2, IrType::Object, Expr::Ctor(c0, vec![Arg::Var(1)])),
            ],
            term: Terminal::Jmp(1, vec![Arg::Var(2)]),
        };
        let (f_r64a, _) = fold_known_ctor_cases(b_r64a, &mut nv, &mut nj);
        let dbg_r64a = format!("{f_r64a:?}");
        assert!(
            dbg_r64a.contains("Opaque"),
            "R6-4a: shadowing inner Jdecl(1) must NOT inline outer Jdecl(1): {dbg_r64a}"
        );

        // R6-4b: outer `Var(3) := Pap(Test.r64bLam, [1])` shadowed by `Jdecl(5, [Param(3)], Ap(3, [2]))`
        // must NOT beta-reduce `Ap(3, [2])` using the outer `Pap`!
        let lam = mk_fdecl(
            "Test.r64bLam",
            vec![obj_p(1), obj_p(2)],
            IrType::Object,
            FnBody {
                instrs: vec![],
                term: Terminal::Ret(Arg::Var(1)),
            },
        );
        let caller = mk_fdecl(
            "Test.r64bCaller",
            vec![obj_p(1), obj_p(2)],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        3,
                        IrType::Object,
                        Expr::Pap(Name::from_dotted("Test.r64bLam"), vec![Arg::Var(1)]),
                    ),
                    Instr::Jdecl(
                        5,
                        vec![obj_p(3)],
                        FnBody {
                            instrs: vec![Instr::Vdecl(
                                4,
                                IrType::Object,
                                Expr::Ap(3, vec![Arg::Var(2)]),
                            )],
                            term: Terminal::Ret(Arg::Var(4)),
                        },
                    ),
                ],
                term: Terminal::Jmp(5, vec![Arg::Var(2)]),
            },
        );
        let all = vec![lam, caller];
        let lookup = |n: &Name| all.iter().find(|d| d.name() == n).cloned();
        let plan = optimize_module(&all, &FxSet::default(), &lookup, &|_| None);
        if let Some(Decl::Fdecl { body, .. }) =
            plan.rewritten.get(&Name::from_dotted("Test.r64bCaller"))
        {
            let dbg = format!("{body:?}");
            assert!(
                dbg.contains("Ap(") && !dbg.contains("r64bLam"),
                "R6-4b: Jdecl param Var(3) shadows outer Pap Var(3) and must NOT beta-reduce: {dbg}"
            );
        }
    }

    /// P0 regression (spec 015 FR23): a deep 28-level chain of nested `Jdecl` + `Case` diamonds
    /// (as in macro-elaborated `Init.Simproc` / `Init.CbvSimproc` / `Init.Grind.Propagator`)
    /// must finish in linear time with `ScopedJpMap` (`Arc` + O(1) undo trail) and fold budget,
    /// never blowing up exponentially via per-arm `FnBody` map cloning.
    #[test]
    fn fold_kc_go_deep_jdecl_case_chain_stays_linear() {
        let obj_p = |x| Param {
            x,
            borrow: false,
            ty: IrType::Object,
        };
        let bf = CtorInfo {
            name: Name::from_dotted("Bool.false"),
            cidx: 0,
            size: 0,
            usize: 0,
            ssize: 0,
        };
        let bt = CtorInfo {
            name: Name::from_dotted("Bool.true"),
            cidx: 1,
            size: 0,
            usize: 0,
            ssize: 0,
        };
        let mut body = FnBody {
            instrs: vec![],
            term: Terminal::Ret(Arg::Var(1)),
        };
        for d in (1u32..=28).rev() {
            let jp = d;
            let p = 100 + d;
            let c = 200 + d;
            body = FnBody {
                instrs: vec![
                    Instr::Jdecl(jp, vec![obj_p(p)], body),
                    Instr::Vdecl(c, IrType::Object, Expr::Ctor(bf.clone(), vec![])),
                ],
                term: Terminal::Case {
                    tid: Name::from_dotted("Bool"),
                    x: 2,
                    x_ty: IrType::UInt8,
                    alts: vec![
                        Alt::Ctor(
                            bf.clone(),
                            FnBody {
                                instrs: vec![],
                                term: Terminal::Jmp(jp, vec![Arg::Var(c)]),
                            },
                        ),
                        Alt::Ctor(
                            bt.clone(),
                            FnBody {
                                instrs: vec![],
                                term: Terminal::Jmp(jp, vec![Arg::Var(1)]),
                            },
                        ),
                    ],
                },
            };
        }
        let t0 = std::time::Instant::now();
        let (mut nv, mut nj) = (500u32, 500u32);
        let (_out, _) = fold_known_ctor_cases(body, &mut nv, &mut nj);
        assert!(
            t0.elapsed() < std::time::Duration::from_millis(500),
            "28-level Jdecl+Case diamond took {:?} (expected < 500 ms)",
            t0.elapsed()
        );
    }
}
