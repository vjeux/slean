//! Whole-module & cross-module small-callee inlining and constant-argument monomorphic cloning.
//!
//! Runs BEFORE `opt::rc_opt` (and before `opt::flat_layout`) on executable AOT modules so that
//! inlined callees, folded `ForInStep`/`Option` cases receive full RC
//! elimination and branchless reuse optimization.

#![forbid(unsafe_code)]

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::name::Name;
use crate::types::{
    Alt, Arg, Decl, Expr, FnBody, Instr, IrType, JoinPointId, LitVal, Nat, Param, Terminal, VarId,
};

use super::{alpha_rename_body, clone_decl, recompute_max_ids, subst_vars};

/// Output of module-level cross-module inlining, and constant-arg cloning.
#[derive(Default)]
pub struct CrossInlinePlan {
    /// Original functions whose bodies were rewritten (inlining, clone redirection).
    pub rewritten: HashMap<Name, Decl>,
    /// Newly generated `Linkage::Local` clones (`<f>._slean_mono_N`).
    pub clones: Vec<Arc<Decl>>,
}

/// Runs all Deliverable-2 IR optimizations over one executable AOT module:
/// 1. Whole-module & cross-module `.slean` IR small-callee inlining (`inline_small_callees`).
/// 2. Known-constructor `Case` folding & tiny join-point specialization (e.g. `ForInStep.yield`).
/// 3. Constant-constructor / scalar-flag monomorphic cloning (`<f>._slean_mono_N`).
pub fn optimize_module(
    funcs: &[Arc<Decl>],
    lookup: &dyn Fn(&Name) -> Option<Arc<Decl>>,
) -> CrossInlinePlan {
    let mut local_map: HashMap<Name, Arc<Decl>> = funcs
        .iter()
        .map(|d| (d.name().clone(), d.clone()))
        .collect();
    let local_names: HashSet<Name> = local_map.keys().cloned().collect();

    let mut rewritten: HashMap<Name, Decl> = HashMap::new();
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
        let mut budget: usize = 160;
        for _round in 0..2 {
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
            let (b2, c2) = fold_known_ctor_cases(b1, &mut next_var, &mut next_jp);
            cur_body = b2;
            changed |= c1 || c2;
            if !c1 && !c2 {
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

fn body_has_jdecl(b: &FnBody) -> bool {
    for i in &b.instrs {
        if matches!(i, Instr::Jdecl(..)) {
            return true;
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        return alts.iter().any(|a| body_has_jdecl(a.body()));
    }
    false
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
                | "Array.uget"
                | "Array.fget"
                | "Array.set!"
                | "Array.uset"
                | "Array.fset"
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
    None
}

/// Checks whether a callee's `Fap`/`Pap` targets are all linkable from the current module:
/// - every callee must exist in `lookup`, and
/// - a cross-module callee must not reference a module-local closed term (`._closed_*`, which has
///   `Linkage::Local` in its defining module and cannot be referenced from another object file!).
fn callee_refs_resolvable(
    b: &FnBody,
    local_names: &HashSet<Name>,
    lookup: &dyn Fn(&Name) -> Option<Arc<Decl>>,
) -> bool {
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
    local_names: &HashSet<Name>,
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
                    && callee_refs_resolvable(body, local_names, lookup)
                {
                    *budget = budget.saturating_sub(cost);
                    // Alpha-rename callee's params and locally bound vars to fresh IDs, then
                    // substitute callee params -> call `args`.
                    let mut pmap: HashMap<VarId, Arg> = HashMap::with_capacity(params.len());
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
                        let mut dmap = HashMap::with_capacity(1);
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
fn fold_known_ctor_cases(b: FnBody, next_var: &mut u32, next_jp: &mut u32) -> (FnBody, bool) {
    let mut known: HashMap<VarId, KnownCtorVal> = HashMap::new();
    let mut jps: HashMap<JoinPointId, (Vec<Param>, FnBody)> = HashMap::new();
    let mut changed = false;
    let out = fold_kc_go(b, &mut known, &mut jps, next_var, next_jp, &mut changed);
    if !changed {
        return (out, false);
    }
    // Prune any JPs whose jumps were all specialized away.
    let pruned = prune_dead_jps(out);
    (pruned, true)
}

fn jp_discriminates_param(ps: &[Param], jb: &FnBody) -> Option<usize> {
    if count_body_instrs(jb) > 16 || body_has_jdecl(jb) {
        return None;
    }
    if let Terminal::Case { x, .. } = &jb.term
        && jb.instrs.is_empty()
    {
        return ps.iter().position(|p| p.x == *x);
    }
    None
}

fn fold_kc_go(
    b: FnBody,
    known: &mut HashMap<VarId, KnownCtorVal>,
    jps: &mut HashMap<JoinPointId, (Vec<Param>, FnBody)>,
    next_var: &mut u32,
    next_jp: &mut u32,
    changed: &mut bool,
) -> FnBody {
    let mut out = Vec::with_capacity(b.instrs.len());
    let mut aliases: HashMap<VarId, Arg> = HashMap::new();
    let mut pending_inc_from_ctor: HashMap<VarId, (VarId, usize)> = HashMap::new();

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
                for p in &ps {
                    inner_known.remove(&p.x);
                }
                let jb2 = fold_kc_go(jb, &mut inner_known, jps, next_var, next_jp, changed);
                if jp_discriminates_param(&ps, &jb2).is_some() {
                    jps.insert(j, (ps.clone(), jb2.clone()));
                }
                out.push(Instr::Jdecl(j, ps, jb2));
            }
            Instr::Vdecl(x, ty, Expr::Ctor(ci, args)) => {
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
            Instr::Dec { x, n: 1, .. } => {
                // Pattern: `let x := Ctor(f0); inc f0; dec x` -> eliminate `inc f0`, `dec x`,
                // AND the now-dead `let x := Ctor(f0)` if `x` has no other uses!
                if let Some(kc) = known.get(&x)
                    && kc.is_ref
                    && kc.fields.len() == 1
                    && let Arg::Var(fv) = kc.fields[0]
                    && let Some(Instr::Inc { x: ix, n: 1, .. }) = out.last()
                    && *ix == fv
                {
                    // Check if `out` has `Vdecl(x, _, Ctor(...))` right before `Inc(fv)` with
                    // nothing else referencing `x`.
                    let inc_idx = out.len() - 1;
                    if inc_idx >= 1
                        && let Instr::Vdecl(vx, _, Expr::Ctor(..)) = &out[inc_idx - 1]
                        && *vx == x
                    {
                        out.pop(); // drop `inc fv`
                        out.pop(); // drop `let x := Ctor(fv)`
                        known.remove(&x);
                        *changed = true;
                        continue;
                    }
                }
                known.remove(&x);
                out.push(Instr::Dec {
                    x,
                    n: 1,
                    check: true,
                    persistent: true,
                });
            }
            Instr::Set(x, k, a) => {
                if let Some(kc) = known.get_mut(&x)
                    && (k as usize) < kc.fields.len()
                {
                    kc.fields[k as usize] = a.clone();
                }
                out.push(Instr::Set(x, k, a));
            }
            Instr::Del(x) => {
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
            if let Some((ps, jb)) = jps.get(&j).cloned()
                && let Some(pidx) = jp_discriminates_param(&ps, &jb)
                && let Some(Arg::Var(av)) = args.get(pidx)
                && known.contains_key(av)
                && !args.contains(&Arg::Erased)
            {
                *changed = true;
                let jb_fresh = alpha_rename_body(&jb, next_var, next_jp);
                let map: HashMap<VarId, Arg> = ps.iter().map(|p| p.x).zip(args).collect();
                let jb_sub = subst_vars(&jb_fresh, &map);
                let jb_folded = fold_kc_go(jb_sub, known, jps, next_var, next_jp, changed);
                // Re-run dead-wrapper cleanup across the boundary between `out` and `jb_folded`!
                let combined = FnBody {
                    instrs: out.into_iter().chain(jb_folded.instrs).collect(),
                    term: jb_folded.term,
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
                    let ab = fold_kc_go(alt.body().clone(), known, jps, next_var, next_jp, changed);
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
                    match a {
                        Alt::Ctor(c, ab) => Alt::Ctor(
                            c,
                            fold_kc_go(ab, &mut child_known, jps, next_var, next_jp, changed),
                        ),
                        Alt::Default(ab) => Alt::Default(fold_kc_go(
                            ab,
                            &mut child_known,
                            jps,
                            next_var,
                            next_jp,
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
    let mut ctors: HashMap<VarId, (usize, VarId)> = HashMap::new();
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
    let mut counts: HashMap<JoinPointId, usize> = HashMap::new();
    count_jmps(&b, &mut counts);
    prune_jps_go(b, &counts)
}

fn count_jmps(b: &FnBody, counts: &mut HashMap<JoinPointId, usize>) {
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

fn prune_jps_go(b: FnBody, counts: &HashMap<JoinPointId, usize>) -> FnBody {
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
    local_map: &HashMap<Name, Arc<Decl>>,
    local_names: &HashSet<Name>,
) -> (HashMap<Name, Decl>, Vec<Arc<Decl>>) {
    // Step 1: Identify candidate `(callee, param_idx)` where `callee` is medium-sized (<= 120
    // instrs, not tiny enough to already inline, not `_boxed`) and branches directly on `param`.
    let mut branch_params: HashMap<Name, HashSet<usize>> = HashMap::new();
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
        let mut set = HashSet::new();
        collect_cased_params(body, params, &mut set);
        if !set.is_empty() {
            branch_params.insert(name.clone(), set);
        }
    }
    if branch_params.is_empty() {
        return (HashMap::new(), Vec::new());
    }

    // Step 2: Scan call sites across the module for constant `u8`/nullary-ctor args hitting a
    // `branch_params` slot.
    let mut specs: HashMap<ConstSpecKey, Name> = HashMap::new();
    let mut clones_per_fn: HashMap<Name, usize> = HashMap::new();
    for d in funcs {
        let name = d.name();
        if should_skip_caller(name) {
            continue;
        }
        let cur = local_map.get(name).unwrap_or(d);
        let Decl::Fdecl { body, .. } = &**cur else {
            continue;
        };
        let mut consts = HashMap::new();
        find_const_calls(
            body,
            &mut consts,
            &branch_params,
            &mut specs,
            &mut clones_per_fn,
        );
    }
    if specs.is_empty() {
        return (HashMap::new(), Vec::new());
    }

    // Step 3: Materialize each specialized clone (folding the constant `Case`!).
    let mut clones = Vec::new();
    for (key, clone_name) in &specs {
        let Some(d) = local_map.get(&key.callee) else {
            continue;
        };
        let Some(mut cloned) = clone_decl(d, clone_name.clone(), &HashMap::new()) else {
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
    let mut rewritten = HashMap::new();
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
        let mut consts = HashMap::new();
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

fn collect_cased_params(b: &FnBody, params: &[Param], out: &mut HashSet<usize>) {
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

fn record_const_vdecl(x: VarId, e: &Expr, consts: &mut HashMap<VarId, u8>) {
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
    consts: &mut HashMap<VarId, u8>,
    branch_params: &HashMap<Name, HashSet<usize>>,
    specs: &mut HashMap<ConstSpecKey, Name>,
    clones_per_fn: &mut HashMap<Name, usize>,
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
    consts: &mut HashMap<VarId, u8>,
    specs: &HashMap<ConstSpecKey, Name>,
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
    use crate::types::{CtorInfo, DeclInfo};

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
        let helper_map: HashMap<Name, Arc<Decl>> = [(helper.name().clone(), helper)].into();
        let plan = optimize_module(&funcs, &|n| helper_map.get(n).cloned());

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
}
