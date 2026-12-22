//! Reference counts of executables: which can go, and how the others are written.
//!
//! 1. **Whole-program `Task`-freeness ([`is_single_threaded_exe`]):** walks the full reachable call
//!    graph of an executable (starting from `main` and all module `[init]` initializers) and proves
//!    that no `Task` / `Thread` / `Promise` / `UV` / `mark_mt` / unknown C extern is reachable.
//!    When true, Cranelift lowers `inc` without the MT `slow`/`atomic` (`lock xadd`) blocks and
//!    `dec_ref_known` without a redundant `rc` load or `lean_dec_ref_cold` fallback.
//! 2. **Per function ([`optimize_rc`]):** folds an `isShared x` that follows an `inc x` to 1 and the
//!    `case`s of known constants, threads join points, drops `inc`/`dec` of tagged scalars, cancels
//!    `inc`/`dec` pairs and `box`/`unbox` round trips, and writes a boxed 64-bit scalar's new value
//!    in the box of the old one where the box is not shared, asked at run time.
//!
//! No pass concludes that an object has one reference (spec 015 FR68): code that updates or frees
//! one in place asks `isShared` first, as Lean's IR does.

#![forbid(unsafe_code)]

use crate::code::{FxMap, FxSet};
use std::collections::VecDeque;
use std::sync::Arc;

use crate::fileenv::ModuleInfo;
use crate::name::Name;
use crate::types::{
    Alt, Arg, CtorInfo, Decl, Expr, ExternEntry, FnBody, Instr, IrType, JoinPointId, LitObj,
    LitVal, Nat, Param, Terminal, VarId,
};

use super::{alpha_rename_body, recompute_max_ids, subst_vars};

// -----------------------------------------------------------------------------
// 1. Whole-program Task-freeness (`is_single_threaded_exe`)
// -----------------------------------------------------------------------------

/// Audited prefixes of C runtime primitives known never to spawn threads, create `Task`s, or mark
/// objects multi-threaded (`m_rc < 0`). Any extern not matching this allowlist conservatively
/// disqualifies single-threaded lowering.
const ST_SAFE_PREFIXES: &[&str] = &[
    "lean_nat_",
    "lean_int_",
    "lean_uint8_",
    "lean_uint16_",
    "lean_uint32_",
    "lean_uint64_",
    "lean_usize_",
    "lean_float_",
    "lean_float32_",
    "lean_string_",
    "lean_char_",
    "lean_array_",
    "lean_mk_empty_array",
    "lean_mk_array",
    "lean_byte_array_",
    "lean_mk_empty_byte_array",
    "lean_float_array_",
    "lean_mk_empty_float_array",
    "lean_sarray_",
    "lean_copy_sarray",
    "lean_name_",
    "lean_box",
    "lean_unbox",
    "lean_panic_fn",
    "lean_dbg_",
    "lean_io_prim_put_str",
    "lean_io_prim_handle_",
    "lean_get_stdin",
    "lean_get_stdout",
    "lean_get_stderr",
    "lean_get_set_stdin",
    "lean_get_set_stdout",
    "lean_get_set_stderr",
    "lean_io_get_stdout",
    "lean_io_get_stderr",
    "lean_io_get_stdin",
    "lean_io_get_random_bytes",
    "lean_io_get_num_heartbeats",
    "lean_io_set_heartbeats",
    "lean_io_get_tid",
    "lean_io_initializing",
    "lean_io_mono_",
    "lean_io_timeit",
    "lean_io_allocprof",
    "lean_io_getenv",
    "lean_io_realpath",
    "lean_io_current_dir",
    "lean_io_app_path",
    "lean_io_is_dir",
    "lean_io_file_exists",
    "lean_io_read_dir",
    "lean_io_metadata",
    "lean_io_symlink_metadata",
    "lean_io_create_dir",
    "lean_io_create_temp",
    "lean_io_remove_file",
    "lean_io_remove_dir",
    "lean_io_rename",
    "lean_io_hard_link",
    "lean_io_exit",
    "lean_io_force_exit",
    "lean_io_process_get_pid",
    "lean_io_process_get_current_dir",
    "lean_io_process_set_current_dir",
    "lean_io_check_canceled",
    "lean_io_result_",
    "lean_mk_io_",
    // Audited against `engines/slean-rt-core/src/object.rs`: `st_mk_ref`, `st_ref_get`,
    // `st_ref_take`, and `st_ref_ptr_eq` never call `lean_mark_mt`; `st_ref_put`/`st_ref_swap`
    // and `lean_thunk_get_core` DO call `lean_mark_mt` and are intentionally excluded!
    "lean_st_mk_ref",
    "lean_st_ref_get",
    "lean_st_ref_take",
    "lean_st_ref_ptr_eq",
    "lean_ptr_addr",
    "lean_strict_and",
    "lean_strict_or",
    "lean_hashmap_",
    "lean_format_",
    "lean_system_",
];

/// Exact C extern names that are strictly single-threaded safe.
const ST_SAFE_EXACT: &[&str] = &[
    "lean_io_println",
    "lean_io_eprintln",
    "lean_io_print",
    "lean_io_eprint",
    "lean_io_result_mk_ok",
    "lean_io_result_mk_error",
    "lean_mk_io_user_error",
    "lean_io_error_to_string",
    "lean_expr_eqv",
    "lean_expr_hash",
];

/// Names/prefixes that explicitly indicate multi-threading or task creation.
const MT_FORBIDDEN_PREFIXES: &[&str] = &[
    "lean_task_",
    "lean_io_as_task",
    "lean_io_map_task",
    "lean_io_bind_task",
    "lean_io_wait",
    "lean_io_promise_",
    "lean_mark_mt",
    "lean_runtime_mark_multi_threaded",
    "lean_uv_",
    "lean_io_mutex_",
    "lean_io_condvar_",
    "lean_io_rwlock_",
];

fn is_st_safe_c_symbol(sym: &str) -> bool {
    if MT_FORBIDDEN_PREFIXES.iter().any(|p| sym.starts_with(p)) {
        return false;
    }
    ST_SAFE_EXACT.contains(&sym) || ST_SAFE_PREFIXES.iter().any(|p| sym.starts_with(p))
}

fn is_mt_lean_name(n: &Name) -> bool {
    let s = n.to_string();
    s.starts_with("Task.")
        || s.starts_with("Thunk.")
        || s.starts_with("IO.asTask")
        || s.starts_with("IO.mapTask")
        || s.starts_with("IO.bindTask")
        || s.starts_with("IO.cancel")
        || s.starts_with("IO.hasFinished")
        || s.starts_with("EIO.asTask")
        || s.starts_with("BaseIO.asTask")
        || s.starts_with("BaseIO.mapTask")
        || s.starts_with("BaseIO.bindTask")
        || s.starts_with("IO.Promise.")
        || s.starts_with("Std.Mutex.")
        || s.starts_with("Std.Condvar.")
        || s.starts_with("Std.Channel.")
        || s.starts_with("Std.Internal.UV.")
        || s.starts_with("Lean.Runtime.markMultiThreaded")
        || s.starts_with("Lean.Server.")
}

/// Whole-program single-threadedness proof for an executable root module (`info` defining `main`).
///
/// Walks the full transitive call graph starting from `main`, every `[init]` initializer in `info`,
/// and every caller-supplied extra root (such as imported modules' `[init]` initializers). Returns
/// `true` iff every reachable declaration is resolved in `lookup` and every reachable `Extern` is
/// in the audited single-threaded allowlist (and no `Task`/`Promise`/`Mutex`/`UV` declaration is
/// reachable).
pub fn is_single_threaded_exe(
    info: &ModuleInfo,
    extra_roots: &[Name],
    lookup: &dyn Fn(&Name) -> Option<Arc<Decl>>,
) -> bool {
    let main_name = Name::from_dotted("main");
    if !info.decls.contains(&main_name) {
        return false;
    }
    // Conservative: programs importing `Lean.*` call `lean_initialize()`, which initializes
    // `libLean` globals outside `infos`.
    if info.uses_lean {
        return false;
    }

    let mut visited: FxSet<Name> = FxSet::default();
    let mut queue: VecDeque<Name> = VecDeque::new();

    let enqueue = |n: Name, visited: &mut FxSet<Name>, queue: &mut VecDeque<Name>| {
        if visited.insert(n.clone()) {
            queue.push_back(n);
        }
    };

    // Track the set of `[init]`-initialized declarations whose initializer is audited in `queue`
    // (such as `IO.stdGenRef` initialized by `Init.Data.Random.initFn`): an `ExternEntry::Opaque`
    // with no C call is ONLY accepted if it is one of those audited `[init]` globals!
    let mut init_decls: FxSet<Name> = FxSet::default();
    enqueue(main_name, &mut visited, &mut queue);
    for (decl, init, _) in &info.inits {
        init_decls.insert(decl.clone());
        enqueue(decl.clone(), &mut visited, &mut queue);
        enqueue(init.clone(), &mut visited, &mut queue);
    }
    for r in extra_roots {
        init_decls.insert(r.clone());
        enqueue(r.clone(), &mut visited, &mut queue);
    }

    // Also include every exported non-boxed decl in `main`'s module if reachable from `main` or
    // initializers — BFS handles transitive `Fap` and `Pap` edges.
    let mut callees = Vec::new();
    while let Some(name) = queue.pop_front() {
        if is_mt_lean_name(&name) {
            slean_base::logln!("jit", "rc-opt st=false: mt lean name {name}");
            return false;
        }
        let Some(decl) = lookup(&name) else {
            // Unresolved callee: could be an external task-spawning helper.
            slean_base::logln!("jit", "rc-opt st=false: unresolved decl {name}");
            return false;
        };
        match &*decl {
            Decl::Fdecl { body, .. } => {
                callees.clear();
                body.callees(&mut callees);
                for c in callees.drain(..) {
                    enqueue(c, &mut visited, &mut queue);
                }
            }
            Decl::Extern { ext, .. } => {
                // Every C entry must be in the audited single-threaded allowlist; opaque/unknown
                // externs conservatively disable single-threaded lowering unless backed by an
                // audited `[init]` root with zero unknown C calls.
                let mut found_c = false;
                for e in ext {
                    match e {
                        ExternEntry::Standard(_, c) | ExternEntry::Inline(_, c) => {
                            found_c = true;
                            if !is_st_safe_c_symbol(c) {
                                slean_base::logln!("jit", "rc-opt st=false: extern {name} -> {c}");
                                return false;
                            }
                        }
                        ExternEntry::Adhoc(_) => {
                            slean_base::logln!("jit", "rc-opt st=false: adhoc extern {name}");
                            return false;
                        }
                        ExternEntry::Opaque => {
                            if !init_decls.contains(&name) {
                                slean_base::logln!("jit", "rc-opt st=false: opaque extern {name}");
                                return false;
                            }
                        }
                    }
                }
                if !found_c && !init_decls.contains(&name) {
                    slean_base::logln!("jit", "rc-opt st=false: empty extern {name}");
                    return false;
                }
            }
        }
    }

    slean_base::logln!("jit", "rc-opt st=true ({} reachable decls)", visited.len());
    true
}

// -----------------------------------------------------------------------------
// 2. Per function
// -----------------------------------------------------------------------------

/// `decl` with fewer reference counts:
/// 1. `isShared` folding to 1 after an `inc`, constant-`case` elimination and join-point threading
///    (in rounds),
/// 2. `inc`s sunk into the `case` arm that cancels them,
/// 3. known-scalar `inc`/`dec` deletion, `box`/`unbox` round trips, adjacent `inc`/`dec`
///    cancellation,
/// 4. boxed 64-bit scalars written in place where they are not shared, asked at run time.
pub fn optimize_rc(decl: &Decl) -> Decl {
    let Decl::Fdecl {
        name,
        params,
        ty,
        body,
        info,
    } = decl
    else {
        return decl.clone();
    };

    let mut cur_body = body.clone();

    // Round B0: Pure control-flow jump threading for constant-Bool join-point flags (Lean's
    // `ExpandResetReuse` pattern: `block_k (slot) (is_shared : u8)` called with `0` on the fast
    // reuse path and `1` on the slow alloc path). Splitting `block_k` into `jp0` (reuse-only) and
    // `jp1` (alloc-only) eliminates all repeated `case is_shared` branches and lets Round B
    // (`thread_and_prune_jps`) inline the 1-use fast reuse path straight into the `isShared == 0`
    // fall-through! Multi-thread-safe and sound for every function (unique or shared).
    let (mut next_var, mut next_jp) = recompute_max_ids(params, &cur_body);
    let split_candidate = split_const_bool_jps(cur_body.clone(), &mut next_var, &mut next_jp);
    if crate::opt::verify_vars_defined(params, &split_candidate).is_ok() {
        cur_body = split_candidate;
    }

    // Each round leaves a whole program: one that stops early only leaves more to do.
    for _round in 0..8 {
        // Round A: `isShared` after an `inc`, and constant `case` discriminants.
        let (b1, c1) = fold_is_shared_and_cases(&cur_body, &mut FoldEnv::default());
        // Round B: Thread single-use join points (propagating constant `u8` / variable aliases!)
        // and remove unreachable dead join points.
        let (b2, c2) = thread_and_prune_jps(b1, false, &mut next_var, &mut next_jp);
        cur_body = b2;
        if !c1 && !c2 {
            // Then duplicate tiny flat `Ctor`-allocating join points.
            let (b3, c3) = thread_and_prune_jps(cur_body, true, &mut next_var, &mut next_jp);
            cur_body = b3;
            if !c3 {
                break;
            }
        }
    }

    // Round B2: `Inc` sinking into `Case` arms + multi-thread-safe `Inc`/`Dec` cancellation across
    // RC-transparent instructions (eliminates Lean's speculative `inc child` before `match`
    // followed by immediate `dec child` on non-matching `default` arms, e.g. `Lean.RBNode.ins`
    // balance checks).
    cur_body = sink_inc_and_cancel_pairs(cur_body);

    // Round C: known-scalar counts, `Box`/`Unbox` round trips, adjacent `inc`/`dec`.
    cur_body = clean_rc_body(cur_body, &mut CleanCtx::default());

    // Round D: In-place `Box(UInt64|USize|Float|Float32)` reuse (`Unbox(old); ...; Box + Dec(old, 1)`
    // -> `if !isShared(old) { SSet(old, 0, 0, new_val, ty) } else { Dec(old); Box(ty, new_val) }`).
    cur_body = fuse_scalar_box_reuse(cur_body, &mut FxMap::default(), &mut next_var, &mut next_jp);

    // Cleanup any dead `Vdecl` of unused literals or unused `SProj`/`Proj` left behind (safe only
    // for pure expressions).
    cur_body = elim_dead_pure(cur_body);

    let (mv, mj) = recompute_max_ids(params, &cur_body);
    let mut new_info = info.clone();
    new_info.max_var = mv;
    new_info.max_jp = mj;
    Decl::Fdecl {
        name: name.clone(),
        params: params.clone(),
        ty: ty.clone(),
        body: cur_body,
        info: new_info,
    }
}

// ----- Round B0: Pure jump threading for constant-Bool join-point flags (`ExpandResetReuse`) -----

fn count_body_instrs(b: &FnBody) -> usize {
    let mut n = b.instrs.len() + 1;
    for i in &b.instrs {
        if let Instr::Jdecl(_, _, jb) = i {
            n += count_body_instrs(jb);
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            n += count_body_instrs(a.body());
        }
    }
    n
}

fn body_cases_on_var(b: &FnBody, target: VarId) -> bool {
    for i in &b.instrs {
        if let Instr::Jdecl(_, ps, jb) = i
            && !ps.iter().any(|p| p.x == target)
            && body_cases_on_var(jb, target)
        {
            return true;
        }
    }
    if let Terminal::Case { x, alts, .. } = &b.term {
        if *x == target {
            return true;
        }
        return alts.iter().any(|a| body_cases_on_var(a.body(), target));
    }
    false
}

/// Checks every `Terminal::Jmp(jp, args)` in `(instrs, term)` and tracks whether argument
/// `flag_idx` is ALWAYS a known constant `0` or `1` (tracking `seen0`, `seen1`).
fn check_jp_const_bool_jmps(
    instrs: &[Instr],
    term: &Terminal,
    jp: JoinPointId,
    flag_idx: usize,
    consts: &FxMap<VarId, u8>,
    seen0: &mut bool,
    seen1: &mut bool,
) -> bool {
    let mut local = consts.clone();
    for i in instrs {
        match i {
            Instr::Jdecl(j2, ps, jb) => {
                if *j2 == jp {
                    return true;
                }
                let mut jconsts = local.clone();
                for p in ps {
                    jconsts.remove(&p.x);
                }
                if !check_jp_const_bool_jmps(
                    &jb.instrs, &jb.term, jp, flag_idx, &jconsts, seen0, seen1,
                ) {
                    return false;
                }
            }
            Instr::Vdecl(x, _, Expr::Lit(LitVal::Num(Nat::Small(n)), _)) if *n <= 1 => {
                local.insert(*x, *n as u8);
            }
            Instr::Vdecl(x, _, Expr::Ctor(ci, _)) if !ci.is_ref() && ci.cidx <= 1 => {
                local.insert(*x, ci.cidx as u8);
            }
            Instr::Vdecl(x, _, _) => {
                local.remove(x);
            }
            _ => {}
        }
    }
    match term {
        Terminal::Jmp(j, args) if *j == jp => {
            let Some(Arg::Var(v)) = args.get(flag_idx) else {
                return false;
            };
            match local.get(v) {
                Some(0) => {
                    *seen0 = true;
                    true
                }
                Some(1) => {
                    *seen1 = true;
                    true
                }
                _ => false,
            }
        }
        Terminal::Case { x, x_ty, alts, .. } => {
            for a in alts {
                let mut c = local.clone();
                if let Alt::Ctor(ci, _) = a
                    && !x_ty.is_obj()
                    && !ci.is_ref()
                    && ci.cidx <= 1
                {
                    c.insert(*x, ci.cidx as u8);
                }
                if !check_jp_const_bool_jmps(
                    &a.body().instrs,
                    &a.body().term,
                    jp,
                    flag_idx,
                    &c,
                    seen0,
                    seen1,
                ) {
                    return false;
                }
            }
            true
        }
        _ => true,
    }
}

fn rewrite_split_jp_jmps(
    instrs: &mut [Instr],
    term: &mut Terminal,
    jp: JoinPointId,
    flag_idx: usize,
    jp0: JoinPointId,
    jp1: JoinPointId,
    consts: &FxMap<VarId, u8>,
) {
    let mut local = consts.clone();
    for i in instrs.iter_mut() {
        match i {
            Instr::Jdecl(j2, ps, jb) => {
                if *j2 == jp {
                    return;
                }
                let mut jconsts = local.clone();
                for p in ps.iter() {
                    jconsts.remove(&p.x);
                }
                rewrite_split_jp_jmps(
                    &mut jb.instrs,
                    &mut jb.term,
                    jp,
                    flag_idx,
                    jp0,
                    jp1,
                    &jconsts,
                );
            }
            Instr::Vdecl(x, _, Expr::Lit(LitVal::Num(Nat::Small(n)), _)) if *n <= 1 => {
                local.insert(*x, *n as u8);
            }
            Instr::Vdecl(x, _, Expr::Ctor(ci, _)) if !ci.is_ref() && ci.cidx <= 1 => {
                local.insert(*x, ci.cidx as u8);
            }
            Instr::Vdecl(x, _, _) => {
                local.remove(x);
            }
            _ => {}
        }
    }
    match term {
        Terminal::Jmp(j, args) if *j == jp => {
            if let Some(Arg::Var(v)) = args.get(flag_idx).copied() {
                let target_jp = match local.get(&v) {
                    Some(0) => jp0,
                    Some(1) => jp1,
                    _ => return,
                };
                *j = target_jp;
                args.remove(flag_idx);
            }
        }
        Terminal::Case { x, x_ty, alts, .. } => {
            for a in alts.iter_mut() {
                let mut c = local.clone();
                if let Alt::Ctor(ci, _) = a
                    && !x_ty.is_obj()
                    && !ci.is_ref()
                    && ci.cidx <= 1
                {
                    c.insert(*x, ci.cidx as u8);
                }
                let ab = match a {
                    Alt::Ctor(_, ab) | Alt::Default(ab) => ab,
                };
                rewrite_split_jp_jmps(&mut ab.instrs, &mut ab.term, jp, flag_idx, jp0, jp1, &c);
            }
        }
        _ => {}
    }
}

fn fold_flag_cases_in_body(b: FnBody, flag_var: VarId, val: u8) -> FnBody {
    let mut instrs = Vec::with_capacity(b.instrs.len());
    for i in b.instrs {
        match i {
            Instr::Jdecl(j, ps, jb) if !ps.iter().any(|p| p.x == flag_var) => {
                instrs.push(Instr::Jdecl(
                    j,
                    ps,
                    fold_flag_cases_in_body(jb, flag_var, val),
                ));
            }
            other => instrs.push(other),
        }
    }
    match b.term {
        Terminal::Case { x, alts, .. } if x == flag_var => {
            let chosen = alts
                .iter()
                .find(|a| matches!(a, Alt::Ctor(ci, _) if ci.cidx == u32::from(val)))
                .or_else(|| alts.iter().find(|a| matches!(a, Alt::Default(_))));
            if let Some(alt) = chosen {
                let ab = fold_flag_cases_in_body(alt.body().clone(), flag_var, val);
                instrs.extend(ab.instrs);
                FnBody {
                    instrs,
                    term: ab.term,
                }
            } else {
                FnBody {
                    instrs,
                    term: Terminal::Unreachable,
                }
            }
        }
        Terminal::Case { tid, x, x_ty, alts } => {
            let alts = alts
                .into_iter()
                .map(|a| match a {
                    Alt::Ctor(ci, ab) => Alt::Ctor(ci, fold_flag_cases_in_body(ab, flag_var, val)),
                    Alt::Default(ab) => Alt::Default(fold_flag_cases_in_body(ab, flag_var, val)),
                })
                .collect();
            FnBody {
                instrs,
                term: Terminal::Case { tid, x, x_ty, alts },
            }
        }
        other => FnBody {
            instrs,
            term: other,
        },
    }
}

fn alpha_rename_jp_body(
    b: &FnBody,
    vmap: &FxMap<VarId, VarId>,
    jmap: &FxMap<JoinPointId, JoinPointId>,
    next_var: &mut VarId,
    next_jp: &mut JoinPointId,
) -> FnBody {
    let rv = |v: VarId, m: &FxMap<VarId, VarId>| m.get(&v).copied().unwrap_or(v);
    let ra = |a: &Arg, m: &FxMap<VarId, VarId>| match a {
        Arg::Var(v) => Arg::Var(rv(*v, m)),
        Arg::Erased => Arg::Erased,
    };
    let mut lv = vmap.clone();
    let mut lj = jmap.clone();
    let mut instrs = Vec::with_capacity(b.instrs.len());
    for i in &b.instrs {
        match i {
            Instr::Jdecl(j, ps, jb) => {
                *next_jp += 1;
                let nj = *next_jp;
                lj.insert(*j, nj);
                let mut jv = lv.clone();
                let mut nps = Vec::with_capacity(ps.len());
                for p in ps {
                    *next_var += 1;
                    let np = *next_var;
                    jv.insert(p.x, np);
                    nps.push(Param {
                        x: np,
                        borrow: p.borrow,
                        ty: p.ty.clone(),
                    });
                }
                let njb = alpha_rename_jp_body(jb, &jv, &lj, next_var, next_jp);
                instrs.push(Instr::Jdecl(nj, nps, njb));
            }
            Instr::Vdecl(x, ty, e) => {
                let ne = match e {
                    Expr::Ctor(ci, args) => {
                        Expr::Ctor(ci.clone(), args.iter().map(|a| ra(a, &lv)).collect())
                    }
                    Expr::Reset(n, v) => Expr::Reset(*n, rv(*v, &lv)),
                    Expr::Reuse(v, ci, u, args) => Expr::Reuse(
                        rv(*v, &lv),
                        ci.clone(),
                        *u,
                        args.iter().map(|a| ra(a, &lv)).collect(),
                    ),
                    Expr::Proj(k, v) => Expr::Proj(*k, rv(*v, &lv)),
                    Expr::UProj(k, v) => Expr::UProj(*k, rv(*v, &lv)),
                    Expr::SProj(n, o, v) => Expr::SProj(*n, *o, rv(*v, &lv)),
                    Expr::Fap(f, args) => {
                        Expr::Fap(f.clone(), args.iter().map(|a| ra(a, &lv)).collect())
                    }
                    Expr::Pap(f, args) => {
                        Expr::Pap(f.clone(), args.iter().map(|a| ra(a, &lv)).collect())
                    }
                    Expr::Ap(f, args) => {
                        Expr::Ap(rv(*f, &lv), args.iter().map(|a| ra(a, &lv)).collect())
                    }
                    Expr::Box(t, v) => Expr::Box(t.clone(), rv(*v, &lv)),
                    Expr::Unbox(v) => Expr::Unbox(rv(*v, &lv)),
                    Expr::Lit(l, o) => Expr::Lit(l.clone(), *o),
                    Expr::IsShared(v) => Expr::IsShared(rv(*v, &lv)),
                };
                *next_var += 1;
                let nx = *next_var;
                lv.insert(*x, nx);
                instrs.push(Instr::Vdecl(nx, ty.clone(), ne));
            }
            Instr::Set(v, k, a) => instrs.push(Instr::Set(rv(*v, &lv), *k, ra(a, &lv))),
            Instr::SetTag(v, c) => instrs.push(Instr::SetTag(rv(*v, &lv), *c)),
            Instr::USet(v, k, w) => instrs.push(Instr::USet(rv(*v, &lv), *k, rv(*w, &lv))),
            Instr::SSet(v, n, o, w, t) => {
                instrs.push(Instr::SSet(rv(*v, &lv), *n, *o, rv(*w, &lv), t.clone()))
            }
            Instr::Inc {
                x,
                n,
                check,
                persistent,
            } => instrs.push(Instr::Inc {
                x: rv(*x, &lv),
                n: *n,
                check: *check,
                persistent: *persistent,
            }),
            Instr::Dec {
                x,
                n,
                check,
                persistent,
            } => instrs.push(Instr::Dec {
                x: rv(*x, &lv),
                n: *n,
                check: *check,
                persistent: *persistent,
            }),
            Instr::Del(v) => instrs.push(Instr::Del(rv(*v, &lv))),
        }
    }
    let term = match &b.term {
        Terminal::Ret(a) => Terminal::Ret(ra(a, &lv)),
        Terminal::Jmp(j, args) => Terminal::Jmp(
            lj.get(j).copied().unwrap_or(*j),
            args.iter().map(|a| ra(a, &lv)).collect(),
        ),
        Terminal::Unreachable => Terminal::Unreachable,
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid: tid.clone(),
            x: rv(*x, &lv),
            x_ty: x_ty.clone(),
            alts: alts
                .iter()
                .map(|a| match a {
                    Alt::Ctor(ci, ab) => Alt::Ctor(
                        ci.clone(),
                        alpha_rename_jp_body(ab, &lv, &lj, next_var, next_jp),
                    ),
                    Alt::Default(ab) => {
                        Alt::Default(alpha_rename_jp_body(ab, &lv, &lj, next_var, next_jp))
                    }
                })
                .collect(),
        },
    };
    FnBody { instrs, term }
}

fn split_const_bool_jps_rec(
    mut b: FnBody,
    consts: &FxMap<VarId, u8>,
    next_var: &mut VarId,
    next_jp: &mut JoinPointId,
    budget: &mut usize,
) -> FnBody {
    const MAX_TWO_WAY_SPLIT_JP_SIZE: usize = 320;
    let mut local_consts = consts.clone();
    let mut idx = 0usize;
    while idx < b.instrs.len() {
        match &b.instrs[idx] {
            Instr::Vdecl(x, _, Expr::Lit(LitVal::Num(Nat::Small(n)), _)) if *n <= 1 => {
                local_consts.insert(*x, *n as u8);
            }
            Instr::Vdecl(x, _, Expr::Ctor(ci, _)) if !ci.is_ref() && ci.cidx <= 1 => {
                local_consts.insert(*x, ci.cidx as u8);
            }
            Instr::Vdecl(x, _, _) => {
                local_consts.remove(x);
            }
            Instr::Jdecl(j, ps, jb) if *budget > 0 => {
                let j = *j;
                let flag_idx_opt = ps
                    .iter()
                    .enumerate()
                    .find(|(_, p)| p.ty == IrType::UInt8 && body_cases_on_var(jb, p.x))
                    .map(|(i, _)| i);
                if let Some(flag_idx) = flag_idx_opt
                    && !body_contains_jmp(jb, j)
                {
                    let mut seen0 = false;
                    let mut seen1 = false;
                    if check_jp_const_bool_jmps(
                        &b.instrs[idx + 1..],
                        &b.term,
                        j,
                        flag_idx,
                        &local_consts,
                        &mut seen0,
                        &mut seen1,
                    ) && (seen0 || seen1)
                        && (!(seen0 && seen1) || count_body_instrs(jb) <= MAX_TWO_WAY_SPLIT_JP_SIZE)
                    {
                        *budget -= 1;
                        let Instr::Jdecl(_, ps_owned, jb_owned) = b.instrs.remove(idx) else {
                            unreachable!();
                        };
                        let flag_var = ps_owned[flag_idx].x;
                        let mut ps0 = ps_owned.clone();
                        ps0.remove(flag_idx);

                        let jp0 = j;
                        let jp1 = if seen0 && seen1 {
                            *next_jp += 1;
                            *next_jp
                        } else {
                            j
                        };
                        rewrite_split_jp_jmps(
                            &mut b.instrs[idx..],
                            &mut b.term,
                            j,
                            flag_idx,
                            jp0,
                            jp1,
                            &local_consts,
                        );
                        if seen0 && seen1 {
                            let mut jb0 = fold_flag_cases_in_body(jb_owned.clone(), flag_var, 0);
                            jb0.instrs.insert(
                                0,
                                Instr::Vdecl(
                                    flag_var,
                                    IrType::UInt8,
                                    Expr::Lit(LitVal::Num(Nat::Small(0)), LitObj(0)),
                                ),
                            );
                            let mut jb1_raw = fold_flag_cases_in_body(jb_owned, flag_var, 1);
                            jb1_raw.instrs.insert(
                                0,
                                Instr::Vdecl(
                                    flag_var,
                                    IrType::UInt8,
                                    Expr::Lit(LitVal::Num(Nat::Small(1)), LitObj(1)),
                                ),
                            );
                            let mut vmap = FxMap::default();
                            let mut ps1 = Vec::with_capacity(ps0.len());
                            for p in &ps0 {
                                *next_var += 1;
                                let np = *next_var;
                                vmap.insert(p.x, np);
                                ps1.push(Param {
                                    x: np,
                                    borrow: p.borrow,
                                    ty: p.ty.clone(),
                                });
                            }
                            let jb1 = alpha_rename_jp_body(
                                &jb1_raw,
                                &vmap,
                                &FxMap::default(),
                                next_var,
                                next_jp,
                            );
                            b.instrs.insert(idx, Instr::Jdecl(jp1, ps1, jb1));
                            b.instrs.insert(idx, Instr::Jdecl(jp0, ps0, jb0));
                            continue;
                        } else {
                            let val = if seen0 { 0 } else { 1 };
                            let mut jb_only = fold_flag_cases_in_body(jb_owned, flag_var, val);
                            jb_only.instrs.insert(
                                0,
                                Instr::Vdecl(
                                    flag_var,
                                    IrType::UInt8,
                                    Expr::Lit(
                                        LitVal::Num(Nat::Small(u64::from(val))),
                                        LitObj(usize::from(val)),
                                    ),
                                ),
                            );
                            b.instrs.insert(idx, Instr::Jdecl(j, ps0, jb_only));
                            continue;
                        }
                    }
                }
            }
            _ => {}
        }
        idx += 1;
    }

    let mut rec_consts = consts.clone();
    let mut instrs = Vec::with_capacity(b.instrs.len());
    for i in b.instrs {
        match i {
            Instr::Jdecl(j, ps, jb) => {
                let mut jc = rec_consts.clone();
                for p in &ps {
                    jc.remove(&p.x);
                }
                let jb2 = split_const_bool_jps_rec(jb, &jc, next_var, next_jp, budget);
                instrs.push(Instr::Jdecl(j, ps, jb2));
            }
            Instr::Vdecl(x, ty, e) => {
                match &e {
                    Expr::Lit(LitVal::Num(Nat::Small(n)), _) if *n <= 1 => {
                        rec_consts.insert(x, *n as u8);
                    }
                    Expr::Ctor(ci, _) if !ci.is_ref() && ci.cidx <= 1 => {
                        rec_consts.insert(x, ci.cidx as u8);
                    }
                    _ => {
                        rec_consts.remove(&x);
                    }
                }
                instrs.push(Instr::Vdecl(x, ty, e));
            }
            other => instrs.push(other),
        }
    }
    let term = match b.term {
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid,
            x,
            x_ty: x_ty.clone(),
            alts: alts
                .into_iter()
                .map(|a| {
                    let mut c = rec_consts.clone();
                    if let Alt::Ctor(ci, _) = &a
                        && !x_ty.is_obj()
                        && !ci.is_ref()
                        && ci.cidx <= 1
                    {
                        c.insert(x, ci.cidx as u8);
                    }
                    match a {
                        Alt::Ctor(ci, ab) => Alt::Ctor(
                            ci,
                            split_const_bool_jps_rec(ab, &c, next_var, next_jp, budget),
                        ),
                        Alt::Default(ab) => Alt::Default(split_const_bool_jps_rec(
                            ab, &c, next_var, next_jp, budget,
                        )),
                    }
                })
                .collect(),
        },
        other => other,
    };
    FnBody { instrs, term }
}

fn split_const_bool_jps(b: FnBody, next_var: &mut VarId, next_jp: &mut JoinPointId) -> FnBody {
    let mut budget = 4usize;
    split_const_bool_jps_rec(b, &FxMap::default(), next_var, next_jp, &mut budget)
}

// ----- Round A: `isShared` after an `inc`, constant `case`s

/// What a function knows of its variables at a point of its body.
#[derive(Clone, Default)]
struct FoldEnv {
    /// Variables bound to heap objects (made here, or matched as a constructor with fields).
    non_scalar: FxSet<VarId>,
    /// Variables known to hold a constant below 256: a literal, or a constructor without fields.
    const_u8: FxMap<VarId, u8>,
    /// Variables of `non_scalar` that have received an `inc` with no instruction since that may
    /// decrement a count (`Dec`/`Del`/`Reset`/`Reuse`/`Fap`/`Ap`): `m_rc` is not 1.
    must_shared: FxSet<VarId>,
}

fn body_contains_jmp(b: &FnBody, target: JoinPointId) -> bool {
    for i in &b.instrs {
        if let Instr::Jdecl(_, _, jb) = i
            && body_contains_jmp(jb, target)
        {
            return true;
        }
    }
    match &b.term {
        Terminal::Jmp(j, _) => *j == target,
        Terminal::Case { alts, .. } => alts.iter().any(|a| body_contains_jmp(a.body(), target)),
        _ => false,
    }
}

fn instr_may_dec_rc(i: &Instr) -> bool {
    match i {
        Instr::Dec { .. } | Instr::Del(..) => true,
        Instr::Vdecl(_, _, Expr::Reset(..) | Expr::Reuse(..) | Expr::Fap(..) | Expr::Ap(..)) => {
            true
        }
        Instr::Jdecl(_, _, jb) => body_tail_has_rc_dec(&jb.instrs, &jb.term),
        _ => false,
    }
}

fn body_tail_has_rc_dec(instrs: &[Instr], term: &Terminal) -> bool {
    if instrs.iter().any(instr_may_dec_rc) {
        return true;
    }
    if let Terminal::Case { alts, .. } = term {
        return alts
            .iter()
            .any(|a| body_tail_has_rc_dec(&a.body().instrs, &a.body().term));
    }
    false
}

/// Walks `(instrs, term)` tracking `(must_shared, non_scalar)` forward and returns the
/// intersection of `must_shared` across ALL `Terminal::Jmp(target_jp, _)` sites.
/// Returns empty if no jump to `target_jp` is found, or if any nested `Jdecl` jumps to `target_jp`
/// (conservative: avoids tracking through arbitrary inner join points).
fn incoming_must_shared_for_jp(
    instrs: &[Instr],
    term: &Terminal,
    target_jp: JoinPointId,
    init_must_shared: &FxSet<VarId>,
    init_non_scalar: &FxSet<VarId>,
) -> FxSet<VarId> {
    fn walk(
        instrs: &[Instr],
        term: &Terminal,
        target_jp: JoinPointId,
        mut ms: FxSet<VarId>,
        mut ns: FxSet<VarId>,
        acc: &mut Option<FxSet<VarId>>,
        bailed: &mut bool,
    ) {
        if *bailed {
            return;
        }
        for i in instrs {
            match i {
                Instr::Jdecl(j2, _, jb) => {
                    if body_contains_jmp(jb, target_jp) {
                        *bailed = true;
                        return;
                    }
                    if *j2 == target_jp {
                        // Shadowed: all subsequent `Jmp(target_jp)` target `j2`, NOT the outer JP!
                        return;
                    }
                }
                Instr::Inc { x, n, .. } => {
                    if *n >= 1 && ns.contains(x) {
                        ms.insert(*x);
                    }
                }
                Instr::Vdecl(x, _, Expr::Ctor(ci, _) | Expr::Reuse(_, ci, _, _)) => {
                    ms.remove(x);
                    ns.remove(x);
                    if matches!(i, Instr::Vdecl(_, _, Expr::Reuse(..))) {
                        ms.clear();
                    }
                    if ci.is_ref() {
                        ns.insert(*x);
                    }
                }
                Instr::Vdecl(x, _, Expr::Box(bt, _))
                    if matches!(
                        bt,
                        IrType::UInt64 | IrType::USize | IrType::Float | IrType::Float32
                    ) =>
                {
                    ms.remove(x);
                    ns.insert(*x);
                }
                other => {
                    if let Instr::Vdecl(x, _, _) = other {
                        ms.remove(x);
                        ns.remove(x);
                    }
                    if instr_may_dec_rc(other) {
                        ms.clear();
                    }
                }
            }
        }
        match term {
            Terminal::Jmp(j, _) if *j == target_jp => match acc {
                None => *acc = Some(ms),
                Some(prev) => prev.retain(|v| ms.contains(v)),
            },
            Terminal::Case { x, alts, .. } => {
                for a in alts {
                    let mut ans = ns.clone();
                    if let Alt::Ctor(ci, _) = a
                        && ci.is_ref()
                    {
                        ans.insert(*x);
                    }
                    walk(
                        &a.body().instrs,
                        &a.body().term,
                        target_jp,
                        ms.clone(),
                        ans,
                        acc,
                        bailed,
                    );
                }
            }
            _ => {}
        }
    }
    let mut acc = None;
    let mut bailed = false;
    walk(
        instrs,
        term,
        target_jp,
        init_must_shared.clone(),
        init_non_scalar.clone(),
        &mut acc,
        &mut bailed,
    );
    if bailed {
        FxSet::default()
    } else {
        acc.unwrap_or_default()
    }
}

fn slice_contains_jmp(instrs: &[Instr], target: JoinPointId) -> bool {
    for i in instrs {
        if let Instr::Jdecl(_, _, jb) = i
            && body_contains_jmp(jb, target)
        {
            return true;
        }
    }
    false
}

fn fold_is_shared_and_cases(b: &FnBody, env: &mut FoldEnv) -> (FnBody, bool) {
    let mut changed = false;
    let mut instrs = Vec::with_capacity(b.instrs.len());

    for (idx, instr) in b.instrs.iter().enumerate() {
        match instr {
            Instr::Jdecl(j, ps, jb) => {
                let mut jenv = env.clone();
                // Compute `must_shared` at entry to `jb` by intersecting `must_shared` across ALL
                // reachable `Jmp(j, _)` sites in the continuation after this `Jdecl` (since in Lean
                // IR, `Jdecl` precedes the `Inc` + `Set` + `Jmp(j)` that jumps to it — e.g.
                // `Std.DTreeMap` `ExpandResetReuse` rotations!).
                if body_contains_jmp(jb, *j) {
                    jenv.must_shared.clear();
                } else {
                    jenv.must_shared = incoming_must_shared_for_jp(
                        &b.instrs[idx + 1..],
                        &b.term,
                        *j,
                        &env.must_shared,
                        &env.non_scalar,
                    );
                }
                for p in ps {
                    jenv.const_u8.remove(&p.x);
                    jenv.non_scalar.remove(&p.x);
                    jenv.must_shared.remove(&p.x);
                }
                let (jb2, jc) = fold_is_shared_and_cases(jb, &mut jenv);
                changed |= jc;
                instrs.push(Instr::Jdecl(*j, ps.clone(), jb2));
                continue;
            }
            Instr::Vdecl(x, ty, Expr::IsShared(p)) if env.must_shared.contains(p) => {
                env.const_u8.insert(*x, 1);
                let one = Expr::Lit(LitVal::Num(Nat::Small(1)), LitObj(1));
                instrs.push(Instr::Vdecl(*x, ty.clone(), one));
                changed = true;
                continue;
            }
            Instr::Vdecl(x, _, e) => match e {
                Expr::Lit(LitVal::Num(Nat::Small(n)), _) if *n <= 255 => {
                    env.const_u8.insert(*x, *n as u8);
                }
                Expr::Ctor(ci, _) if ci.is_ref() => {
                    env.non_scalar.insert(*x);
                }
                Expr::Ctor(ci, _) if ci.cidx <= 255 => {
                    env.const_u8.insert(*x, ci.cidx as u8);
                }
                Expr::Reuse(_, ci, _, _) => {
                    env.must_shared.clear();
                    if ci.is_ref() {
                        env.non_scalar.insert(*x);
                    }
                }
                Expr::Box(bt, _) if is_heap_boxed_scalar_ty(bt) => {
                    env.non_scalar.insert(*x);
                }
                Expr::Reset(..) | Expr::Fap(..) | Expr::Ap(..) => env.must_shared.clear(),
                _ => {}
            },
            Instr::Inc { x, n, .. } => {
                if *n >= 1 && env.non_scalar.contains(x) {
                    env.must_shared.insert(*x);
                }
            }
            Instr::Dec { .. } | Instr::Del(_) => env.must_shared.clear(),
            Instr::Set(..) | Instr::SetTag(..) | Instr::USet(..) | Instr::SSet(..) => {}
        }
        instrs.push(instr.clone());
    }

    let term = match &b.term {
        Terminal::Case { tid, x, x_ty, alts } => {
            if let Some(&c) = env.const_u8.get(x) {
                let chosen = alts
                    .iter()
                    .find(|a| matches!(a, Alt::Ctor(ci, _) if ci.cidx == u32::from(c)))
                    .or_else(|| alts.iter().find(|a| matches!(a, Alt::Default(_))));
                if let Some(alt) = chosen {
                    let (ab, _) = fold_is_shared_and_cases(alt.body(), env);
                    instrs.extend(ab.instrs);
                    return (
                        FnBody {
                            instrs,
                            term: ab.term,
                        },
                        true,
                    );
                }
            }
            let is_obj = x_ty.is_obj();
            let mut new_alts = Vec::with_capacity(alts.len());
            for alt in alts {
                let mut child = env.clone();
                if let Alt::Ctor(ci, _) = alt {
                    if is_obj && ci.is_ref() {
                        child.non_scalar.insert(*x);
                    } else {
                        child.non_scalar.remove(x);
                        if ci.cidx <= 255 {
                            child.const_u8.insert(*x, ci.cidx as u8);
                        }
                    }
                }
                let (ab, ac) = fold_is_shared_and_cases(alt.body(), &mut child);
                changed |= ac;
                new_alts.push(match alt {
                    Alt::Ctor(c, _) => Alt::Ctor(c.clone(), ab),
                    Alt::Default(_) => Alt::Default(ab),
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

    (FnBody { instrs, term }, changed)
}

// ----- Round B: Single-use join-point threading & dead join-point pruning

fn body_mentions_var(b: &FnBody, target: VarId) -> bool {
    let am = |a: &Arg| matches!(a, Arg::Var(v) if *v == target);
    for i in &b.instrs {
        match i {
            Instr::Jdecl(_, ps, jb) => {
                if !ps.iter().any(|p| p.x == target) && body_mentions_var(jb, target) {
                    return true;
                }
            }
            Instr::Vdecl(_, _, e) => {
                let hit = match e {
                    Expr::Ctor(_, args) | Expr::Fap(_, args) | Expr::Pap(_, args) => {
                        args.iter().any(am)
                    }
                    Expr::Reuse(v, _, _, args) | Expr::Ap(v, args) => {
                        *v == target || args.iter().any(am)
                    }
                    Expr::Reset(_, v)
                    | Expr::Proj(_, v)
                    | Expr::UProj(_, v)
                    | Expr::SProj(_, _, v)
                    | Expr::Box(_, v)
                    | Expr::Unbox(v)
                    | Expr::IsShared(v) => *v == target,
                    Expr::Lit(..) => false,
                };
                if hit {
                    return true;
                }
            }
            Instr::Set(v, _, a) => {
                if *v == target || am(a) {
                    return true;
                }
            }
            Instr::SetTag(v, _)
            | Instr::Del(v)
            | Instr::Inc { x: v, .. }
            | Instr::Dec { x: v, .. } => {
                if *v == target {
                    return true;
                }
            }
            Instr::USet(v, _, w) | Instr::SSet(v, _, _, w, _) => {
                if *v == target || *w == target {
                    return true;
                }
            }
        }
    }
    match &b.term {
        Terminal::Ret(a) => am(a),
        Terminal::Jmp(_, args) => args.iter().any(am),
        Terminal::Unreachable => false,
        Terminal::Case { x, alts, .. } => {
            *x == target || alts.iter().any(|a| body_mentions_var(a.body(), target))
        }
    }
}

fn count_jp_jumps(b: &FnBody, out: &mut FxMap<JoinPointId, usize>) {
    for i in &b.instrs {
        if let Instr::Jdecl(_, _, jb) = i {
            count_jp_jumps(jb, out);
        }
    }
    match &b.term {
        Terminal::Jmp(j, _) => *out.entry(*j).or_default() += 1,
        Terminal::Case { alts, .. } => {
            for a in alts {
                count_jp_jumps(a.body(), out);
            }
        }
        _ => {}
    }
}

fn jp_is_small_ctor_block(b: &FnBody) -> bool {
    if b.instrs.len() > 20 {
        return false;
    }
    if matches!(b.term, Terminal::Case { .. }) {
        return false;
    }
    let mut has_ctor = false;
    for i in &b.instrs {
        if matches!(i, Instr::Jdecl(..)) {
            return false;
        }
        if matches!(i, Instr::Vdecl(_, _, Expr::Ctor(ci, _)) if ci.is_ref()) {
            has_ctor = true;
        }
    }
    has_ctor
}

fn thread_and_prune_jps(
    b: FnBody,
    dup_small_ctor_jps: bool,
    next_var: &mut u32,
    next_jp: &mut u32,
) -> (FnBody, bool) {
    let mut counts = FxMap::default();
    count_jp_jumps(&b, &mut counts);
    let mut moved: FxMap<JoinPointId, (Vec<Param>, FnBody, bool)> = FxMap::default();
    let mut changed = false;
    let out = thread_jps_go(
        b,
        &counts,
        dup_small_ctor_jps,
        &mut moved,
        next_var,
        next_jp,
        &mut changed,
    );
    (out, changed)
}

fn thread_jps_go(
    b: FnBody,
    counts: &FxMap<JoinPointId, usize>,
    dup_small_ctor_jps: bool,
    moved: &mut FxMap<JoinPointId, (Vec<Param>, FnBody, bool)>,
    next_var: &mut u32,
    next_jp: &mut u32,
    changed: &mut bool,
) -> FnBody {
    let mut instrs = Vec::with_capacity(b.instrs.len());
    for i in b.instrs {
        match i {
            Instr::Jdecl(j, _, _) if counts.get(&j).copied().unwrap_or(0) == 0 => {
                *changed = true;
            }
            Instr::Jdecl(j, ps, jb) if counts.get(&j) == Some(&1) => {
                moved.insert(j, (ps, jb, false));
            }
            Instr::Jdecl(j, ps, jb)
                if dup_small_ctor_jps
                    && (2..=4).contains(&counts.get(&j).copied().unwrap_or(0))
                    && jp_is_small_ctor_block(&jb) =>
            {
                moved.insert(j, (ps, jb, true));
            }
            Instr::Jdecl(j, ps, jb) => {
                instrs.push(Instr::Jdecl(
                    j,
                    ps,
                    thread_jps_go(
                        jb,
                        counts,
                        dup_small_ctor_jps,
                        moved,
                        next_var,
                        next_jp,
                        changed,
                    ),
                ));
            }
            other => instrs.push(other),
        }
    }
    let term = match b.term {
        Terminal::Jmp(j, args) => {
            let entry = if let Some((_, _, true)) = moved.get(&j) {
                moved.get(&j).cloned()
            } else {
                moved.remove(&j)
            };
            match entry {
                Some((ps, jb, dup))
                    if ps.iter().zip(&args).all(|(p, a)| {
                        !matches!(a, Arg::Erased) || !body_mentions_var(&jb, p.x)
                    }) =>
                {
                    *changed = true;
                    let jb_use = if dup {
                        alpha_rename_body(&jb, next_var, next_jp)
                    } else {
                        jb
                    };
                    let map: FxMap<VarId, Arg> = ps.iter().map(|p| p.x).zip(args).collect();
                    let jb2 = thread_jps_go(
                        subst_vars(&jb_use, &map),
                        counts,
                        dup_small_ctor_jps,
                        moved,
                        next_var,
                        next_jp,
                        changed,
                    );
                    instrs.extend(jb2.instrs);
                    jb2.term
                }
                Some((ps, jb, false)) => {
                    let jb = thread_jps_go(
                        jb,
                        counts,
                        dup_small_ctor_jps,
                        moved,
                        next_var,
                        next_jp,
                        changed,
                    );
                    instrs.push(Instr::Jdecl(j, ps, jb));
                    Terminal::Jmp(j, args)
                }
                _ => Terminal::Jmp(j, args),
            }
        }
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid,
            x,
            x_ty,
            alts: alts
                .into_iter()
                .map(|a| match a {
                    Alt::Ctor(c, ab) => Alt::Ctor(
                        c,
                        thread_jps_go(
                            ab,
                            counts,
                            dup_small_ctor_jps,
                            moved,
                            next_var,
                            next_jp,
                            changed,
                        ),
                    ),
                    Alt::Default(ab) => Alt::Default(thread_jps_go(
                        ab,
                        counts,
                        dup_small_ctor_jps,
                        moved,
                        next_var,
                        next_jp,
                        changed,
                    )),
                })
                .collect(),
        },
        t => t,
    };
    FnBody { instrs, term }
}

// ----- Round C: known-scalar counts, `Box`/`Unbox` round trips, adjacent `Inc`/`Dec`

/// What [`clean_rc_body`] knows of a function's variables.
#[derive(Clone, Default)]
struct CleanCtx {
    /// Variables bound to tagged scalars, whose counts do nothing, or to boxes it dropped.
    scalars: FxSet<VarId>,
    /// Variables bound to heap objects made here, whose counts need no test for a scalar.
    heap: FxSet<VarId>,
    /// `boxed_var -> (type, unboxed_src_var)` for `let b := Box(t, src)`.
    boxed_from: FxMap<VarId, (IrType, VarId)>,
    /// `(obj, n, off) -> s` where `obj` holds `s` at scalar field `(n, off)`: read from it, or set.
    sfields: FxMap<(VarId, u32, u32), VarId>,
}

/// Checks whether every occurrence of `target` in `b` is strictly `Unbox(target)` (of matching type
/// `bt`) or `Dec { x: target, .. }` — safe to delete `Box(bt, src)` and substitute `src`.
fn only_unboxed_or_dec(b: &FnBody, target: VarId, bt: &IrType) -> bool {
    let has_arg = |args: &[Arg]| args.iter().any(|a| *a == Arg::Var(target));
    for i in &b.instrs {
        let ok = match i {
            Instr::Vdecl(_, ty, Expr::Unbox(y)) if *y == target => ty == bt,
            Instr::Vdecl(_, _, e) => match e {
                Expr::Ctor(_, a) | Expr::Fap(_, a) | Expr::Pap(_, a) => !has_arg(a),
                Expr::Reuse(y, _, _, a) | Expr::Ap(y, a) => *y != target && !has_arg(a),
                Expr::Reset(_, y)
                | Expr::Proj(_, y)
                | Expr::UProj(_, y)
                | Expr::SProj(_, _, y)
                | Expr::Box(_, y)
                | Expr::Unbox(y)
                | Expr::IsShared(y) => *y != target,
                Expr::Lit(..) => true,
            },
            Instr::Jdecl(_, _, jb) => only_unboxed_or_dec(jb, target, bt),
            Instr::Dec { x, .. } if *x == target => true,
            Instr::Set(x, _, a) => *x != target && *a != Arg::Var(target),
            Instr::SetTag(x, _) | Instr::Del(x) | Instr::Inc { x, .. } => *x != target,
            Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => *x != target && *y != target,
            Instr::Dec { .. } => true,
        };
        if !ok {
            return false;
        }
    }
    match &b.term {
        Terminal::Case { x, alts, .. } => {
            *x != target
                && alts
                    .iter()
                    .all(|a| only_unboxed_or_dec(a.body(), target, bt))
        }
        Terminal::Ret(a) => *a != Arg::Var(target),
        Terminal::Jmp(_, a) => !has_arg(a),
        Terminal::Unreachable => true,
    }
}

/// Returns `true` iff `f` is a pure Lean primitive that borrows all arguments, never inspects any
/// object's `m_rc`, never decrements any object, and returns either an unboxed scalar or a fresh
/// `Nat` (scalar or mpz with ZERO heap object children).
fn is_pure_nat_or_scalar_prim(f: &Name) -> bool {
    matches!(
        f.to_string().as_str(),
        "Nat.add"
            | "Nat.sub"
            | "Nat.mul"
            | "Nat.div"
            | "Nat.mod"
            | "Nat.pow"
            | "Nat.gcd"
            | "Nat.land"
            | "Nat.lor"
            | "Nat.xor"
            | "Nat.shiftLeft"
            | "Nat.shiftRight"
            | "Nat.decEq"
            | "Nat.decLe"
            | "Nat.decLt"
            | "Nat.beq"
            | "Nat.ble"
            | "Nat.blt"
            | "UInt8.add"
            | "UInt8.sub"
            | "UInt8.mul"
            | "UInt8.div"
            | "UInt8.mod"
            | "UInt8.land"
            | "UInt8.lor"
            | "UInt8.xor"
            | "UInt8.decEq"
            | "UInt8.decLt"
            | "UInt8.decLe"
            | "UInt16.add"
            | "UInt16.sub"
            | "UInt16.mul"
            | "UInt16.decEq"
            | "UInt16.decLt"
            | "UInt16.decLe"
            | "UInt32.add"
            | "UInt32.sub"
            | "UInt32.mul"
            | "UInt32.land"
            | "UInt32.lor"
            | "UInt32.xor"
            | "UInt32.shiftLeft"
            | "UInt32.shiftRight"
            | "UInt32.decEq"
            | "UInt32.decLt"
            | "UInt32.decLe"
            | "UInt64.add"
            | "UInt64.sub"
            | "UInt64.mul"
            | "UInt64.div"
            | "UInt64.mod"
            | "UInt64.land"
            | "UInt64.lor"
            | "UInt64.xor"
            | "UInt64.shiftLeft"
            | "UInt64.shiftRight"
            | "UInt64.decEq"
            | "UInt64.decLt"
            | "UInt64.decLe"
            | "USize.add"
            | "USize.sub"
            | "USize.mul"
            | "USize.land"
            | "USize.lor"
            | "USize.xor"
            | "USize.shiftLeft"
            | "USize.shiftRight"
            | "USize.decEq"
            | "USize.decLt"
            | "USize.decLe"
            | "Float.add"
            | "Float.sub"
            | "Float.mul"
            | "Float.div"
            | "Float.neg"
            | "Float.beq"
            | "Float.decLt"
            | "Float.decLe"
    )
}

/// True iff `f` produces a freshly allocated `Nat` (scalar or mpz with ZERO child object pointers),
/// so a subsequent `Dec` on its result can NEVER transitively decrement `target` or any alias!
fn is_fresh_leaf_nat_prim(f: &Name) -> bool {
    matches!(
        f.to_string().as_str(),
        "Nat.add"
            | "Nat.sub"
            | "Nat.mul"
            | "Nat.div"
            | "Nat.mod"
            | "Nat.pow"
            | "Nat.gcd"
            | "Nat.land"
            | "Nat.lor"
            | "Nat.xor"
            | "Nat.shiftLeft"
            | "Nat.shiftRight"
    )
}

/// True iff `instr` neither observes `target->m_rc`, nor decrements/mutates any object reference
/// count that could reach `target`, nor invokes any opaque function/closure, nor frees `target`.
///
/// Updates `fresh_nats` with any locally created leaf `Nat` (which has zero object children, so a
/// subsequent `Dec` on it cannot reach `target` or observe `target->m_rc`).
fn is_rc_transparent_step(instr: &Instr, target: VarId, fresh_nats: &mut FxSet<VarId>) -> bool {
    match instr {
        Instr::Vdecl(x, _, Expr::Fap(f, args)) => {
            if is_pure_nat_or_scalar_prim(f) && !args.iter().any(|a| *a == Arg::Var(target)) {
                if is_fresh_leaf_nat_prim(f) && *x != target {
                    fresh_nats.insert(*x);
                }
                true
            } else {
                false
            }
        }
        Instr::Vdecl(_, _, e) => matches!(
            e,
            Expr::Lit(..)
                | Expr::Proj(..)
                | Expr::UProj(..)
                | Expr::SProj(..)
                | Expr::Unbox(_)
                | Expr::Box(..)
                | Expr::Ctor(..)
                | Expr::Pap(..)
        ),
        Instr::Inc { .. } | Instr::USet(..) | Instr::SSet(..) | Instr::SetTag(..) => true,
        Instr::Jdecl(..) => true,
        Instr::Del(y) => *y != target,
        Instr::Set(y, _, _) => *y != target,
        Instr::Dec { x, .. } => *x != target && fresh_nats.contains(x),
    }
}

/// Checks that every execution path through `(instrs, term)` is 100% RC-transparent for `target`
/// and terminates at `Terminal::Jmp(jp, _)`.
fn tail_always_jmps_rc_transparent(
    instrs: &[Instr],
    term: &Terminal,
    jp: JoinPointId,
    target: VarId,
    fresh_nats: &FxSet<VarId>,
) -> bool {
    let mut f = fresh_nats.clone();
    for i in instrs {
        // Disallow nested `Jdecl`s in the continuation so no control-flow escape can bypass `jp`.
        if matches!(i, Instr::Jdecl(..)) || !is_rc_transparent_step(i, target, &mut f) {
            return false;
        }
    }
    match term {
        Terminal::Jmp(j, _) => *j == jp,
        Terminal::Case { alts, .. } => {
            !alts.is_empty()
                && alts.iter().all(|a| {
                    tail_always_jmps_rc_transparent(
                        &a.body().instrs,
                        &a.body().term,
                        jp,
                        target,
                        &f,
                    )
                })
        }
        _ => false,
    }
}

/// Finds the index of a leading `Instr::Dec { x: target, n: 1 }` inside `jb` reachable across
/// ONLY `Jdecl`s and `is_rc_transparent_step(_, target, _)` instructions.
fn find_leading_dec_in_jp(jb: &FnBody, target: VarId) -> Option<usize> {
    let mut fresh = FxSet::default();
    for (idx, ins) in jb.instrs.iter().enumerate() {
        if let Instr::Dec { x, n: 1, .. } = ins
            && *x == target
        {
            return Some(idx);
        }
        if !is_rc_transparent_step(ins, target, &mut fresh) {
            return None;
        }
    }
    None
}

/// Checks whether sinking `Inc { x, n: 1 }` through `b` (up to `depth` nested `Case`s) can cancel
/// a matching `Dec { x, n: 1 }` on at least one reachable arm across purely RC-transparent ops.
fn body_can_cancel_inc(b: &FnBody, target: VarId, depth: usize, fresh_nats: &FxSet<VarId>) -> bool {
    let mut f = fresh_nats.clone();
    for instr in &b.instrs {
        if let Instr::Dec { x, n: 1, .. } = instr
            && *x == target
        {
            return true;
        }
        if !is_rc_transparent_step(instr, target, &mut f) {
            return false;
        }
    }
    if depth == 0 {
        return false;
    }
    if let Terminal::Case { alts, .. } = &b.term
        && alts.len() <= 4
    {
        return alts
            .iter()
            .any(|a| body_can_cancel_inc(a.body(), target, depth - 1, &f));
    }
    false
}

/// Sinks `Instr::Inc { x, n: 1 }` into `Terminal::Case` arms ONLY when doing so cancels a
/// matching `Instr::Dec { x, n: 1 }` on at least one arm, and cancels balanced
/// `Inc { x, n: 1 }; <RC-transparent>; Dec { x, n: 1 }` pairs within each block.
///
/// Soundness (multi-thread safe, zero `single_threaded` assumption):
/// Because `<RC-transparent>` contains zero `IsShared`, `Reset`, `Reuse`, `Ap`, or opaque `Fap`,
/// and any allowed `Dec` is strictly on a freshly created leaf `Nat` (zero heap children, never
/// aliasing `target`), nothing between `Inc(x, 1)` and `Dec(x, 1)` can observe `x->m_rc` or drop
/// any alias's refcount to 0; before `Inc(x, 1)` `x` is already live (`m_rc == 0` persistent or
/// `>= 1`), so skipping the `+1` followed by `-1` preserves exact memory safety and semantics.
fn sink_inc_and_cancel_pairs(mut b: FnBody) -> FnBody {
    // 1. Cancel local `Inc { x, n: 1 }; <RC-transparent>; Dec { x, n: 1 }` pairs to fixpoint
    //    (cancelling an earlier pair can remove a blocking `Dec` for an outer `Inc`!).
    loop {
        let mut removed = false;
        let len = b.instrs.len();
        'outer: for i in 0..len {
            if let Instr::Inc { x, n: 1, .. } = b.instrs[i] {
                let mut fresh = FxSet::default();
                for j in (i + 1)..len {
                    if let Instr::Dec { x: dx, n: 1, .. } = b.instrs[j]
                        && dx == x
                    {
                        b.instrs.remove(j);
                        b.instrs.remove(i);
                        removed = true;
                        break 'outer;
                    }
                    if !is_rc_transparent_step(&b.instrs[j], x, &mut fresh) {
                        break;
                    }
                }
            }
        }
        if !removed {
            break;
        }
    }

    // 1b. Cancel `Inc { x, n: 1 }` paired with a leading `Dec { x, n: 1 }` in a `Jdecl(j, ps, jb)`
    //     when EVERY dynamic entry to `j` comes strictly from after `Inc { x, n: 1 }` across
    //     purely RC-transparent ops (`Jdecl` may appear either before or after `Inc`, since in
    //     Lean IR `Jdecl` normally precedes the `Inc; Set; Jmp(j)` block — e.g. `Std.DTreeMap`
    //     rotations once `isShared` folds to `1`!).
    loop {
        let mut removed = false;
        let len = b.instrs.len();
        'jp_outer: for i in 0..len {
            if let Instr::Inc { x, n: 1, .. } = b.instrs[i] {
                // Case A: `Jdecl(j)` appears AFTER `Inc(x)` (`k > i`).
                let mut fresh = FxSet::default();
                for k in (i + 1)..len {
                    if let Instr::Jdecl(j, ps, jb) = &b.instrs[k] {
                        if !ps.iter().any(|p| p.x == x)
                            && !body_contains_jmp(jb, *j)
                            && tail_always_jmps_rc_transparent(
                                &b.instrs[k + 1..],
                                &b.term,
                                *j,
                                x,
                                &fresh,
                            )
                            && let Some(dec_idx) = find_leading_dec_in_jp(jb, x)
                        {
                            if let Instr::Jdecl(_, _, jb_mut) = &mut b.instrs[k] {
                                jb_mut.instrs.remove(dec_idx);
                            }
                            b.instrs.remove(i);
                            removed = true;
                            break 'jp_outer;
                        }
                    }
                    if !is_rc_transparent_step(&b.instrs[k], x, &mut fresh) {
                        break;
                    }
                }
                // Case B: `Jdecl(j)` appears BEFORE `Inc(x)` (`k < i`), with ZERO jumps to `j`
                // in `b.instrs[k + 1..i]` and ALL paths after `i` reaching `Jmp(j)` across
                // purely RC-transparent ops!
                let empty_fresh = FxSet::default();
                for k in (0..i).rev() {
                    if let Instr::Jdecl(j, ps, jb) = &b.instrs[k]
                        && !ps.iter().any(|p| p.x == x)
                        && !body_contains_jmp(jb, *j)
                        && !b.instrs[k + 1..i]
                            .iter()
                            .any(|ins| matches!(ins, Instr::Jdecl(j2, _, _) if j2 == j))
                        && !slice_contains_jmp(&b.instrs[k + 1..i], *j)
                        && tail_always_jmps_rc_transparent(
                            &b.instrs[i + 1..],
                            &b.term,
                            *j,
                            x,
                            &empty_fresh,
                        )
                        && let Some(dec_idx) = find_leading_dec_in_jp(jb, x)
                    {
                        if let Instr::Jdecl(_, _, jb_mut) = &mut b.instrs[k] {
                            jb_mut.instrs.remove(dec_idx);
                        }
                        b.instrs.remove(i);
                        removed = true;
                        break 'jp_outer;
                    }
                }
            }
        }
        if !removed {
            break;
        }
    }

    // 2. Sink any `Inc { x, n: 1 }` that is RC-transparent up to `Terminal::Case` into all arms
    //    of `Case` when at least one arm cancels it with a matching `Dec { x, n: 1 }`!
    if let Terminal::Case { alts, .. } = &mut b.term
        && alts.len() <= 4
    {
        let mut sunk = Vec::new();
        let mut idx = b.instrs.len();
        while idx > 0 {
            idx -= 1;
            if let Instr::Inc { x, n: 1, .. } = b.instrs[idx] {
                let mut fresh = FxSet::default();
                let tail_ok = b.instrs[idx + 1..]
                    .iter()
                    .all(|ins| is_rc_transparent_step(ins, x, &mut fresh));
                if tail_ok
                    && alts
                        .iter()
                        .any(|a| body_can_cancel_inc(a.body(), x, 6, &fresh))
                {
                    sunk.push(b.instrs.remove(idx));
                }
            }
        }
        if !sunk.is_empty() {
            // Preserve original relative order of sunk `Inc`s at the start of each arm.
            sunk.reverse();
            for alt in alts.iter_mut() {
                let ab = match alt {
                    Alt::Ctor(_, ab) | Alt::Default(ab) => ab,
                };
                let mut new_instrs = Vec::with_capacity(sunk.len() + ab.instrs.len());
                new_instrs.extend(sunk.iter().cloned());
                new_instrs.append(&mut ab.instrs);
                ab.instrs = new_instrs;
            }
        }
    }

    // 3. Recurse into `Jdecl`s and `Case` arms.
    let instrs = b
        .instrs
        .into_iter()
        .map(|i| match i {
            Instr::Jdecl(j, ps, jb) => Instr::Jdecl(j, ps, sink_inc_and_cancel_pairs(jb)),
            other => other,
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
                    Alt::Ctor(ci, ab) => Alt::Ctor(ci, sink_inc_and_cancel_pairs(ab)),
                    Alt::Default(ab) => Alt::Default(sink_inc_and_cancel_pairs(ab)),
                })
                .collect(),
        },
        other => other,
    };
    FnBody { instrs, term }
}

fn clean_rc_body(b: FnBody, ctx: &mut CleanCtx) -> FnBody {
    let mut out: Vec<Instr> = Vec::with_capacity(b.instrs.len());
    let mut unbox_subst: FxMap<VarId, Arg> = FxMap::default();

    let mut it = b.instrs.into_iter();
    while let Some(instr) = it.next() {
        // Apply any accumulated `Box`/`Unbox` scalar substitutions to this instruction.
        let instr = if unbox_subst.is_empty() {
            instr
        } else {
            let tmp = FnBody {
                instrs: vec![instr],
                term: Terminal::Unreachable,
            };
            subst_vars(&tmp, &unbox_subst).instrs.pop().unwrap()
        };

        match instr {
            Instr::Jdecl(j, ps, jb) => {
                let mut jctx = ctx.clone();
                // What follows sets fields before it jumps here.
                jctx.sfields.clear();
                for p in &ps {
                    jctx.scalars.remove(&p.x);
                    jctx.heap.remove(&p.x);
                }
                out.push(Instr::Jdecl(j, ps, clean_rc_body(jb, &mut jctx)));
            }
            Instr::Inc {
                x,
                n,
                check,
                persistent,
            } => {
                // A tagged scalar's `inc` is a no-op.
                if ctx.scalars.contains(&x) || n == 0 {
                    continue;
                }
                out.push(Instr::Inc {
                    x,
                    n,
                    check: check && !ctx.heap.contains(&x),
                    persistent,
                });
            }
            Instr::Dec {
                x,
                n,
                check,
                persistent,
            } => {
                if ctx.scalars.contains(&x) || n == 0 {
                    continue;
                }
                // Adjacent `inc[k] x; dec[m] x`.
                let mut n = n;
                if let Some(Instr::Inc { x: ix, n: in_n, .. }) = out.last_mut()
                    && *ix == x
                {
                    let cancel = (*in_n).min(n);
                    *in_n -= cancel;
                    n -= cancel;
                    if *in_n == 0 {
                        out.pop();
                    }
                    if n == 0 {
                        continue;
                    }
                }
                out.push(Instr::Dec {
                    x,
                    n,
                    check: check && !ctx.heap.contains(&x),
                    persistent,
                });
            }
            Instr::Vdecl(x, ty, e) => {
                match &e {
                    Expr::Lit(LitVal::Num(Nat::Small(n)), _)
                        if *n <= crate::facts::MAX_SMALL as u64 =>
                    {
                        ctx.scalars.insert(x);
                    }
                    Expr::Ctor(ci, _) | Expr::Reuse(_, ci, _, _) => {
                        if ci.is_ref() {
                            ctx.heap.insert(x);
                        } else {
                            ctx.scalars.insert(x);
                        }
                    }
                    Expr::Box(bt, src) => {
                        ctx.boxed_from.insert(x, (bt.clone(), *src));
                        if is_heap_boxed_scalar_ty(bt) {
                            ctx.heap.insert(x);
                            // Check if every remaining use of `x` is strictly `Unbox(x)` (same
                            // type) or `Dec(x)` — if so, eliminate the heap `Box` allocation!
                            let rest_check = FnBody {
                                instrs: it.as_slice().to_vec(),
                                term: b.term.clone(),
                            };
                            if only_unboxed_or_dec(&rest_check, x, bt) {
                                ctx.scalars.insert(x);
                                continue;
                            }
                        } else if matches!(bt, IrType::UInt8 | IrType::UInt16 | IrType::UInt32) {
                            ctx.scalars.insert(x);
                        }
                    }
                    Expr::Unbox(bvar) => {
                        if let Some((bt, src)) = ctx.boxed_from.get(bvar)
                            && *bt == ty
                        {
                            // Direct scalar forwarding: skip the `Unbox` load!
                            unbox_subst.insert(x, Arg::Var(*src));
                            continue;
                        }
                    }
                    Expr::SProj(n, off, p) => {
                        ctx.sfields.insert((*p, *n, *off), x);
                    }
                    _ => {}
                }
                out.push(Instr::Vdecl(x, ty, e));
            }
            Instr::SSet(x, n, off, y, ty) => {
                // Skip redundant `sset` if `x` already holds `y` at `(n, off)`!
                if ctx.sfields.insert((x, n, off), y) != Some(y) {
                    out.push(Instr::SSet(x, n, off, y, ty));
                }
            }
            other => out.push(other),
        }
    }

    let term = if unbox_subst.is_empty() {
        b.term
    } else {
        let tmp = FnBody {
            instrs: Vec::new(),
            term: b.term,
        };
        subst_vars(&tmp, &unbox_subst).term
    };

    let term = match term {
        Terminal::Case { tid, x, x_ty, alts } => {
            let is_obj = x_ty.is_obj();
            let alts = alts
                .into_iter()
                .map(|a| {
                    let mut child = ctx.clone();
                    if let Alt::Ctor(ci, _) = &a
                        && is_obj
                        && !ci.is_ref()
                    {
                        child.scalars.insert(x);
                    }
                    match a {
                        Alt::Ctor(c, ab) => Alt::Ctor(c, clean_rc_body(ab, &mut child)),
                        Alt::Default(ab) => Alt::Default(clean_rc_body(ab, &mut child)),
                    }
                })
                .collect();
            Terminal::Case { tid, x, x_ty, alts }
        }
        t => t,
    };

    FnBody { instrs: out, term }
}

// ----- Round D: boxed 64-bit scalars in place, where not shared at run time

/// True iff `ty` is one of the four 64-bit-ABI heap-boxed scalar types whose `Expr::Box` allocates
/// `Ctor(tag=0, size=0, usize=0, ssize=8|4)` with the scalar payload at byte offset 8 and whose
/// `Expr::Unbox` loads directly from byte offset 8 (never an immediate tagged scalar!).
fn is_heap_boxed_scalar_ty(ty: &IrType) -> bool {
    matches!(
        ty,
        IrType::UInt64 | IrType::USize | IrType::Float | IrType::Float32
    )
}

fn update_unboxed_types(i: &Instr, unboxed_types: &mut FxMap<VarId, IrType>) {
    match i {
        Instr::Vdecl(x, ty, e) => {
            unboxed_types.remove(x);
            match e {
                Expr::Unbox(p) if is_heap_boxed_scalar_ty(ty) => {
                    unboxed_types.insert(*p, ty.clone());
                }
                Expr::Box(bty, _) if is_heap_boxed_scalar_ty(bty) => {
                    unboxed_types.insert(*x, bty.clone());
                }
                Expr::Reset(_, p) | Expr::Reuse(p, ..) => {
                    unboxed_types.remove(p);
                }
                _ => {}
            }
        }
        Instr::Del(x)
        | Instr::Set(x, ..)
        | Instr::SetTag(x, _)
        | Instr::USet(x, ..)
        | Instr::SSet(x, ..) => {
            unboxed_types.remove(x);
        }
        _ => {}
    }
}

fn body_has_matching_box(b: &FnBody, bty: &IrType, old_box: VarId) -> bool {
    for i in &b.instrs {
        if let Instr::Vdecl(new_box, _, Expr::Box(ebty, new_val)) = i
            && ebty == bty
            && *new_box != old_box
            && *new_val != old_box
        {
            return true;
        }
        if !is_pure_box_reuse_between(i, &[old_box]) {
            return false;
        }
    }
    if let Terminal::Case { x, alts, .. } = &b.term
        && *x != old_box
    {
        return alts
            .iter()
            .any(|a| body_has_matching_box(a.body(), bty, old_box));
    }
    false
}

/// Pure, non-aliasing step allowed between `Box(bty, new_val)` and `Dec(old_box, 1)` (either order)
/// during [`fuse_scalar_box_reuse`]: never mutates RC, never calls arbitrary functions, never
/// creates a `Jdecl`, and never mentions any variable in `forbid`.
fn is_pure_box_reuse_between(i: &Instr, forbid: &[VarId]) -> bool {
    let mentions_forbid = |v: VarId| forbid.contains(&v);
    let args_ok = |args: &[Arg]| {
        args.iter()
            .all(|a| !matches!(a, Arg::Var(v) if mentions_forbid(*v)))
    };
    match i {
        Instr::Vdecl(x, _, e) => {
            if mentions_forbid(*x) {
                return false;
            }
            match e {
                Expr::Lit(..) => true,
                Expr::Proj(_, y) | Expr::SProj(_, _, y) | Expr::UProj(_, y) | Expr::Unbox(y) => {
                    !mentions_forbid(*y)
                }
                Expr::Fap(f, a) => is_pure_nat_or_scalar_prim(f) && args_ok(a),
                _ => false,
            }
        }
        _ => false,
    }
}

/// Round D2 (spec 015 FR23): In-place `Box(UInt64 | USize | Float | Float32)` reuse.
///
/// When `old_box` was already unboxed on the dominating path via `Expr::Unbox(old_box) : ty`
/// (proving `old_box` is a live aligned heap-boxed scalar of type `ty`, `tag=0, objs=0, ssize=8|4`)
/// and is consumed by `Instr::Dec { x: old_box, n: 1, .. }` paired in the same block (either order)
/// with `Vdecl(new_box, new_ty, Expr::Box(ty, new_val))` across only pure, non-aliasing scalar steps,
/// rewrites the pair to:
/// ```text
/// if !isShared(old_box) {
///     sset old_box[0, 0] := new_val;   // 1 store, 0 alloc, 0 free
///     continue with old_box
/// } else {
///     dec old_box;
///     new_box := box ty new_val;       // exact original fallback (e.g. persistent m_rc == 0)
///     continue with new_box
/// }
/// ```
fn fuse_scalar_box_reuse(
    b: FnBody,
    unboxed_types: &mut FxMap<VarId, IrType>,
    next_var: &mut VarId,
    next_jp: &mut JoinPointId,
) -> FnBody {
    let mut out: Vec<Instr> = Vec::with_capacity(b.instrs.len());
    let instrs = b.instrs;
    let term = b.term;
    let mut idx = 0usize;

    while idx < instrs.len() {
        // Check Order A: `instrs[idx]` is `Vdecl(new_box, new_ty, Box(bty, new_val))` followed by
        // `Dec { x: old_box, n: 1 }` at `j > idx` with `unboxed_types[old_box] == bty`.
        if let Instr::Vdecl(new_box, new_ty, Expr::Box(bty, new_val)) = &instrs[idx]
            && is_heap_boxed_scalar_ty(bty)
        {
            let (new_box, new_ty, bty, new_val) = (*new_box, new_ty.clone(), bty.clone(), *new_val);
            let mut found_j = None;
            for j in (idx + 1)..instrs.len() {
                if let Instr::Dec {
                    x: old_box,
                    n: 1,
                    check,
                    persistent,
                } = instrs[j]
                    && old_box != new_box
                    && old_box != new_val
                    && unboxed_types.get(&old_box) == Some(&bty)
                {
                    let between_ok = instrs[idx + 1..j]
                        .iter()
                        .all(|ins| is_pure_box_reuse_between(ins, &[old_box, new_box, new_val]));
                    if between_ok {
                        let tail_check = FnBody {
                            instrs: instrs[j + 1..].to_vec(),
                            term: term.clone(),
                        };
                        if !var_mentioned(&tail_check, old_box) {
                            found_j = Some((j, old_box, check, persistent));
                            break;
                        }
                    }
                }
                if !is_pure_box_reuse_between(&instrs[j], &[new_box, new_val]) {
                    break;
                }
            }
            if let Some((j, old_box, check, persistent)) = found_j {
                for ins in &instrs[idx + 1..j] {
                    update_unboxed_types(ins, unboxed_types);
                    out.push(ins.clone());
                }
                unboxed_types.remove(&old_box);
                let mut tail_types = unboxed_types.clone();
                tail_types.insert(new_box, bty.clone());
                let tail = fuse_scalar_box_reuse(
                    FnBody {
                        instrs: instrs[j + 1..].to_vec(),
                        term,
                    },
                    &mut tail_types,
                    next_var,
                    next_jp,
                );
                return emit_scalar_box_reuse_split(
                    out, old_box, check, persistent, new_box, new_ty, bty, new_val, tail, next_var,
                    next_jp,
                );
            }
        }

        // Check Order B: `instrs[idx]` is `Dec { x: old_box, n: 1 }` with `unboxed_types[old_box] == bty`
        // followed by `Vdecl(new_box, new_ty, Box(bty, new_val))` at `j > idx`.
        if let Instr::Dec {
            x: old_box,
            n: 1,
            check,
            persistent,
        } = instrs[idx]
            && let Some(bty) = unboxed_types.get(&old_box).cloned()
            && is_heap_boxed_scalar_ty(&bty)
        {
            let mut found_j = None;
            for j in (idx + 1)..instrs.len() {
                if let Instr::Vdecl(new_box, new_ty, Expr::Box(ebty, new_val)) = &instrs[j]
                    && *ebty == bty
                    && *new_box != old_box
                    && *new_val != old_box
                {
                    let tail_check = FnBody {
                        instrs: instrs[j + 1..].to_vec(),
                        term: term.clone(),
                    };
                    if !var_mentioned(&tail_check, old_box) {
                        found_j = Some((j, *new_box, new_ty.clone(), *new_val));
                        break;
                    }
                }
                if !is_pure_box_reuse_between(&instrs[j], &[old_box]) {
                    break;
                }
            }
            if let Some((j, new_box, new_ty, new_val)) = found_j {
                for ins in &instrs[idx + 1..j] {
                    update_unboxed_types(ins, unboxed_types);
                    out.push(ins.clone());
                }
                unboxed_types.remove(&old_box);
                let mut tail_types = unboxed_types.clone();
                tail_types.insert(new_box, bty.clone());
                let tail = fuse_scalar_box_reuse(
                    FnBody {
                        instrs: instrs[j + 1..].to_vec(),
                        term,
                    },
                    &mut tail_types,
                    next_var,
                    next_jp,
                );
                return emit_scalar_box_reuse_split(
                    out, old_box, check, persistent, new_box, new_ty, bty, new_val, tail, next_var,
                    next_jp,
                );
            }
            // Also check if `Dec(old_box, 1)` sits right before a `Terminal::Case` across pure
            // non-aliasing steps, where at least one `Case` arm allocates a matching `Expr::Box(bty, _)`
            // (e.g. `if sum == 0 then throw else Box(sum')` in `Array.foldlMUnsafe.fold`!): sink
            // `Dec(old_box, 1)` to the start of every `Case` arm so the hot arm fuses immediately!
            if let Terminal::Case {
                tid,
                x: cx,
                x_ty,
                alts,
            } = &term
                && *cx != old_box
                && !alts.is_empty()
                && instrs[idx + 1..]
                    .iter()
                    .all(|ins| is_pure_box_reuse_between(ins, &[old_box]))
                && !alts.iter().any(|a| var_mentioned(a.body(), old_box))
                && alts
                    .iter()
                    .any(|a| body_has_matching_box(a.body(), &bty, old_box))
            {
                for ins in &instrs[idx + 1..] {
                    update_unboxed_types(ins, unboxed_types);
                    out.push(ins.clone());
                }
                let new_alts = alts
                    .iter()
                    .map(|a| {
                        let mut arm = a.body().clone();
                        arm.instrs.insert(
                            0,
                            Instr::Dec {
                                x: old_box,
                                n: 1,
                                check,
                                persistent,
                            },
                        );
                        let mut child = unboxed_types.clone();
                        let arm2 = fuse_scalar_box_reuse(arm, &mut child, next_var, next_jp);
                        match a {
                            Alt::Ctor(c, _) => Alt::Ctor(c.clone(), arm2),
                            Alt::Default(_) => Alt::Default(arm2),
                        }
                    })
                    .collect();
                return FnBody {
                    instrs: out,
                    term: Terminal::Case {
                        tid: tid.clone(),
                        x: *cx,
                        x_ty: x_ty.clone(),
                        alts: new_alts,
                    },
                };
            }
        }

        // Standard step: maintain `unboxed_types` and recurse into `Jdecl`.
        match instrs[idx].clone() {
            Instr::Jdecl(j, ps, jb) => {
                let mut jtypes = unboxed_types.clone();
                for p in &ps {
                    jtypes.remove(&p.x);
                }
                let jb2 = fuse_scalar_box_reuse(jb, &mut jtypes, next_var, next_jp);
                out.push(Instr::Jdecl(j, ps, jb2));
            }
            other => {
                update_unboxed_types(&other, unboxed_types);
                out.push(other);
            }
        }
        idx += 1;
    }

    let term = match term {
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid,
            x,
            x_ty,
            alts: alts
                .into_iter()
                .map(|a| {
                    let mut child = unboxed_types.clone();
                    match a {
                        Alt::Ctor(c, ab) => {
                            Alt::Ctor(c, fuse_scalar_box_reuse(ab, &mut child, next_var, next_jp))
                        }
                        Alt::Default(ab) => {
                            Alt::Default(fuse_scalar_box_reuse(ab, &mut child, next_var, next_jp))
                        }
                    }
                })
                .collect(),
        },
        t => t,
    };

    FnBody { instrs: out, term }
}

#[allow(clippy::too_many_arguments)]
fn emit_scalar_box_reuse_split(
    mut out: Vec<Instr>,
    old_box: VarId,
    check: bool,
    persistent: bool,
    new_box: VarId,
    new_ty: IrType,
    bty: IrType,
    new_val: VarId,
    tail: FnBody,
    next_var: &mut VarId,
    next_jp: &mut JoinPointId,
) -> FnBody {
    *next_var += 1;
    let sh_var = *next_var;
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

    // Fast path: if `tail` is already an empty-instr `Jmp` or `Ret`, emit the jump/ret directly
    // in both arms without allocating a wrapper `Jdecl`!
    if tail.instrs.is_empty() && matches!(tail.term, Terminal::Jmp(..) | Terminal::Ret(..)) {
        let mut m0 = FxMap::default();
        m0.insert(new_box, Arg::Var(old_box));
        let t0 = subst_vars(&tail, &m0).term;
        let t1 = tail.term;
        out.push(Instr::Vdecl(sh_var, IrType::UInt8, Expr::IsShared(old_box)));
        return FnBody {
            instrs: out,
            term: Terminal::Case {
                tid: Name::from_dotted("Bool"),
                x: sh_var,
                x_ty: IrType::UInt8,
                alts: vec![
                    Alt::Ctor(
                        bf,
                        FnBody {
                            instrs: vec![Instr::SSet(old_box, 0, 0, new_val, bty.clone())],
                            term: t0,
                        },
                    ),
                    Alt::Ctor(
                        bt,
                        FnBody {
                            instrs: vec![
                                Instr::Dec {
                                    x: old_box,
                                    n: 1,
                                    check,
                                    persistent,
                                },
                                Instr::Vdecl(new_box, new_ty, Expr::Box(bty, new_val)),
                            ],
                            term: t1,
                        },
                    ),
                ],
            },
        };
    }

    *next_jp += 1;
    let jp_id = *next_jp;
    *next_var += 1;
    let jp_param = *next_var;
    let mut m = FxMap::default();
    m.insert(new_box, Arg::Var(jp_param));
    let jp_body = subst_vars(&tail, &m);
    out.push(Instr::Jdecl(
        jp_id,
        vec![Param {
            x: jp_param,
            borrow: false,
            ty: new_ty.clone(),
        }],
        jp_body,
    ));
    out.push(Instr::Vdecl(sh_var, IrType::UInt8, Expr::IsShared(old_box)));
    FnBody {
        instrs: out,
        term: Terminal::Case {
            tid: Name::from_dotted("Bool"),
            x: sh_var,
            x_ty: IrType::UInt8,
            alts: vec![
                Alt::Ctor(
                    bf,
                    FnBody {
                        instrs: vec![Instr::SSet(old_box, 0, 0, new_val, bty.clone())],
                        term: Terminal::Jmp(jp_id, vec![Arg::Var(old_box)]),
                    },
                ),
                Alt::Ctor(
                    bt,
                    FnBody {
                        instrs: vec![
                            Instr::Dec {
                                x: old_box,
                                n: 1,
                                check,
                                persistent,
                            },
                            Instr::Vdecl(new_box, new_ty, Expr::Box(bty, new_val)),
                        ],
                        term: Terminal::Jmp(jp_id, vec![Arg::Var(new_box)]),
                    },
                ),
            ],
        },
    }
}

fn var_mentioned(b: &FnBody, target: VarId) -> bool {
    let has_arg = |args: &[Arg]| args.iter().any(|a| *a == Arg::Var(target));
    for i in &b.instrs {
        let hit = match i {
            Instr::Vdecl(x, _, e) => {
                *x == target
                    || match e {
                        Expr::Ctor(_, a) | Expr::Fap(_, a) | Expr::Pap(_, a) => has_arg(a),
                        Expr::Reuse(y, _, _, a) | Expr::Ap(y, a) => *y == target || has_arg(a),
                        Expr::Reset(_, y)
                        | Expr::Proj(_, y)
                        | Expr::UProj(_, y)
                        | Expr::SProj(_, _, y)
                        | Expr::Box(_, y)
                        | Expr::Unbox(y)
                        | Expr::IsShared(y) => *y == target,
                        Expr::Lit(..) => false,
                    }
            }
            Instr::Jdecl(_, ps, jb) => {
                ps.iter().any(|p| p.x == target) || var_mentioned(jb, target)
            }
            Instr::Set(x, _, a) => *x == target || *a == Arg::Var(target),
            Instr::SetTag(x, _) | Instr::Del(x) | Instr::Inc { x, .. } | Instr::Dec { x, .. } => {
                *x == target
            }
            Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => *x == target || *y == target,
        };
        if hit {
            return true;
        }
    }
    match &b.term {
        Terminal::Case { x, alts, .. } => {
            *x == target || alts.iter().any(|a| var_mentioned(a.body(), target))
        }
        Terminal::Ret(a) => *a == Arg::Var(target),
        Terminal::Jmp(_, a) => has_arg(a),
        Terminal::Unreachable => false,
    }
}

/// The variables `b` reads, its join points' bodies and alternatives included.
fn used_vars(b: &FnBody, out: &mut FxSet<VarId>) {
    let args = |out: &mut FxSet<VarId>, args: &[Arg]| {
        out.extend(args.iter().filter_map(|a| match a {
            Arg::Var(v) => Some(*v),
            Arg::Erased => None,
        }));
    };
    for i in &b.instrs {
        match i {
            Instr::Vdecl(_, _, e) => match e {
                Expr::Ctor(_, xs) | Expr::Fap(_, xs) | Expr::Pap(_, xs) => args(out, xs),
                Expr::Reuse(y, _, _, xs) | Expr::Ap(y, xs) => {
                    out.insert(*y);
                    args(out, xs);
                }
                Expr::Reset(_, y)
                | Expr::Proj(_, y)
                | Expr::UProj(_, y)
                | Expr::SProj(_, _, y)
                | Expr::Box(_, y)
                | Expr::Unbox(y)
                | Expr::IsShared(y) => {
                    out.insert(*y);
                }
                Expr::Lit(..) => {}
            },
            Instr::Jdecl(_, _, jb) => used_vars(jb, out),
            Instr::Set(x, _, a) => {
                out.insert(*x);
                args(out, std::slice::from_ref(a));
            }
            Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => {
                out.extend([*x, *y]);
            }
            Instr::SetTag(x, _) | Instr::Inc { x, .. } | Instr::Dec { x, .. } | Instr::Del(x) => {
                out.insert(*x);
            }
        }
    }
    match &b.term {
        Terminal::Case { x, alts, .. } => {
            out.insert(*x);
            for a in alts {
                used_vars(a.body(), out);
            }
        }
        Terminal::Ret(a) => args(out, std::slice::from_ref(a)),
        Terminal::Jmp(_, xs) => args(out, xs),
        Terminal::Unreachable => {}
    }
}

/// Removes dead pure `Vdecl`s (literals, projections, `IsShared`) whose result is never used.
fn elim_dead_pure(b: FnBody) -> FnBody {
    let mut used = FxSet::default();
    used_vars(&b, &mut used);
    elim_dead_pure_go(b, &used)
}

fn elim_dead_pure_go(b: FnBody, used: &FxSet<VarId>) -> FnBody {
    let mut instrs = Vec::with_capacity(b.instrs.len());
    for i in b.instrs {
        match i {
            Instr::Vdecl(
                x,
                _,
                Expr::Lit(..)
                | Expr::Proj(..)
                | Expr::UProj(..)
                | Expr::SProj(..)
                | Expr::IsShared(_),
            ) if !used.contains(&x) => {}
            Instr::Jdecl(j, ps, jb) => {
                instrs.push(Instr::Jdecl(j, ps, elim_dead_pure_go(jb, used)));
            }
            other => instrs.push(other),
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
                    Alt::Ctor(c, ab) => Alt::Ctor(c, elim_dead_pure_go(ab, used)),
                    Alt::Default(ab) => Alt::Default(elim_dead_pure_go(ab, used)),
                })
                .collect(),
        },
        t => t,
    };
    FnBody { instrs, term }
}

// -----------------------------------------------------------------------------
// Unit & positive-control tests
// -----------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::DeclInfo;

    fn mk_module_info(decls: &[&str]) -> ModuleInfo {
        ModuleInfo {
            name: Name::from_dotted("Main"),
            package: None,
            is_module: false,
            imports: Vec::new(),
            decls: decls.iter().map(|s| Name::from_dotted(s)).collect(),
            inits: Vec::new(),
            meta: Default::default(),
            constants_of: Vec::new(),
            uses_lean: false,
        }
    }

    fn mk_extern(name: &str, c_sym: &str) -> Arc<Decl> {
        Arc::new(Decl::Extern {
            name: Name::from_dotted(name),
            params: vec![Param {
                x: 1,
                borrow: true,
                ty: IrType::Object,
            }],
            ty: IrType::Object,
            ext: vec![ExternEntry::Standard(
                Name::from_dotted("all"),
                c_sym.into(),
            )],
        })
    }

    fn mk_fdecl(name: &str, params: Vec<Param>, ty: IrType, body: FnBody) -> Arc<Decl> {
        let (mv, mj) = recompute_max_ids(&params, &body);
        Arc::new(Decl::Fdecl {
            name: Name::from_dotted(name),
            params,
            ty,
            body,
            info: DeclInfo {
                sorry_dep: None,
                max_jp: mj,
                max_var: mv,
            },
        })
    }

    /// Positive & negative control for whole-program `Task`-freeness:
    /// a pure single-threaded executable calling `lean_nat_add` + `lean_io_println` returns `true`;
    /// reaching `lean_task_spawn`, an unknown C extern, or `uses_lean = true` returns `false`.
    #[test]
    fn single_threaded_exe_detects_tasks_and_unknown_externs() {
        let nat_add = mk_extern("Nat.add", "lean_nat_add");
        let task_spawn = mk_extern("Task.spawn", "lean_task_spawn");
        let unknown_ext = mk_extern("MyFFI.run", "my_custom_pthread_fn");

        let main_pure = mk_fdecl(
            "main",
            vec![],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        1,
                        IrType::Object,
                        Expr::Lit(LitVal::Num(Nat::Small(1)), LitObj(0)),
                    ),
                    Instr::Vdecl(
                        2,
                        IrType::Object,
                        Expr::Fap(Name::from_dotted("Nat.add"), vec![Arg::Var(1)]),
                    ),
                ],
                term: Terminal::Ret(Arg::Var(2)),
            },
        );
        let main_task = mk_fdecl(
            "main",
            vec![],
            IrType::Object,
            FnBody {
                instrs: vec![Instr::Vdecl(
                    1,
                    IrType::Object,
                    Expr::Fap(Name::from_dotted("Task.spawn"), vec![Arg::Erased]),
                )],
                term: Terminal::Ret(Arg::Var(1)),
            },
        );
        let main_unknown = mk_fdecl(
            "main",
            vec![],
            IrType::Object,
            FnBody {
                instrs: vec![Instr::Vdecl(
                    1,
                    IrType::Object,
                    Expr::Fap(Name::from_dotted("MyFFI.run"), vec![Arg::Erased]),
                )],
                term: Terminal::Ret(Arg::Var(1)),
            },
        );

        let info = mk_module_info(&["main"]);
        let lookup_pure = |n: &Name| match n.to_string().as_str() {
            "main" => Some(main_pure.clone()),
            "Nat.add" => Some(nat_add.clone()),
            _ => None,
        };
        assert!(is_single_threaded_exe(&info, &[], &lookup_pure));

        let lookup_task = |n: &Name| match n.to_string().as_str() {
            "main" => Some(main_task.clone()),
            "Task.spawn" => Some(task_spawn.clone()),
            _ => None,
        };
        assert!(!is_single_threaded_exe(&info, &[], &lookup_task));

        let lookup_unknown = |n: &Name| match n.to_string().as_str() {
            "main" => Some(main_unknown.clone()),
            "MyFFI.run" => Some(unknown_ext.clone()),
            _ => None,
        };
        assert!(!is_single_threaded_exe(&info, &[], &lookup_unknown));

        let mut info_lean = mk_module_info(&["main"]);
        info_lean.uses_lean = true;
        assert!(!is_single_threaded_exe(&info_lean, &[], &lookup_pure));
    }

    #[test]
    fn r3_sink_inc_and_cancel_pairs_eliminates_default_arm_and_respects_dec_barrier() {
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
        // Positive: `inc x_2; case x_1 of false => dec x_2; ret x_3 | true => ret x_2`
        // sinks `inc x_2` into both arms and cancels `inc x_2; dec x_2` in the `false` arm!
        let pos = FnBody {
            instrs: vec![Instr::Inc {
                x: 2,
                n: 1,
                check: true,
                persistent: true,
            }],
            term: Terminal::Case {
                tid: Name::from_dotted("Bool"),
                x: 1,
                x_ty: IrType::UInt8,
                alts: vec![
                    Alt::Ctor(
                        bf.clone(),
                        FnBody {
                            instrs: vec![Instr::Dec {
                                x: 2,
                                n: 1,
                                check: true,
                                persistent: true,
                            }],
                            term: Terminal::Ret(Arg::Var(3)),
                        },
                    ),
                    Alt::Ctor(
                        bt.clone(),
                        FnBody {
                            instrs: Vec::new(),
                            term: Terminal::Ret(Arg::Var(2)),
                        },
                    ),
                ],
            },
        };
        let pos2 = sink_inc_and_cancel_pairs(pos);
        assert!(pos2.instrs.is_empty(), "inc should sink into Case arms");
        let Terminal::Case { alts, .. } = pos2.term else {
            panic!("expected Case");
        };
        assert!(
            alts[0].body().instrs.is_empty(),
            "false arm must cancel inc+dec to zero instrs: {:?}",
            alts[0].body().instrs
        );
        assert!(
            matches!(
                alts[1].body().instrs.as_slice(),
                [Instr::Inc { x: 2, n: 1, .. }]
            ),
            "true arm must keep inc x_2: {:?}",
            alts[1].body().instrs
        );

        // Negative: an intervening `dec x_9` (potential alias of `x_2`!) MUST block cancellation!
        let neg = FnBody {
            instrs: vec![
                Instr::Inc {
                    x: 2,
                    n: 1,
                    check: true,
                    persistent: true,
                },
                Instr::Dec {
                    x: 9,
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
            term: Terminal::Ret(Arg::Var(3)),
        };
        let neg2 = sink_inc_and_cancel_pairs(neg);
        assert_eq!(
            neg2.instrs.len(),
            3,
            "intervening unmatched dec(x_9) MUST block inc(x_2)/dec(x_2) cancellation!"
        );
    }

    #[test]
    fn incs_sink_and_cancel_across_pure_nat_check_and_respects_opaque_barrier() {
        let obj_p = |x| Param {
            x,
            borrow: false,
            ty: IrType::TObject,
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
        let good = mk_fdecl(
            "Test.dtBalance",
            vec![obj_p(1), obj_p(2), obj_p(3)],
            IrType::TObject,
            FnBody {
                instrs: vec![
                    Instr::Inc {
                        x: 1,
                        n: 1,
                        check: true,
                        persistent: false,
                    },
                    Instr::Vdecl(
                        4,
                        IrType::Object,
                        Expr::Lit(LitVal::Num(Nat::Small(3)), LitObj(0)),
                    ),
                    Instr::Vdecl(
                        5,
                        IrType::Object,
                        Expr::Fap(Name::from_dotted("Nat.mul"), vec![Arg::Var(4), Arg::Var(2)]),
                    ),
                    Instr::Vdecl(
                        6,
                        IrType::UInt8,
                        Expr::Fap(
                            Name::from_dotted("Nat.decLt"),
                            vec![Arg::Var(5), Arg::Var(3)],
                        ),
                    ),
                    Instr::Dec {
                        x: 5,
                        n: 1,
                        check: true,
                        persistent: false,
                    },
                ],
                term: Terminal::Case {
                    tid: Name::from_dotted("Bool"),
                    x: 6,
                    x_ty: IrType::UInt8,
                    alts: vec![
                        Alt::Ctor(
                            bf.clone(),
                            FnBody {
                                instrs: vec![Instr::Dec {
                                    x: 1,
                                    n: 1,
                                    check: true,
                                    persistent: false,
                                }],
                                term: Terminal::Ret(Arg::Var(2)),
                            },
                        ),
                        Alt::Ctor(
                            bt.clone(),
                            FnBody {
                                instrs: vec![],
                                term: Terminal::Ret(Arg::Var(1)),
                            },
                        ),
                    ],
                },
            },
        );
        // Negative control: `Dec { x: 2 }` on a non-fresh parameter MUST block sinking `Inc(1)`!
        let bad = mk_fdecl(
            "Test.dtBlocked",
            vec![obj_p(1), obj_p(2), obj_p(3)],
            IrType::TObject,
            FnBody {
                instrs: vec![
                    Instr::Inc {
                        x: 1,
                        n: 1,
                        check: true,
                        persistent: false,
                    },
                    Instr::Dec {
                        x: 2,
                        n: 1,
                        check: true,
                        persistent: false,
                    },
                    Instr::Vdecl(
                        6,
                        IrType::UInt8,
                        Expr::Lit(LitVal::Num(Nat::Small(0)), LitObj(0)),
                    ),
                ],
                term: Terminal::Case {
                    tid: Name::from_dotted("Bool"),
                    x: 6,
                    x_ty: IrType::UInt8,
                    alts: vec![
                        Alt::Ctor(
                            bf,
                            FnBody {
                                instrs: vec![Instr::Dec {
                                    x: 1,
                                    n: 1,
                                    check: true,
                                    persistent: false,
                                }],
                                term: Terminal::Ret(Arg::Var(3)),
                            },
                        ),
                        Alt::Ctor(
                            bt,
                            FnBody {
                                instrs: vec![],
                                term: Terminal::Ret(Arg::Var(1)),
                            },
                        ),
                    ],
                },
            },
        );
        let simplified = |d: &Decl| {
            let Decl::Fdecl { body, .. } = d else {
                panic!();
            };
            let (b, _) = fold_is_shared_and_cases(body, &mut FoldEnv::default());
            sink_inc_and_cancel_pairs(b)
        };
        let (good_body, bad_body) = (simplified(&good), simplified(&bad));

        assert!(
            !good_body
                .instrs
                .iter()
                .any(|i| matches!(i, Instr::Inc { x: 1, .. })),
            "Inc(1) should sink out of top-level block across Nat.mul + Nat.decLt + Dec(fresh): {good_body:?}"
        );
        if let Terminal::Case { alts, .. } = &good_body.term {
            assert!(
                alts[0].body().instrs.is_empty(),
                "false arm should have cancelled Inc(1) + Dec(1): {:?}",
                alts[0].body()
            );
            assert!(
                alts[1]
                    .body()
                    .instrs
                    .iter()
                    .any(|i| matches!(i, Instr::Inc { x: 1, .. })),
                "true arm must retain sunk Inc(1): {:?}",
                alts[1].body()
            );
        }

        assert!(
            bad_body
                .instrs
                .iter()
                .any(|i| matches!(i, Instr::Inc { x: 1, .. })),
            "negative control: non-fresh Dec(2) MUST block sinking Inc(1): {bad_body:?}"
        );

        // R6-3a + R6-3b: shadowing `Jdecl(1)` between outer `Jdecl(1)` and `Inc(1, 1); Jmp(1)`
        // MUST block Case B from cancelling `Inc(1, 1)` against outer `Jdecl(1)`'s leading `Dec(1)`
        // AND must stop `incoming_must_shared_for_jp` at the shadowing `Jdecl(1)`!
        let shadowed = mk_fdecl(
            "Test.r63ShadowedJp",
            vec![obj_p(1)],
            IrType::TObject,
            FnBody {
                instrs: vec![
                    Instr::Jdecl(
                        1,
                        vec![],
                        FnBody {
                            instrs: vec![Instr::Dec {
                                x: 1,
                                n: 1,
                                check: true,
                                persistent: false,
                            }],
                            term: Terminal::Ret(Arg::Var(1)),
                        },
                    ),
                    Instr::Jdecl(
                        1,
                        vec![],
                        FnBody {
                            instrs: vec![],
                            term: Terminal::Ret(Arg::Var(1)),
                        },
                    ),
                    Instr::Inc {
                        x: 1,
                        n: 1,
                        check: true,
                        persistent: false,
                    },
                ],
                term: Terminal::Jmp(1, vec![]),
            },
        );
        let sb = simplified(&shadowed);
        assert!(
            sb.instrs
                .iter()
                .any(|i| matches!(i, Instr::Inc { x: 1, .. })),
            "R6-3b: shadowing Jdecl(1) MUST prevent Case B from cancelling Inc(1): {sb:?}"
        );
        if let Instr::Jdecl(1, _, outer_jb) = &sb.instrs[0] {
            assert!(
                outer_jb
                    .instrs
                    .iter()
                    .any(|i| matches!(i, Instr::Dec { x: 1, .. })),
                "R6-3b: outer Jdecl(1)'s Dec(1) MUST remain intact: {outer_jb:?}"
            );
        } else {
            panic!("expected outer Jdecl(1): {sb:?}");
        }
    }

    /// Round 7 (spec 015 FR23): `fuse_scalar_box_reuse` rewrites `Unbox(old : UInt64); ...; Dec(old, 1)`
    /// paired with `Box(UInt64, new_val)` (in either order or across a `Case`) into an `IsShared(old)`
    /// check with in-place `SSet(old, 0, 0, new_val, UInt64)` on the exclusive arm and the original
    /// `Dec + Box` fallback on the shared/persistent arm, while rejecting mismatched types, non-heap
    /// `UInt32` scalars, un-unboxed parameters, and live post-`Dec` uses of `old`.
    #[test]
    fn r7_scalar_box_reuse_fuses_both_orders_and_case_and_rejects_unsafe() {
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
        let u8_p = |x| Param {
            x,
            borrow: false,
            ty: IrType::UInt8,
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

        // 1. Order B across Case (`Unbox(1) : UInt64; Dec(1, 1); Case cond { 0 => Box(UInt64, 3) | 1 => Ret(4) }`)
        let f_case = mk_fdecl(
            "Test.r7BoxReuseCase",
            vec![obj_p(1), u8_p(2), u64_p(3), obj_p(4)],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(5, IrType::UInt64, Expr::Unbox(1)),
                    Instr::Vdecl(
                        6,
                        IrType::UInt64,
                        Expr::Fap(
                            Name::from_dotted("UInt64.add"),
                            vec![Arg::Var(5), Arg::Var(3)],
                        ),
                    ),
                    Instr::Dec {
                        x: 1,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                ],
                term: Terminal::Case {
                    tid: Name::from_dotted("Bool"),
                    x: 2,
                    x_ty: IrType::UInt8,
                    alts: vec![
                        Alt::Ctor(
                            bf,
                            FnBody {
                                instrs: vec![Instr::Vdecl(
                                    7,
                                    IrType::Object,
                                    Expr::Box(IrType::UInt64, 6),
                                )],
                                term: Terminal::Ret(Arg::Var(7)),
                            },
                        ),
                        Alt::Ctor(
                            bt,
                            FnBody {
                                instrs: vec![],
                                term: Terminal::Ret(Arg::Var(4)),
                            },
                        ),
                    ],
                },
            },
        );
        let opt_case = optimize_rc(&f_case);
        let dbg_case = format!("{opt_case:?}");
        assert!(
            dbg_case.contains("IsShared(1)") && dbg_case.contains("SSet(1, 0, 0, 6, UInt64)"),
            "expected IsShared(1) + SSet(1, 0, 0, 6, UInt64) in hot arm: {dbg_case}"
        );

        // 2. Negative control: mismatched scalar types (`Unbox(1) : Float` vs `Box(UInt64, 3)`)
        let f_mismatch = mk_fdecl(
            "Test.r7BoxMismatch",
            vec![obj_p(1), u64_p(3)],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(5, IrType::Float, Expr::Unbox(1)),
                    Instr::Vdecl(6, IrType::Object, Expr::Box(IrType::UInt64, 3)),
                    Instr::Dec {
                        x: 1,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                ],
                term: Terminal::Ret(Arg::Var(6)),
            },
        );
        let opt_mis = optimize_rc(&f_mismatch);
        assert!(
            !format!("{opt_mis:?}").contains("SSet("),
            "mismatched Float vs UInt64 box MUST NOT reuse in place: {opt_mis:?}"
        );

        // 3. Negative control: parameter never unboxed (`Dec(1, 1); Box(UInt64, 3)` — could be tagged scalar!)
        let f_nounbox = mk_fdecl(
            "Test.r7BoxNoUnbox",
            vec![obj_p(1), u64_p(3)],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Dec {
                        x: 1,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                    Instr::Vdecl(6, IrType::Object, Expr::Box(IrType::UInt64, 3)),
                ],
                term: Terminal::Ret(Arg::Var(6)),
            },
        );
        let opt_nu = optimize_rc(&f_nounbox);
        assert!(
            !format!("{opt_nu:?}").contains("SSet("),
            "un-unboxed object parameter MUST NOT assume heap UInt64 box: {opt_nu:?}"
        );
    }
}
