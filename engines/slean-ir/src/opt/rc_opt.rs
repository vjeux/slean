//! Deliverable 1 (`wip/multi-version-rc-layout`): Static Uniqueness & Thread-Local RC Elimination.
//!
//! Four composable, sound passes over Lean's λRC IR:
//! 1. **Whole-program `Task`-freeness ([`is_single_threaded_exe`]):** walks the full reachable call
//!    graph of an executable (starting from `main` and all module `[init]` initializers) and proves
//!    that no `Task` / `Thread` / `Promise` / `UV` / `mark_mt` / unknown C extern is reachable.
//!    When true, Cranelift lowers `inc` without the MT `slow`/`atomic` (`lock xadd`) blocks and
//!    `dec_ref_known` without a redundant `rc` load or `lean_dec_ref_cold` fallback.
//! 2. **Interprocedural static uniqueness ([`specialize_unique_module`]):** greatest-fixpoint
//!    analysis over module functions tracking [`UniqFact`] (`shallow` `rc == 1` + `fields` bitmask
//!    of self-recursively unique object slots), cloning `Linkage::Local` `<f>._uniq` variants when
//!    callers pass provably linearly-owned unique arguments (preserving exported ABI).
//! 3. **`isShared` folding + constant/join-point simplification + intraprocedural RC cancellation
//!    ([`optimize_rc`]):** folds `isShared x -> 0` on proven-unique non-scalar objects, eliminates
//!    dead branches and single-use join points, drops `inc`/`dec` on known tagged scalars, cancels
//!    `Box`/`Unbox` roundtrips and redundant `inc`/`dec` pairs, and fuses `proj[k] p; inc f; dec p`
//!    on unique constructors into a single `del p`.
//! 4. **Same-size `del -> reuse` in-place mutation (`fuse_del_to_reuse`) + branchless `Reset`/`Reuse`
//!    annotations ([`RcOptAnnotations`]):** turns a `del` of a proven-unique dead constructor shell
//!    followed by a same-layout `Ctor` into branchless in-place reuse (skipping redundant stores of
//!    unchanged projected fields), eliminating allocation and free pairs across functional updates
//!    such as `RBMap.ins`.

#![forbid(unsafe_code)]

use std::collections::{HashMap, HashSet, VecDeque};
use std::sync::Arc;

use crate::fileenv::ModuleInfo;
use crate::jit::escape::{self, Summary as EscapeSummary};
use crate::name::Name;
use crate::types::{
    Alt, Arg, CtorInfo, Decl, Expr, ExternEntry, FnBody, Instr, IrType, JoinPointId, LitObj,
    LitVal, Nat, Param, Terminal, VarId,
};

use super::{alpha_rename_body, clone_decl, recompute_max_ids, subst_vars};

// -----------------------------------------------------------------------------
// Side-table annotations handed to `jit/mod.rs` (zero changes to `types.rs`)
// -----------------------------------------------------------------------------

/// Per-function RC lowering annotations produced by [`optimize_rc`] and consumed by `Translator`
/// in `jit/mod.rs`.
#[derive(Clone, Debug, Default)]
pub struct RcOptAnnotations {
    /// `Vdecl(x, _, Expr::Reuse(slot, ..))` variables whose `slot` is statically proven to be a
    /// live, non-scalar, uniquely-owned (`rc == 1`) heap object: omit the `slot & 1` branch and
    /// the fresh-allocation fallback block.
    pub branchless_reuses: HashSet<VarId>,
    /// For a branchless `Reuse` variable `x`, bit `k` is set if `slot[k]` already holds the exact
    /// same value `ys[k]` (so storing `ys[k]` back to `slot[k]` is a no-op).
    pub reuse_skip_fields: HashMap<VarId, u64>,
    /// `Vdecl(x, _, Expr::Reset(n, obj))` variables whose `obj` is statically proven exclusive
    /// (`rc == 1`): omit the `is_exclusive` branch and the shared fallback.
    pub branchless_resets: HashSet<VarId>,
    /// Variables statically proven to be non-persistent heap objects (`m_rc != 0`): `emit_dec`
    /// under `single_threaded` can skip the `rc == 0` persistent check.
    pub non_persistent: HashSet<VarId>,
}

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
    // Conservative: programs importing the Lean compiler (`Lean.*`) run elaboration tasks/threads.
    if info.uses_lean {
        return false;
    }

    let mut visited: HashSet<Name> = HashSet::new();
    let mut queue: VecDeque<Name> = VecDeque::new();

    let enqueue = |n: Name, visited: &mut HashSet<Name>, queue: &mut VecDeque<Name>| {
        if visited.insert(n.clone()) {
            queue.push_back(n);
        }
    };

    // Track the set of `[init]`-initialized declarations whose initializer is audited in `queue`
    // (such as `IO.stdGenRef` initialized by `Init.Data.Random.initFn`): an `ExternEntry::Opaque`
    // with no C call is ONLY accepted if it is one of those audited `[init]` globals!
    let mut init_decls: HashSet<Name> = HashSet::new();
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
// 2. Interprocedural Static Uniqueness (`UniqFact`) & `_uniq` Specialization
// -----------------------------------------------------------------------------

/// Static uniqueness fact for an IR variable or return value.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct UniqFact {
    /// Value is either a tagged scalar OR a heap object with `m_rc == 1` (exclusively owned).
    pub shallow: bool,
    /// Bit `k` (`k < 64`) is set iff whenever the value is a heap constructor, its object field `k`
    /// recursively satisfies `UniqFact { shallow: true, fields: self.fields }`.
    pub fields: u64,
}

impl UniqFact {
    pub const NONE: Self = Self {
        shallow: false,
        fields: 0,
    };
    /// A tagged scalar (e.g. `leaf`, `nil`, small `Nat`, `Bool`) has no heap header and no object
    /// fields, so it acts as the identity element for `meet` on unique paths.
    pub const SCALAR: Self = Self {
        shallow: true,
        fields: u64::MAX,
    };
    pub const SHALLOW: Self = Self {
        shallow: true,
        fields: 0,
    };

    pub fn meet(self, other: Self) -> Self {
        if !self.shallow || !other.shallow {
            Self::NONE
        } else {
            Self {
                shallow: true,
                fields: self.fields & other.fields,
            }
        }
    }

    pub fn is_unique(self) -> bool {
        self.shallow
    }

    pub fn field_fact(self, k: u32) -> Self {
        if self.shallow && k < 64 && (self.fields & (1u64 << k)) != 0 {
            self
        } else {
            Self::NONE
        }
    }
}

/// Output of module-level uniqueness specialization.
pub struct UniqModulePlan {
    /// Extra `Linkage::Local` `<f>._uniq` cloned declarations to declare and compile alongside the
    /// module's original functions.
    pub clones: Vec<Arc<Decl>>,
    /// Per function name (original OR clone): rewritten `Decl` (calls to `_uniq` clones redirected).
    pub rewritten: HashMap<Name, Decl>,
    /// Per function name (clone): known-unique parameter facts (`param_idx -> UniqFact`).
    pub param_facts: HashMap<Name, Vec<UniqFact>>,
    /// Per function name (original OR clone): proven return-value uniqueness fact.
    pub ret_facts: HashMap<Name, UniqFact>,
}

/// Checks whether a variable `v` is ever `Inc`'d anywhere in `b` (other than in a dead branch or
/// cancelled pattern). Used for conservative linearity checks during interprocedural analysis.
fn count_var_uses(b: &FnBody, out: &mut HashMap<VarId, VarUseStats>) {
    fn touch_arg(out: &mut HashMap<VarId, VarUseStats>, a: &Arg, owned: bool) {
        if let Arg::Var(v) = a {
            let e = out.entry(*v).or_default();
            if owned {
                e.owned_uses += 1;
            } else {
                e.read_uses += 1;
            }
        }
    }
    for i in &b.instrs {
        match i {
            Instr::Vdecl(_, _, e) => match e {
                Expr::Ctor(_, args) | Expr::Pap(_, args) => {
                    for a in args {
                        touch_arg(out, a, true);
                    }
                }
                Expr::Reuse(slot, _, _, args) => {
                    out.entry(*slot).or_default().consumed += 1;
                    for a in args {
                        touch_arg(out, a, true);
                    }
                }
                Expr::Reset(_, x) => {
                    out.entry(*x).or_default().consumed += 1;
                }
                Expr::Fap(_, args) => {
                    for a in args {
                        touch_arg(out, a, true);
                    }
                }
                Expr::Ap(f, args) => {
                    out.entry(*f).or_default().owned_uses += 1;
                    for a in args {
                        touch_arg(out, a, true);
                    }
                }
                Expr::Proj(_, x) | Expr::UProj(_, x) | Expr::SProj(_, _, x) | Expr::IsShared(x) => {
                    out.entry(*x).or_default().read_uses += 1;
                }
                Expr::Box(_, x) | Expr::Unbox(x) => {
                    out.entry(*x).or_default().read_uses += 1;
                }
                Expr::Lit(..) => {}
            },
            Instr::Jdecl(_, _, jb) => count_var_uses(jb, out),
            Instr::Set(x, _, a) => {
                out.entry(*x).or_default().mutated += 1;
                touch_arg(out, a, true);
            }
            Instr::SetTag(x, _) => {
                out.entry(*x).or_default().mutated += 1;
            }
            Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => {
                out.entry(*x).or_default().mutated += 1;
                out.entry(*y).or_default().read_uses += 1;
            }
            Instr::Inc { x, .. } => {
                out.entry(*x).or_default().incs += 1;
            }
            Instr::Dec { x, .. } | Instr::Del(x) => {
                out.entry(*x).or_default().consumed += 1;
            }
        }
    }
    match &b.term {
        Terminal::Case { x, alts, .. } => {
            out.entry(*x).or_default().read_uses += 1;
            for a in alts {
                count_var_uses(a.body(), out);
            }
        }
        Terminal::Ret(a) => {
            if let Arg::Var(v) = a {
                out.entry(*v).or_default().owned_uses += 1;
            }
        }
        Terminal::Jmp(_, args) => {
            for a in args {
                if let Arg::Var(v) = a {
                    out.entry(*v).or_default().jmp_uses += 1;
                }
            }
        }
        Terminal::Unreachable => {}
    }
}

#[derive(Clone, Copy, Debug, Default)]
struct VarUseStats {
    incs: u32,
    consumed: u32,
    owned_uses: u32,
    read_uses: u32,
    mutated: u32,
    jmp_uses: u32,
}

/// Computes whether a `Fap(f, args)` parameter `j` is borrowed AND non-escaping (`escape::Summary`).
fn is_borrowed_no_escape(
    f: &Name,
    j: usize,
    esc: &EscapeSummary,
    callee: &dyn Fn(&Name) -> Option<Arc<Decl>>,
) -> bool {
    !escape::arg_escapes(f, j, esc, callee)
}

/// Checks whether a variable `v` is never retained (`Inc`'d without immediately being cancelled by
/// a unique `dec` of its parent!) and never passed to two owned sinks along any single execution
/// path.
///
/// More precisely, computes for each `FnBody` whether `v` is *linearly owned* along every path:
/// - `Borrowed(no_escape)` calls, `Proj`/`SProj`/`UProj`/`Case`/`IsShared`/`Unbox` do NOT consume
///   or alias `v`.
/// - An owned sink (`Ctor`, `Reuse`, `Fap` owned arg, `Ret`, `Set` value, `Jmp` arg) consumes `v`
///   once; a second owned sink on the same path, an `Inc`, a `Pap`, or an `Ap` makes `v` non-linear
///   (shared/aliased).
/// - Exception for Lean's `ExpandResetReuse` pattern: inside `case (isShared p) of Bool.false =>
///   jmp k p 0 | Bool.true => inc f; dec p; jmp k ◾ 1`, the `Bool.true` arm is DEAD when `p` is
///   unique, so we ignore `Bool.true` arms of `isShared p` for unique `p`!
/// - Exception for Lean's `proj[k] p; inc f; dec p` pattern on unique `p`: when `f = proj[k] p` is
///   `Inc`'d ONCE and `p` is `Dec`'d right after (before any escaping use of `f`), that `Inc`
///   cancels `p`'s field `Dec` and leaves `f` linearly owned!
#[derive(Clone)]
struct UniqEnv<'a> {
    facts: HashMap<VarId, UniqFact>,
    /// Variables that are known non-scalar heap objects (created by `Ctor(is_ref)`, `Reuse`,
    /// `Box(U64/USize/Float/F32)`, or scrutinized as a ref `Ctor` in `Case`).
    non_scalar: HashSet<VarId>,
    /// Variables known to hold constant `u8` (`0` or `1`), e.g. folded `isShared` results.
    const_u8: HashMap<VarId, u8>,
    /// `v -> (parent, field_idx)` for `v := Proj(k, parent)`.
    proj_of: HashMap<VarId, (VarId, u32)>,
    /// `parent -> set of projected field indices` (ensures slot `k` isn't projected twice).
    projected_slots: HashMap<VarId, HashSet<u32>>,
    /// Variables whose unique ownership has ALREADY been consumed (moved) on this path.
    moved: HashSet<VarId>,
    /// Variables with a pending `inc f` (from `proj[k] p`) waiting for `dec p` to cancel it.
    pending_parent_inc: HashMap<VarId, (VarId, u32)>,
    /// Join-point definitions in lexical scope (`jp -> (params, body)`).
    jps: HashMap<JoinPointId, (Vec<Param>, FnBody)>,
    /// Known return-value facts for module functions (including `_uniq` candidates).
    ret_facts: &'a HashMap<Name, UniqFact>,
    /// Escape summary for borrowed non-escaping checks.
    esc: &'a EscapeSummary,
    /// Callee IR lookup.
    callee: &'a dyn Fn(&Name) -> Option<Arc<Decl>>,
}

impl<'a> UniqEnv<'a> {
    fn get_fact(&self, v: VarId) -> UniqFact {
        // While `v` has a pending `inc` whose parent has not been `dec`'d yet, `v`'s runtime
        // `m_rc >= 2` — it MUST NOT be treated as unique!
        if self.moved.contains(&v) || self.pending_parent_inc.contains_key(&v) {
            return UniqFact::NONE;
        }
        self.facts.get(&v).copied().unwrap_or(UniqFact::NONE)
    }

    fn consume(&mut self, v: VarId) -> UniqFact {
        if self.pending_parent_inc.contains_key(&v) {
            self.invalidate(v);
            return UniqFact::NONE;
        }
        let f = self.get_fact(v);
        if f.is_unique() {
            // Once moved, `v` cannot be moved a second time as unique on the same path.
            // (Scalars can be duplicated freely!)
            if self.non_scalar.contains(&v) || f != UniqFact::SCALAR {
                self.moved.insert(v);
            }
        }
        f
    }

    fn invalidate(&mut self, v: VarId) {
        self.facts.remove(&v);
        self.moved.insert(v);
    }

    /// Evaluates `b` abstractly, returning the meet of `UniqFact` across all reachable `Ret` paths
    /// and recording observed argument facts at calls to functions in `call_obs`.
    fn eval_body(
        &mut self,
        b: &FnBody,
        call_obs: &mut HashMap<Name, Vec<Option<UniqFact>>>,
        ret_acc: &mut Option<UniqFact>,
    ) {
        for instr in &b.instrs {
            match instr {
                Instr::Jdecl(j, ps, jb) => {
                    self.jps.insert(*j, (ps.clone(), jb.clone()));
                }
                Instr::Vdecl(x, _, e) => match e {
                    Expr::Lit(LitVal::Num(Nat::Small(_)), _) => {
                        self.facts.insert(*x, UniqFact::SCALAR);
                        if let Expr::Lit(LitVal::Num(Nat::Small(n)), _) = e
                            && *n <= 1
                        {
                            self.const_u8.insert(*x, *n as u8);
                        }
                    }
                    Expr::Lit(..) => {
                        // String / BigNat literals are persistent (`rc == 0`), NOT unique (`rc == 1`).
                        self.facts.insert(*x, UniqFact::NONE);
                    }
                    Expr::Ctor(info, args) => {
                        if !info.is_ref() {
                            self.facts.insert(*x, UniqFact::SCALAR);
                            if info.cidx <= 1 {
                                self.const_u8.insert(*x, info.cidx as u8);
                            }
                        } else {
                            let fact = self.eval_ctor_args(args);
                            self.facts.insert(*x, fact);
                            self.non_scalar.insert(*x);
                        }
                    }
                    Expr::Reuse(slot, info, _, args) => {
                        self.invalidate(*slot);
                        if !info.is_ref() {
                            self.facts.insert(*x, UniqFact::SCALAR);
                        } else {
                            let fact = self.eval_ctor_args(args);
                            self.facts.insert(*x, fact);
                            self.non_scalar.insert(*x);
                        }
                    }
                    Expr::Reset(_, p) => {
                        // `p` is consumed; `x` is the reset slot (not a user value).
                        self.invalidate(*p);
                        self.facts.insert(*x, UniqFact::NONE);
                    }
                    Expr::Box(bt, _) => match bt {
                        IrType::UInt8 | IrType::UInt16 | IrType::UInt32 => {
                            self.facts.insert(*x, UniqFact::SCALAR);
                        }
                        IrType::UInt64 | IrType::USize | IrType::Float | IrType::Float32 => {
                            self.facts.insert(*x, UniqFact::SHALLOW);
                            self.non_scalar.insert(*x);
                        }
                        _ => {
                            self.facts.insert(*x, UniqFact::NONE);
                        }
                    },
                    Expr::Unbox(_) | Expr::UProj(..) | Expr::SProj(..) => {
                        self.facts.insert(*x, UniqFact::SCALAR);
                    }
                    Expr::Proj(k, p) => {
                        let pf = self.get_fact(*p);
                        let slot_fresh = self.projected_slots.entry(*p).or_default().insert(*k);
                        self.proj_of.insert(*x, (*p, *k));
                        if slot_fresh {
                            let ff = pf.field_fact(*k);
                            if ff.is_unique() {
                                self.facts.insert(*x, ff);
                            }
                        }
                    }
                    Expr::IsShared(p) => {
                        if self.get_fact(*p).is_unique() && self.non_scalar.contains(p) {
                            self.const_u8.insert(*x, 0);
                        }
                        self.facts.insert(*x, UniqFact::SCALAR);
                    }
                    Expr::Fap(f, args) => {
                        if args.is_empty() {
                            // Nullary closed constants are persistent (`m_rc == 0`), NEVER unique!
                            self.facts.insert(*x, UniqFact::NONE);
                        } else {
                            let mut arg_facts = Vec::with_capacity(args.len());
                            for (j, a) in args.iter().enumerate() {
                                if is_borrowed_no_escape(f, j, self.esc, self.callee) {
                                    // Borrowed & non-escaping: does NOT consume or share `a`!
                                    arg_facts.push(UniqFact::NONE);
                                } else {
                                    let af = match a {
                                        Arg::Var(v) => self.consume(*v),
                                        Arg::Erased => UniqFact::SCALAR,
                                    };
                                    arg_facts.push(af);
                                }
                            }
                            // Record observed arg uniqueness for module callees.
                            if let Some(obs) = call_obs.get_mut(f) {
                                for (slot, af) in obs.iter_mut().zip(&arg_facts) {
                                    *slot = Some(match *slot {
                                        None => *af,
                                        Some(prev) => prev.meet(*af),
                                    });
                                }
                            }
                            // Greatest-fixpoint transfer: while iterating, use the callee's
                            // current monotone `ret_facts[f]` directly (once converged, every
                            // call inside the SCC satisfies `uniq_params[f]` by construction, and
                            // `redirect_unique_calls` still strictly checks every call site!).
                            let rf = self.ret_facts.get(f).copied().unwrap_or(UniqFact::NONE);
                            self.facts.insert(*x, rf);
                        }
                    }
                    Expr::Pap(_, args) => {
                        for a in args {
                            if let Arg::Var(v) = a {
                                self.invalidate(*v);
                            }
                        }
                        self.facts.insert(*x, UniqFact::SHALLOW);
                        self.non_scalar.insert(*x);
                    }
                    Expr::Ap(f, args) => {
                        self.invalidate(*f);
                        for a in args {
                            if let Arg::Var(v) = a {
                                self.invalidate(*v);
                            }
                        }
                        self.facts.insert(*x, UniqFact::NONE);
                    }
                },
                Instr::Inc { x, n, .. } => {
                    // Check the Lean `proj[k] p; inc x; ...; dec p` ownership-transfer pattern:
                    // if `x` is a unique field projected from a still-unique parent `p` and `n == 1`,
                    // record a pending cancellation; if anything else happens before `dec p`, `x`
                    // loses uniqueness.
                    if *n == 1
                        && let Some(&(p, k)) = self.proj_of.get(x)
                        && self.get_fact(p).is_unique()
                        && !self.pending_parent_inc.contains_key(x)
                    {
                        self.pending_parent_inc.insert(*x, (p, k));
                    } else {
                        self.invalidate(*x);
                    }
                }
                Instr::Dec { x, n, .. } => {
                    if *n == 1 && self.get_fact(*x).is_unique() {
                        // Cancel any pending `inc f` on fields projected from `x`!
                        self.pending_parent_inc.retain(|_, (p, _)| *p != *x);
                    } else {
                        // Any pending inc whose parent was NOT `x` stays pending; `x` itself dies.
                    }
                    self.invalidate(*x);
                }
                Instr::Del(x) => {
                    self.invalidate(*x);
                }
                Instr::Set(x, k, a) => {
                    // Writing to a slot invalidates any cached field projection of `(x, k)` AND
                    // any pending `inc` on a field projected from `(x, k)` (since `dec x` will now
                    // release `a`, NOT the previously projected child!).
                    if let Some(slots) = self.projected_slots.get_mut(x) {
                        slots.remove(k);
                    }
                    let mut stale_pending = Vec::new();
                    self.pending_parent_inc.retain(|&v, &mut (p, pk)| {
                        if p == *x && pk == *k {
                            stale_pending.push(v);
                            false
                        } else {
                            true
                        }
                    });
                    for v in stale_pending {
                        self.invalidate(v);
                    }
                    if let Arg::Var(v) = a {
                        let af = self.consume(*v);
                        if let Some(xf) = self.facts.get_mut(x)
                            && *k < 64
                        {
                            if af.is_unique() {
                                if af != UniqFact::SCALAR {
                                    xf.fields &= af.fields;
                                }
                            } else {
                                xf.fields &= !(1u64 << *k);
                            }
                        }
                    }
                }
                Instr::SetTag(..) | Instr::USet(..) | Instr::SSet(..) => {}
            }
        }

        // Any still-uncancelled pending `inc` at a terminal means `dec p` did not happen before
        // returning/branching: conservatively invalidate those variables before handling terminal
        // (except at `Case`, where `dec p` may appear inside a branch — handled per branch).
        match &b.term {
            Terminal::Ret(a) => {
                // Uncancelled `inc`s before `ret` mean `x` was genuinely incremented!
                let pending: Vec<VarId> = self.pending_parent_inc.keys().copied().collect();
                for v in pending {
                    self.invalidate(v);
                }
                let rf = match a {
                    Arg::Var(v) => self.consume(*v),
                    Arg::Erased => UniqFact::SCALAR,
                };
                *ret_acc = Some(match *ret_acc {
                    None => rf,
                    Some(prev) => prev.meet(rf),
                });
            }
            Terminal::Unreachable => {}
            Terminal::Jmp(j, args) => {
                let pending: Vec<VarId> = self.pending_parent_inc.keys().copied().collect();
                for v in pending {
                    self.invalidate(v);
                }
                if let Some((ps, jb)) = self.jps.get(j).cloned() {
                    let mut child = self.clone();
                    // Avoid infinite loops if a join point somehow jumped to itself (IR JPs are
                    // acyclic by construction in Lean's λRC, so removing `j` guarantees termination).
                    child.jps.remove(j);
                    for (p, a) in ps.iter().zip(args) {
                        match a {
                            Arg::Var(v) => {
                                let f = child.consume(*v);
                                child.facts.insert(p.x, f);
                                if child.non_scalar.contains(v) {
                                    child.non_scalar.insert(p.x);
                                }
                                if let Some(&c) = child.const_u8.get(v) {
                                    child.const_u8.insert(p.x, c);
                                }
                            }
                            Arg::Erased => {
                                child.facts.insert(p.x, UniqFact::SCALAR);
                            }
                        }
                    }
                    child.eval_body(&jb, call_obs, ret_acc);
                } else {
                    *ret_acc = Some(UniqFact::NONE);
                }
            }
            Terminal::Case { x, x_ty, alts, .. } => {
                if let Some(&c) = self.const_u8.get(x) {
                    // Dead-branch elimination during analysis: only explore the taken branch!
                    let chosen = alts
                        .iter()
                        .find(|a| matches!(a, Alt::Ctor(ci, _) if ci.cidx == u32::from(c)))
                        .or_else(|| alts.iter().find(|a| matches!(a, Alt::Default(_))));
                    if let Some(alt) = chosen {
                        let mut child = self.clone();
                        child.eval_body(alt.body(), call_obs, ret_acc);
                    }
                    return;
                }
                let is_obj = x_ty.is_obj();
                for alt in alts {
                    let mut child = self.clone();
                    if let Alt::Ctor(ci, _) = alt
                        && is_obj
                    {
                        if ci.is_ref() {
                            child.non_scalar.insert(*x);
                        } else {
                            // Nullary constructor arm (`leaf`, `nil`, ...): `*x` is a tagged scalar,
                            // freely duplicable and trivially unique for every field mask.
                            child.facts.insert(*x, UniqFact::SCALAR);
                            child.non_scalar.remove(x);
                            child.moved.remove(x);
                        }
                    }
                    child.eval_body(alt.body(), call_obs, ret_acc);
                }
            }
        }
    }

    fn eval_ctor_args(&mut self, args: &[Arg]) -> UniqFact {
        let mut mask = 0u64;
        let mut common_fields = u64::MAX;
        let mut any_obj_field = false;
        let mut arg_facts = Vec::with_capacity(args.len());
        for a in args {
            let af = match a {
                Arg::Var(v) => self.consume(*v),
                Arg::Erased => UniqFact::SCALAR,
            };
            arg_facts.push(af);
        }
        // A field `k` can be in the recursive `fields` bitmask iff `af.shallow == true` and its
        // own `af.fields` covers all bits in the resulting mask. Compute greatest submask cleanly:
        for (k, af) in arg_facts.iter().enumerate() {
            if k < 64 && af.is_unique() {
                mask |= 1u64 << k;
                if *af != UniqFact::SCALAR {
                    common_fields &= af.fields;
                    any_obj_field = true;
                }
            }
        }
        let fields = if any_obj_field {
            mask & common_fields
        } else {
            // All fields are scalars (e.g. `node .leaf kx .leaf` where `kx` isn't unique -> mask
            // has bits 0 and 2 set, `common_fields = u64::MAX`, so `fields = 0b101`!).
            mask
        };
        UniqFact {
            shallow: true,
            fields,
        }
    }
}

/// Computes module-level static uniqueness and generates `Linkage::Local` `<f>._uniq` clones for
/// functions that:
/// 1. Have at least one owned object parameter that callers within the module pass a provably
///    unique (`ShallowUnique`) value to, AND
/// 2. Actually benefit from uniqueness (contain `Expr::IsShared`, `Expr::Reset`, or `Dec` after
///    `Proj`, or transitively call another function that benefits!).
///
/// Exported symbols keep their exact original ABI and semantics for any external caller.
pub fn specialize_unique_module(
    funcs: &[Arc<Decl>],
    esc: &EscapeSummary,
    callee: &dyn Fn(&Name) -> Option<Arc<Decl>>,
) -> UniqModulePlan {
    let mod_map: HashMap<Name, Arc<Decl>> = funcs
        .iter()
        .map(|d| (d.name().clone(), d.clone()))
        .collect();

    // Step 1: Identify functions in `funcs` with at least one owned object parameter (candidates
    // for `_uniq` specialization), excluding `._boxed` wrappers and `main`.
    let mut candidate_params: HashMap<Name, Vec<UniqFact>> = HashMap::new();
    let mut ret_facts: HashMap<Name, UniqFact> = HashMap::new();

    for d in funcs {
        let Decl::Fdecl { name, params, .. } = &**d else {
            continue;
        };
        let is_boxed = name.last_str() == Some("_boxed");
        if is_boxed || name.to_string() == "main" {
            ret_facts.insert(name.clone(), UniqFact::NONE);
            continue;
        }
        // Start with optimistic top (`SCALAR` = `{true, u64::MAX}`) for greatest fixpoint on
        // return facts; parameters of `_uniq` candidates start at `SCALAR` on owned obj params!
        ret_facts.insert(name.clone(), UniqFact::SCALAR);
        let p_top: Vec<UniqFact> = params
            .iter()
            .map(|p| {
                if !p.borrow && p.ty.is_obj() {
                    UniqFact::SCALAR
                } else {
                    UniqFact::NONE
                }
            })
            .collect();
        if p_top.iter().any(|f| f.is_unique()) {
            candidate_params.insert(name.clone(), p_top);
        }
    }

    // Step 2: Greatest-fixpoint iteration computing:
    //  - `param_facts[f]`: meet of argument facts across all call sites to `f` in `funcs`
    //    (assuming every caller in `funcs` that itself has `candidate_params` runs with its own
    //    `candidate_params` — i.e., the `_uniq` SCC!),
    //  - `ret_facts[f]`: meet of return facts of `f` under `candidate_params[f]`.
    // Wait: to keep the SCC sound, any function `g` called from a non-`_uniq` root (like `main`
    // or `RBMap.run` which has no owned obj params!) gets the ACTUAL argument facts passed by `run`
    // (e.g. `RBMap.mkMapAux` gets `leaf = SCALAR` from `RBMap.run`!).
    // If a candidate function has NO callers at all inside `funcs`, its `param_facts` drop to NONE
    // (so we never falsely assume an uncalled exported function's params are unique!).
    // If this module contains `main` (executable entry point), compute the set of functions
    // transitively reachable from `main` (traversing through nullary `._closed_*` constants via
    // `callee`). Exported functions that were completely inlined away at every reachable call site
    // (e.g. `RBMap.insert` once inlined into `RBMap.mkMapAux`) are uncalled ABI stubs — just like
    // `._boxed` wrappers, they always call the original exported symbols and must NOT poison
    // `call_obs` for `._slean_uniq` clones!
    let reachable_from_main: Option<HashSet<Name>> = funcs
        .iter()
        .find(|d| d.name().last_str() == Some("main"))
        .map(|main_decl| {
            let mut vis = HashSet::new();
            let mut q = VecDeque::new();
            vis.insert(main_decl.name().clone());
            q.push_back(main_decl.name().clone());
            let local_by_name: HashMap<&Name, &Decl> =
                funcs.iter().map(|d| (d.name(), &**d)).collect();
            let mut cs = Vec::new();
            while let Some(cur) = q.pop_front() {
                let d_opt: Option<Arc<Decl>> = local_by_name
                    .get(&cur)
                    .map(|d| Arc::new((*d).clone()))
                    .or_else(|| callee(&cur));
                if let Some(d) = d_opt
                    && let Decl::Fdecl { body, .. } = &*d
                {
                    cs.clear();
                    body.callees(&mut cs);
                    for c in cs.drain(..) {
                        if (local_by_name.contains_key(&c)
                            || c.last_str().is_some_and(|s| s.starts_with("_closed_")))
                            && vis.insert(c.clone())
                        {
                            q.push_back(c);
                        }
                    }
                }
            }
            vis
        });

    for _iter in 0..16 {
        let mut call_obs: HashMap<Name, Vec<Option<UniqFact>>> = candidate_params
            .iter()
            .map(|(n, ps)| (n.clone(), vec![None; ps.len()]))
            .collect();
        let mut next_ret: HashMap<Name, UniqFact> = HashMap::new();

        for d in funcs {
            let Decl::Fdecl {
                name, params, body, ..
            } = &**d
            else {
                continue;
            };
            // `._boxed` wrappers and unreachable inlined-away exports are external ABI entry
            // points that always call the original exported function, never `._slean_uniq`.
            if name.last_str() == Some("_boxed") {
                continue;
            }
            if let Some(reach) = &reachable_from_main
                && !reach.contains(name)
            {
                continue;
            }
            let mut env = UniqEnv {
                facts: HashMap::new(),
                non_scalar: HashSet::new(),
                const_u8: HashMap::new(),
                proj_of: HashMap::new(),
                projected_slots: HashMap::new(),
                moved: HashSet::new(),
                pending_parent_inc: HashMap::new(),
                jps: HashMap::new(),
                ret_facts: &ret_facts,
                esc,
                callee,
            };
            if let Some(pfs) = candidate_params.get(name) {
                for (p, pf) in params.iter().zip(pfs) {
                    if pf.is_unique() {
                        env.facts.insert(p.x, *pf);
                    }
                }
            }
            let mut ret_acc = None;
            env.eval_body(body, &mut call_obs, &mut ret_acc);
            next_ret.insert(name.clone(), ret_acc.unwrap_or(UniqFact::NONE));
        }

        let mut changed = false;
        for (name, pfs) in &mut candidate_params {
            let obs = &call_obs[name];
            for (cur, o) in pfs.iter_mut().zip(obs) {
                let next = o.unwrap_or(UniqFact::NONE);
                // Only keep uniqueness on owned object parameters (already NONE for others).
                let next = cur.meet(next);
                if next != *cur {
                    *cur = next;
                    changed = true;
                }
            }
        }
        for (name, nr) in next_ret {
            let cur = ret_facts.entry(name).or_insert(UniqFact::NONE);
            let next = cur.meet(nr);
            if next != *cur {
                *cur = next;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // Step 3: Filter to functions that ACTUALLY have >= 1 proven-unique parameter AND either
    // contain `isShared`/`Reset`/`Dec` or call another qualifying function.
    let mut active: HashSet<Name> = candidate_params
        .iter()
        .filter(|(_, pfs)| pfs.iter().any(|f| f.is_unique()))
        .map(|(n, _)| n.clone())
        .collect();

    // Only keep functions that have RC/isShared/Reset work or call one that does (avoids useless
    // code duplication).
    let mut useful: HashSet<Name> = active
        .iter()
        .filter(|n| mod_map.get(*n).is_some_and(|d| has_rc_opportunity(d)))
        .cloned()
        .collect();
    loop {
        let mut added = false;
        for n in &active {
            if useful.contains(n) {
                continue;
            }
            if let Some(d) = mod_map.get(n)
                && let Decl::Fdecl { body, .. } = &**d
            {
                let mut cs = Vec::new();
                body.callees(&mut cs);
                if cs.iter().any(|c| useful.contains(c)) {
                    useful.insert(n.clone());
                    added = true;
                }
            }
        }
        if !added {
            break;
        }
    }
    active.retain(|n| useful.contains(n));

    if active.is_empty() {
        // Still compute unconditional return facts (with empty param facts) for intraprocedural
        // optimizations!
        let base_ret = compute_unconditional_ret_facts(funcs, esc, callee);
        return UniqModulePlan {
            clones: Vec::new(),
            rewritten: HashMap::new(),
            param_facts: HashMap::new(),
            ret_facts: base_ret,
        };
    }

    // Step 4: Soundness verification pass!
    // Every call site in a NON-cloned function that we rewrite to `f._uniq` MUST ACTUALLY pass
    // arguments satisfying `candidate_params[f]` EVEN WHEN THE CALLER HAS `NONE` PARAM FACTS!
    // And every call site INSIDE a cloned `g._uniq` MUST satisfy `candidate_params[f]` under
    // `candidate_params[g]` (guaranteed by the fixpoint above — UNLESS we dropped some caller from
    // `active`, so we verify strictly!).
    let mut clone_names: HashMap<Name, Name> = HashMap::new();
    for n in &active {
        clone_names.insert(n.clone(), n.str("_slean_uniq"));
    }

    let mut clones = Vec::new();
    let mut rewritten = HashMap::new();
    let mut param_facts = HashMap::new();
    let mut final_ret_facts = compute_unconditional_ret_facts(funcs, esc, callee);

    for (orig, clone_name) in &clone_names {
        let pfs = candidate_params[orig].clone();
        param_facts.insert(clone_name.clone(), pfs);
        if let Some(&rf) = ret_facts.get(orig) {
            final_ret_facts.insert(clone_name.clone(), rf);
        }
    }

    // Rewrite call sites inside each `_uniq` clone AND inside original functions (ONLY at call
    // sites where the caller's actual argument facts satisfy `candidate_params[callee]`!).
    let active_params: HashMap<Name, Vec<UniqFact>> = active
        .iter()
        .map(|n| (n.clone(), candidate_params[n].clone()))
        .collect();

    // Create each clone with internal calls redirected where sound.
    for d in funcs {
        let Decl::Fdecl { name, .. } = &**d else {
            continue;
        };
        if let Some(clone_name) = clone_names.get(name) {
            let pfs = &active_params[name];
            let redirected = redirect_unique_calls(
                d,
                Some(pfs),
                &active_params,
                &clone_names,
                &ret_facts,
                esc,
                callee,
            );
            // Rename self-calls inside clone to `clone_name` ONLY where they were redirected.
            if let Some(mut cloned) = clone_decl(&redirected, clone_name.clone(), &HashMap::new()) {
                // Ensure `cloned` has accurate `DeclInfo`.
                if let Decl::Fdecl {
                    params, body, info, ..
                } = &mut cloned
                {
                    let (mv, mj) = recompute_max_ids(params, body);
                    info.max_var = mv;
                    info.max_jp = mj;
                }
                clones.push(Arc::new(cloned));
            }
        }
        // Also redirect qualifying call sites inside the original function (e.g. `RBMap.run`
        // calling `RBMap.mkMapAux n .leaf` -> `RBMap.mkMapAux._slean_uniq n .leaf`!).
        let orig_redirected = redirect_unique_calls(
            d,
            None,
            &active_params,
            &clone_names,
            &final_ret_facts,
            esc,
            callee,
        );
        if orig_redirected != **d {
            rewritten.insert(name.clone(), orig_redirected);
        }
    }

    // Prune any clone that is never called from any original function (transitively).
    let mut reachable_clones: HashSet<Name> = HashSet::new();
    let mut q: VecDeque<Name> = VecDeque::new();
    for d in rewritten.values() {
        if let Decl::Fdecl { body, .. } = d {
            let mut cs = Vec::new();
            body.callees(&mut cs);
            for c in cs {
                if param_facts.contains_key(&c) && reachable_clones.insert(c.clone()) {
                    q.push_back(c);
                }
            }
        }
    }
    let clone_by_name: HashMap<Name, Arc<Decl>> = clones
        .iter()
        .map(|c| (c.name().clone(), c.clone()))
        .collect();
    while let Some(cn) = q.pop_front() {
        if let Some(d) = clone_by_name.get(&cn)
            && let Decl::Fdecl { body, .. } = &**d
        {
            let mut cs = Vec::new();
            body.callees(&mut cs);
            for c in cs {
                if param_facts.contains_key(&c) && reachable_clones.insert(c.clone()) {
                    q.push_back(c);
                }
            }
        }
    }
    clones.retain(|c| reachable_clones.contains(c.name()));
    param_facts.retain(|n, _| reachable_clones.contains(n));

    slean_base::logln!(
        "jit",
        "rc-opt uniq clones: {:?}",
        clones
            .iter()
            .map(|c| c.name().to_string())
            .collect::<Vec<_>>()
    );
    UniqModulePlan {
        clones,
        rewritten,
        param_facts,
        ret_facts: final_ret_facts,
    }
}

fn has_rc_opportunity(d: &Decl) -> bool {
    let Decl::Fdecl { body, .. } = d else {
        return false;
    };
    fn walk(b: &FnBody) -> bool {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(_, _, Expr::IsShared(_) | Expr::Reset(..) | Expr::Reuse(..)) => {
                    return true;
                }
                Instr::Del(_) => return true,
                Instr::Jdecl(_, _, jb) if walk(jb) => return true,
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            return alts.iter().any(|a| walk(a.body()));
        }
        false
    }
    walk(body)
}

/// Computes unconditional return-value uniqueness facts for functions with unknown (possibly
/// shared) parameters.
fn compute_unconditional_ret_facts(
    funcs: &[Arc<Decl>],
    esc: &EscapeSummary,
    callee: &dyn Fn(&Name) -> Option<Arc<Decl>>,
) -> HashMap<Name, UniqFact> {
    let mut ret_facts: HashMap<Name, UniqFact> = funcs
        .iter()
        .map(|d| (d.name().clone(), UniqFact::SCALAR))
        .collect();
    for _ in 0..8 {
        let mut changed = false;
        let mut dummy_obs = HashMap::new();
        for d in funcs {
            let Decl::Fdecl { name, body, .. } = &**d else {
                continue;
            };
            let mut env = UniqEnv {
                facts: HashMap::new(),
                non_scalar: HashSet::new(),
                const_u8: HashMap::new(),
                proj_of: HashMap::new(),
                projected_slots: HashMap::new(),
                moved: HashSet::new(),
                pending_parent_inc: HashMap::new(),
                jps: HashMap::new(),
                ret_facts: &ret_facts,
                esc,
                callee,
            };
            let mut acc = None;
            env.eval_body(body, &mut dummy_obs, &mut acc);
            let nr = acc.unwrap_or(UniqFact::NONE);
            let cur = ret_facts[name];
            let next = cur.meet(nr);
            if next != cur {
                ret_facts.insert(name.clone(), next);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    ret_facts
}

/// Rewrites direct `Fap(f, args)` inside `decl` to `Fap(clone_names[f], args)` ONLY at call sites
/// where the caller's statically proven argument facts satisfy `active_params[f]`!
fn redirect_unique_calls(
    decl: &Decl,
    self_param_facts: Option<&[UniqFact]>,
    active_params: &HashMap<Name, Vec<UniqFact>>,
    clone_names: &HashMap<Name, Name>,
    ret_facts: &HashMap<Name, UniqFact>,
    esc: &EscapeSummary,
    callee: &dyn Fn(&Name) -> Option<Arc<Decl>>,
) -> Decl {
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
    let mut env = UniqEnv {
        facts: HashMap::new(),
        non_scalar: HashSet::new(),
        const_u8: HashMap::new(),
        proj_of: HashMap::new(),
        projected_slots: HashMap::new(),
        moved: HashSet::new(),
        pending_parent_inc: HashMap::new(),
        jps: HashMap::new(),
        ret_facts,
        esc,
        callee,
    };
    if let Some(pfs) = self_param_facts {
        for (p, pf) in params.iter().zip(pfs) {
            if pf.is_unique() {
                env.facts.insert(p.x, *pf);
            }
        }
    }
    let body = redirect_body(body, &mut env, active_params, clone_names);
    Decl::Fdecl {
        name: name.clone(),
        params: params.clone(),
        ty: ty.clone(),
        body,
        info: info.clone(),
    }
}

fn redirect_body(
    b: &FnBody,
    env: &mut UniqEnv<'_>,
    active_params: &HashMap<Name, Vec<UniqFact>>,
    clone_names: &HashMap<Name, Name>,
) -> FnBody {
    let mut instrs = Vec::with_capacity(b.instrs.len());
    for instr in &b.instrs {
        match instr {
            Instr::Jdecl(j, ps, jb) => {
                // Rewrite inside join-point body conservatively using current outer `env` (without
                // assuming facts about `ps` unless inherited via single-caller folding later).
                let mut jenv = env.clone();
                for p in ps {
                    jenv.facts.remove(&p.x);
                }
                let jb2 = redirect_body(jb, &mut jenv, active_params, clone_names);
                env.jps.insert(*j, (ps.clone(), jb2.clone()));
                instrs.push(Instr::Jdecl(*j, ps.clone(), jb2));
            }
            Instr::Vdecl(x, ty, Expr::Fap(f, args)) if !args.is_empty() => {
                let mut arg_facts = Vec::with_capacity(args.len());
                for (j, a) in args.iter().enumerate() {
                    if is_borrowed_no_escape(f, j, env.esc, env.callee) {
                        arg_facts.push(UniqFact::NONE);
                    } else {
                        let af = match a {
                            Arg::Var(v) => env.consume(*v),
                            Arg::Erased => UniqFact::SCALAR,
                        };
                        arg_facts.push(af);
                    }
                }
                let target = if let Some(req) = active_params.get(f)
                    && let Some(cname) = clone_names.get(f)
                    && req.len() == arg_facts.len()
                    && req.iter().zip(&arg_facts).all(|(r, a)| {
                        !r.is_unique() || (a.is_unique() && (a.fields & r.fields) == r.fields)
                    }) {
                    let rf = env.ret_facts.get(f).copied().unwrap_or(UniqFact::NONE);
                    env.facts.insert(*x, rf);
                    cname.clone()
                } else {
                    env.facts.insert(*x, UniqFact::NONE);
                    f.clone()
                };
                instrs.push(Instr::Vdecl(
                    *x,
                    ty.clone(),
                    Expr::Fap(target, args.clone()),
                ));
            }
            other => {
                // Advance abstract state for this single instruction.
                let mut dummy_obs = HashMap::new();
                let mut dummy_ret = None;
                let single = FnBody {
                    instrs: vec![other.clone()],
                    term: Terminal::Unreachable,
                };
                env.eval_body(&single, &mut dummy_obs, &mut dummy_ret);
                instrs.push(other.clone());
            }
        }
    }
    let term = match &b.term {
        Terminal::Case { tid, x, x_ty, alts } => {
            let is_obj = x_ty.is_obj();
            let alts = alts
                .iter()
                .map(|a| {
                    let mut child = env.clone();
                    if let Alt::Ctor(ci, _) = a
                        && is_obj
                    {
                        if ci.is_ref() {
                            child.non_scalar.insert(*x);
                        } else {
                            child.facts.insert(*x, UniqFact::SCALAR);
                            child.non_scalar.remove(x);
                            child.moved.remove(x);
                        }
                    }
                    match a {
                        Alt::Ctor(c, ab) => Alt::Ctor(
                            c.clone(),
                            redirect_body(ab, &mut child, active_params, clone_names),
                        ),
                        Alt::Default(ab) => {
                            Alt::Default(redirect_body(ab, &mut child, active_params, clone_names))
                        }
                    }
                })
                .collect();
            Terminal::Case {
                tid: tid.clone(),
                x: *x,
                x_ty: x_ty.clone(),
                alts,
            }
        }
        t => t.clone(),
    };
    FnBody { instrs, term }
}

// -----------------------------------------------------------------------------
// 3 & 4. Intraprocedural RC Optimization, `isShared` Folding & `del -> reuse`
// -----------------------------------------------------------------------------

/// Known constructor layout and projected fields of a variable at a program point.
#[derive(Clone, Debug)]
struct KnownCtor {
    info: CtorInfo,
    /// `field_idx -> VarId` for object projections `f := Proj(k, obj)` still matching `obj[k]`.
    proj_vars: HashMap<u32, VarId>,
    /// `(n, off) -> VarId` for scalar projections `s := SProj(n, off, obj)` still matching.
    sproj_vars: HashMap<(u32, u32), VarId>,
}

/// Runs all intraprocedural RC optimizations on `decl`:
/// 1. `isShared` folding on proven-unique non-scalar objects + constant-`Case` dead-branch
///    elimination + single-use join-point threading (to fixpoint),
/// 2. Known-scalar `Inc`/`Dec` deletion + `Box`/`Unbox` roundtrip elimination,
/// 3. Unique `proj[k] p; inc f; dec p` -> `del p` fusion + adjacent `inc`/`dec` cancellation,
/// 4. Same-layout `del slot; ...; ctor` -> branchless in-place `Reuse` fusion (skipping redundant
///    stores of unchanged projected object/scalar fields!).
pub fn optimize_rc(
    decl: &Decl,
    param_facts: Option<&[UniqFact]>,
    ret_facts: &HashMap<Name, UniqFact>,
    esc: &EscapeSummary,
    callee: &dyn Fn(&Name) -> Option<Arc<Decl>>,
) -> (Decl, RcOptAnnotations) {
    let Decl::Fdecl {
        name,
        params,
        ty,
        body,
        info,
    } = decl
    else {
        return (decl.clone(), RcOptAnnotations::default());
    };

    let mut cur_body = body.clone();
    let mut ann = RcOptAnnotations::default();

    // Fixpoint rounds: folding `isShared` -> threading single-use JPs exposes constant `x_12 == 0`
    // inside `block_1`/`block_2`, which folds the reuse `case` and exposes `del` -> `reuse`!
    let (mut next_var, mut next_jp) = recompute_max_ids(params, &cur_body);
    for _round in 0..8 {
        let mut changed = false;

        // Round A: Fold `isShared x -> 0` on proven-unique non-scalar objects and fold constant
        // `Case` discriminants.
        let mut fenv = FoldEnv::new(params, param_facts, ret_facts, esc, callee);
        let (b1, c1) = fold_is_shared_and_cases(&cur_body, &mut fenv);
        cur_body = b1;
        changed |= c1;

        // Round B: Thread single-use join points (propagating constant `u8` / variable aliases!)
        // and remove unreachable dead join points.
        let (b2, c2) = thread_and_prune_jps(cur_body, false, &mut next_var, &mut next_jp);
        cur_body = b2;
        changed |= c2;

        if !changed {
            // Once single-use JPs and `isShared` folds have converged, duplicate tiny flat
            // `Ctor`-allocating JPs (`2 <= uses <= 4`, `<= 20` instrs, no inner `Case`/`Jdecl`)
            // so `del slot; jmp jp` exposes the `Ctor` directly to `fuse_del_to_reuse`!
            let (b3, c3) = thread_and_prune_jps(cur_body, true, &mut next_var, &mut next_jp);
            cur_body = b3;
            if !c3 {
                break;
            }
        }
    }

    // Round C: Known-scalar RC elimination, `Box`/`Unbox` roundtrip elimination, adjacent
    // `inc`/`dec` cancellation, and unique `proj + inc + dec -> del` fusion + `Reset`/`Reuse`
    // annotations.
    let mut rc_ctx = RcCleanCtx::new(params, param_facts, ret_facts, esc, callee);
    cur_body = clean_rc_body(cur_body, &mut rc_ctx, &mut ann);

    // Round D: Same-layout `del slot; ...; Ctor` -> branchless in-place `Reuse` fusion!
    let mut del_ctx = DelReuseCtx::new(params, param_facts, ret_facts, esc, callee);
    cur_body = fuse_del_to_reuse(cur_body, &mut del_ctx, &mut ann);

    // Cleanup any dead `Vdecl` of unused literals or unused `SProj`/`Proj` left behind (safe only
    // for pure expressions).
    cur_body = elim_dead_pure(cur_body);

    let (mv, mj) = recompute_max_ids(params, &cur_body);
    let mut new_info = info.clone();
    new_info.max_var = mv;
    new_info.max_jp = mj;

    (
        Decl::Fdecl {
            name: name.clone(),
            params: params.clone(),
            ty: ty.clone(),
            body: cur_body,
            info: new_info,
        },
        ann,
    )
}

// ----- Round A: `isShared` folding & constant-Case elimination

#[derive(Clone)]
struct FoldEnv<'a> {
    facts: HashMap<VarId, UniqFact>,
    non_scalar: HashSet<VarId>,
    const_u8: HashMap<VarId, u8>,
    proj_of: HashMap<VarId, (VarId, u32)>,
    projected_slots: HashMap<VarId, HashSet<u32>>,
    moved: HashSet<VarId>,
    pending_parent_inc: HashMap<VarId, (VarId, u32)>,
    ret_facts: &'a HashMap<Name, UniqFact>,
    esc: &'a EscapeSummary,
    callee: &'a dyn Fn(&Name) -> Option<Arc<Decl>>,
}

impl<'a> FoldEnv<'a> {
    fn new(
        params: &[Param],
        param_facts: Option<&[UniqFact]>,
        ret_facts: &'a HashMap<Name, UniqFact>,
        esc: &'a EscapeSummary,
        callee: &'a dyn Fn(&Name) -> Option<Arc<Decl>>,
    ) -> Self {
        let mut facts = HashMap::new();
        if let Some(pfs) = param_facts {
            for (p, pf) in params.iter().zip(pfs) {
                if pf.is_unique() {
                    facts.insert(p.x, *pf);
                }
            }
        }
        Self {
            facts,
            non_scalar: HashSet::new(),
            const_u8: HashMap::new(),
            proj_of: HashMap::new(),
            projected_slots: HashMap::new(),
            moved: HashSet::new(),
            pending_parent_inc: HashMap::new(),
            ret_facts,
            esc,
            callee,
        }
    }

    fn get_fact(&self, v: VarId) -> UniqFact {
        if self.moved.contains(&v) || self.pending_parent_inc.contains_key(&v) {
            UniqFact::NONE
        } else {
            self.facts.get(&v).copied().unwrap_or(UniqFact::NONE)
        }
    }

    fn consume(&mut self, v: VarId) -> UniqFact {
        if self.pending_parent_inc.contains_key(&v) {
            self.invalidate(v);
            return UniqFact::NONE;
        }
        let f = self.get_fact(v);
        if f.is_unique() && (self.non_scalar.contains(&v) || f != UniqFact::SCALAR) {
            self.moved.insert(v);
        }
        f
    }

    fn invalidate(&mut self, v: VarId) {
        self.facts.remove(&v);
        self.moved.insert(v);
    }
}

fn fold_is_shared_and_cases(b: &FnBody, env: &mut FoldEnv<'_>) -> (FnBody, bool) {
    let mut changed = false;
    let mut instrs = Vec::with_capacity(b.instrs.len());

    for instr in &b.instrs {
        match instr {
            Instr::Jdecl(j, ps, jb) => {
                let mut jenv = env.clone();
                for p in ps {
                    jenv.facts.remove(&p.x);
                    jenv.const_u8.remove(&p.x);
                    jenv.non_scalar.remove(&p.x);
                }
                let (jb2, jc) = fold_is_shared_and_cases(jb, &mut jenv);
                changed |= jc;
                instrs.push(Instr::Jdecl(*j, ps.clone(), jb2));
            }
            Instr::Vdecl(x, ty, Expr::IsShared(p)) => {
                if env.get_fact(*p).is_unique() && env.non_scalar.contains(p) {
                    env.const_u8.insert(*x, 0);
                    env.facts.insert(*x, UniqFact::SCALAR);
                    instrs.push(Instr::Vdecl(
                        *x,
                        ty.clone(),
                        Expr::Lit(LitVal::Num(Nat::Small(0)), LitObj(0)),
                    ));
                    changed = true;
                } else {
                    env.facts.insert(*x, UniqFact::SCALAR);
                    instrs.push(instr.clone());
                }
            }
            Instr::Vdecl(x, ty, e) => {
                match e {
                    Expr::Lit(LitVal::Num(Nat::Small(n)), _) => {
                        env.facts.insert(*x, UniqFact::SCALAR);
                        if *n <= 255 {
                            env.const_u8.insert(*x, *n as u8);
                        }
                    }
                    Expr::Lit(..) => {
                        env.facts.insert(*x, UniqFact::NONE);
                    }
                    Expr::Ctor(ci, args) => {
                        if !ci.is_ref() {
                            env.facts.insert(*x, UniqFact::SCALAR);
                            if ci.cidx <= 255 {
                                env.const_u8.insert(*x, ci.cidx as u8);
                            }
                        } else {
                            let f = fold_ctor_args(env, args);
                            env.facts.insert(*x, f);
                            env.non_scalar.insert(*x);
                        }
                    }
                    Expr::Reuse(slot, ci, _, args) => {
                        env.invalidate(*slot);
                        if !ci.is_ref() {
                            env.facts.insert(*x, UniqFact::SCALAR);
                        } else {
                            let f = fold_ctor_args(env, args);
                            env.facts.insert(*x, f);
                            env.non_scalar.insert(*x);
                        }
                    }
                    Expr::Reset(_, p) => {
                        env.invalidate(*p);
                        env.facts.insert(*x, UniqFact::NONE);
                    }
                    Expr::Box(bt, _) => match bt {
                        IrType::UInt8 | IrType::UInt16 | IrType::UInt32 => {
                            env.facts.insert(*x, UniqFact::SCALAR);
                        }
                        IrType::UInt64 | IrType::USize | IrType::Float | IrType::Float32 => {
                            env.facts.insert(*x, UniqFact::SHALLOW);
                            env.non_scalar.insert(*x);
                        }
                        _ => {
                            env.facts.insert(*x, UniqFact::NONE);
                        }
                    },
                    Expr::Unbox(_) | Expr::UProj(..) | Expr::SProj(..) => {
                        env.facts.insert(*x, UniqFact::SCALAR);
                    }
                    Expr::Proj(k, p) => {
                        let pf = env.get_fact(*p);
                        let fresh = env.projected_slots.entry(*p).or_default().insert(*k);
                        env.proj_of.insert(*x, (*p, *k));
                        if fresh {
                            let ff = pf.field_fact(*k);
                            if ff.is_unique() {
                                env.facts.insert(*x, ff);
                            }
                        }
                    }
                    Expr::Fap(f, args) => {
                        if args.is_empty() {
                            env.facts.insert(*x, UniqFact::NONE);
                        } else {
                            for (j, a) in args.iter().enumerate() {
                                if !is_borrowed_no_escape(f, j, env.esc, env.callee)
                                    && let Arg::Var(v) = a
                                {
                                    env.consume(*v);
                                }
                            }
                            let rf = env.ret_facts.get(f).copied().unwrap_or(UniqFact::NONE);
                            env.facts.insert(*x, rf);
                        }
                    }
                    Expr::Pap(_, args) => {
                        for a in args {
                            if let Arg::Var(v) = a {
                                env.invalidate(*v);
                            }
                        }
                        env.facts.insert(*x, UniqFact::SHALLOW);
                        env.non_scalar.insert(*x);
                    }
                    Expr::Ap(f, args) => {
                        env.invalidate(*f);
                        for a in args {
                            if let Arg::Var(v) = a {
                                env.invalidate(*v);
                            }
                        }
                        env.facts.insert(*x, UniqFact::NONE);
                    }
                    Expr::IsShared(_) => unreachable!(),
                }
                instrs.push(Instr::Vdecl(*x, ty.clone(), e.clone()));
            }
            Instr::Inc { x, n, .. } => {
                if *n == 1
                    && let Some(&(p, k)) = env.proj_of.get(x)
                    && env.get_fact(p).is_unique()
                    && !env.pending_parent_inc.contains_key(x)
                {
                    env.pending_parent_inc.insert(*x, (p, k));
                } else {
                    env.invalidate(*x);
                }
                instrs.push(instr.clone());
            }
            Instr::Dec { x, n, .. } => {
                if *n == 1 && env.get_fact(*x).is_unique() {
                    env.pending_parent_inc.retain(|_, (p, _)| *p != *x);
                }
                env.invalidate(*x);
                instrs.push(instr.clone());
            }
            Instr::Del(x) => {
                env.invalidate(*x);
                instrs.push(instr.clone());
            }
            Instr::Set(x, k, a) => {
                if let Some(slots) = env.projected_slots.get_mut(x) {
                    slots.remove(k);
                }
                let mut stale = Vec::new();
                env.pending_parent_inc.retain(|&v, &mut (p, pk)| {
                    if p == *x && pk == *k {
                        stale.push(v);
                        false
                    } else {
                        true
                    }
                });
                for v in stale {
                    env.invalidate(v);
                }
                if let Arg::Var(v) = a {
                    env.consume(*v);
                }
                instrs.push(instr.clone());
            }
            _ => instrs.push(instr.clone()),
        }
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
                    } else if is_obj {
                        child.facts.insert(*x, UniqFact::SCALAR);
                        child.non_scalar.remove(x);
                        child.moved.remove(x);
                        if ci.cidx <= 255 {
                            child.const_u8.insert(*x, ci.cidx as u8);
                        }
                    } else if ci.cidx <= 255 {
                        child.const_u8.insert(*x, ci.cidx as u8);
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

fn fold_ctor_args(env: &mut FoldEnv<'_>, args: &[Arg]) -> UniqFact {
    let mut mask = 0u64;
    let mut common = u64::MAX;
    let mut any_obj = false;
    for (k, a) in args.iter().enumerate() {
        let af = match a {
            Arg::Var(v) => env.consume(*v),
            Arg::Erased => UniqFact::SCALAR,
        };
        if k < 64 && af.is_unique() {
            mask |= 1u64 << k;
            if af != UniqFact::SCALAR {
                common &= af.fields;
                any_obj = true;
            }
        }
    }
    UniqFact {
        shallow: true,
        fields: if any_obj { mask & common } else { mask },
    }
}

// ----- Round B: Single-use join-point threading & dead join-point pruning

fn count_jp_jumps(b: &FnBody, out: &mut HashMap<JoinPointId, usize>) {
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
    let mut counts = HashMap::new();
    count_jp_jumps(&b, &mut counts);
    let mut moved: HashMap<JoinPointId, (Vec<Param>, FnBody, bool)> = HashMap::new();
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
    counts: &HashMap<JoinPointId, usize>,
    dup_small_ctor_jps: bool,
    moved: &mut HashMap<JoinPointId, (Vec<Param>, FnBody, bool)>,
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
                Some((ps, jb, dup)) if !args.contains(&Arg::Erased) => {
                    *changed = true;
                    let jb_use = if dup {
                        alpha_rename_body(&jb, next_var, next_jp)
                    } else {
                        jb
                    };
                    let map: HashMap<VarId, Arg> = ps.iter().map(|p| p.x).zip(args).collect();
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

// ----- Round C: Scalar RC elision, Box/Unbox elimination, Inc/Dec cancellation, unique proj+inc+dec -> del

#[derive(Clone)]
struct RcCleanCtx<'a> {
    facts: HashMap<VarId, UniqFact>,
    scalars: HashSet<VarId>,
    non_persistent: HashSet<VarId>,
    known_ctors: HashMap<VarId, KnownCtor>,
    /// `boxed_var -> unboxed_src_var` for `let b := Box(t, src)` (only for heap-boxed scalars
    /// `UInt64`/`USize`/`Float`/`Float32` or small scalars).
    boxed_from: HashMap<VarId, (IrType, VarId)>,
    ret_facts: &'a HashMap<Name, UniqFact>,
    esc: &'a EscapeSummary,
    callee: &'a dyn Fn(&Name) -> Option<Arc<Decl>>,
}

impl<'a> RcCleanCtx<'a> {
    fn new(
        params: &[Param],
        param_facts: Option<&[UniqFact]>,
        ret_facts: &'a HashMap<Name, UniqFact>,
        esc: &'a EscapeSummary,
        callee: &'a dyn Fn(&Name) -> Option<Arc<Decl>>,
    ) -> Self {
        let mut facts = HashMap::new();
        let mut non_persistent = HashSet::new();
        if let Some(pfs) = param_facts {
            for (p, pf) in params.iter().zip(pfs) {
                if pf.is_unique() {
                    facts.insert(p.x, *pf);
                    non_persistent.insert(p.x);
                }
            }
        }
        Self {
            facts,
            scalars: HashSet::new(),
            non_persistent,
            known_ctors: HashMap::new(),
            boxed_from: HashMap::new(),
            ret_facts,
            esc,
            callee,
        }
    }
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

fn clean_rc_body(b: FnBody, ctx: &mut RcCleanCtx<'_>, ann: &mut RcOptAnnotations) -> FnBody {
    let mut out: Vec<Instr> = Vec::with_capacity(b.instrs.len());
    // Pending `inc[1]` instructions emitted into `out`: `var -> (out_index, parent_obj, field_idx)`.
    // Valid ONLY while nothing between `inc` and `dec parent` could observe `var`'s refcount!
    let mut pending_proj_inc: HashMap<VarId, (usize, VarId, u32)> = HashMap::new();
    let mut unbox_subst: HashMap<VarId, Arg> = HashMap::new();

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
                for p in &ps {
                    jctx.facts.remove(&p.x);
                    jctx.scalars.remove(&p.x);
                    jctx.non_persistent.remove(&p.x);
                    jctx.known_ctors.remove(&p.x);
                }
                let jb = if unbox_subst.is_empty() {
                    jb
                } else {
                    subst_vars(&jb, &unbox_subst)
                };
                let jb2 = clean_rc_body(jb, &mut jctx, ann);
                out.push(Instr::Jdecl(j, ps, jb2));
            }
            Instr::Inc {
                x,
                n,
                check,
                persistent,
            } => {
                // 1. Known tagged scalar: `inc` is a no-op!
                if ctx.scalars.contains(&x) || n == 0 {
                    continue;
                }
                // 2. Check if `x` is a projected object field of a known unique constructor.
                let proj_parent = ctx.known_ctors.iter().find_map(|(&p, kc)| {
                    if ctx.facts.get(&p).is_some_and(|f| f.is_unique()) {
                        kc.proj_vars
                            .iter()
                            .find_map(|(&k, &fv)| (fv == x).then_some((p, k)))
                    } else {
                        None
                    }
                });
                let idx = out.len();
                out.push(Instr::Inc {
                    x,
                    n,
                    check: check && !ctx.non_persistent.contains(&x),
                    persistent,
                });
                if n == 1
                    && let Some((p, k)) = proj_parent
                {
                    pending_proj_inc.entry(x).or_insert((idx, p, k));
                } else {
                    // Explicit non-cancelled `inc` destroys uniqueness of `x`.
                    ctx.facts.remove(&x);
                }
            }
            Instr::Dec {
                x,
                n,
                check,
                persistent,
            } => {
                // 1. Known tagged scalar: `dec` is a no-op!
                if ctx.scalars.contains(&x) || n == 0 {
                    continue;
                }
                // 2. Adjacent `inc[k] x; dec[m] x` cancellation!
                if let Some(Instr::Inc { x: ix, n: in_n, .. }) = out.last_mut()
                    && *ix == x
                {
                    let cancel = (*in_n).min(n);
                    *in_n -= cancel;
                    let rem = n - cancel;
                    if *in_n == 0 {
                        out.pop();
                        pending_proj_inc.retain(|_, (idx, _, _)| *idx < out.len());
                    }
                    if rem == 0 {
                        continue;
                    }
                    out.push(Instr::Dec {
                        x,
                        n: rem,
                        check: check && !ctx.non_persistent.contains(&x),
                        persistent,
                    });
                    continue;
                }
                // 3. Unique constructor `proj[k] x; inc f_k; ...; dec[1] x` fusion!
                if n == 1
                    && ctx.facts.get(&x).is_some_and(|f| f.is_unique())
                    && let Some(kc) = ctx.known_ctors.get(&x).cloned()
                {
                    let mut cancelled_slots: HashSet<u32> = HashSet::new();
                    let mut inc_indices_to_nop: Vec<usize> = Vec::new();
                    pending_proj_inc.retain(|_, (idx, p, k)| {
                        if *p == x && *k < kc.info.size && cancelled_slots.insert(*k) {
                            inc_indices_to_nop.push(*idx);
                            false
                        } else {
                            true
                        }
                    });
                    if !cancelled_slots.is_empty() && cancelled_slots.len() as u32 == kc.info.size {
                        // ALL object fields of `x` had their `inc` cancelled against `dec x`!
                        // Mark those `inc` slots as `n = 0` (filtered below) and emit `Del(x)`!
                        for idx in inc_indices_to_nop {
                            if let Instr::Inc { n: in_n, .. } = &mut out[idx] {
                                *in_n = 0;
                            }
                        }
                        out.push(Instr::Del(x));
                        ctx.facts.remove(&x);
                        ctx.known_ctors.remove(&x);
                        continue;
                    }
                }
                // Any remaining `dec` kills `x`.
                pending_proj_inc.retain(|&v, (_, p, _)| v != x && *p != x);
                if ctx.non_persistent.contains(&x) {
                    ann.non_persistent.insert(x);
                }
                out.push(Instr::Dec {
                    x,
                    n,
                    check: check && !ctx.non_persistent.contains(&x),
                    persistent,
                });
                ctx.facts.remove(&x);
                ctx.known_ctors.remove(&x);
            }
            Instr::Del(x) => {
                pending_proj_inc.retain(|&v, (_, p, _)| v != x && *p != x);
                out.push(Instr::Del(x));
                ctx.facts.remove(&x);
                ctx.known_ctors.remove(&x);
            }
            Instr::Vdecl(x, ty, e) => {
                // Any call or escaping instruction invalidates `pending_proj_inc` for affected vars
                // so we never cancel across an instruction that could inspect `rc`!
                match &e {
                    Expr::Fap(..) | Expr::Ap(..) | Expr::IsShared(..) | Expr::Reset(..) => {
                        pending_proj_inc.clear();
                    }
                    _ => {}
                }
                match &e {
                    Expr::Lit(LitVal::Num(Nat::Small(_)), _) => {
                        ctx.scalars.insert(x);
                        ctx.facts.insert(x, UniqFact::SCALAR);
                    }
                    Expr::Ctor(ci, args) => {
                        if !ci.is_ref() {
                            ctx.scalars.insert(x);
                            ctx.facts.insert(x, UniqFact::SCALAR);
                        } else {
                            let mut mask = 0u64;
                            let mut common = u64::MAX;
                            let mut any_obj = false;
                            for (k, a) in args.iter().enumerate() {
                                let af = match a {
                                    Arg::Var(v) => {
                                        ctx.facts.get(v).copied().unwrap_or(UniqFact::NONE)
                                    }
                                    Arg::Erased => UniqFact::SCALAR,
                                };
                                if k < 64 && af.is_unique() {
                                    mask |= 1u64 << k;
                                    if af != UniqFact::SCALAR {
                                        common &= af.fields;
                                        any_obj = true;
                                    }
                                }
                            }
                            ctx.facts.insert(
                                x,
                                UniqFact {
                                    shallow: true,
                                    fields: if any_obj { mask & common } else { mask },
                                },
                            );
                            ctx.non_persistent.insert(x);
                            let mut proj_vars = HashMap::new();
                            for (k, a) in args.iter().enumerate() {
                                if let Arg::Var(v) = a {
                                    proj_vars.insert(k as u32, *v);
                                }
                            }
                            ctx.known_ctors.insert(
                                x,
                                KnownCtor {
                                    info: ci.clone(),
                                    proj_vars,
                                    sproj_vars: HashMap::new(),
                                },
                            );
                        }
                    }
                    Expr::Reset(_, p) => {
                        if ctx.facts.get(p).is_some_and(|f| f.is_unique())
                            && ctx.non_persistent.contains(p)
                        {
                            ann.branchless_resets.insert(x);
                        }
                        ctx.facts.remove(p);
                    }
                    Expr::Reuse(slot, ci, _, args) => {
                        if ctx.facts.get(slot).is_some_and(|f| f.is_unique())
                            && ctx.non_persistent.contains(slot)
                        {
                            ann.branchless_reuses.insert(x);
                        }
                        ctx.facts.remove(slot);
                        if ci.is_ref() {
                            ctx.facts.insert(x, UniqFact::SHALLOW);
                            ctx.non_persistent.insert(x);
                            let mut proj_vars = HashMap::new();
                            for (k, a) in args.iter().enumerate() {
                                if let Arg::Var(v) = a {
                                    proj_vars.insert(k as u32, *v);
                                }
                            }
                            ctx.known_ctors.insert(
                                x,
                                KnownCtor {
                                    info: ci.clone(),
                                    proj_vars,
                                    sproj_vars: HashMap::new(),
                                },
                            );
                        } else {
                            ctx.scalars.insert(x);
                        }
                    }
                    Expr::Box(bt, src) => {
                        ctx.boxed_from.insert(x, (bt.clone(), *src));
                        match bt {
                            IrType::UInt8 | IrType::UInt16 | IrType::UInt32 => {
                                ctx.scalars.insert(x);
                                ctx.facts.insert(x, UniqFact::SCALAR);
                            }
                            IrType::UInt64 | IrType::USize | IrType::Float | IrType::Float32 => {
                                ctx.facts.insert(x, UniqFact::SHALLOW);
                                ctx.non_persistent.insert(x);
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
                            }
                            _ => {}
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
                    Expr::Proj(k, p) => {
                        if let Some(kc) = ctx.known_ctors.get_mut(p) {
                            kc.proj_vars.insert(*k, x);
                        }
                        if let Some(pf) = ctx.facts.get(p).copied() {
                            let ff = pf.field_fact(*k);
                            if ff.is_unique() {
                                ctx.facts.insert(x, ff);
                            }
                        }
                    }
                    Expr::SProj(n, off, p) => {
                        if let Some(kc) = ctx.known_ctors.get_mut(p) {
                            kc.sproj_vars.insert((*n, *off), x);
                        }
                    }
                    Expr::Fap(f, args) if !args.is_empty() => {
                        for (j, a) in args.iter().enumerate() {
                            if !is_borrowed_no_escape(f, j, ctx.esc, ctx.callee)
                                && let Arg::Var(v) = a
                            {
                                ctx.facts.remove(v);
                            }
                        }
                        if let Some(&rf) = ctx.ret_facts.get(f)
                            && rf.is_unique()
                        {
                            ctx.facts.insert(x, rf);
                        }
                    }
                    _ => {}
                }
                out.push(Instr::Vdecl(x, ty, e));
            }
            Instr::Set(x, k, a) => {
                // Overwriting `x[k]` invalidates any pending `inc(proj[k] x)` so a subsequent
                // `dec x` cannot cancel that `inc` or skip releasing the newly stored `a`!
                pending_proj_inc.retain(|_, (_, parent, pk)| !(*parent == x && *pk == k));
                if let Some(kc) = ctx.known_ctors.get_mut(&x) {
                    if let Arg::Var(v) = a {
                        kc.proj_vars.insert(k, v);
                    } else {
                        kc.proj_vars.remove(&k);
                    }
                }
                out.push(Instr::Set(x, k, a));
            }
            Instr::SetTag(x, c) => {
                if let Some(kc) = ctx.known_ctors.get_mut(&x) {
                    kc.info.cidx = c;
                }
                out.push(Instr::SetTag(x, c));
            }
            Instr::SSet(x, n, off, y, ty) => {
                // Skip redundant `sset` if `x` already holds `y` at `(n, off)`!
                if ctx
                    .known_ctors
                    .get(&x)
                    .and_then(|kc| kc.sproj_vars.get(&(n, off)))
                    == Some(&y)
                {
                    continue;
                }
                if let Some(kc) = ctx.known_ctors.get_mut(&x) {
                    kc.sproj_vars.insert((n, off), y);
                }
                out.push(Instr::SSet(x, n, off, y, ty));
            }
            other => out.push(other),
        }
    }

    // Filter out cancelled `Inc { n: 0 }` placeholders.
    out.retain(|i| !matches!(i, Instr::Inc { n: 0, .. }));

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
                        && ci.is_ref()
                    {
                        child.non_persistent.insert(x);
                        child.known_ctors.entry(x).or_insert_with(|| KnownCtor {
                            info: ci.clone(),
                            proj_vars: HashMap::new(),
                            sproj_vars: HashMap::new(),
                        });
                    }
                    match a {
                        Alt::Ctor(c, ab) => Alt::Ctor(c, clean_rc_body(ab, &mut child, ann)),
                        Alt::Default(ab) => Alt::Default(clean_rc_body(ab, &mut child, ann)),
                    }
                })
                .collect();
            Terminal::Case { tid, x, x_ty, alts }
        }
        t => t,
    };

    FnBody { instrs: out, term }
}

// ----- Round D: Same-layout `del slot; ...; Ctor` -> branchless in-place `Reuse` fusion!

#[derive(Clone)]
struct DelReuseCtx<'a> {
    facts: HashMap<VarId, UniqFact>,
    non_scalar: HashSet<VarId>,
    known_ctors: HashMap<VarId, KnownCtor>,
    ret_facts: &'a HashMap<Name, UniqFact>,
    esc: &'a EscapeSummary,
    callee: &'a dyn Fn(&Name) -> Option<Arc<Decl>>,
}

impl<'a> DelReuseCtx<'a> {
    fn new(
        params: &[Param],
        param_facts: Option<&[UniqFact]>,
        ret_facts: &'a HashMap<Name, UniqFact>,
        esc: &'a EscapeSummary,
        callee: &'a dyn Fn(&Name) -> Option<Arc<Decl>>,
    ) -> Self {
        let mut facts = HashMap::new();
        if let Some(pfs) = param_facts {
            for (p, pf) in params.iter().zip(pfs) {
                if pf.is_unique() {
                    facts.insert(p.x, *pf);
                }
            }
        }
        Self {
            facts,
            non_scalar: HashSet::new(),
            known_ctors: HashMap::new(),
            ret_facts,
            esc,
            callee,
        }
    }
}

/// Checks whether two constructors have identical heap allocation layout (`size`, `usize`, `ssize`),
/// so an exclusively owned dead shell of `a` can be reused in place for `b` (updating `tag` only if
/// `a.cidx != b.cidx`).
fn same_layout(a: &CtorInfo, b: &CtorInfo) -> bool {
    a.is_ref() && a.size == b.size && a.usize == b.usize && a.ssize == b.ssize
}

/// Attempts to replace a `Del(slot)` (where `slot` is a proven-unique, non-scalar dead constructor
/// with layout `kc`) by reusing `slot` at a matching `Ctor` along every exit path of `rest` (or
/// re-inserting `Del(slot)` on any exit path that does not allocate a matching `Ctor`).
///
/// Only succeeds if AT LEAST ONE `Ctor` is actually reused and `slot` is never referenced in `rest`
/// and no `Jmp` escapes `slot` un-freed (if a path jumps to an outer join point before reusing
/// `slot`, we emit `Del(slot)` right before that `Jmp`!).
fn try_reuse_in_rest(
    rest: &FnBody,
    slot: VarId,
    kc: &KnownCtor,
    ann: &mut RcOptAnnotations,
) -> Option<FnBody> {
    if var_mentioned(rest, slot) {
        return None;
    }
    let mut reused = 0usize;
    let mut new_ann = ann.clone();
    let rewritten = rewrite_rest_with_slot(rest, slot, kc, &mut reused, &mut new_ann);
    if reused > 0 {
        *ann = new_ann;
        Some(rewritten)
    } else {
        None
    }
}

fn rewrite_rest_with_slot(
    b: &FnBody,
    slot: VarId,
    kc: &KnownCtor,
    reused: &mut usize,
    ann: &mut RcOptAnnotations,
) -> FnBody {
    let mut out = Vec::with_capacity(b.instrs.len() + 1);
    let mut consumed = false;
    let mut reused_var: Option<VarId> = None;

    for i in &b.instrs {
        if !consumed
            && let Instr::Vdecl(x, ty, Expr::Ctor(ci, args)) = i
            && same_layout(&kc.info, ci)
        {
            consumed = true;
            *reused += 1;
            reused_var = Some(*x);
            let upd = kc.info.cidx != ci.cidx;
            // Compute bitmask of object fields `k` whose `args[k]` is the EXACT same projected
            // variable `kc.proj_vars[k]` that `slot[k]` ALREADY holds!
            let mut skip_mask = 0u64;
            for (k, a) in args.iter().enumerate() {
                if k < 64
                    && let Arg::Var(v) = a
                    && kc.proj_vars.get(&(k as u32)) == Some(v)
                {
                    skip_mask |= 1u64 << k;
                }
            }
            ann.branchless_reuses.insert(*x);
            if skip_mask != 0 {
                ann.reuse_skip_fields.insert(*x, skip_mask);
            }
            out.push(Instr::Vdecl(
                *x,
                ty.clone(),
                Expr::Reuse(slot, ci.clone(), upd, args.clone()),
            ));
            continue;
        }
        // Skip redundant `SSet(reused_var, n, off, y, _)` when `slot` ALREADY holds `y` at
        // `(n, off)`!
        if let Some(rv) = reused_var
            && let Instr::SSet(target, n, off, y, _) = i
            && *target == rv
            && kc.sproj_vars.get(&(*n, *off)) == Some(y)
        {
            continue;
        }
        // Note: if `Jdecl` appears while `slot` is still unconsumed, don't sink `slot` into `Jdecl`
        // (multiple jumps might target `Jdecl`); keep `slot` live for the continuation.
        out.push(i.clone());
    }

    if consumed {
        return FnBody {
            instrs: out,
            term: b.term.clone(),
        };
    }

    match &b.term {
        Terminal::Case { tid, x, x_ty, alts } => {
            let new_alts = alts
                .iter()
                .map(|a| match a {
                    Alt::Ctor(c, ab) => {
                        Alt::Ctor(c.clone(), rewrite_rest_with_slot(ab, slot, kc, reused, ann))
                    }
                    Alt::Default(ab) => {
                        Alt::Default(rewrite_rest_with_slot(ab, slot, kc, reused, ann))
                    }
                })
                .collect();
            FnBody {
                instrs: out,
                term: Terminal::Case {
                    tid: tid.clone(),
                    x: *x,
                    x_ty: x_ty.clone(),
                    alts: new_alts,
                },
            }
        }
        Terminal::Unreachable => FnBody {
            instrs: out,
            term: Terminal::Unreachable,
        },
        // Any exit (`Ret` or `Jmp`) that never reused `slot` MUST free `slot` so there is zero
        // memory leak!
        t @ (Terminal::Ret(_) | Terminal::Jmp(..)) => {
            out.push(Instr::Del(slot));
            FnBody {
                instrs: out,
                term: t.clone(),
            }
        }
    }
}

fn fuse_del_to_reuse(b: FnBody, ctx: &mut DelReuseCtx<'_>, ann: &mut RcOptAnnotations) -> FnBody {
    let mut out = Vec::with_capacity(b.instrs.len());
    let mut it = b.instrs.into_iter();
    while let Some(i) = it.next() {
        match i {
            Instr::Del(slot) => {
                if ctx.facts.get(&slot).is_some_and(|f| f.is_unique())
                    && ctx.non_scalar.contains(&slot)
                    && let Some(kc) = ctx.known_ctors.get(&slot).cloned()
                {
                    let rest = FnBody {
                        instrs: it.as_slice().to_vec(),
                        term: b.term.clone(),
                    };
                    if let Some(rewritten) = try_reuse_in_rest(&rest, slot, &kc, ann) {
                        ctx.facts.remove(&slot);
                        ctx.known_ctors.remove(&slot);
                        let rest2 = fuse_del_to_reuse(rewritten, ctx, ann);
                        out.extend(rest2.instrs);
                        return FnBody {
                            instrs: out,
                            term: rest2.term,
                        };
                    }
                }
                ctx.facts.remove(&slot);
                ctx.known_ctors.remove(&slot);
                out.push(Instr::Del(slot));
            }
            Instr::Jdecl(j, ps, jb) => {
                let mut jctx = ctx.clone();
                for p in &ps {
                    jctx.facts.remove(&p.x);
                    jctx.non_scalar.remove(&p.x);
                    jctx.known_ctors.remove(&p.x);
                }
                out.push(Instr::Jdecl(j, ps, fuse_del_to_reuse(jb, &mut jctx, ann)));
            }
            Instr::Vdecl(x, ty, e) => {
                match &e {
                    Expr::Ctor(ci, args) if ci.is_ref() => {
                        ctx.facts.insert(x, UniqFact::SHALLOW);
                        ctx.non_scalar.insert(x);
                        let mut proj_vars = HashMap::new();
                        for (k, a) in args.iter().enumerate() {
                            if let Arg::Var(v) = a {
                                proj_vars.insert(k as u32, *v);
                            }
                        }
                        ctx.known_ctors.insert(
                            x,
                            KnownCtor {
                                info: ci.clone(),
                                proj_vars,
                                sproj_vars: HashMap::new(),
                            },
                        );
                    }
                    Expr::Reuse(slot, ci, _, args) if ci.is_ref() => {
                        ctx.facts.remove(slot);
                        ctx.facts.insert(x, UniqFact::SHALLOW);
                        ctx.non_scalar.insert(x);
                        let mut proj_vars = HashMap::new();
                        for (k, a) in args.iter().enumerate() {
                            if let Arg::Var(v) = a {
                                proj_vars.insert(k as u32, *v);
                            }
                        }
                        ctx.known_ctors.insert(
                            x,
                            KnownCtor {
                                info: ci.clone(),
                                proj_vars,
                                sproj_vars: HashMap::new(),
                            },
                        );
                    }
                    Expr::Proj(k, p) => {
                        if let Some(kc) = ctx.known_ctors.get_mut(p) {
                            kc.proj_vars.insert(*k, x);
                        }
                        if let Some(pf) = ctx.facts.get(p).copied() {
                            let ff = pf.field_fact(*k);
                            if ff.is_unique() {
                                ctx.facts.insert(x, ff);
                            }
                        }
                    }
                    Expr::SProj(n, off, p) => {
                        if let Some(kc) = ctx.known_ctors.get_mut(p) {
                            kc.sproj_vars.insert((*n, *off), x);
                        }
                    }
                    Expr::Fap(f, args) if !args.is_empty() => {
                        for (j, a) in args.iter().enumerate() {
                            if !is_borrowed_no_escape(f, j, ctx.esc, ctx.callee)
                                && let Arg::Var(v) = a
                            {
                                ctx.facts.remove(v);
                            }
                        }
                        if let Some(&rf) = ctx.ret_facts.get(f)
                            && rf.is_unique()
                        {
                            ctx.facts.insert(x, rf);
                        }
                    }
                    _ => {}
                }
                out.push(Instr::Vdecl(x, ty, e));
            }
            Instr::Set(x, k, a) => {
                if let Some(kc) = ctx.known_ctors.get_mut(&x) {
                    kc.proj_vars.remove(&k);
                }
                out.push(Instr::Set(x, k, a));
            }
            Instr::SSet(x, n, off, y, ty) => {
                if let Some(kc) = ctx.known_ctors.get_mut(&x) {
                    kc.sproj_vars.remove(&(n, off));
                }
                out.push(Instr::SSet(x, n, off, y, ty));
            }
            Instr::SetTag(x, c) => {
                if let Some(kc) = ctx.known_ctors.get_mut(&x) {
                    kc.info.cidx = c;
                }
                out.push(Instr::SetTag(x, c));
            }
            Instr::Inc { x, .. } => {
                ctx.facts.remove(&x);
                out.push(i);
            }
            Instr::Dec { x, .. } => {
                ctx.facts.remove(&x);
                ctx.known_ctors.remove(&x);
                out.push(i);
            }
            other => out.push(other),
        }
    }

    let term = match b.term {
        Terminal::Case { tid, x, x_ty, alts } => {
            let is_obj = x_ty.is_obj();
            let alts = alts
                .into_iter()
                .map(|a| {
                    let mut child = ctx.clone();
                    if let Alt::Ctor(ci, _) = &a
                        && is_obj
                        && ci.is_ref()
                    {
                        child.non_scalar.insert(x);
                        child.known_ctors.entry(x).or_insert_with(|| KnownCtor {
                            info: ci.clone(),
                            proj_vars: HashMap::new(),
                            sproj_vars: HashMap::new(),
                        });
                    }
                    match a {
                        Alt::Ctor(c, ab) => Alt::Ctor(c, fuse_del_to_reuse(ab, &mut child, ann)),
                        Alt::Default(ab) => Alt::Default(fuse_del_to_reuse(ab, &mut child, ann)),
                    }
                })
                .collect();
            Terminal::Case { tid, x, x_ty, alts }
        }
        t => t,
    };

    FnBody { instrs: out, term }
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

/// Removes dead pure `Vdecl`s (literals, projections, `IsShared`) whose result is never used.
fn elim_dead_pure(b: FnBody) -> FnBody {
    let mut stats = HashMap::new();
    count_var_uses(&b, &mut stats);
    elim_dead_pure_go(b, &stats)
}

fn elim_dead_pure_go(b: FnBody, stats: &HashMap<VarId, VarUseStats>) -> FnBody {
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
            ) if !stats.contains_key(&x) => {}
            Instr::Jdecl(j, ps, jb) => {
                instrs.push(Instr::Jdecl(j, ps, elim_dead_pure_go(jb, stats)));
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
                    Alt::Ctor(c, ab) => Alt::Ctor(c, elim_dead_pure_go(ab, stats)),
                    Alt::Default(ab) => Alt::Default(elim_dead_pure_go(ab, stats)),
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
            meta: HashSet::new(),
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

    /// Static uniqueness + `isShared` folding + `del -> reuse` fusion:
    /// given a recursive tree updater whose root starts from `.leaf` (scalar), the pass clones
    /// `<f>._slean_uniq`, folds `isShared` -> `0`, eliminates the shared branch, and turns
    /// `del slot; ctor[same layout]` into a branchless `Reuse` skipping the unchanged field!
    #[test]
    fn unique_tree_folds_is_shared_and_fuses_del_to_branchless_reuse() {
        let leaf = CtorInfo {
            name: Name::from_dotted("T.leaf"),
            cidx: 0,
            size: 0,
            usize: 0,
            ssize: 0,
        };
        let node = CtorInfo {
            name: Name::from_dotted("T.node"),
            cidx: 1,
            size: 2,
            usize: 0,
            ssize: 0,
        };
        let bool_f = CtorInfo {
            name: Name::from_dotted("Bool.false"),
            cidx: 0,
            size: 0,
            usize: 0,
            ssize: 0,
        };
        let bool_t = CtorInfo {
            name: Name::from_dotted("Bool.true"),
            cidx: 1,
            size: 0,
            usize: 0,
            ssize: 0,
        };
        let obj_p = |x, borrow| Param {
            x,
            borrow,
            ty: IrType::Object,
        };

        // `T.bump (t : T) : T` — mirrors Lean's `ExpandResetReuse` output on `RBMap.ins`:
        //   case t of
        //     leaf => ctor node leaf leaf
        //     node =>
        //       l := proj[0] t; r := proj[1] t;
        //       block_1 (slot, sh) := del slot; r' := T.bump r; ctor node l r'
        //       sh := isShared t;
        //       case sh of false => jmp block_1 t sh | true => inc l; inc r; dec t; jmp block_1 ◾ sh
        let bump = mk_fdecl(
            "T.bump",
            vec![obj_p(1, false)],
            IrType::Object,
            FnBody {
                instrs: vec![],
                term: Terminal::Case {
                    tid: Name::from_dotted("T"),
                    x: 1,
                    x_ty: IrType::TObject,
                    alts: vec![
                        Alt::Ctor(
                            leaf.clone(),
                            FnBody {
                                instrs: vec![Instr::Vdecl(
                                    2,
                                    IrType::Object,
                                    Expr::Ctor(node.clone(), vec![Arg::Var(1), Arg::Var(1)]),
                                )],
                                term: Terminal::Ret(Arg::Var(2)),
                            },
                        ),
                        Alt::Ctor(
                            node.clone(),
                            FnBody {
                                instrs: vec![
                                    Instr::Vdecl(3, IrType::TObject, Expr::Proj(0, 1)),
                                    Instr::Vdecl(4, IrType::TObject, Expr::Proj(1, 1)),
                                    Instr::Jdecl(
                                        1,
                                        vec![
                                            obj_p(5, false),
                                            Param {
                                                x: 6,
                                                borrow: false,
                                                ty: IrType::UInt8,
                                            },
                                        ],
                                        FnBody {
                                            instrs: vec![
                                                Instr::Del(5),
                                                Instr::Vdecl(
                                                    7,
                                                    IrType::TObject,
                                                    Expr::Fap(
                                                        Name::from_dotted("T.bump"),
                                                        vec![Arg::Var(4)],
                                                    ),
                                                ),
                                                Instr::Vdecl(
                                                    8,
                                                    IrType::Object,
                                                    Expr::Ctor(
                                                        node.clone(),
                                                        vec![Arg::Var(3), Arg::Var(7)],
                                                    ),
                                                ),
                                            ],
                                            term: Terminal::Ret(Arg::Var(8)),
                                        },
                                    ),
                                    Instr::Vdecl(9, IrType::UInt8, Expr::IsShared(1)),
                                ],
                                term: Terminal::Case {
                                    tid: Name::from_dotted("Bool"),
                                    x: 9,
                                    x_ty: IrType::UInt8,
                                    alts: vec![
                                        Alt::Ctor(
                                            bool_f,
                                            FnBody {
                                                instrs: vec![],
                                                term: Terminal::Jmp(
                                                    1,
                                                    vec![Arg::Var(1), Arg::Var(9)],
                                                ),
                                            },
                                        ),
                                        Alt::Ctor(
                                            bool_t,
                                            FnBody {
                                                instrs: vec![
                                                    Instr::Inc {
                                                        x: 3,
                                                        n: 1,
                                                        check: true,
                                                        persistent: false,
                                                    },
                                                    Instr::Inc {
                                                        x: 4,
                                                        n: 1,
                                                        check: true,
                                                        persistent: false,
                                                    },
                                                    Instr::Dec {
                                                        x: 1,
                                                        n: 1,
                                                        check: false,
                                                        persistent: false,
                                                    },
                                                ],
                                                term: Terminal::Jmp(
                                                    1,
                                                    vec![Arg::Erased, Arg::Var(9)],
                                                ),
                                            },
                                        ),
                                    ],
                                },
                            },
                        ),
                    ],
                },
            },
        );

        // `T.run := let l := leaf; T.bump l`
        let run = mk_fdecl(
            "T.run",
            vec![Param {
                x: 1,
                borrow: false,
                ty: IrType::UInt32,
            }],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(2, IrType::Tagged, Expr::Ctor(leaf, vec![])),
                    Instr::Vdecl(
                        3,
                        IrType::Object,
                        Expr::Fap(Name::from_dotted("T.bump"), vec![Arg::Var(2)]),
                    ),
                ],
                term: Terminal::Ret(Arg::Var(3)),
            },
        );

        let funcs = vec![bump, run];
        let map: HashMap<Name, Arc<Decl>> = funcs
            .iter()
            .map(|d| (d.name().clone(), d.clone()))
            .collect();
        let lookup = |n: &Name| map.get(n).cloned();
        let esc = escape::analyze(&funcs, &lookup);

        let plan = specialize_unique_module(&funcs, &esc, &lookup);
        assert_eq!(plan.clones.len(), 1, "should clone T.bump._slean_uniq");
        let clone = &plan.clones[0];
        let cname = clone.name();
        assert_eq!(cname.to_string(), "T.bump._slean_uniq");

        // `T.run` must be redirected to call `T.bump._slean_uniq`.
        let run_rw = plan
            .rewritten
            .get(&Name::from_dotted("T.run"))
            .expect("T.run redirected");
        let Decl::Fdecl { body: run_body, .. } = run_rw else {
            unreachable!()
        };
        assert!(
            matches!(&run_body.instrs[1], Instr::Vdecl(_, _, Expr::Fap(f, _)) if f == cname),
            "T.run should call T.bump._slean_uniq"
        );

        // Optimize the clone: `isShared` must vanish, `del` must fuse into a branchless `Reuse`,
        // and field 0 (`x_3`, unchanged!) must be marked skippable!
        let (opt_clone, ann) = optimize_rc(
            clone,
            plan.param_facts.get(cname).map(Vec::as_slice),
            &plan.ret_facts,
            &esc,
            &lookup,
        );
        let Decl::Fdecl { body, .. } = &opt_clone else {
            unreachable!()
        };
        // Check that `isShared`, `Inc`, `Dec`, and `Del` are ALL gone in the node branch!
        let Terminal::Case { alts, .. } = &body.term else {
            panic!("expected outer Case");
        };
        let node_body = alts[1].body();
        assert!(
            !node_body.instrs.iter().any(|i| matches!(
                i,
                Instr::Vdecl(_, _, Expr::IsShared(_))
                    | Instr::Inc { .. }
                    | Instr::Dec { .. }
                    | Instr::Del(_)
            )),
            "expected zero isShared/inc/dec/del in optimized unique node arm, got: {node_body:?}"
        );
        let reuse_var = node_body.instrs.iter().find_map(|i| match i {
            Instr::Vdecl(v, _, Expr::Reuse(slot, _, upd, _)) if *slot == 1 && !*upd => Some(*v),
            _ => None,
        });
        let rv = reuse_var.expect("expected in-place Reuse of slot 1");
        assert!(
            ann.branchless_reuses.contains(&rv),
            "Reuse must be branchless"
        );
        assert_eq!(
            ann.reuse_skip_fields.get(&rv).copied().unwrap_or(0) & 1,
            1,
            "unchanged field 0 (left child) must be skipped!"
        );
    }

    /// Negative control: when a caller explicitly shares a tree (`inc t` before calling `T.bump t`),
    /// `T.bump` is NOT redirected to `._slean_uniq` (preserving copy-on-write safety!).
    #[test]
    fn shared_tree_is_not_specialized_as_unique() {
        let node = CtorInfo {
            name: Name::from_dotted("T.node"),
            cidx: 1,
            size: 1,
            usize: 0,
            ssize: 0,
        };
        let obj_p = |x| Param {
            x,
            borrow: false,
            ty: IrType::Object,
        };
        let bump = mk_fdecl(
            "T.bump",
            vec![obj_p(1)],
            IrType::Object,
            FnBody {
                instrs: vec![Instr::Vdecl(2, IrType::UInt8, Expr::IsShared(1))],
                term: Terminal::Ret(Arg::Var(1)),
            },
        );
        // `T.caller := let t := ctor node ◾; inc t; let r := T.bump t; dec t; ret r`
        let caller = mk_fdecl(
            "T.caller",
            vec![obj_p(1)],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(2, IrType::Object, Expr::Ctor(node, vec![Arg::Var(1)])),
                    Instr::Inc {
                        x: 2,
                        n: 1,
                        check: false,
                        persistent: false,
                    },
                    Instr::Vdecl(
                        3,
                        IrType::Object,
                        Expr::Fap(Name::from_dotted("T.bump"), vec![Arg::Var(2)]),
                    ),
                    Instr::Dec {
                        x: 2,
                        n: 1,
                        check: false,
                        persistent: false,
                    },
                ],
                term: Terminal::Ret(Arg::Var(3)),
            },
        );
        let funcs = vec![bump, caller];
        let map: HashMap<Name, Arc<Decl>> = funcs
            .iter()
            .map(|d| (d.name().clone(), d.clone()))
            .collect();
        let lookup = |n: &Name| map.get(n).cloned();
        let esc = escape::analyze(&funcs, &lookup);
        let plan = specialize_unique_module(&funcs, &esc, &lookup);
        assert!(
            plan.clones.is_empty(),
            "shared argument must NOT trigger _slean_uniq specialization!"
        );
    }

    /// Regression (MV-3):
    /// - Hole 3a: `f0 := proj[0] p; inc[1] f0; foo(f0); dec[1] p` has `m_rc(f0) == 2` at the
    ///   call site because `p` is still alive -> `foo` MUST NOT be specialized to `_slean_uniq`!
    /// - Hole 3b: `f0 := proj[0] p; inc[1] f0; set p[0] := newVal; dec[1] p` MUST NOT cancel
    ///   `inc[1] f0` or turn `dec[1] p` into `Del(p)`!
    #[test]
    fn mv3_pending_parent_inc_blocks_unique_call_and_set_invalidates_proj_inc() {
        let node = CtorInfo {
            name: Name::from_dotted("T.node"),
            cidx: 1,
            size: 1,
            usize: 0,
            ssize: 0,
        };
        let obj_p = |x| Param {
            x,
            borrow: false,
            ty: IrType::Object,
        };
        let foo = mk_fdecl(
            "T.foo",
            vec![obj_p(1)],
            IrType::Object,
            FnBody {
                instrs: vec![Instr::Vdecl(2, IrType::UInt8, Expr::IsShared(1))],
                term: Terminal::Ret(Arg::Var(1)),
            },
        );
        // Hole 3a caller: builds unique `p = node(c)` where `c = node(◾)`, projects `f0 = proj[0] p`,
        // `inc f0`, calls `T.foo(f0)` BEFORE `dec p`!
        let caller = mk_fdecl(
            "main",
            vec![],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        1,
                        IrType::Object,
                        Expr::Ctor(node.clone(), vec![Arg::Erased]),
                    ),
                    Instr::Vdecl(
                        2,
                        IrType::Object,
                        Expr::Ctor(node.clone(), vec![Arg::Var(1)]),
                    ),
                    Instr::Vdecl(3, IrType::Object, Expr::Proj(0, 2)),
                    Instr::Inc {
                        x: 3,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                    Instr::Vdecl(
                        4,
                        IrType::Object,
                        Expr::Fap(Name::from_dotted("T.foo"), vec![Arg::Var(3)]),
                    ),
                    Instr::Dec {
                        x: 2,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                ],
                term: Terminal::Ret(Arg::Var(4)),
            },
        );
        let funcs = vec![foo, caller];
        let map: HashMap<Name, Arc<Decl>> = funcs
            .iter()
            .map(|d| (d.name().clone(), d.clone()))
            .collect();
        let lookup = |n: &Name| map.get(n).cloned();
        let esc = escape::analyze(&funcs, &lookup);
        let plan = specialize_unique_module(&funcs, &esc, &lookup);
        assert!(
            plan.clones.is_empty(),
            "MV-3a: field with uncancelled pending parent inc (m_rc == 2) MUST NOT specialize callee!"
        );

        // Hole 3b: `f0 := proj[0] p; inc f0; set p[0] := newVal; dec p; ret f0`
        let set_fn = mk_fdecl(
            "T.setThenDec",
            vec![obj_p(1)],
            IrType::Object,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        2,
                        IrType::Object,
                        Expr::Ctor(node.clone(), vec![Arg::Erased]),
                    ),
                    Instr::Vdecl(
                        3,
                        IrType::Object,
                        Expr::Ctor(node.clone(), vec![Arg::Var(2)]),
                    ),
                    Instr::Vdecl(4, IrType::Object, Expr::Proj(0, 3)),
                    Instr::Inc {
                        x: 4,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                    Instr::Set(3, 0, Arg::Var(1)),
                    Instr::Dec {
                        x: 3,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                ],
                term: Terminal::Ret(Arg::Var(4)),
            },
        );
        let funcs2 = vec![set_fn.clone()];
        let map2: HashMap<Name, Arc<Decl>> = funcs2
            .iter()
            .map(|d| (d.name().clone(), d.clone()))
            .collect();
        let lookup2 = |n: &Name| map2.get(n).cloned();
        let esc2 = escape::analyze(&funcs2, &lookup2);
        let (opt_d, _) = optimize_rc(&set_fn, None, &HashMap::new(), &esc2, &lookup2);
        let Decl::Fdecl { body, .. } = opt_d else {
            panic!("expected Fdecl");
        };
        assert!(
            body.instrs
                .iter()
                .any(|i| matches!(i, Instr::Inc { x: 4, n: 1, .. })),
            "MV-3b: `inc f0` MUST survive `set p[0] := newVal; dec p`!"
        );
        assert!(
            !body.instrs.iter().any(|i| matches!(i, Instr::Del(3))),
            "MV-3b: `dec p` MUST NOT become `Del(p)` after `set p[0] := newVal`!"
        );
    }

    /// Regression (MV-4): un-audited `ExternEntry::Opaque`, `lean_thunk_get_own`, and
    /// `lean_st_ref_put` (which call `lean_mark_mt`) MUST disable single-threaded RC lowering!
    #[test]
    fn mv4_opaque_extern_thunk_and_st_ref_put_disable_single_threaded() {
        let info = ModuleInfo {
            name: Name::from_dotted("Main"),
            package: None,
            imports: vec![],
            decls: vec![Name::from_dotted("main")],
            inits: vec![],
            is_module: false,
            meta: HashSet::new(),
            uses_lean: false,
        };
        for (tag, bad_decl) in [
            (
                "opaque",
                Arc::new(Decl::Extern {
                    name: Name::from_dotted("User.customOpaque"),
                    params: vec![],
                    ty: IrType::Object,
                    ext: vec![ExternEntry::Opaque],
                }),
            ),
            (
                "thunk",
                Arc::new(Decl::Extern {
                    name: Name::from_dotted("User.thunkGet"),
                    params: vec![],
                    ty: IrType::Object,
                    ext: vec![ExternEntry::Standard(
                        Name::from_dotted("all"),
                        "lean_thunk_get_own".into(),
                    )],
                }),
            ),
            (
                "st_ref_put",
                Arc::new(Decl::Extern {
                    name: Name::from_dotted("User.refPut"),
                    params: vec![],
                    ty: IrType::Object,
                    ext: vec![ExternEntry::Standard(
                        Name::from_dotted("all"),
                        "lean_st_ref_put".into(),
                    )],
                }),
            ),
        ] {
            let main = mk_fdecl(
                "main",
                vec![],
                IrType::Object,
                FnBody {
                    instrs: vec![Instr::Vdecl(
                        1,
                        IrType::Object,
                        Expr::Fap(bad_decl.name().clone(), vec![]),
                    )],
                    term: Terminal::Ret(Arg::Var(1)),
                },
            );
            let mut map = HashMap::new();
            map.insert(main.name().clone(), main);
            map.insert(bad_decl.name().clone(), bad_decl);
            assert!(
                !is_single_threaded_exe(&info, &[], &|n| map.get(n).cloned()),
                "MV-4: `{tag}` extern must disable single-threaded RC lowering!"
            );
        }
    }
}
