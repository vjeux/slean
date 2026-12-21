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

use crate::code::{FxMap, FxSet};
use std::collections::VecDeque;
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
    pub branchless_reuses: FxSet<VarId>,
    /// For a branchless `Reuse` variable `x`, bit `k` is set if `slot[k]` already holds the exact
    /// same value `ys[k]` (so storing `ys[k]` back to `slot[k]` is a no-op).
    pub reuse_skip_fields: FxMap<VarId, u64>,
    /// `Vdecl(x, _, Expr::Reset(n, obj))` variables whose `obj` is statically proven exclusive
    /// (`rc == 1`): omit the `is_exclusive` branch and the shared fallback.
    pub branchless_resets: FxSet<VarId>,
    /// Variables statically proven to be non-persistent heap objects (`m_rc != 0`): `emit_dec`
    /// under `single_threaded` can skip the `rc == 0` persistent check.
    pub non_persistent: FxSet<VarId>,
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
// 2. Interprocedural Static Uniqueness (`UniqFact`) & `_uniq` Specialization
// -----------------------------------------------------------------------------

/// Number of distinct constructor tags tracked with per-tag recursive field bitmasks in `UniqFact`.
pub const MAX_UNIQ_TAGS: usize = 8;

/// Static uniqueness fact for an IR variable or return value, supporting both unconditional
/// uniqueness (`shallow == true`) and constructor-tag-aware uniqueness (`tag_mask` +
/// `fields_of_tag`, so persistent `._closed_*` leaf constants like `Expr.Var 1` never poison
/// uniqueness of freshly allocated internal nodes like `Expr.Add`/`Expr.Mul`!).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct UniqFact {
    /// Value is either a tagged scalar OR a heap object with `m_rc == 1` (exclusively owned) for
    /// EVERY constructor tag.
    pub shallow: bool,
    /// Bit `c` (`c < 64`) is set iff whenever this value (or any recursive descendant reached via
    /// `fields_of_tag`) is a heap object with constructor tag `c`, its `m_rc == 1`.
    pub tag_mask: u64,
    /// For constructor tag `c < MAX_UNIQ_TAGS`, bit `k` (`k < 64`) is set iff whenever this value
    /// is a heap constructor with tag `c` and `m_rc == 1`, its object field `k` recursively
    /// satisfies `UniqFact { shallow: self.tag_mask == u64::MAX, tag_mask: self.tag_mask,
    /// fields_of_tag: self.fields_of_tag }`.
    pub fields_of_tag: [u64; MAX_UNIQ_TAGS],
}

impl UniqFact {
    pub const NONE: Self = Self {
        shallow: false,
        tag_mask: 0,
        fields_of_tag: [0; MAX_UNIQ_TAGS],
    };
    /// A tagged scalar (e.g. `leaf`, `nil`, small `Nat`, `Bool`) has no heap header and no object
    /// fields, so it acts as the identity element for `meet` on unique paths.
    pub const SCALAR: Self = Self {
        shallow: true,
        tag_mask: u64::MAX,
        fields_of_tag: [u64::MAX; MAX_UNIQ_TAGS],
    };
    pub const SHALLOW: Self = Self {
        shallow: true,
        tag_mask: 0,
        fields_of_tag: [0; MAX_UNIQ_TAGS],
    };

    /// Fact for a value whose runtime constructor tag is guaranteed NOT to be any bit in
    /// `excluded_tags` (for instance, a variable scrutinized by `Alt::Default` after explicit
    /// `Alt::Ctor` arms, or a persistent `._closed_*` constant with a known `cidx`):
    /// vacuously satisfies uniqueness for every tag in `excluded_tags` and claims nothing for
    /// any other tag!
    pub fn excluded_tags(excluded_tags: u64) -> Self {
        Self::NONE.with_excluded_tags(excluded_tags)
    }

    /// Strengthens `self` with the knowledge that at runtime `lean_obj_tag(o)` cannot be any bit
    /// in `excluded_tags` (e.g. inside `Alt::Default` after explicit `Alt::Ctor` arms).
    ///
    /// Soundness (R2-2): `tag_mask` governs BOTH `o` itself AND every descendant reached through
    /// `fields_of_tag`. Adding any tag bit not already in `self.tag_mask` is only sound for `o`
    /// itself — `o`'s children may still have that tag and be persistent (`m_rc == 0`) — so if
    /// `excluded_tags` sets any new bit in `tag_mask`, every non-excluded `fields_of_tag[c]` is
    /// cleared to `0` so no child can inherit the stronger `tag_mask`!
    pub fn with_excluded_tags(mut self, excluded_tags: u64) -> Self {
        if excluded_tags == 0 {
            return self;
        }
        if (excluded_tags & !self.tag_mask) != 0 {
            for c in 0..MAX_UNIQ_TAGS {
                if (excluded_tags & (1u64 << c)) == 0 {
                    self.fields_of_tag[c] = 0;
                }
            }
        }
        self.tag_mask |= excluded_tags;
        for c in 0..MAX_UNIQ_TAGS {
            if (excluded_tags & (1u64 << c)) != 0 {
                self.fields_of_tag[c] = u64::MAX;
            }
        }
        self
    }

    /// Fact for a persistent `._closed_*` constant whose constructor tag is known to be `cidx`:
    /// it is NOT unique at `cidx` (`shallow = false`, bit `cidx` cleared), and vacuously satisfies
    /// uniqueness for all other constructor tags `c != cidx`!
    pub fn persistent_ctor(cidx: u32) -> Self {
        if cidx >= 64 {
            return Self::NONE;
        }
        Self::excluded_tags(!(1u64 << cidx))
    }

    #[inline]
    pub fn own_tag_mask(self) -> u64 {
        if self.shallow {
            u64::MAX
        } else {
            self.tag_mask
        }
    }

    pub fn meet(self, other: Self) -> Self {
        let shallow = self.shallow && other.shallow;
        let mut fields_of_tag = [0u64; MAX_UNIQ_TAGS];
        let mut any_fields = false;
        for c in 0..MAX_UNIQ_TAGS {
            fields_of_tag[c] = self.fields_of_tag[c] & other.fields_of_tag[c];
            any_fields |= fields_of_tag[c] != 0;
        }
        let tag_mask = if any_fields {
            self.tag_mask & other.tag_mask
        } else {
            self.own_tag_mask() & other.own_tag_mask()
        };
        if !shallow && tag_mask == 0 {
            return Self::NONE;
        }
        Self {
            shallow,
            tag_mask,
            fields_of_tag,
        }
    }

    /// True iff this value is unconditionally `m_rc == 1` (or a tagged scalar) for ALL tags.
    #[inline]
    pub fn is_unique(self) -> bool {
        self.shallow
    }

    /// True iff this fact carries either unconditional uniqueness OR tag-conditional uniqueness.
    #[inline]
    pub fn is_useful(self) -> bool {
        self.shallow || self.tag_mask != 0
    }

    /// True iff a caller passing a value with fact `self` soundly satisfies callee requirement `req`.
    pub fn satisfies(self, req: Self) -> bool {
        if req.shallow && !self.shallow {
            return false;
        }
        let need_child_tm = req.fields_of_tag.iter().any(|&m| m != 0);
        let ok_tm = if need_child_tm {
            (self.tag_mask & req.tag_mask) == req.tag_mask
        } else {
            (self.own_tag_mask() & req.tag_mask) == req.tag_mask
        };
        if !ok_tm {
            return false;
        }
        for c in 0..MAX_UNIQ_TAGS {
            if (self.fields_of_tag[c] & req.fields_of_tag[c]) != req.fields_of_tag[c] {
                return false;
            }
        }
        true
    }

    /// Narrows `self` inside a `Case` arm known to have heap constructor tag `cidx`: upgrades
    /// `shallow = true` iff `self` guarantees `m_rc == 1` for tag `cidx`!
    pub fn narrow_tag(self, cidx: u32) -> Self {
        if self.shallow || (cidx < 64 && (self.tag_mask & (1u64 << cidx)) != 0) {
            Self {
                shallow: true,
                tag_mask: self.tag_mask,
                fields_of_tag: self.fields_of_tag,
            }
        } else {
            Self::NONE
        }
    }

    /// Fact for `Expr::Proj(k, p)` given `p`'s fact `self` and optional statically known tag of `p`.
    pub fn field_fact(self, ctor_tag: Option<u32>, k: u32) -> Self {
        if !self.shallow || k >= 64 {
            return Self::NONE;
        }
        let bit = 1u64 << k;
        let ok = match ctor_tag {
            Some(c) if (c as usize) < MAX_UNIQ_TAGS => (self.fields_of_tag[c as usize] & bit) != 0,
            Some(_) => false,
            None => self.fields_of_tag.iter().all(|&m| (m & bit) != 0),
        };
        if ok && self.tag_mask != 0 {
            Self {
                shallow: self.tag_mask == u64::MAX,
                tag_mask: self.tag_mask,
                fields_of_tag: self.fields_of_tag,
            }
        } else {
            Self::NONE
        }
    }

    /// Computes the `UniqFact` of a freshly allocated heap `Ctor(cidx, args)` (`m_rc == 1`).
    pub fn from_ctor(cidx: u32, arg_facts: &[Self]) -> Self {
        let mut my_mask = 0u64;
        let mut tag_mask = u64::MAX;
        let mut fields_of_tag = [u64::MAX; MAX_UNIQ_TAGS];
        for (k, &af) in arg_facts.iter().enumerate() {
            if k >= 64 {
                continue;
            }
            if af == Self::SCALAR {
                my_mask |= 1u64 << k;
            } else if af.tag_mask != 0 {
                my_mask |= 1u64 << k;
                tag_mask &= af.tag_mask;
                for c in 0..MAX_UNIQ_TAGS {
                    fields_of_tag[c] &= af.fields_of_tag[c];
                }
            }
        }
        if (cidx as usize) < MAX_UNIQ_TAGS {
            fields_of_tag[cidx as usize] &= my_mask;
        } else {
            fields_of_tag = [0; MAX_UNIQ_TAGS];
        }
        Self {
            shallow: true,
            tag_mask,
            fields_of_tag,
        }
    }

    /// Updates `self` after `Instr::Set(x, k, a)` writes a value with fact `af` into field `k`.
    pub fn after_set(&mut self, ctor_tag: Option<u32>, k: u32, af: Self) {
        if k >= 64 {
            return;
        }
        // Soundness (R2-1): `fields_of_tag[c]` is a recursive invariant over BOTH `self` and all
        // tag-`c` descendants of `self`. Never `|=` a `0` bit back to `1`, because another slot of
        // `self` may still hold a tag-`c` descendant whose own slot `k` is shared! (FBIP
        // `ExpandResetReuse` restores slot `k` via per-cell `dead_slots`, without mutating
        // `fields_of_tag`.)
        if af == Self::SCALAR {
            // Scalar field preserves existing recursive invariant.
        } else if af.tag_mask != 0 {
            self.tag_mask &= af.tag_mask;
            for c in 0..MAX_UNIQ_TAGS {
                self.fields_of_tag[c] &= af.fields_of_tag[c];
            }
        } else {
            match ctor_tag {
                Some(c) if (c as usize) < MAX_UNIQ_TAGS => {
                    self.fields_of_tag[c as usize] &= !(1u64 << k);
                }
                _ => {
                    for m in &mut self.fields_of_tag {
                        *m &= !(1u64 << k);
                    }
                }
            }
        }
    }

    /// Updates field-uniqueness masks soundly when `Instr::SetTag(x, new_tag)` changes a cell's
    /// constructor tag in-place (FBIP reuse, e.g. `Tree.node` <-> `Zipper.nodeR`): both `x`'s own
    /// slots (previously governed by `old_tag`) AND any descendants of `x` that already have tag
    /// `new_tag` must satisfy the new mask, so `fields_of_tag[new_tag]` is intersected with
    /// `old_mask` (conservatively `0` if `old_tag` is unknown).
    pub fn after_set_tag(&mut self, old_tag: Option<u32>, new_tag: u32) {
        let old_mask = old_tag
            .filter(|&c| (c as usize) < MAX_UNIQ_TAGS)
            .map(|c| self.fields_of_tag[c as usize])
            .unwrap_or(0);
        if (new_tag as usize) < MAX_UNIQ_TAGS {
            self.fields_of_tag[new_tag as usize] &= old_mask;
        } else {
            self.fields_of_tag = [0; MAX_UNIQ_TAGS];
        }
    }
}

/// Inspects a 0-arity `Decl::Fdecl` (such as a persistent `._closed_*` constant) to determine its
/// static tag-aware `UniqFact`:
/// - pure scalar literal / nullary ctor / small-boxed `UInt8|16|32` -> `UniqFact::SCALAR`,
/// - persistent heap `Ctor(ci, _)` with `ci.cidx < 64` -> `UniqFact::persistent_ctor(ci.cidx)`,
/// - anything else -> `UniqFact::NONE`.
fn closed_const_fact(f: &Name, callee: &dyn Fn(&Name) -> Option<Arc<Decl>>) -> UniqFact {
    let Some(d) = callee(f) else {
        return UniqFact::NONE;
    };
    let Decl::Fdecl { params, body, .. } = &*d else {
        return UniqFact::NONE;
    };
    if !params.is_empty() {
        return UniqFact::NONE;
    }
    let Terminal::Ret(Arg::Var(rv)) = body.term else {
        return UniqFact::NONE;
    };
    for i in body.instrs.iter().rev() {
        if let Instr::Vdecl(x, _, e) = i
            && *x == rv
        {
            return match e {
                Expr::Lit(LitVal::Num(Nat::Small(_)), _) => UniqFact::SCALAR,
                Expr::Box(IrType::UInt8 | IrType::UInt16 | IrType::UInt32, _) => UniqFact::SCALAR,
                Expr::Ctor(ci, _) if !ci.is_ref() => UniqFact::SCALAR,
                Expr::Ctor(ci, _) if ci.is_ref() && ci.cidx < 64 => {
                    UniqFact::persistent_ctor(ci.cidx)
                }
                _ => UniqFact::NONE,
            };
        }
    }
    UniqFact::NONE
}

/// Output of module-level uniqueness specialization.
pub struct UniqModulePlan {
    /// Extra `Linkage::Local` `<f>._uniq` cloned declarations to declare and compile alongside the
    /// module's original functions.
    pub clones: Vec<Arc<Decl>>,
    /// Per function name (original OR clone): rewritten `Decl` (calls to `_uniq` clones redirected).
    pub rewritten: FxMap<Name, Decl>,
    /// Per function name (clone): known-unique parameter facts (`param_idx -> UniqFact`).
    pub param_facts: FxMap<Name, Vec<UniqFact>>,
    /// Per function name (original OR clone): proven return-value uniqueness fact.
    pub ret_facts: FxMap<Name, UniqFact>,
}

/// Checks whether a variable `v` is ever `Inc`'d anywhere in `b` (other than in a dead branch or
/// cancelled pattern). Used for conservative linearity checks during interprocedural analysis.
fn count_var_uses(b: &FnBody, out: &mut FxMap<VarId, VarUseStats>) {
    fn touch_arg(out: &mut FxMap<VarId, VarUseStats>, a: &Arg, owned: bool) {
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
    facts: FxMap<VarId, UniqFact>,
    /// Variables that are known non-scalar heap objects (created by `Ctor(is_ref)`, `Reuse`,
    /// `Box(U64/USize/Float/F32)`, or scrutinized as a ref `Ctor` in `Case`).
    non_scalar: FxSet<VarId>,
    /// Variables DEFINITELY known at runtime to hold an immediate tagged scalar (not a heap
    /// pointer): `Lit(Small)`, nullary `!ci.is_ref()` `Ctor`/`Reuse`, or a `Case` arm matching a
    /// nullary `!ci.is_ref()` `Ctor`. Never seeded optimistically; intersected at join points.
    known_scalar: FxSet<VarId>,
    /// Known constructor tag `cidx` for heap `Ctor`/`Reuse` variables or scrutinized `Case` arms.
    known_tags: FxMap<VarId, u32>,
    /// Known object-field count (`ci.size`) for heap `Ctor`/`Reuse` variables or scrutinized `Case` arms.
    known_sizes: FxMap<VarId, u32>,
    /// Maps `x -> p` for `x := Expr::IsShared(p)` so entering `Case x of Bool.false => ...`
    /// dynamically proves `m_rc(p) == 1` (`UniqFact::SHALLOW`).
    is_shared_of: FxMap<VarId, VarId>,
    /// Per-cell tracker for `Set(p, k, a)` overwriting all `0..known_sizes[p]` object slots of a
    /// unique cell `p` (Lean `ExpandResetReuse`). Once every slot `0..sz` is overwritten, zero old
    /// children survive in `p`, so `p`'s fact is soundly equivalent to `UniqFact::from_ctor(tag, slots)`.
    written_slots: FxMap<VarId, Vec<Option<UniqFact>>>,
    /// Bitmask of constructor tags a variable is guaranteed NOT to hold (inside `Alt::Default`).
    not_tags: FxMap<VarId, u64>,
    /// Variables known to hold constant `u8` (`0` or `1`), e.g. folded `isShared` results.
    const_u8: FxMap<VarId, u8>,
    /// `v -> (parent, field_idx)` for `v := Proj(k, parent)`.
    proj_of: FxMap<VarId, (VarId, u32)>,
    /// `parent -> set of projected field indices` (ensures slot `k` isn't projected twice).
    projected_slots: FxMap<VarId, FxSet<u32>>,
    /// Variables whose unique ownership has ALREADY been consumed (moved) on this path.
    moved: FxSet<VarId>,
    /// Variables with a pending `inc f` (from `proj[k] p`) waiting for `dec p` to cancel it.
    /// Unioned at join points (negative blocker preventing false `isShared -> 0`).
    pending_parent_inc: FxMap<VarId, (VarId, u32)>,
    /// Definite (all-paths) pending `inc f` whose parent `p` and child `f` are both live and
    /// unmoved. Intersected at join points (positive fact enabling sound `isShared f -> 1`).
    must_pending_inc: FxMap<VarId, (VarId, u32)>,
    /// Variables proven `non_scalar` that have received `Instr::Inc { x, n >= 1 }` with ZERO
    /// intervening refcount-decrementing instructions (`Dec`/`Del`/`Reset`/`Reuse`/`Fap`/`Ap`)
    /// on ALL reaching paths (intersected in `meet_uniq_env`, cleared on every `Dec`/`Del`/
    /// `Reset`/`Reuse`/`Fap`/`Ap`). Guarantees `m_rc(x) != 1`, so `Expr::IsShared(x) == 1`.
    must_shared: FxSet<VarId>,
    /// Per-cell bitmask of field slots `k` whose ownership was released by `v_unused = proj[k] p;
    /// dec v_unused` during `ExpandResetReuse` and not yet overwritten by `Set(p, k, _)`. Kept
    /// separate from the recursive `fields_of_tag` invariant so `SetTag(p, _); Set(p, k, _)`
    /// cleanly restores slot `k` without poisoning descendants, while any consumption of `p` with
    /// a still-dead slot soundly masks out those bits.
    dead_slots: FxMap<VarId, u64>,
    /// Known return-value facts for module functions (including `_uniq` candidates).
    ret_facts: &'a FxMap<Name, UniqFact>,
    /// Escape summary for borrowed non-escaping checks.
    esc: &'a EscapeSummary,
    /// Callee IR lookup.
    callee: &'a dyn Fn(&Name) -> Option<Arc<Decl>>,
}

impl<'a> UniqEnv<'a> {
    fn get_fact(&self, v: VarId) -> UniqFact {
        // While `v` has a pending `inc` whose parent has not been `dec`'d yet, `v`'s runtime
        // `m_rc >= 2` — it MUST NOT be treated as unique at its own tag!
        if self.moved.contains(&v) || self.pending_parent_inc.contains_key(&v) {
            return self
                .not_tags
                .get(&v)
                .map(|&m| UniqFact::excluded_tags(m))
                .unwrap_or(UniqFact::NONE);
        }
        self.facts.get(&v).copied().unwrap_or_else(|| {
            self.not_tags
                .get(&v)
                .map(|&m| UniqFact::excluded_tags(m))
                .unwrap_or(UniqFact::NONE)
        })
    }

    /// Consumes `v` for a local join-point jump (`Jmp`), returning `(fact, dead_slots)` so a
    /// reset-reuse cell (`v_unused = proj[k] p; dec v_unused; jmp resetjp p 0`) carries its
    /// `dead_slots` into the join point where `Set(slot, k, _)` overwrites it — instead of
    /// prematurely poisoning `fields_of_tag` before the `Set` runs!
    fn consume_for_jmp(&mut self, v: VarId) -> (UniqFact, u64) {
        if self.known_scalar.contains(&v) {
            return (UniqFact::SCALAR, 0);
        }
        if self.pending_parent_inc.contains_key(&v) {
            self.invalidate(v);
            let f = self
                .not_tags
                .get(&v)
                .map(|&m| UniqFact::excluded_tags(m))
                .unwrap_or(UniqFact::NONE);
            return (f, 0);
        }
        let dm = self.dead_slots.get(&v).copied().unwrap_or(0);
        let f = self.get_fact(v);
        if f.is_useful() && (self.non_scalar.contains(&v) || f != UniqFact::SCALAR) {
            self.moved.insert(v);
        }
        (f, dm)
    }

    fn consume(&mut self, v: VarId) -> UniqFact {
        if self.known_scalar.contains(&v) {
            return UniqFact::SCALAR;
        }
        if let Some((p, k)) = self.pending_parent_inc.remove(&v) {
            if k < 64 {
                *self.dead_slots.entry(p).or_insert(0) |= 1u64 << k;
            }
            self.invalidate(v);
            return self
                .not_tags
                .get(&v)
                .map(|&m| UniqFact::excluded_tags(m))
                .unwrap_or(UniqFact::NONE);
        }
        let mut f = self.get_fact(v);
        let mut pending_mask = 0u64;
        for &(p, k) in self.pending_parent_inc.values() {
            if p == v && k < 64 {
                pending_mask |= 1u64 << k;
            }
        }
        let dm = self.dead_slots.get(&v).copied().unwrap_or(0) | pending_mask;
        if dm != 0 {
            if let Some(&c) = self.known_tags.get(&v) {
                if (c as usize) < MAX_UNIQ_TAGS {
                    f.fields_of_tag[c as usize] &= !dm;
                }
            } else {
                for m in &mut f.fields_of_tag {
                    *m &= !dm;
                }
            }
        }
        if f.is_useful() {
            // Once moved, `v` cannot be moved a second time as unique on the same path.
            // (Scalars and pure tag-exclusion facts can be duplicated freely!)
            if self.non_scalar.contains(&v) || f != UniqFact::SCALAR {
                self.moved.insert(v);
            }
        }
        f
    }

    fn invalidate(&mut self, v: VarId) {
        self.facts.remove(&v);
        self.written_slots.remove(&v);
        self.is_shared_of.retain(|_, &mut target| target != v);
        self.must_pending_inc
            .retain(|&c, &mut (p, _)| c != v && p != v);
        self.moved.insert(v);
    }

    /// Evaluates `b` abstractly in strict linear `O(|b|)` time, accumulating incoming jump states
    /// per join point (`jp_incoming`) and evaluating each `Jdecl` body AT MOST ONCE in reverse
    /// declaration order using `meet_uniq_env` across all reachable incoming `Jmp`s.
    fn eval_body(
        &mut self,
        caller: &Name,
        b: &FnBody,
        call_obs: &mut FxMap<Name, Vec<(bool, Vec<UniqFact>)>>,
        ret_acc: &mut Option<UniqFact>,
        jp_incoming: &mut FxMap<JoinPointId, JpIncoming<'a>>,
    ) {
        let mut deferred_jps: Vec<(JoinPointId, &[Param], &FnBody)> = Vec::new();
        for instr in &b.instrs {
            match instr {
                Instr::Jdecl(j, ps, jb) => {
                    deferred_jps.push((*j, ps.as_slice(), jb));
                }
                Instr::Vdecl(x, _, e) => match e {
                    Expr::Lit(LitVal::Num(Nat::Small(_)), _) => {
                        self.facts.insert(*x, UniqFact::SCALAR);
                        self.known_scalar.insert(*x);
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
                            self.known_scalar.insert(*x);
                            if info.cidx <= 1 {
                                self.const_u8.insert(*x, info.cidx as u8);
                            }
                        } else {
                            let fact = self.eval_ctor_args(info.cidx, args);
                            self.facts.insert(*x, fact);
                            self.non_scalar.insert(*x);
                            self.known_tags.insert(*x, info.cidx);
                            self.known_sizes.insert(*x, info.size);
                        }
                    }
                    Expr::Reuse(slot, info, _, args) => {
                        self.written_slots.clear();
                        self.is_shared_of.clear();
                        self.must_shared.clear();
                        self.invalidate(*slot);
                        if !info.is_ref() {
                            self.facts.insert(*x, UniqFact::SCALAR);
                            self.known_scalar.insert(*x);
                        } else {
                            let fact = self.eval_ctor_args(info.cidx, args);
                            self.facts.insert(*x, fact);
                            self.non_scalar.insert(*x);
                            self.known_tags.insert(*x, info.cidx);
                            self.known_sizes.insert(*x, info.size);
                        }
                    }
                    Expr::Reset(_, p) => {
                        self.written_slots.clear();
                        self.is_shared_of.clear();
                        self.must_shared.clear();
                        // `p` is consumed; `x` is the reset slot (not a user value).
                        self.invalidate(*p);
                        self.facts.insert(*x, UniqFact::NONE);
                    }
                    Expr::Box(bt, _) => match bt {
                        IrType::UInt8 | IrType::UInt16 | IrType::UInt32 => {
                            self.facts.insert(*x, UniqFact::SCALAR);
                        }
                        IrType::UInt64 | IrType::USize | IrType::Float | IrType::Float32 => {
                            // Fresh heap scalar box (`m_rc == 1`, `num_objs == 0` object fields):
                            // vacuously has zero object children so it is `SCALAR` in `UniqFact`
                            // (while staying in `non_scalar` so heap RC ops are never skipped!).
                            self.facts.insert(*x, UniqFact::SCALAR);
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
                        let ptag = self.known_tags.get(p).copied();
                        let slot_fresh = self.projected_slots.entry(*p).or_default().insert(*k);
                        self.proj_of.insert(*x, (*p, *k));
                        let slot_dead = *k < 64
                            && (self.dead_slots.get(p).copied().unwrap_or(0) & (1u64 << *k)) != 0;
                        if slot_fresh && !slot_dead {
                            let ff = pf.field_fact(ptag, *k);
                            if ff.is_useful() {
                                self.facts.insert(*x, ff);
                            }
                        }
                    }
                    Expr::IsShared(p) => {
                        if self.get_fact(*p).is_unique() && self.non_scalar.contains(p) {
                            self.const_u8.insert(*x, 0);
                        } else if self.non_scalar.contains(p)
                            && (self.must_shared.contains(p)
                                || (!self.moved.contains(p)
                                    && self
                                        .must_pending_inc
                                        .get(p)
                                        .is_some_and(|&(parent, _)| !self.moved.contains(&parent))))
                        {
                            // Heap object `p` is guaranteed to have `m_rc(p) != 1` on ALL paths
                            // (`0` persistent or `>= 2` shared) -> `isShared p == 1`!
                            self.const_u8.insert(*x, 1);
                        }
                        self.is_shared_of.insert(*x, *p);
                        self.facts.insert(*x, UniqFact::SCALAR);
                    }
                    Expr::Fap(f, args) => {
                        self.written_slots.clear();
                        self.is_shared_of.clear();
                        self.must_shared.clear();
                        if args.is_empty() {
                            // Nullary closed constants are persistent (`m_rc == 0`), so they are
                            // NEVER unique at their own constructor tag, while vacuously satisfying
                            // uniqueness for all other constructor tags (`persistent_ctor(cidx)`).
                            let cf = closed_const_fact(f, self.callee);
                            self.facts.insert(*x, cf);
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
                            // Record per-call-site observed arg uniqueness for module callees
                            // (tagged with `f == caller` so mixed unique + shared external callers
                            // do not poison `_slean_uniq` specialization for the unique callers).
                            if let Some(sites) = call_obs.get_mut(f) {
                                sites.push((f == caller, arg_facts));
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
                        self.written_slots.clear();
                        self.is_shared_of.clear();
                        for a in args {
                            if let Arg::Var(v) = a {
                                self.invalidate(*v);
                            }
                        }
                        self.facts.insert(*x, UniqFact::SHALLOW);
                        self.non_scalar.insert(*x);
                    }
                    Expr::Ap(f, args) => {
                        self.written_slots.clear();
                        self.is_shared_of.clear();
                        self.must_shared.clear();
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
                    if self.known_scalar.contains(x) {
                        continue;
                    }
                    self.written_slots.clear();
                    self.is_shared_of.clear();
                    if *n >= 1 && self.non_scalar.contains(x) {
                        self.must_shared.insert(*x);
                    }
                    if *n == 1
                        && let Some(&(p, k)) = self.proj_of.get(x)
                        && self.get_fact(p).is_unique()
                        && !self.pending_parent_inc.contains_key(x)
                    {
                        let existing: Vec<VarId> = self
                            .pending_parent_inc
                            .iter()
                            .filter(|&(_, &(pp, pk))| pp == p && pk == k)
                            .map(|(&v, _)| v)
                            .collect();
                        if existing.is_empty() {
                            self.pending_parent_inc.insert(*x, (p, k));
                            self.must_pending_inc.insert(*x, (p, k));
                        } else {
                            for ev in existing {
                                if let Some((ep, ek)) = self.pending_parent_inc.remove(&ev)
                                    && ek < 64
                                {
                                    *self.dead_slots.entry(ep).or_insert(0) |= 1u64 << ek;
                                }
                                self.must_pending_inc.remove(&ev);
                                self.invalidate(ev);
                            }
                            self.invalidate(*x);
                        }
                    } else {
                        // R3-2: double `Inc` (or `n >= 2`) on a variable already in
                        // `pending_parent_inc` raises `m_rc` to >= 3 — remove it from
                        // `pending_parent_inc` AND permanently mask `(p, k)` in `dead_slots` so a
                        // single subsequent `Dec(x)` cannot unmask shared slot `k` on parent `p`!
                        if let Some((p, k)) = self.pending_parent_inc.remove(x)
                            && k < 64
                        {
                            *self.dead_slots.entry(p).or_insert(0) |= 1u64 << k;
                        }
                        self.must_pending_inc.remove(x);
                        self.invalidate(*x);
                    }
                }
                Instr::Dec { x, n, .. } => {
                    if self.known_scalar.contains(x) {
                        continue;
                    }
                    self.written_slots.clear();
                    self.is_shared_of.clear();
                    self.must_shared.clear();
                    if *n == 1
                        && !self.moved.contains(x)
                        && self.pending_parent_inc.remove(x).is_some()
                    {
                        // Balanced `v = proj[k] p; inc v; ...; dec v` (without moving `v`):
                        // cancels the pending `inc` as a no-op, restoring `m_rc(v)` from 2 back to
                        // 1 while leaving parent `p` and its slot `k` intact and unique!
                        self.must_pending_inc.remove(x);
                    } else if *n == 1 && self.get_fact(*x).is_unique() {
                        // Cancel any pending `inc f` on fields projected from `x`!
                        self.pending_parent_inc.retain(|_, (p, _)| *p != *x);
                        self.must_pending_inc.retain(|_, (p, _)| *p != *x);
                    } else if *n == 1
                        && !self.pending_parent_inc.contains_key(x)
                        && let Some(&(p, k)) = self.proj_of.get(x)
                        && self.get_fact(p).is_unique()
                        && k < 64
                        && (self.dead_slots.get(&p).copied().unwrap_or(0) & (1u64 << k)) == 0
                    {
                        let matches: Vec<VarId> = self
                            .pending_parent_inc
                            .iter()
                            .filter(|&(_, &(pp, pk))| pp == p && pk == k)
                            .map(|(&v, _)| v)
                            .collect();
                        if matches.len() == 1 {
                            self.pending_parent_inc.remove(&matches[0]);
                            self.must_pending_inc.remove(&matches[0]);
                            *self.dead_slots.entry(p).or_insert(0) |= 1u64 << k;
                        }
                    }
                    self.invalidate(*x);
                }
                Instr::Del(x) => {
                    self.written_slots.clear();
                    self.is_shared_of.clear();
                    self.must_shared.clear();
                    self.invalidate(*x);
                }
                Instr::Set(x, k, a) => {
                    self.written_slots.retain(|&wk, _| wk == *x);
                    self.is_shared_of.clear();
                    if let Some(slots) = self.projected_slots.get_mut(x) {
                        slots.remove(k);
                    }
                    if *k < 64
                        && let Some(dm) = self.dead_slots.get_mut(x)
                    {
                        *dm &= !(1u64 << *k);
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
                        self.must_pending_inc.remove(&v);
                        self.invalidate(v);
                    }
                    let af = match a {
                        Arg::Var(v) => self.consume(*v),
                        Arg::Erased => UniqFact::SCALAR,
                    };
                    let xtag = self.known_tags.get(x).copied();
                    if let Arg::Var(_) = a
                        && let Some(xf) = self.facts.get_mut(x)
                    {
                        xf.after_set(xtag, *k, af);
                    }
                    // Full-cell overwrite rule (Lean `ExpandResetReuse`): if `x` is unique
                    // (`m_rc == 1`), has known ctor tag `c` and known object-field count `sz`
                    // (`1 <= sz <= 8`), and EVERY object slot `0..sz` has now been overwritten by
                    // `Set` on this path, zero old object children survive in `x` — its fact is
                    // soundly equivalent to a fresh `UniqFact::from_ctor(c, &slot_facts)`!
                    if self.get_fact(*x).is_unique()
                        && let Some(&sz) = self.known_sizes.get(x)
                        && (1..=8).contains(&sz)
                        && *k < sz
                    {
                        let ws = self
                            .written_slots
                            .entry(*x)
                            .or_insert_with(|| vec![None; sz as usize]);
                        if ws.len() == sz as usize {
                            ws[*k as usize] = Some(af);
                            if ws.iter().all(Option::is_some)
                                && let Some(c) = xtag
                            {
                                let sfs: Vec<UniqFact> =
                                    ws.iter().map(|o| o.unwrap_or(UniqFact::NONE)).collect();
                                self.facts.insert(*x, UniqFact::from_ctor(c, &sfs));
                                self.dead_slots.remove(x);
                                self.written_slots.remove(x);
                            }
                        }
                    }
                }
                Instr::SetTag(x, c) => {
                    let old_tag = self.known_tags.insert(*x, *c);
                    self.written_slots.clear();
                    if let Some(xf) = self.facts.get_mut(x) {
                        xf.after_set_tag(old_tag, *c);
                    }
                }
                Instr::USet(..) | Instr::SSet(..) => {}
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
                record_jmp_incoming(self, *j, args, jp_incoming);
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
                        child.eval_body(caller, alt.body(), call_obs, ret_acc, jp_incoming);
                    }
                } else {
                    let is_obj = x_ty.is_obj();
                    let mut covered_tags = 0u64;
                    if is_obj {
                        for alt in alts {
                            if let Alt::Ctor(ci, _) = alt
                                && ci.cidx < 64
                            {
                                covered_tags |= 1u64 << ci.cidx;
                            }
                        }
                    }
                    for alt in alts {
                        let mut child = self.clone();
                        match alt {
                            Alt::Ctor(ci, _) if is_obj => {
                                if ci.is_ref() {
                                    child.non_scalar.insert(*x);
                                    child.known_tags.insert(*x, ci.cidx);
                                    child.known_sizes.insert(*x, ci.size);
                                    if child.pending_parent_inc.contains_key(x) {
                                        // Preserve the underlying pre-`Inc` fact while `pending_parent_inc`
                                        // keeps `get_fact(*x) == NONE` until the matching `Dec` cancels it.
                                        if let Some(xf) = child.facts.get_mut(x) {
                                            let narrowed = xf.narrow_tag(ci.cidx);
                                            if narrowed.is_useful() {
                                                *xf = narrowed;
                                            } else {
                                                child.facts.remove(x);
                                            }
                                        }
                                    } else {
                                        let narrowed = child.get_fact(*x).narrow_tag(ci.cidx);
                                        if narrowed.is_useful() {
                                            child.facts.insert(*x, narrowed);
                                        } else {
                                            child.facts.remove(x);
                                        }
                                    }
                                } else {
                                    // Nullary constructor arm (`leaf`, `nil`, ...): `*x` is a tagged
                                    // scalar, freely duplicable and trivially unique for every field mask.
                                    child.facts.insert(*x, UniqFact::SCALAR);
                                    child.non_scalar.remove(x);
                                    child.known_scalar.insert(*x);
                                    child.known_tags.remove(x);
                                    child.moved.remove(x);
                                    child.pending_parent_inc.remove(x);
                                    child.must_pending_inc.remove(x);
                                    child.must_shared.remove(x);
                                }
                            }
                            Alt::Ctor(ci, _) if !is_obj && !ci.is_ref() && ci.cidx <= 255 => {
                                child.const_u8.insert(*x, ci.cidx as u8);
                                if ci.cidx == 0
                                    && let Some(&p) = self.is_shared_of.get(x)
                                    && !child.get_fact(p).is_unique()
                                    && !child.moved.contains(&p)
                                    && !child.pending_parent_inc.contains_key(&p)
                                {
                                    // Dynamic `isShared p == Bool.false` guard proves `m_rc(p) == 1`
                                    // on this path when no intervening op modified `p`'s RC (R3-1).
                                    child.facts.insert(p, UniqFact::SHALLOW);
                                }
                            }
                            Alt::Default(_) if is_obj && covered_tags != 0 => {
                                *child.not_tags.entry(*x).or_insert(0) |= covered_tags;
                                let joined = child.get_fact(*x).with_excluded_tags(covered_tags);
                                if joined.is_useful() {
                                    child.facts.insert(*x, joined);
                                }
                            }
                            _ => {}
                        }
                        child.eval_body(caller, alt.body(), call_obs, ret_acc, jp_incoming);
                    }
                }
            }
        }

        // Evaluate each `Jdecl` in reverse declaration order AT MOST ONCE using the exact meet of
        // all reachable incoming jumps targeting `j` (strictly linear O(|b|), matching `redirect_body`!).
        for (j, ps, jb) in deferred_jps.into_iter().rev() {
            if let Some(inc) = jp_incoming.remove(&j) {
                let mut jenv = enter_jp_env(inc, ps);
                jenv.eval_body(caller, jb, call_obs, ret_acc, jp_incoming);
            }
        }
    }

    fn eval_ctor_args(&mut self, cidx: u32, args: &[Arg]) -> UniqFact {
        let mut arg_facts = Vec::with_capacity(args.len());
        for a in args {
            let af = match a {
                Arg::Var(v) => self.consume(*v),
                Arg::Erased => UniqFact::SCALAR,
            };
            arg_facts.push(af);
        }
        UniqFact::from_ctor(cidx, &arg_facts)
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
    let mod_map: FxMap<Name, Arc<Decl>> = funcs
        .iter()
        .map(|d| (d.name().clone(), d.clone()))
        .collect();

    // Step 1: Identify functions in `funcs` with at least one owned object parameter (candidates
    // for `_uniq` specialization), excluding `._boxed` wrappers and `main`.
    let mut candidate_params: FxMap<Name, Vec<UniqFact>> = FxMap::default();
    let mut ret_facts: FxMap<Name, UniqFact> = FxMap::default();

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
    let reachable_from_main: Option<FxSet<Name>> = funcs
        .iter()
        .find(|d| d.name().last_str() == Some("main"))
        .map(|main_decl| {
            let mut vis = FxSet::default();
            let mut q = VecDeque::new();
            vis.insert(main_decl.name().clone());
            q.push_back(main_decl.name().clone());
            let local_by_name: FxMap<&Name, &Decl> =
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

    // Precompute which owned object parameters of each module function actually flow into
    // `Case`/`IsShared`/`Reset`/`Proj` (directly or transitively into a callee's RC-relevant
    // parameter). External call sites that pass shared (`NONE`) values for non-RC value parameters
    // or for mixed unique/shared callers won't poison `_slean_uniq` specialization of the unique
    // call sites!
    let rc_param_mask = compute_rc_param_masks(funcs);

    // Runs until nothing changes, never a fixed number of rounds: the facts start at the optimistic
    // top, so a state short of the fixpoint claims shared values unique (spec 015 FR68). It ends:
    // each round only `meet`s a fact with another, which descends a finite lattice.
    loop {
        let mut call_obs: FxMap<Name, Vec<(bool, Vec<UniqFact>)>> = candidate_params
            .keys()
            .map(|n| (n.clone(), Vec::new()))
            .collect();
        let mut next_ret: FxMap<Name, UniqFact> = FxMap::default();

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
                facts: FxMap::default(),
                non_scalar: FxSet::default(),
                known_scalar: FxSet::default(),
                known_tags: FxMap::default(),
                known_sizes: FxMap::default(),
                is_shared_of: FxMap::default(),
                written_slots: FxMap::default(),
                not_tags: FxMap::default(),
                const_u8: FxMap::default(),
                proj_of: FxMap::default(),
                projected_slots: FxMap::default(),
                moved: FxSet::default(),
                pending_parent_inc: FxMap::default(),
                must_pending_inc: FxMap::default(),
                must_shared: FxSet::default(),
                dead_slots: FxMap::default(),
                ret_facts: &ret_facts,
                esc,
                callee,
            };
            if let Some(pfs) = candidate_params.get(name) {
                for (p, pf) in params.iter().zip(pfs) {
                    if pf.is_useful() {
                        env.facts.insert(p.x, *pf);
                    }
                }
            }
            let mut ret_acc = None;
            let mut jp_incoming = FxMap::default();
            env.eval_body(name, body, &mut call_obs, &mut ret_acc, &mut jp_incoming);
            next_ret.insert(name.clone(), ret_acc.unwrap_or(UniqFact::NONE));
        }

        let mut changed = false;
        for (name, pfs) in &mut candidate_params {
            let sites = &call_obs[name];
            let rcm = rc_param_mask.get(name);
            let has_rc_mask = rcm.is_some_and(|m| m.iter().any(|&b| b));
            // Call-site-sensitive filtering: keep ALL self-recursive calls (`is_self == true`)
            // plus external calls that pass a unique value on at least one RC-scrutinized param
            // (so one shared benchmark/call-site such as `benchInsertRandomMissEmptyShared` never
            // poisons `_slean_uniq` for the unique call sites; Step 4 still verifies every site
            // individually and leaves shared callers on the original function!).
            let has_qualifying_ext = has_rc_mask
                && sites.iter().any(|(is_self, args)| {
                    !is_self
                        && rcm.is_some_and(|m| {
                            args.iter()
                                .zip(m)
                                .any(|(af, &is_rc)| is_rc && af.is_unique())
                        })
                });
            let mut met: Vec<Option<UniqFact>> = vec![None; pfs.len()];
            for (is_self, args) in sites {
                if !*is_self
                    && has_qualifying_ext
                    && !rcm.is_some_and(|m| {
                        args.iter()
                            .zip(m)
                            .any(|(af, &is_rc)| is_rc && af.is_unique())
                    })
                {
                    continue;
                }
                for (slot, af) in met.iter_mut().zip(args) {
                    *slot = Some(match *slot {
                        None => *af,
                        Some(prev) => prev.meet(*af),
                    });
                }
            }
            for (cur, o) in pfs.iter_mut().zip(&met) {
                let next = o.unwrap_or(UniqFact::NONE);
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
    let mut active: FxSet<Name> = candidate_params
        .iter()
        .filter(|(_, pfs)| pfs.iter().any(|f| f.is_useful()))
        .map(|(n, _)| n.clone())
        .collect();

    // Only keep functions that have RC/isShared/Reset work or call one that does (avoids useless
    // code duplication).
    let mut useful: FxSet<Name> = active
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
        let base_ret = compute_ret_facts_for(funcs, &FxMap::default(), esc, callee);
        return UniqModulePlan {
            clones: Vec::new(),
            rewritten: FxMap::default(),
            param_facts: FxMap::default(),
            ret_facts: base_ret,
        };
    }

    // Step 4: Soundness verification pass!
    // Every call site in a NON-cloned function that we rewrite to `f._uniq` MUST ACTUALLY pass
    // arguments satisfying `candidate_params[f]` EVEN WHEN THE CALLER HAS `NONE` PARAM FACTS!
    // And every call site INSIDE a cloned `g._uniq` MUST satisfy `candidate_params[f]` under
    // `candidate_params[g]` (guaranteed by the fixpoint above — UNLESS we dropped some caller from
    // `active`, so we verify strictly!).
    let mut clone_names: FxMap<Name, Name> = FxMap::default();
    for n in &active {
        clone_names.insert(n.clone(), n.str("_slean_uniq"));
    }

    let mut clones = Vec::new();
    let mut rewritten = FxMap::default();
    let mut param_facts = FxMap::default();
    let base_ret = compute_ret_facts_for(funcs, &FxMap::default(), esc, callee);
    // Co-inductive greatest-fixpoint verification (R2-4):
    // Seed `guess_ret` optimistically for clones (`clone_name -> ret_facts[orig]`) and for
    // non-cloned functions (`!clone_names.contains_key(f)` -> `ret_facts[f]`, e.g. recursive
    // `Expr.reassoc` whose internal calls to `appendAdd`/`appendMul` redirect to `_slean_uniq`).
    // Each iteration builds the ACTUAL post-redirect bodies via `redirect_unique_calls`, then
    // independently computes `verified_ret = compute_ret_facts_for(&post_funcs, ...)`. We ONLY
    // accept once `verified_ret[f].satisfies(guess_ret[f])` holds for EVERY function `f`, proving
    // by co-induction that zero redirect relies on a return fact stronger than what the actual
    // emitted post-redirect code achieves!
    let mut guess_ret: FxMap<Name, UniqFact> = base_ret;
    for (orig, clone_name) in &clone_names {
        let pfs = candidate_params[orig].clone();
        param_facts.insert(clone_name.clone(), pfs);
        if let Some(&rf) = ret_facts.get(orig) {
            guess_ret.insert(clone_name.clone(), rf);
        }
    }
    for d in funcs {
        let name = d.name();
        if !clone_names.contains_key(name)
            && candidate_params
                .get(name)
                .is_none_or(|pfs| pfs.iter().all(|f| !f.is_useful()))
            && let Some(&rf) = ret_facts.get(name)
            && rf.is_useful()
        {
            let cur = guess_ret.get(name).copied().unwrap_or(UniqFact::NONE);
            if !cur.satisfies(rf) {
                guess_ret.insert(name.clone(), rf);
            }
        }
    }

    // Rewrite call sites inside each `_uniq` clone AND inside original functions (ONLY at call
    // sites where the caller's actual argument facts satisfy `candidate_params[callee]`!).
    let active_params: FxMap<Name, Vec<UniqFact>> = active
        .iter()
        .map(|n| (n.clone(), candidate_params[n].clone()))
        .collect();

    let mut final_ret_facts = FxMap::default();
    let mut converged = false;
    for _iter in 0..8 {
        clones.clear();
        rewritten.clear();
        let clone_ret_by_orig: FxMap<Name, UniqFact> = clone_names
            .iter()
            .map(|(orig, cn)| {
                (
                    orig.clone(),
                    guess_ret.get(cn).copied().unwrap_or(UniqFact::NONE),
                )
            })
            .collect();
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
                    &clone_ret_by_orig,
                    &guess_ret,
                    esc,
                    callee,
                );
                if let Some(mut cloned) =
                    clone_decl(&redirected, clone_name.clone(), &FxMap::default())
                {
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
            let orig_redirected = redirect_unique_calls(
                d,
                None,
                &active_params,
                &clone_names,
                &clone_ret_by_orig,
                &guess_ret,
                esc,
                callee,
            );
            if orig_redirected != **d {
                rewritten.insert(name.clone(), orig_redirected);
            }
        }

        // Verify return facts strictly over the ACTUAL post-redirect bodies!
        let mut post_funcs: Vec<Arc<Decl>> = funcs
            .iter()
            .map(|d| {
                rewritten
                    .get(d.name())
                    .map(|rw| Arc::new(rw.clone()))
                    .unwrap_or_else(|| d.clone())
            })
            .collect();
        post_funcs.extend(clones.iter().cloned());
        let post_map: FxMap<Name, Arc<Decl>> = post_funcs
            .iter()
            .map(|d| (d.name().clone(), d.clone()))
            .collect();
        let verified_ret = compute_ret_facts_for(&post_funcs, &param_facts, esc, &|f| {
            post_map.get(f).cloned().or_else(|| callee(f))
        });

        let mut drifted = false;
        for (n, g) in &mut guess_ret {
            let v = verified_ret.get(n).copied().unwrap_or(UniqFact::NONE);
            if !v.satisfies(*g) {
                let next = g.meet(v);
                if next != *g {
                    *g = next;
                    drifted = true;
                }
            }
        }
        final_ret_facts = verified_ret;
        if !drifted {
            converged = true;
            break;
        }
    }
    if !converged {
        clones.clear();
        rewritten.clear();
        param_facts.clear();
        final_ret_facts = compute_ret_facts_for(funcs, &FxMap::default(), esc, callee);
    }

    // Prune any clone that is never called from any original function (transitively).
    let mut reachable_clones: FxSet<Name> = FxSet::default();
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
    let clone_by_name: FxMap<Name, Arc<Decl>> = clones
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

/// Identifies which owned object parameters of each module function actually flow into RC work
/// (`IsShared`/`Reset`/`Case`/`Proj`/`Del`, or transitively into a module callee's RC-relevant
/// parameter). Purely an optimization heuristic for call-site-sensitive filtering — Step 4 still
/// strictly verifies every redirect and every return fact over actual emitted bodies.
fn compute_rc_param_masks(funcs: &[Arc<Decl>]) -> FxMap<Name, Vec<bool>> {
    fn collect_direct(b: &FnBody, direct: &mut FxSet<VarId>, calls: &mut Vec<(Name, Vec<Arg>)>) {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(_, _, Expr::IsShared(p) | Expr::Reset(_, p) | Expr::Proj(_, p)) => {
                    direct.insert(*p);
                }
                Instr::Vdecl(_, _, Expr::Fap(f, args)) => {
                    calls.push((f.clone(), args.clone()));
                }
                Instr::Del(x) => {
                    direct.insert(*x);
                }
                Instr::Jdecl(_, _, jb) => collect_direct(jb, direct, calls),
                _ => {}
            }
        }
        if let Terminal::Case { x, x_ty, alts, .. } = &b.term {
            if x_ty.is_obj() {
                direct.insert(*x);
            }
            for a in alts {
                collect_direct(a.body(), direct, calls);
            }
        }
    }

    let mut masks: FxMap<Name, Vec<bool>> = FxMap::default();
    let mut fn_calls: Vec<(Name, Vec<VarId>, Vec<(Name, Vec<Arg>)>)> = Vec::new();
    for d in funcs {
        let Decl::Fdecl {
            name, params, body, ..
        } = &**d
        else {
            continue;
        };
        let mut direct = FxSet::default();
        let mut calls = Vec::new();
        collect_direct(body, &mut direct, &mut calls);
        let mask: Vec<bool> = params
            .iter()
            .map(|p| !p.borrow && p.ty.is_obj() && direct.contains(&p.x))
            .collect();
        masks.insert(name.clone(), mask);
        fn_calls.push((name.clone(), params.iter().map(|p| p.x).collect(), calls));
    }
    for _ in 0..8 {
        let mut changed = false;
        for (name, pvars, calls) in &fn_calls {
            for (callee_name, args) in calls {
                let Some(cm) = masks.get(callee_name).cloned() else {
                    continue;
                };
                if let Some(m) = masks.get_mut(name) {
                    for (ci, &is_rc) in cm.iter().enumerate() {
                        if is_rc
                            && let Some(Arg::Var(av)) = args.get(ci)
                            && let Some(pi) = pvars.iter().position(|pv| pv == av)
                            && !m[pi]
                        {
                            m[pi] = true;
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    masks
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

/// Computes return-value uniqueness facts directly over `funcs`, assuming `known_param_facts[f]`
/// for functions listed in `known_param_facts` (e.g. `_slean_uniq` clones) and `NONE` for every
/// other function.
fn compute_ret_facts_for(
    funcs: &[Arc<Decl>],
    known_param_facts: &FxMap<Name, Vec<UniqFact>>,
    esc: &EscapeSummary,
    callee: &dyn Fn(&Name) -> Option<Arc<Decl>>,
) -> FxMap<Name, UniqFact> {
    let mut ret_facts: FxMap<Name, UniqFact> = funcs
        .iter()
        .map(|d| (d.name().clone(), UniqFact::SCALAR))
        .collect();
    // Until nothing changes, as in `specialize_unique_module`: after 8 rounds, the caller of a chain
    // of 12 functions returning a shared argument still had it unique, and updated it in place.
    loop {
        let mut changed = false;
        let mut dummy_obs = FxMap::default();
        for d in funcs {
            let Decl::Fdecl {
                name, params, body, ..
            } = &**d
            else {
                continue;
            };
            let mut init_facts = FxMap::default();
            if let Some(pfs) = known_param_facts.get(name) {
                for (p, pf) in params.iter().zip(pfs) {
                    if pf.is_useful() {
                        init_facts.insert(p.x, *pf);
                    }
                }
            }
            let mut env = UniqEnv {
                facts: init_facts,
                non_scalar: FxSet::default(),
                known_scalar: FxSet::default(),
                known_tags: FxMap::default(),
                known_sizes: FxMap::default(),
                is_shared_of: FxMap::default(),
                written_slots: FxMap::default(),
                not_tags: FxMap::default(),
                const_u8: FxMap::default(),
                proj_of: FxMap::default(),
                projected_slots: FxMap::default(),
                moved: FxSet::default(),
                pending_parent_inc: FxMap::default(),
                must_pending_inc: FxMap::default(),
                must_shared: FxSet::default(),
                dead_slots: FxMap::default(),
                ret_facts: &ret_facts,
                esc,
                callee,
            };
            let mut acc = None;
            let mut jp_incoming = FxMap::default();
            env.eval_body(name, body, &mut dummy_obs, &mut acc, &mut jp_incoming);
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

/// Sound lattice meet of two `UniqEnv` states at a join point (`Jdecl`).
///
/// Positive uniqueness / tag / scalar facts intersect (`meet`); negative invalidations (`moved`,
/// `pending_parent_inc`) union so an outer variable moved or with a pending parent `Inc` on *any*
/// incoming jump path is conservatively treated as non-unique inside the join point.
fn meet_uniq_env<'a>(dst: &mut UniqEnv<'a>, src: &UniqEnv<'a>) {
    dst.facts.retain(|k, df| {
        if let Some(&sf) = src.facts.get(k) {
            let m = df.meet(sf);
            if m.is_useful() {
                *df = m;
                return true;
            }
        }
        false
    });
    dst.non_scalar.retain(|k| src.non_scalar.contains(k));
    dst.known_scalar.retain(|k| src.known_scalar.contains(k));
    dst.known_tags
        .retain(|k, t| src.known_tags.get(k) == Some(t));
    dst.known_sizes
        .retain(|k, s| src.known_sizes.get(k) == Some(s));
    dst.is_shared_of
        .retain(|k, p| src.is_shared_of.get(k) == Some(p));
    dst.written_slots.clear();
    dst.not_tags.retain(|k, dm| {
        if let Some(&sm) = src.not_tags.get(k) {
            *dm &= sm;
            *dm != 0
        } else {
            false
        }
    });
    dst.const_u8.retain(|k, c| src.const_u8.get(k) == Some(c));
    dst.moved.extend(src.moved.iter().copied());
    for (&k, &v) in &src.pending_parent_inc {
        dst.pending_parent_inc.entry(k).or_insert(v);
    }
    dst.must_pending_inc
        .retain(|k, v| src.must_pending_inc.get(k) == Some(v));
    dst.must_shared.retain(|k| src.must_shared.contains(k));
    for (&k, &m) in &src.dead_slots {
        *dst.dead_slots.entry(k).or_insert(0) |= m;
    }
    // Drop field-projection caches across join points (conservative: never rely on stale
    // outer projection-cancellation across merges).
    dst.proj_of.clear();
    dst.projected_slots.clear();
}

/// Incoming abstract state accumulated across all reachable `Jmp(j, args)` targeting join point `j`.
struct JpIncoming<'a> {
    env: UniqEnv<'a>,
    arg_facts: Vec<UniqFact>,
    arg_non_scalar: Vec<bool>,
    arg_known_scalar: Vec<bool>,
    /// `None` = only `Arg::Erased` seen (neutral for `ExpandResetReuse` dead `◾` arg),
    /// `Some(Some(t))` = consistent known tag `t`, `Some(None)` = unknown/conflicted.
    arg_known_tag: Vec<Option<Option<u32>>>,
    arg_known_size: Vec<Option<Option<u32>>>,
    arg_not_tags: Vec<u64>,
    arg_const_u8: Vec<Option<u8>>,
    arg_dead_slots: Vec<u64>,
}

/// Records an incoming `Terminal::Jmp(j, args)` into `jp_incoming`, flushing any uncancelled
/// `pending_parent_inc` and meeting with any earlier jump to `j`.
fn record_jmp_incoming<'a>(
    env: &mut UniqEnv<'a>,
    j: JoinPointId,
    args: &[Arg],
    jp_incoming: &mut FxMap<JoinPointId, JpIncoming<'a>>,
) {
    let pending: Vec<VarId> = env.pending_parent_inc.keys().copied().collect();
    for v in pending {
        env.invalidate(v);
    }
    let mut arg_facts = Vec::with_capacity(args.len());
    let mut arg_non_scalar = Vec::with_capacity(args.len());
    let mut arg_known_scalar = Vec::with_capacity(args.len());
    let mut arg_known_tag = Vec::with_capacity(args.len());
    let mut arg_known_size = Vec::with_capacity(args.len());
    let mut arg_not_tags = Vec::with_capacity(args.len());
    let mut arg_const_u8 = Vec::with_capacity(args.len());
    let mut arg_dead_slots = Vec::with_capacity(args.len());
    for a in args {
        match a {
            Arg::Var(v) => {
                arg_non_scalar.push(env.non_scalar.contains(v));
                arg_known_scalar.push(env.known_scalar.contains(v));
                arg_known_tag.push(Some(env.known_tags.get(v).copied()));
                arg_known_size.push(Some(env.known_sizes.get(v).copied()));
                arg_not_tags.push(env.not_tags.get(v).copied().unwrap_or(0));
                arg_const_u8.push(env.const_u8.get(v).copied());
                let (f, dm) = env.consume_for_jmp(*v);
                arg_facts.push(f);
                arg_dead_slots.push(dm);
            }
            Arg::Erased => {
                arg_non_scalar.push(false);
                arg_known_scalar.push(false);
                arg_known_tag.push(None);
                arg_known_size.push(None);
                arg_not_tags.push(0);
                arg_const_u8.push(None);
                arg_facts.push(UniqFact::SCALAR);
                arg_dead_slots.push(0);
            }
        }
    }
    let mut snap = env.clone();
    snap.proj_of.clear();
    snap.projected_slots.clear();
    snap.written_slots.clear();
    match jp_incoming.get_mut(&j) {
        Some(inc) => {
            meet_uniq_env(&mut inc.env, &snap);
            for i in 0..inc.arg_facts.len().min(arg_facts.len()) {
                inc.arg_facts[i] = inc.arg_facts[i].meet(arg_facts[i]);
                inc.arg_non_scalar[i] &= arg_non_scalar[i];
                inc.arg_known_scalar[i] &= arg_known_scalar[i];
                inc.arg_known_tag[i] = match (inc.arg_known_tag[i], arg_known_tag[i]) {
                    (None, b) => b,
                    (a, None) => a,
                    (Some(a), Some(b)) if a == b => Some(a),
                    _ => Some(None),
                };
                inc.arg_known_size[i] = match (inc.arg_known_size[i], arg_known_size[i]) {
                    (None, b) => b,
                    (a, None) => a,
                    (Some(a), Some(b)) if a == b => Some(a),
                    _ => Some(None),
                };
                inc.arg_not_tags[i] &= arg_not_tags[i];
                if inc.arg_const_u8[i] != arg_const_u8[i] {
                    inc.arg_const_u8[i] = None;
                }
                inc.arg_dead_slots[i] |= arg_dead_slots[i];
            }
        }
        None => {
            jp_incoming.insert(
                j,
                JpIncoming {
                    env: snap,
                    arg_facts,
                    arg_non_scalar,
                    arg_known_scalar,
                    arg_known_tag,
                    arg_known_size,
                    arg_not_tags,
                    arg_const_u8,
                    arg_dead_slots,
                },
            );
        }
    }
}

/// Binds a join point's formal parameters `ps` into its met incoming `UniqEnv`.
fn enter_jp_env<'a>(inc: JpIncoming<'a>, ps: &[Param]) -> UniqEnv<'a> {
    let mut jenv = inc.env;
    for (i, p) in ps.iter().enumerate() {
        jenv.facts.remove(&p.x);
        jenv.non_scalar.remove(&p.x);
        jenv.known_scalar.remove(&p.x);
        jenv.known_tags.remove(&p.x);
        jenv.known_sizes.remove(&p.x);
        jenv.is_shared_of.remove(&p.x);
        jenv.written_slots.remove(&p.x);
        jenv.not_tags.remove(&p.x);
        jenv.const_u8.remove(&p.x);
        jenv.moved.remove(&p.x);
        jenv.pending_parent_inc.remove(&p.x);
        jenv.must_pending_inc
            .retain(|&c, &mut (pp, _)| c != p.x && pp != p.x);
        jenv.must_shared.remove(&p.x);
        jenv.dead_slots.remove(&p.x);
        if let Some(&af) = inc.arg_facts.get(i)
            && af.is_useful()
        {
            jenv.facts.insert(p.x, af);
        }
        if inc.arg_non_scalar.get(i).copied().unwrap_or(false) {
            jenv.non_scalar.insert(p.x);
        }
        if inc.arg_known_scalar.get(i).copied().unwrap_or(false) {
            jenv.known_scalar.insert(p.x);
        }
        if let Some(Some(Some(t))) = inc.arg_known_tag.get(i).copied() {
            jenv.known_tags.insert(p.x, t);
        }
        if let Some(Some(Some(sz))) = inc.arg_known_size.get(i).copied() {
            jenv.known_sizes.insert(p.x, sz);
        }
        if let Some(&nt) = inc.arg_not_tags.get(i)
            && nt != 0
        {
            jenv.not_tags.insert(p.x, nt);
        }
        if let Some(Some(c)) = inc.arg_const_u8.get(i).copied() {
            jenv.const_u8.insert(p.x, c);
        }
        if let Some(&dm) = inc.arg_dead_slots.get(i)
            && dm != 0
        {
            jenv.dead_slots.insert(p.x, dm);
        }
    }
    jenv
}

/// Rewrites direct `Fap(f, args)` inside `decl` to `Fap(clone_names[f], args)` ONLY at call sites
/// where the caller's statically proven argument facts satisfy `active_params[f]`!
#[allow(clippy::too_many_arguments)]
fn redirect_unique_calls(
    decl: &Decl,
    self_param_facts: Option<&[UniqFact]>,
    active_params: &FxMap<Name, Vec<UniqFact>>,
    clone_names: &FxMap<Name, Name>,
    ret_facts: &FxMap<Name, UniqFact>,
    uncond_ret_facts: &FxMap<Name, UniqFact>,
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
        facts: FxMap::default(),
        non_scalar: FxSet::default(),
        known_scalar: FxSet::default(),
        known_tags: FxMap::default(),
        known_sizes: FxMap::default(),
        is_shared_of: FxMap::default(),
        written_slots: FxMap::default(),
        not_tags: FxMap::default(),
        const_u8: FxMap::default(),
        proj_of: FxMap::default(),
        projected_slots: FxMap::default(),
        moved: FxSet::default(),
        pending_parent_inc: FxMap::default(),
        must_pending_inc: FxMap::default(),
        must_shared: FxSet::default(),
        dead_slots: FxMap::default(),
        ret_facts,
        esc,
        callee,
    };
    if let Some(pfs) = self_param_facts {
        for (p, pf) in params.iter().zip(pfs) {
            if pf.is_useful() {
                env.facts.insert(p.x, *pf);
            }
        }
    }
    let mut jp_incoming: FxMap<JoinPointId, JpIncoming<'_>> = FxMap::default();
    let body = redirect_body(
        body,
        &mut env,
        active_params,
        clone_names,
        uncond_ret_facts,
        &mut jp_incoming,
    );
    Decl::Fdecl {
        name: name.clone(),
        params: params.clone(),
        ty: ty.clone(),
        body,
        info: info.clone(),
    }
}

fn redirect_body<'a>(
    b: &FnBody,
    env: &mut UniqEnv<'a>,
    active_params: &FxMap<Name, Vec<UniqFact>>,
    clone_names: &FxMap<Name, Name>,
    uncond_ret_facts: &FxMap<Name, UniqFact>,
    jp_incoming: &mut FxMap<JoinPointId, JpIncoming<'a>>,
) -> FnBody {
    // Lean IR `Jdecl`s are strictly lexically scoped and non-recursive: every `Jmp(j, args)` lives
    // in the tail of `b` (or in a later `Jdecl` in `b`). Defer rewriting each `Jdecl` body until
    // `b`'s tail and `b.term` have run and accumulated the exact meet of all reachable `Jmp(j, _)`
    // states into `jp_incoming`, then rewrite `Jdecl`s in reverse declaration order!
    let mut instrs = Vec::with_capacity(b.instrs.len());
    let mut deferred_jps: Vec<(usize, JoinPointId, Vec<Param>, &FnBody)> = Vec::new();
    for instr in &b.instrs {
        match instr {
            Instr::Jdecl(j, ps, jb) => {
                let slot = instrs.len();
                deferred_jps.push((slot, *j, ps.clone(), jb));
                // Placeholder replaced in reverse order once all jumps to `j` have been observed.
                instrs.push(instr.clone());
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
                    && req.iter().zip(&arg_facts).all(|(r, a)| a.satisfies(*r))
                {
                    let rf = env.ret_facts.get(f).copied().unwrap_or(UniqFact::NONE);
                    env.facts.insert(*x, rf);
                    cname.clone()
                } else {
                    let rf = uncond_ret_facts.get(f).copied().unwrap_or(UniqFact::NONE);
                    env.facts.insert(*x, rf);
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
                let mut dummy_obs = FxMap::default();
                let mut dummy_ret = None;
                let single = FnBody {
                    instrs: vec![other.clone()],
                    term: Terminal::Unreachable,
                };
                let mut dummy_jps = FxMap::default();
                let dummy_name = Name::anonymous();
                env.eval_body(
                    &dummy_name,
                    &single,
                    &mut dummy_obs,
                    &mut dummy_ret,
                    &mut dummy_jps,
                );
                instrs.push(other.clone());
            }
        }
    }
    let term = match &b.term {
        Terminal::Jmp(j, args) => {
            record_jmp_incoming(env, *j, args, jp_incoming);
            Terminal::Jmp(*j, args.clone())
        }
        Terminal::Case { tid, x, x_ty, alts } => {
            let is_obj = x_ty.is_obj();
            let known_u8 = env.const_u8.get(x).copied();
            let mut covered_tags = 0u64;
            if is_obj {
                for a in alts {
                    if let Alt::Ctor(ci, _) = a
                        && ci.cidx < 64
                    {
                        covered_tags |= 1u64 << ci.cidx;
                    }
                }
            }
            let has_matching_ctor = known_u8.is_some_and(|c| {
                alts.iter()
                    .any(|a| matches!(a, Alt::Ctor(ci, _) if ci.cidx == u32::from(c)))
            });
            let alts = alts
                .iter()
                .map(|a| {
                    let reachable = match (known_u8, a) {
                        (Some(c), Alt::Ctor(ci, _)) => ci.cidx == u32::from(c),
                        (Some(_), Alt::Default(_)) => !has_matching_ctor,
                        (None, _) => true,
                    };
                    if !reachable {
                        // Dead branch (folded away by `optimize_body_rc`): keep untouched and do
                        // NOT pollute `jp_incoming` with unreachable jumps!
                        return a.clone();
                    }
                    let mut child = env.clone();
                    match a {
                        Alt::Ctor(ci, _) if is_obj => {
                            if ci.is_ref() {
                                child.non_scalar.insert(*x);
                                child.known_tags.insert(*x, ci.cidx);
                                child.known_sizes.insert(*x, ci.size);
                                if child.pending_parent_inc.contains_key(x) {
                                    // Preserve the underlying pre-`Inc` fact while `pending_parent_inc`
                                    // keeps `get_fact(*x) == NONE` until the matching `Dec` cancels it.
                                    if let Some(xf) = child.facts.get_mut(x) {
                                        let narrowed = xf.narrow_tag(ci.cidx);
                                        if narrowed.is_useful() {
                                            *xf = narrowed;
                                        } else {
                                            child.facts.remove(x);
                                        }
                                    }
                                } else {
                                    let narrowed = child.get_fact(*x).narrow_tag(ci.cidx);
                                    if narrowed.is_useful() {
                                        child.facts.insert(*x, narrowed);
                                    } else {
                                        child.facts.remove(x);
                                    }
                                }
                            } else {
                                child.facts.insert(*x, UniqFact::SCALAR);
                                child.non_scalar.remove(x);
                                child.known_scalar.insert(*x);
                                child.known_tags.remove(x);
                                child.moved.remove(x);
                                child.pending_parent_inc.remove(x);
                                child.must_pending_inc.remove(x);
                                child.must_shared.remove(x);
                            }
                        }
                        Alt::Ctor(ci, _) if !is_obj && !ci.is_ref() && ci.cidx <= 255 => {
                            child.const_u8.insert(*x, ci.cidx as u8);
                            if ci.cidx == 0
                                && let Some(&p) = env.is_shared_of.get(x)
                                && !child.get_fact(p).is_unique()
                                && !child.moved.contains(&p)
                                && !child.pending_parent_inc.contains_key(&p)
                            {
                                child.facts.insert(p, UniqFact::SHALLOW);
                            }
                        }
                        Alt::Default(_) if is_obj && covered_tags != 0 => {
                            *child.not_tags.entry(*x).or_insert(0) |= covered_tags;
                            let joined = child.get_fact(*x).with_excluded_tags(covered_tags);
                            if joined.is_useful() {
                                child.facts.insert(*x, joined);
                            }
                        }
                        _ => {}
                    }
                    match a {
                        Alt::Ctor(c, ab) => Alt::Ctor(
                            c.clone(),
                            redirect_body(
                                ab,
                                &mut child,
                                active_params,
                                clone_names,
                                uncond_ret_facts,
                                jp_incoming,
                            ),
                        ),
                        Alt::Default(ab) => Alt::Default(redirect_body(
                            ab,
                            &mut child,
                            active_params,
                            clone_names,
                            uncond_ret_facts,
                            jp_incoming,
                        )),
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

    // Now rewrite deferred `Jdecl`s in reverse declaration order using the exact meet of all
    // incoming reachable jumps targeting each `j`!
    for (slot, j, ps, jb) in deferred_jps.into_iter().rev() {
        let jb2 = if let Some(inc) = jp_incoming.remove(&j) {
            let mut jenv = enter_jp_env(inc, &ps);
            redirect_body(
                jb,
                &mut jenv,
                active_params,
                clone_names,
                uncond_ret_facts,
                jp_incoming,
            )
        } else {
            // Unreachable join point: keep untouched.
            jb.clone()
        };
        instrs[slot] = Instr::Jdecl(j, ps, jb2);
    }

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
    proj_vars: FxMap<u32, VarId>,
    /// `(n, off) -> VarId` for scalar projections `s := SProj(n, off, obj)` still matching.
    sproj_vars: FxMap<(u32, u32), VarId>,
}

/// Runs all intraprocedural RC optimizations on `decl`:
/// 1. `isShared` folding on proven-unique non-scalar objects + constant-`Case` dead-branch
///    elimination + single-use join-point threading (to fixpoint),
/// 2. Known-scalar `Inc`/`Dec` deletion + `Box`/`Unbox` roundtrip elimination,
/// 3. Unique `proj[k] p; inc f; dec p` -> `del p` fusion + adjacent `inc`/`dec` cancellation,
/// 4. Same-layout `del slot; ...; ctor` -> branchless in-place `Reuse` fusion (skipping redundant
///    stores of unchanged projected object/scalar fields!).
/// Pre-pass that folds dead `inc x; ...; isShared x` branches (proven `1` via `must_shared`) and
/// cancels the exposed balanced `inc x; ...; dec x` pairs (including across all-paths RC-transparent
/// join points) on every function in `funcs`. Multi-thread-safe and unconditionally sound — running
/// before `specialize_unique_module` removes Lean's spurious `inc x; isShared x; dec x` blocks in
/// tree-rebalancing code (`Std.DTreeMap.Internal.Impl.insert`/`erase`) that otherwise hide static
/// uniqueness of child nodes!
pub fn pre_simplify_dead_shared_rc(
    funcs: &mut [Arc<Decl>],
    esc: &EscapeSummary,
    callee: &dyn Fn(&Name) -> Option<Arc<Decl>>,
) -> bool {
    let empty_ret = FxMap::default();
    let mut any = false;
    for d in funcs.iter_mut() {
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
        let mut cur = body.clone();
        let mut env = FoldEnv::new(params, None, &empty_ret, esc, callee);
        let (b1, folded) = fold_is_shared_and_cases(&cur, &mut env);
        if folded {
            cur = sink_inc_and_cancel_pairs(b1);
            *d = Arc::new(Decl::Fdecl {
                name: name.clone(),
                params: params.clone(),
                ty: ty.clone(),
                body: cur,
                info: info.clone(),
            });
            any = true;
        }
    }
    any
}

pub fn optimize_rc(
    decl: &Decl,
    param_facts: Option<&[UniqFact]>,
    ret_facts: &FxMap<Name, UniqFact>,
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

    // Fixpoint rounds: folding `isShared` -> threading single-use JPs exposes constant `x_12 == 0`
    // inside `block_1`/`block_2`, which folds the reuse `case` and exposes `del` -> `reuse`!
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

    // Round B2: Profit-guided `Inc` sinking into `Case` arms + multi-thread-safe `Inc`/`Dec`
    // cancellation across RC-transparent instructions (eliminates Lean's speculative `inc child`
    // before `match` followed by immediate `dec child` on non-matching `default` arms, e.g.
    // `Lean.RBNode.ins` balance checks).
    cur_body = sink_inc_and_cancel_pairs(cur_body);

    // Round C: Known-scalar RC elimination, `Box`/`Unbox` roundtrip elimination, adjacent
    // `inc`/`dec` cancellation, and unique `proj + inc + dec -> del` fusion + `Reset`/`Reuse`
    // annotations.
    let mut rc_ctx = RcCleanCtx::new(params, param_facts, ret_facts, esc, callee);
    cur_body = clean_rc_body(cur_body, &mut rc_ctx, &mut ann);

    // Round D: Same-layout `del slot; ...; Ctor` -> branchless in-place `Reuse` fusion!
    let mut del_ctx = DelReuseCtx::new(params, param_facts, ret_facts, esc, callee);
    cur_body = fuse_del_to_reuse(cur_body, &mut del_ctx, &mut ann);

    // Round D2: In-place `Box(UInt64|USize|Float|Float32)` reuse (`Unbox(old); ...; Box + Dec(old, 1)`
    // -> `if !isShared(old) { SSet(old, 0, 0, new_val, ty) } else { Dec(old); Box(ty, new_val) }`).
    // Sound for BOTH unique and persistent-init accumulator loops (iteration 0 allocates once if
    // persistent `m_rc == 0`, iterations 1..N overwrite the 16-byte box in place with zero alloc/free!).
    cur_body = fuse_scalar_box_reuse(cur_body, &mut FxMap::default(), &mut next_var, &mut next_jp);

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

#[derive(Clone)]
struct FoldEnv<'a> {
    facts: FxMap<VarId, UniqFact>,
    non_scalar: FxSet<VarId>,
    known_tags: FxMap<VarId, u32>,
    const_u8: FxMap<VarId, u8>,
    proj_of: FxMap<VarId, (VarId, u32)>,
    projected_slots: FxMap<VarId, FxSet<u32>>,
    moved: FxSet<VarId>,
    pending_parent_inc: FxMap<VarId, (VarId, u32)>,
    must_pending_inc: FxMap<VarId, (VarId, u32)>,
    /// Variables proven `non_scalar` that have received `Instr::Inc { x, n >= 1 }` with zero
    /// intervening refcount-decrementing instructions (`Dec`/`Del`/`Reset`/`Reuse`/`Fap`/`Ap`).
    must_shared: FxSet<VarId>,
    dead_slots: FxMap<VarId, u64>,
    ret_facts: &'a FxMap<Name, UniqFact>,
    esc: &'a EscapeSummary,
    callee: &'a dyn Fn(&Name) -> Option<Arc<Decl>>,
}

impl<'a> FoldEnv<'a> {
    fn new(
        params: &[Param],
        param_facts: Option<&[UniqFact]>,
        ret_facts: &'a FxMap<Name, UniqFact>,
        esc: &'a EscapeSummary,
        callee: &'a dyn Fn(&Name) -> Option<Arc<Decl>>,
    ) -> Self {
        let mut facts = FxMap::default();
        if let Some(pfs) = param_facts {
            for (p, pf) in params.iter().zip(pfs) {
                if pf.is_useful() {
                    facts.insert(p.x, *pf);
                }
            }
        }
        Self {
            facts,
            non_scalar: FxSet::default(),
            known_tags: FxMap::default(),
            const_u8: FxMap::default(),
            proj_of: FxMap::default(),
            projected_slots: FxMap::default(),
            moved: FxSet::default(),
            pending_parent_inc: FxMap::default(),
            must_pending_inc: FxMap::default(),
            must_shared: FxSet::default(),
            dead_slots: FxMap::default(),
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
        if let Some((p, k)) = self.pending_parent_inc.remove(&v) {
            if k < 64 {
                *self.dead_slots.entry(p).or_insert(0) |= 1u64 << k;
            }
            self.invalidate(v);
            return UniqFact::NONE;
        }
        let mut f = self.get_fact(v);
        let mut pending_mask = 0u64;
        for &(p, k) in self.pending_parent_inc.values() {
            if p == v && k < 64 {
                pending_mask |= 1u64 << k;
            }
        }
        let dm = self.dead_slots.get(&v).copied().unwrap_or(0) | pending_mask;
        if dm != 0 {
            if let Some(&c) = self.known_tags.get(&v) {
                if (c as usize) < MAX_UNIQ_TAGS {
                    f.fields_of_tag[c as usize] &= !dm;
                }
            } else {
                for m in &mut f.fields_of_tag {
                    *m &= !dm;
                }
            }
        }
        if f.is_useful() && (self.non_scalar.contains(&v) || f != UniqFact::SCALAR) {
            self.moved.insert(v);
        }
        f
    }

    fn invalidate(&mut self, v: VarId) {
        self.facts.remove(&v);
        self.must_pending_inc
            .retain(|&c, &mut (p, _)| c != v && p != v);
        self.moved.insert(v);
    }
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

fn fold_is_shared_and_cases(b: &FnBody, env: &mut FoldEnv<'_>) -> (FnBody, bool) {
    let mut changed = false;
    let mut instrs = Vec::with_capacity(b.instrs.len());

    for (idx, instr) in b.instrs.iter().enumerate() {
        match instr {
            Instr::Jdecl(j, ps, jb) => {
                let mut jenv = env.clone();
                // Any jump path to `j` may have decremented or moved a parent/child after this
                // `Jdecl`, so never rely on outer `must_pending_inc` inside `jb`.
                jenv.must_pending_inc.clear();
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
                    jenv.facts.remove(&p.x);
                    jenv.const_u8.remove(&p.x);
                    jenv.non_scalar.remove(&p.x);
                    jenv.must_shared.remove(&p.x);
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
                } else if env.non_scalar.contains(p)
                    && (env.must_shared.contains(p)
                        || (!env.moved.contains(p)
                            && env
                                .must_pending_inc
                                .get(p)
                                .is_some_and(|&(parent, _)| !env.moved.contains(&parent))))
                {
                    env.const_u8.insert(*x, 1);
                    env.facts.insert(*x, UniqFact::SCALAR);
                    instrs.push(Instr::Vdecl(
                        *x,
                        ty.clone(),
                        Expr::Lit(LitVal::Num(Nat::Small(1)), LitObj(1)),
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
                            let f = fold_ctor_args(env, ci.cidx, args);
                            env.facts.insert(*x, f);
                            env.non_scalar.insert(*x);
                            env.known_tags.insert(*x, ci.cidx);
                        }
                    }
                    Expr::Reuse(slot, ci, _, args) => {
                        env.must_shared.clear();
                        env.invalidate(*slot);
                        if !ci.is_ref() {
                            env.facts.insert(*x, UniqFact::SCALAR);
                        } else {
                            let f = fold_ctor_args(env, ci.cidx, args);
                            env.facts.insert(*x, f);
                            env.non_scalar.insert(*x);
                            env.known_tags.insert(*x, ci.cidx);
                        }
                    }
                    Expr::Reset(_, p) => {
                        env.must_shared.clear();
                        env.invalidate(*p);
                        env.facts.insert(*x, UniqFact::NONE);
                    }
                    Expr::Box(bt, _) => match bt {
                        IrType::UInt8 | IrType::UInt16 | IrType::UInt32 => {
                            env.facts.insert(*x, UniqFact::SCALAR);
                        }
                        IrType::UInt64 | IrType::USize | IrType::Float | IrType::Float32 => {
                            env.facts.insert(*x, UniqFact::SCALAR);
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
                        let ptag = env.known_tags.get(p).copied();
                        let fresh = env.projected_slots.entry(*p).or_default().insert(*k);
                        env.proj_of.insert(*x, (*p, *k));
                        let slot_dead = *k < 64
                            && (env.dead_slots.get(p).copied().unwrap_or(0) & (1u64 << *k)) != 0;
                        if fresh && !slot_dead {
                            let ff = pf.field_fact(ptag, *k);
                            if ff.is_useful() {
                                env.facts.insert(*x, ff);
                            }
                        }
                    }
                    Expr::Fap(f, args) => {
                        env.must_shared.clear();
                        if args.is_empty() {
                            let cf = closed_const_fact(f, env.callee);
                            env.facts.insert(*x, cf);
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
                        env.must_shared.clear();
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
                if *n >= 1 && env.non_scalar.contains(x) {
                    env.must_shared.insert(*x);
                }
                if *n == 1
                    && let Some(&(p, k)) = env.proj_of.get(x)
                    && env.get_fact(p).is_unique()
                    && !env.pending_parent_inc.contains_key(x)
                {
                    let existing: Vec<VarId> = env
                        .pending_parent_inc
                        .iter()
                        .filter(|&(_, &(pp, pk))| pp == p && pk == k)
                        .map(|(&v, _)| v)
                        .collect();
                    if existing.is_empty() {
                        env.pending_parent_inc.insert(*x, (p, k));
                        env.must_pending_inc.insert(*x, (p, k));
                    } else {
                        for ev in existing {
                            if let Some((ep, ek)) = env.pending_parent_inc.remove(&ev)
                                && ek < 64
                            {
                                *env.dead_slots.entry(ep).or_insert(0) |= 1u64 << ek;
                            }
                            env.must_pending_inc.remove(&ev);
                            env.invalidate(ev);
                        }
                        env.invalidate(*x);
                    }
                } else {
                    if let Some((p, k)) = env.pending_parent_inc.remove(x)
                        && k < 64
                    {
                        *env.dead_slots.entry(p).or_insert(0) |= 1u64 << k;
                    }
                    env.must_pending_inc.remove(x);
                    env.invalidate(*x);
                }
                instrs.push(instr.clone());
            }
            Instr::Dec { x, n, .. } => {
                env.must_shared.clear();
                if *n == 1 && !env.moved.contains(x) && env.pending_parent_inc.remove(x).is_some() {
                    // Balanced `v = proj[k] p; inc v; ...; dec v`: no-op cancellation.
                    env.must_pending_inc.remove(x);
                } else if *n == 1 && env.get_fact(*x).is_unique() {
                    env.pending_parent_inc.retain(|_, (p, _)| *p != *x);
                    env.must_pending_inc.retain(|_, (p, _)| *p != *x);
                } else if *n == 1
                    && !env.pending_parent_inc.contains_key(x)
                    && let Some(&(p, k)) = env.proj_of.get(x)
                    && env.get_fact(p).is_unique()
                    && k < 64
                    && (env.dead_slots.get(&p).copied().unwrap_or(0) & (1u64 << k)) == 0
                {
                    let matches: Vec<VarId> = env
                        .pending_parent_inc
                        .iter()
                        .filter(|&(_, &(pp, pk))| pp == p && pk == k)
                        .map(|(&v, _)| v)
                        .collect();
                    if matches.len() == 1 {
                        env.pending_parent_inc.remove(&matches[0]);
                        env.must_pending_inc.remove(&matches[0]);
                        *env.dead_slots.entry(p).or_insert(0) |= 1u64 << k;
                    }
                }
                env.invalidate(*x);
                instrs.push(instr.clone());
            }
            Instr::Del(x) => {
                env.must_shared.clear();
                env.invalidate(*x);
                instrs.push(instr.clone());
            }
            Instr::Set(x, k, a) => {
                if let Some(slots) = env.projected_slots.get_mut(x) {
                    slots.remove(k);
                }
                if *k < 64
                    && let Some(dm) = env.dead_slots.get_mut(x)
                {
                    *dm &= !(1u64 << *k);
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
                    env.must_pending_inc.remove(&v);
                    env.invalidate(v);
                }
                if let Arg::Var(v) = a {
                    let af = env.consume(*v);
                    let xtag = env.known_tags.get(x).copied();
                    if let Some(xf) = env.facts.get_mut(x) {
                        xf.after_set(xtag, *k, af);
                    }
                }
                instrs.push(instr.clone());
            }
            Instr::SetTag(x, c) => {
                let old_tag = env.known_tags.insert(*x, *c);
                if let Some(xf) = env.facts.get_mut(x) {
                    xf.after_set_tag(old_tag, *c);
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
                        child.known_tags.insert(*x, ci.cidx);
                        if child.pending_parent_inc.contains_key(x) {
                            if let Some(xf) = child.facts.get_mut(x) {
                                let narrowed = xf.narrow_tag(ci.cidx);
                                if narrowed.is_useful() {
                                    *xf = narrowed;
                                } else {
                                    child.facts.remove(x);
                                }
                            }
                        } else {
                            let narrowed = child.get_fact(*x).narrow_tag(ci.cidx);
                            if narrowed.is_useful() {
                                child.facts.insert(*x, narrowed);
                            } else {
                                child.facts.remove(x);
                            }
                        }
                    } else if is_obj {
                        child.facts.insert(*x, UniqFact::SCALAR);
                        child.non_scalar.remove(x);
                        child.known_tags.remove(x);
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

fn fold_ctor_args(env: &mut FoldEnv<'_>, cidx: u32, args: &[Arg]) -> UniqFact {
    let mut arg_facts = Vec::with_capacity(args.len());
    for a in args {
        let af = match a {
            Arg::Var(v) => env.consume(*v),
            Arg::Erased => UniqFact::SCALAR,
        };
        arg_facts.push(af);
    }
    UniqFact::from_ctor(cidx, &arg_facts)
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

// ----- Round C: Scalar RC elision, Box/Unbox elimination, Inc/Dec cancellation, unique proj+inc+dec -> del

#[derive(Clone)]
struct RcCleanCtx<'a> {
    facts: FxMap<VarId, UniqFact>,
    scalars: FxSet<VarId>,
    non_persistent: FxSet<VarId>,
    known_ctors: FxMap<VarId, KnownCtor>,
    /// `boxed_var -> unboxed_src_var` for `let b := Box(t, src)` (only for heap-boxed scalars
    /// `UInt64`/`USize`/`Float`/`Float32` or small scalars).
    boxed_from: FxMap<VarId, (IrType, VarId)>,
    ret_facts: &'a FxMap<Name, UniqFact>,
    esc: &'a EscapeSummary,
    callee: &'a dyn Fn(&Name) -> Option<Arc<Decl>>,
}

impl<'a> RcCleanCtx<'a> {
    fn new(
        params: &[Param],
        param_facts: Option<&[UniqFact]>,
        ret_facts: &'a FxMap<Name, UniqFact>,
        esc: &'a EscapeSummary,
        callee: &'a dyn Fn(&Name) -> Option<Arc<Decl>>,
    ) -> Self {
        let mut facts = FxMap::default();
        let non_persistent = FxSet::default();
        if let Some(pfs) = param_facts {
            for (p, pf) in params.iter().zip(pfs) {
                if pf.is_useful() {
                    facts.insert(p.x, *pf);
                    // NEVER insert function parameters into `non_persistent`: `pf.is_unique()`
                    // (including `UniqFact::SCALAR` and `UniqFact::REC` on inductive types like
                    // `List.nil`, `Tree.leaf`, or polymorphic `Error.entityDoesNotExist = 0x1`)
                    // does NOT prove `p` is non-scalar; clearing `check` on `Inc`/`Dec` would
                    // dereference a tagged scalar!
                }
            }
        }
        Self {
            facts,
            scalars: FxSet::default(),
            non_persistent,
            known_ctors: FxMap::default(),
            boxed_from: FxMap::default(),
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

/// Runs unconditional local `must_shared` `isShared` folding + `sink_inc_and_cancel_pairs` over
/// every module function BEFORE `specialize_unique_module`.
///
/// Soundness: runs with ZERO parameter uniqueness assumptions and empty `ret_facts`, so ONLY
/// unconditionally dead `isShared` checks (e.g. `inc x; set p[k] := x; jmp jp { isShared x }`
/// from Lean's `ExpandResetReuse` in `Std.DTreeMap` rotations!) and balanced local `Inc`/`Dec`
/// pairs across pure Nat/scalar checks are simplified — removing spurious `UniqFact` poisoning
/// before interprocedural uniqueness analysis!
pub fn pre_sink_incs(
    funcs: &mut [Arc<Decl>],
    esc: &EscapeSummary,
    callee: &dyn Fn(&Name) -> Option<Arc<Decl>>,
) {
    let empty_ret: FxMap<Name, UniqFact> = FxMap::default();
    for d in funcs.iter_mut() {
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
        if name.last_str() == Some("_boxed") {
            continue;
        }
        let mut fenv = FoldEnv {
            facts: FxMap::default(),
            non_scalar: FxSet::default(),
            known_tags: FxMap::default(),
            const_u8: FxMap::default(),
            proj_of: FxMap::default(),
            projected_slots: FxMap::default(),
            moved: FxSet::default(),
            pending_parent_inc: FxMap::default(),
            must_pending_inc: FxMap::default(),
            must_shared: FxSet::default(),
            dead_slots: FxMap::default(),
            ret_facts: &empty_ret,
            esc,
            callee,
        };
        let (b1, _) = fold_is_shared_and_cases(body, &mut fenv);
        let b2 = sink_inc_and_cancel_pairs(b1);
        if b2 != *body {
            *d = Arc::new(Decl::Fdecl {
                name: name.clone(),
                params: params.clone(),
                ty: ty.clone(),
                body: b2,
                info: info.clone(),
            });
        }
    }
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

/// Checks whether `decl` has any RC operations (`IsShared`, `Reset`, `Reuse`, `Del`).
fn clean_rc_body(b: FnBody, ctx: &mut RcCleanCtx<'_>, ann: &mut RcOptAnnotations) -> FnBody {
    let mut out: Vec<Instr> = Vec::with_capacity(b.instrs.len());
    // Pending `inc[1]` instructions emitted into `out`: `var -> (out_index, parent_obj, field_idx)`.
    // Valid ONLY while nothing between `inc` and `dec parent` could observe `var`'s refcount!
    let mut pending_proj_inc: FxMap<VarId, (usize, VarId, u32)> = FxMap::default();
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
                    let mut cancelled_slots: FxSet<u32> = FxSet::default();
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
                            let arg_facts: Vec<UniqFact> = args
                                .iter()
                                .map(|a| match a {
                                    Arg::Var(v) => {
                                        ctx.facts.get(v).copied().unwrap_or(UniqFact::NONE)
                                    }
                                    Arg::Erased => UniqFact::SCALAR,
                                })
                                .collect();
                            ctx.facts
                                .insert(x, UniqFact::from_ctor(ci.cidx, &arg_facts));
                            ctx.non_persistent.insert(x);
                            let mut proj_vars = FxMap::default();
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
                                    sproj_vars: FxMap::default(),
                                },
                            );
                        }
                    }
                    Expr::Reset(_, p) => {
                        if ctx
                            .facts
                            .get(p)
                            .is_some_and(|f| f.is_unique() && *f != UniqFact::SCALAR)
                        {
                            ann.branchless_resets.insert(x);
                            ctx.facts.insert(x, UniqFact::SHALLOW);
                            ctx.non_persistent.insert(x);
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
                            let mut proj_vars = FxMap::default();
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
                                    sproj_vars: FxMap::default(),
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
                                ctx.facts.insert(x, UniqFact::SCALAR);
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
                        let ptag = ctx.known_ctors.get(p).map(|kc| kc.info.cidx);
                        if let Some(kc) = ctx.known_ctors.get_mut(p) {
                            kc.proj_vars.insert(*k, x);
                        }
                        if let Some(pf) = ctx.facts.get(p).copied() {
                            let ff = pf.field_fact(ptag, *k);
                            if ff.is_useful() {
                                ctx.facts.insert(x, ff);
                            }
                        }
                    }
                    Expr::SProj(n, off, p) => {
                        if let Some(kc) = ctx.known_ctors.get_mut(p) {
                            kc.sproj_vars.insert((*n, *off), x);
                        }
                    }
                    Expr::Fap(f, args) if args.is_empty() => {
                        let cf = closed_const_fact(f, ctx.callee);
                        if cf.is_useful() {
                            ctx.facts.insert(x, cf);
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
                            && rf.is_useful()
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
                        let cur = child.facts.get(&x).copied().unwrap_or(UniqFact::NONE);
                        let narrowed = cur.narrow_tag(ci.cidx);
                        if narrowed.is_useful() {
                            child.facts.insert(x, narrowed);
                            if narrowed.is_unique() {
                                child.non_persistent.insert(x);
                            }
                        } else {
                            child.facts.remove(&x);
                        }
                        child.known_ctors.entry(x).or_insert_with(|| KnownCtor {
                            info: ci.clone(),
                            proj_vars: FxMap::default(),
                            sproj_vars: FxMap::default(),
                        });
                    } else if let Alt::Ctor(ci, _) = &a
                        && is_obj
                        && !ci.is_ref()
                    {
                        child.scalars.insert(x);
                        child.non_persistent.remove(&x);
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
    facts: FxMap<VarId, UniqFact>,
    non_scalar: FxSet<VarId>,
    known_ctors: FxMap<VarId, KnownCtor>,
    ret_facts: &'a FxMap<Name, UniqFact>,
    esc: &'a EscapeSummary,
    callee: &'a dyn Fn(&Name) -> Option<Arc<Decl>>,
}

impl<'a> DelReuseCtx<'a> {
    fn new(
        params: &[Param],
        param_facts: Option<&[UniqFact]>,
        ret_facts: &'a FxMap<Name, UniqFact>,
        esc: &'a EscapeSummary,
        callee: &'a dyn Fn(&Name) -> Option<Arc<Decl>>,
    ) -> Self {
        let mut facts = FxMap::default();
        if let Some(pfs) = param_facts {
            for (p, pf) in params.iter().zip(pfs) {
                if pf.is_useful() {
                    facts.insert(p.x, *pf);
                }
            }
        }
        Self {
            facts,
            non_scalar: FxSet::default(),
            known_ctors: FxMap::default(),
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
                        let mut proj_vars = FxMap::default();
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
                                sproj_vars: FxMap::default(),
                            },
                        );
                    }
                    Expr::Reuse(slot, ci, _, args) if ci.is_ref() => {
                        ctx.facts.remove(slot);
                        ctx.facts.insert(x, UniqFact::SHALLOW);
                        ctx.non_scalar.insert(x);
                        let mut proj_vars = FxMap::default();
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
                                sproj_vars: FxMap::default(),
                            },
                        );
                    }
                    Expr::Proj(k, p) => {
                        let ptag = ctx.known_ctors.get(p).map(|kc| kc.info.cidx);
                        if let Some(kc) = ctx.known_ctors.get_mut(p) {
                            kc.proj_vars.insert(*k, x);
                        }
                        if let Some(pf) = ctx.facts.get(p).copied() {
                            let ff = pf.field_fact(ptag, *k);
                            if ff.is_useful() {
                                ctx.facts.insert(x, ff);
                            }
                        }
                    }
                    Expr::SProj(n, off, p) => {
                        if let Some(kc) = ctx.known_ctors.get_mut(p) {
                            kc.sproj_vars.insert((*n, *off), x);
                        }
                    }
                    Expr::Fap(f, args) if args.is_empty() => {
                        let cf = closed_const_fact(f, ctx.callee);
                        if cf.is_useful() {
                            ctx.facts.insert(x, cf);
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
                            && rf.is_useful()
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
                        let cur = child.facts.get(&x).copied().unwrap_or(UniqFact::NONE);
                        let narrowed = cur.narrow_tag(ci.cidx);
                        if narrowed.is_useful() {
                            child.facts.insert(x, narrowed);
                        } else {
                            child.facts.remove(&x);
                        }
                        child.known_ctors.entry(x).or_insert_with(|| KnownCtor {
                            info: ci.clone(),
                            proj_vars: FxMap::default(),
                            sproj_vars: FxMap::default(),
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

/// Removes dead pure `Vdecl`s (literals, projections, `IsShared`) whose result is never used.
fn elim_dead_pure(b: FnBody) -> FnBody {
    let mut stats = FxMap::default();
    count_var_uses(&b, &mut stats);
    elim_dead_pure_go(b, &stats)
}

fn elim_dead_pure_go(b: FnBody, stats: &FxMap<VarId, VarUseStats>) -> FnBody {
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
            meta: FxSet::default(),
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
        let map: FxMap<Name, Arc<Decl>> = funcs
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
        let map: FxMap<Name, Arc<Decl>> = funcs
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
        let map: FxMap<Name, Arc<Decl>> = funcs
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
        let map2: FxMap<Name, Arc<Decl>> = funcs2
            .iter()
            .map(|d| (d.name().clone(), d.clone()))
            .collect();
        let lookup2 = |n: &Name| map2.get(n).cloned();
        let esc2 = escape::analyze(&funcs2, &lookup2);
        let (opt_d, _) = optimize_rc(&set_fn, None, &FxMap::default(), &esc2, &lookup2);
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
            meta: FxSet::default(),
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
            let mut map = FxMap::default();
            map.insert(main.name().clone(), main);
            map.insert(bad_decl.name().clone(), bad_decl);
            assert!(
                !is_single_threaded_exe(&info, &[], &|n| map.get(n).cloned()),
                "MV-4: `{tag}` extern must disable single-threaded RC lowering!"
            );
        }
    }

    #[test]
    fn tag_aware_uniq_fact_after_set_and_set_tag_preserve_recursive_invariant() {
        // 1. Recursive invariant soundness for `after_set`: storing a child `af` whose own
        //    `fields_of_tag[1]` has bit 0 = 0 into `(tag=1, slot=0)` must NOT restore bit 0!
        let mut parent =
            UniqFact::from_ctor(1, &[UniqFact::SCALAR, UniqFact::NONE, UniqFact::SCALAR]);
        assert_eq!(parent.fields_of_tag[1] & 0b111, 0b101);
        let child_with_nonuniq_slot0 =
            UniqFact::from_ctor(1, &[UniqFact::NONE, UniqFact::SCALAR, UniqFact::SCALAR]);
        assert_eq!(child_with_nonuniq_slot0.fields_of_tag[1] & 0b111, 0b110);
        parent.after_set(Some(1), 0, child_with_nonuniq_slot0);
        assert_eq!(
            parent.fields_of_tag[1] & 0b001,
            0,
            "after_set must not restore bit k when stored child has non-unique grandchildren at (c, k)"
        );

        // R2-1: `after_set` must NEVER `|=` a 0 bit back to 1 (even for SCALAR or a child whose
        // own bit `k` is 1!), because another slot of `parent` may hold a tag-1 descendant whose
        // slot 0 is shared (`m_rc == 2`)!
        let mut parent2 = UniqFact::from_ctor(1, &[UniqFact::NONE, child_with_nonuniq_slot0]);
        assert_eq!(parent2.fields_of_tag[1] & 0b11, 0b10);
        parent2.after_set(Some(1), 0, UniqFact::SCALAR);
        assert_eq!(
            parent2.fields_of_tag[1] & 0b01,
            0,
            "R2-1: after_set(SCALAR) must not restore bit 0 when another child has shared slot 0"
        );
        parent2.after_set(
            Some(1),
            0,
            UniqFact::from_ctor(1, &[UniqFact::SCALAR, UniqFact::SCALAR]),
        );
        assert_eq!(
            parent2.fields_of_tag[1] & 0b01,
            0,
            "R2-1: after_set(unique child) must not restore bit 0 when sibling has shared slot 0"
        );

        // R2-2: `with_excluded_tags` inside `Alt::Default` must clear non-excluded `fields_of_tag`
        // when setting any new bit in `tag_mask`, so a persistent child (`m_rc == 0`) with tag 0
        // inside a tag-2 parent is NEVER upgraded to `UNIQUE`!
        let persistent_tag0 = UniqFact::persistent_ctor(0);
        let parent_of_persistent = UniqFact::from_ctor(2, &[persistent_tag0]);
        assert_eq!(parent_of_persistent.tag_mask & 1, 0);
        assert_eq!(parent_of_persistent.fields_of_tag[2] & 1, 1);
        let after_default = parent_of_persistent.with_excluded_tags(1u64 << 0);
        let child_fact = after_default.field_fact(Some(2), 0);
        assert!(
            !child_fact.is_unique(),
            "R2-2: persistent tag-0 child inside tag-2 parent must NOT become UNIQUE after with_excluded_tags(1<<0)!"
        );

        // 2. Recursive invariant soundness for `after_set_tag`: changing a `Tree.node` (tag 1,
        //    slot 1 = Nat = non-unique, mask 0b101) to tag 0 (whose vacuous mask was u64::MAX)
        //    must intersect `fields_of_tag[0]` with `old_mask` so slot 1 stays non-unique!
        let mut fbip =
            UniqFact::from_ctor(1, &[UniqFact::SCALAR, UniqFact::NONE, UniqFact::SCALAR]);
        assert_eq!(fbip.fields_of_tag[0], u64::MAX);
        fbip.after_set_tag(Some(1), 0);
        assert_eq!(
            fbip.fields_of_tag[0] & 0b111,
            0b101,
            "after_set_tag must intersect new tag's mask with old tag's mask"
        );
        // Unknown old_tag conservatively clears new tag's mask to 0.
        let mut unknown = UniqFact::from_ctor(1, &[UniqFact::SCALAR]);
        unknown.after_set_tag(None, 0);
        assert_eq!(unknown.fields_of_tag[0], 0);
    }

    #[test]
    fn join_point_redirect_and_reset_reuse_v_unused_dec_cancellation() {
        // Models Lean's `ExpandResetReuse` double-projection idiom (`cb-rbmap-fbip` `balance`):
        //   v1 = proj[0] p; inc v1; case v1 of Ctor(0) => {
        //     v_unused = proj[0] p; dec v_unused; ...
        //     -- `v1` is now back at m_rc == 1 and `isShared v1` folds to 0!
        //   }
        // Plus exact join-point `redirect_body` propagation: a `Jdecl` receiving unique results
        // from both arms of a `Case` redirects calls on its join-point parameter to `_slean_uniq`.
        let node = CtorInfo {
            name: Name::from_dotted("T.node"),
            cidx: 1,
            size: 1,
            usize: 0,
            ssize: 0,
        };
        let leaf = CtorInfo {
            name: Name::from_dotted("T.leaf"),
            cidx: 0,
            size: 0,
            usize: 0,
            ssize: 0,
        };
        let step_name = Name::from_dotted("T.step");
        let step = mk_fdecl(
            "T.step",
            vec![Param {
                x: 1,
                borrow: false,
                ty: IrType::TObject,
            }],
            IrType::TObject,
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
                                instrs: vec![],
                                term: Terminal::Ret(Arg::Var(1)),
                            },
                        ),
                        Alt::Ctor(
                            node.clone(),
                            FnBody {
                                instrs: vec![
                                    Instr::Vdecl(2, IrType::TObject, Expr::Proj(0, 1)),
                                    Instr::Inc {
                                        x: 2,
                                        n: 1,
                                        check: true,
                                        persistent: false,
                                    },
                                ],
                                term: Terminal::Case {
                                    tid: Name::from_dotted("T"),
                                    x: 2,
                                    x_ty: IrType::TObject,
                                    alts: vec![
                                        Alt::Ctor(
                                            leaf.clone(),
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
                                            node.clone(),
                                            FnBody {
                                                instrs: vec![
                                                    Instr::Vdecl(
                                                        3,
                                                        IrType::TObject,
                                                        Expr::Proj(0, 1),
                                                    ),
                                                    Instr::Dec {
                                                        x: 3,
                                                        n: 1,
                                                        check: true,
                                                        persistent: false,
                                                    },
                                                    Instr::Del(1),
                                                    Instr::Vdecl(
                                                        4,
                                                        IrType::UInt8,
                                                        Expr::IsShared(2),
                                                    ),
                                                    Instr::Vdecl(
                                                        5,
                                                        IrType::TObject,
                                                        Expr::Fap(
                                                            step_name.clone(),
                                                            vec![Arg::Var(2)],
                                                        ),
                                                    ),
                                                ],
                                                term: Terminal::Ret(Arg::Var(5)),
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
        // Driver passes a unique tree through a join point (`Jdecl`) before calling `T.step`.
        let run = mk_fdecl(
            "T.run",
            vec![Param {
                x: 1,
                borrow: false,
                ty: IrType::UInt8,
            }],
            IrType::TObject,
            FnBody {
                instrs: vec![Instr::Jdecl(
                    1,
                    vec![Param {
                        x: 10,
                        borrow: false,
                        ty: IrType::TObject,
                    }],
                    FnBody {
                        instrs: vec![Instr::Vdecl(
                            11,
                            IrType::TObject,
                            Expr::Fap(step_name.clone(), vec![Arg::Var(10)]),
                        )],
                        term: Terminal::Ret(Arg::Var(11)),
                    },
                )],
                term: Terminal::Case {
                    tid: Name::from_dotted("Bool"),
                    x: 1,
                    x_ty: IrType::UInt8,
                    alts: vec![
                        Alt::Ctor(
                            CtorInfo {
                                name: Name::from_dotted("Bool.false"),
                                cidx: 0,
                                size: 0,
                                usize: 0,
                                ssize: 0,
                            },
                            FnBody {
                                instrs: vec![Instr::Vdecl(
                                    2,
                                    IrType::TObject,
                                    Expr::Ctor(leaf.clone(), vec![]),
                                )],
                                term: Terminal::Jmp(1, vec![Arg::Var(2)]),
                            },
                        ),
                        Alt::Ctor(
                            CtorInfo {
                                name: Name::from_dotted("Bool.true"),
                                cidx: 1,
                                size: 0,
                                usize: 0,
                                ssize: 0,
                            },
                            FnBody {
                                instrs: vec![
                                    Instr::Vdecl(3, IrType::TObject, Expr::Ctor(leaf, vec![])),
                                    Instr::Vdecl(
                                        4,
                                        IrType::TObject,
                                        Expr::Ctor(node, vec![Arg::Var(3)]),
                                    ),
                                ],
                                term: Terminal::Jmp(1, vec![Arg::Var(4)]),
                            },
                        ),
                    ],
                },
            },
        );
        let funcs = vec![step.clone(), run.clone()];
        let map: FxMap<Name, Arc<Decl>> = funcs
            .iter()
            .map(|d| (d.name().clone(), d.clone()))
            .collect();
        let esc = EscapeSummary::default();
        let plan = specialize_unique_module(&funcs, &esc, &|n| map.get(n).cloned());
        let uniq_name = Name::from_dotted("T.step._slean_uniq");
        assert!(
            plan.clones.iter().any(|c| c.name() == &uniq_name),
            "T.step._slean_uniq should be cloned when v_unused dec cancels pending inc AND Jdecl passes unique arg!"
        );
        // Verify `T.run`'s Jdecl body redirected to `T.step._slean_uniq`.
        let rw_run = plan
            .rewritten
            .get(&Name::from_dotted("T.run"))
            .expect("T.run should be rewritten");
        let Decl::Fdecl { body: run_body, .. } = rw_run else {
            panic!("expected Fdecl");
        };
        let mut cs = Vec::new();
        run_body.callees(&mut cs);
        assert!(
            cs.contains(&uniq_name),
            "Jdecl body in T.run must redirect T.step -> T.step._slean_uniq; callees={cs:?}"
        );
    }

    #[test]
    fn r2_3_double_proj_inc_is_not_over_cancelled_by_single_v_unused_dec() {
        // R2-3 counterexample:
        //   v1 = proj[0] p; inc v1;    // m_rc == 2
        //   v2 = proj[0] p; inc v2;    // m_rc == 3!
        //   v3 = proj[0] p; dec[1] v3; // m_rc == 2 (STILL SHARED!)
        //   isShared v1                // MUST NOT fold to 0!
        let node = CtorInfo {
            name: Name::from_dotted("T.node"),
            cidx: 1,
            size: 1,
            usize: 0,
            ssize: 0,
        };
        let leaf = CtorInfo {
            name: Name::from_dotted("T.leaf"),
            cidx: 0,
            size: 0,
            usize: 0,
            ssize: 0,
        };
        let f = mk_fdecl(
            "T.doubleInc",
            vec![],
            IrType::UInt8,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(1, IrType::TObject, Expr::Ctor(leaf, vec![])),
                    Instr::Vdecl(
                        2,
                        IrType::TObject,
                        Expr::Ctor(node.clone(), vec![Arg::Var(1)]),
                    ),
                    Instr::Vdecl(3, IrType::TObject, Expr::Ctor(node, vec![Arg::Var(2)])),
                    // `p` = var 3 (unique, slot 0 = var 2 which is a heap node!).
                    Instr::Vdecl(4, IrType::TObject, Expr::Proj(0, 3)),
                    Instr::Inc {
                        x: 4,
                        n: 1,
                        check: true,
                        persistent: false,
                    },
                    Instr::Vdecl(5, IrType::TObject, Expr::Proj(0, 3)),
                    Instr::Inc {
                        x: 5,
                        n: 1,
                        check: true,
                        persistent: false,
                    },
                    Instr::Vdecl(6, IrType::TObject, Expr::Proj(0, 3)),
                    Instr::Dec {
                        x: 6,
                        n: 1,
                        check: true,
                        persistent: false,
                    },
                    Instr::Vdecl(7, IrType::UInt8, Expr::IsShared(4)),
                ],
                term: Terminal::Ret(Arg::Var(7)),
            },
        );
        let esc = EscapeSummary::default();
        let ret = FxMap::default();
        let (opt_f, _) = optimize_rc(&f, None, &ret, &esc, &|_| None);
        let Decl::Fdecl { body, .. } = opt_f else {
            panic!("expected Fdecl");
        };
        let still_has_is_shared = body
            .instrs
            .iter()
            .any(|i| matches!(i, Instr::Vdecl(7, _, Expr::IsShared(4))));
        assert!(
            still_has_is_shared,
            "R2-3: double proj+inc (m_rc == 3) followed by single v_unused dec (m_rc == 2) MUST NOT fold isShared to 0!"
        );
    }

    #[test]
    fn eval_body_chained_jdecl_diamond_is_linear_not_exponential() {
        // 30-deep diamond chain of join points (`2^30 = 1,073,741,824` paths if inlined at `Jmp`):
        // must analyze in milliseconds (strictly O(N) per `Jdecl`)!
        let depth: u32 = 30;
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
        let node = CtorInfo {
            name: Name::from_dotted("T.node"),
            cidx: 1,
            size: 1,
            usize: 0,
            ssize: 0,
        };
        let mut instrs = Vec::new();
        // `jp_0(v): ret v`
        instrs.push(Instr::Jdecl(
            1,
            vec![Param {
                x: 100,
                borrow: false,
                ty: IrType::Object,
            }],
            FnBody {
                instrs: Vec::new(),
                term: Terminal::Ret(Arg::Var(100)),
            },
        ));
        for k in 1..=depth {
            let jp = k + 1;
            let prev = k;
            let pv = 100 + k;
            instrs.push(Instr::Jdecl(
                jp,
                vec![Param {
                    x: pv,
                    borrow: false,
                    ty: IrType::Object,
                }],
                FnBody {
                    instrs: Vec::new(),
                    term: Terminal::Case {
                        tid: Name::from_dotted("Bool"),
                        x: 1,
                        x_ty: IrType::UInt8,
                        alts: vec![
                            Alt::Ctor(
                                bf.clone(),
                                FnBody {
                                    instrs: Vec::new(),
                                    term: Terminal::Jmp(prev, vec![Arg::Var(pv)]),
                                },
                            ),
                            Alt::Ctor(
                                bt.clone(),
                                FnBody {
                                    instrs: Vec::new(),
                                    term: Terminal::Jmp(prev, vec![Arg::Var(pv)]),
                                },
                            ),
                        ],
                    },
                },
            ));
        }
        instrs.push(Instr::Vdecl(
            50,
            IrType::TObject,
            Expr::Ctor(node, vec![Arg::Var(2)]),
        ));
        let diamond = mk_fdecl(
            "T.diamond30",
            vec![
                Param {
                    x: 1,
                    borrow: false,
                    ty: IrType::UInt8,
                },
                Param {
                    x: 2,
                    borrow: false,
                    ty: IrType::Object,
                },
            ],
            IrType::Object,
            FnBody {
                instrs,
                term: Terminal::Jmp(depth + 1, vec![Arg::Var(50)]),
            },
        );
        let funcs = vec![diamond];
        let esc = EscapeSummary::default();
        let start = std::time::Instant::now();
        let plan = specialize_unique_module(&funcs, &esc, &|_| None);
        assert!(
            start.elapsed().as_secs() < 5,
            "30-deep Jdecl diamond must finish in milliseconds, not O(2^30)!"
        );
        assert!(
            plan.ret_facts
                .get(&Name::from_dotted("T.diamond30"))
                .is_some_and(|f| f.is_unique()),
            "return value uniqueness must still propagate linearly across all 30 Jdecl joins"
        );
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
    fn r3_full_set_overwrite_and_stale_inc_invalidation() {
        let pair = CtorInfo {
            name: Name::from_dotted("Pair.mk"),
            cidx: 0,
            size: 2,
            usize: 0,
            ssize: 0,
        };
        let leaf = CtorInfo {
            name: Name::from_dotted("Pair.leaf"),
            cidx: 1,
            size: 0,
            usize: 0,
            ssize: 0,
        };
        // Positive: after `case (isShared p) of Bool.false =>`, overwriting all 2 slots of `p`
        // with unique children upgrades `p` to `from_ctor(0, [UNIQUE, UNIQUE])`.
        let ok_fn = mk_fdecl(
            "T.fullOverwrite",
            vec![Param {
                x: 1,
                borrow: false,
                ty: IrType::TObject,
            }],
            IrType::TObject,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(2, IrType::TObject, Expr::Ctor(leaf.clone(), vec![])),
                    Instr::Vdecl(
                        3,
                        IrType::TObject,
                        Expr::Ctor(pair.clone(), vec![Arg::Var(2), Arg::Var(2)]),
                    ),
                ],
                term: Terminal::Case {
                    tid: Name::from_dotted("Pair"),
                    x: 1,
                    x_ty: IrType::TObject,
                    alts: vec![
                        Alt::Ctor(
                            pair.clone(),
                            FnBody {
                                instrs: vec![Instr::Vdecl(4, IrType::UInt8, Expr::IsShared(1))],
                                term: Terminal::Case {
                                    tid: Name::from_dotted("Bool"),
                                    x: 4,
                                    x_ty: IrType::UInt8,
                                    alts: vec![
                                        Alt::Ctor(
                                            CtorInfo {
                                                name: Name::from_dotted("Bool.false"),
                                                cidx: 0,
                                                size: 0,
                                                usize: 0,
                                                ssize: 0,
                                            },
                                            FnBody {
                                                instrs: vec![
                                                    Instr::Set(1, 0, Arg::Var(3)),
                                                    Instr::Set(1, 1, Arg::Var(2)),
                                                ],
                                                term: Terminal::Ret(Arg::Var(1)),
                                            },
                                        ),
                                        Alt::Ctor(
                                            CtorInfo {
                                                name: Name::from_dotted("Bool.true"),
                                                cidx: 1,
                                                size: 0,
                                                usize: 0,
                                                ssize: 0,
                                            },
                                            FnBody {
                                                instrs: vec![Instr::Vdecl(
                                                    5,
                                                    IrType::TObject,
                                                    Expr::Ctor(
                                                        pair.clone(),
                                                        vec![Arg::Var(3), Arg::Var(2)],
                                                    ),
                                                )],
                                                term: Terminal::Ret(Arg::Var(5)),
                                            },
                                        ),
                                    ],
                                },
                            },
                        ),
                        Alt::Ctor(
                            leaf.clone(),
                            FnBody {
                                instrs: Vec::new(),
                                term: Terminal::Ret(Arg::Var(1)),
                            },
                        ),
                    ],
                },
            },
        );
        // Negative: an intervening `Inc(3)` between `Set(1, 0, 3)` and `Set(1, 1, 2)` MUST clear
        // `written_slots` so slot 0 is NOT marked unique in `ret_facts`!
        let bad_fn = mk_fdecl(
            "T.staleOverwrite",
            vec![Param {
                x: 1,
                borrow: false,
                ty: IrType::TObject,
            }],
            IrType::TObject,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(2, IrType::TObject, Expr::Ctor(leaf.clone(), vec![])),
                    Instr::Vdecl(
                        3,
                        IrType::TObject,
                        Expr::Ctor(pair.clone(), vec![Arg::Var(2), Arg::Var(2)]),
                    ),
                ],
                term: Terminal::Case {
                    tid: Name::from_dotted("Pair"),
                    x: 1,
                    x_ty: IrType::TObject,
                    alts: vec![
                        Alt::Ctor(
                            pair,
                            FnBody {
                                instrs: vec![Instr::Vdecl(4, IrType::UInt8, Expr::IsShared(1))],
                                term: Terminal::Case {
                                    tid: Name::from_dotted("Bool"),
                                    x: 4,
                                    x_ty: IrType::UInt8,
                                    alts: vec![
                                        Alt::Ctor(
                                            CtorInfo {
                                                name: Name::from_dotted("Bool.false"),
                                                cidx: 0,
                                                size: 0,
                                                usize: 0,
                                                ssize: 0,
                                            },
                                            FnBody {
                                                instrs: vec![
                                                    Instr::Set(1, 0, Arg::Var(3)),
                                                    Instr::Inc {
                                                        x: 3,
                                                        n: 1,
                                                        check: true,
                                                        persistent: true,
                                                    },
                                                    Instr::Set(1, 1, Arg::Var(2)),
                                                ],
                                                term: Terminal::Ret(Arg::Var(1)),
                                            },
                                        ),
                                        Alt::Default(FnBody {
                                            instrs: Vec::new(),
                                            term: Terminal::Ret(Arg::Var(2)),
                                        }),
                                    ],
                                },
                            },
                        ),
                        Alt::Ctor(
                            leaf,
                            FnBody {
                                instrs: Vec::new(),
                                term: Terminal::Ret(Arg::Var(1)),
                            },
                        ),
                    ],
                },
            },
        );
        let esc = EscapeSummary::default();
        let ret = compute_ret_facts_for(&[ok_fn, bad_fn], &FxMap::default(), &esc, &|_| None);
        let f_ok = ret[&Name::from_dotted("T.fullOverwrite")];
        assert!(
            f_ok.is_unique() && (f_ok.fields_of_tag[0] & 0b11) == 0b11,
            "full overwrite of all 2 slots must prove both children unique: {f_ok:?}"
        );
        let f_bad = ret[&Name::from_dotted("T.staleOverwrite")];
        assert_eq!(
            f_bad.fields_of_tag[0] & 0b01,
            0,
            "intervening Inc(x_3) must invalidate written_slots so slot 0 is NOT marked unique: {f_bad:?}"
        );
    }

    #[test]
    fn r3_1_r3_2_r3_3_soundness_regression_counterexamples() {
        let pair = CtorInfo {
            name: Name::from_dotted("Pair.mk"),
            cidx: 0,
            size: 2,
            usize: 0,
            ssize: 0,
        };
        let leaf = CtorInfo {
            name: Name::from_dotted("Pair.leaf"),
            cidx: 1,
            size: 0,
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

        // R3-1: `b := isShared p; inc[1] p; case b of Bool.false => ret p` MUST NOT claim `p` unique!
        let r3_1 = mk_fdecl(
            "T.r3_1",
            vec![Param {
                x: 1,
                borrow: false,
                ty: IrType::TObject,
            }],
            IrType::TObject,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(2, IrType::UInt8, Expr::IsShared(1)),
                    Instr::Inc {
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
                            bf.clone(),
                            FnBody {
                                instrs: Vec::new(),
                                term: Terminal::Ret(Arg::Var(1)),
                            },
                        ),
                        Alt::Default(FnBody {
                            instrs: vec![Instr::Vdecl(
                                3,
                                IrType::TObject,
                                Expr::Ctor(leaf.clone(), vec![]),
                            )],
                            term: Terminal::Ret(Arg::Var(3)),
                        }),
                    ],
                },
            },
        );

        // R3-2: `v := proj[0] p; inc[1] v; inc[1] v; dec[1] v; ret p` leaves `m_rc(v) == 2`, so
        // slot 0 of `p` MUST stay masked (NOT unique)!
        let r3_2 = mk_fdecl(
            "T.r3_2",
            vec![],
            IrType::TObject,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(1, IrType::TObject, Expr::Ctor(leaf.clone(), vec![])),
                    Instr::Vdecl(
                        2,
                        IrType::TObject,
                        Expr::Ctor(pair.clone(), vec![Arg::Var(1), Arg::Var(1)]),
                    ),
                    Instr::Vdecl(
                        3,
                        IrType::TObject,
                        Expr::Ctor(pair.clone(), vec![Arg::Var(2), Arg::Var(1)]),
                    ),
                    Instr::Vdecl(4, IrType::TObject, Expr::Proj(0, 3)),
                    Instr::Inc {
                        x: 4,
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
                        x: 4,
                        n: 1,
                        check: true,
                        persistent: false,
                    },
                ],
                term: Terminal::Ret(Arg::Var(3)),
            },
        );

        // R3-3: `Set(x, 0, v1); Set(v1, 0, shared); Set(x, 1, leaf)` MUST clear `written_slots[x]`
        // when `Set(v1, ...)` mutates another object!
        let r3_3 = mk_fdecl(
            "T.r3_3",
            vec![
                Param {
                    x: 1,
                    borrow: false,
                    ty: IrType::TObject,
                },
                Param {
                    x: 9,
                    borrow: false,
                    ty: IrType::TObject,
                },
            ],
            IrType::TObject,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(2, IrType::TObject, Expr::Ctor(leaf.clone(), vec![])),
                    Instr::Vdecl(
                        3,
                        IrType::TObject,
                        Expr::Ctor(pair.clone(), vec![Arg::Var(2), Arg::Var(2)]),
                    ),
                ],
                term: Terminal::Case {
                    tid: Name::from_dotted("Pair"),
                    x: 1,
                    x_ty: IrType::TObject,
                    alts: vec![
                        Alt::Ctor(
                            pair,
                            FnBody {
                                instrs: vec![Instr::Vdecl(4, IrType::UInt8, Expr::IsShared(1))],
                                term: Terminal::Case {
                                    tid: Name::from_dotted("Bool"),
                                    x: 4,
                                    x_ty: IrType::UInt8,
                                    alts: vec![
                                        Alt::Ctor(
                                            bf,
                                            FnBody {
                                                instrs: vec![
                                                    Instr::Set(1, 0, Arg::Var(3)),
                                                    Instr::Set(3, 0, Arg::Var(9)),
                                                    Instr::Set(1, 1, Arg::Var(2)),
                                                ],
                                                term: Terminal::Ret(Arg::Var(1)),
                                            },
                                        ),
                                        Alt::Default(FnBody {
                                            instrs: Vec::new(),
                                            term: Terminal::Ret(Arg::Var(2)),
                                        }),
                                    ],
                                },
                            },
                        ),
                        Alt::Ctor(
                            leaf,
                            FnBody {
                                instrs: Vec::new(),
                                term: Terminal::Ret(Arg::Var(1)),
                            },
                        ),
                    ],
                },
            },
        );

        let esc = EscapeSummary::default();
        let ret = compute_ret_facts_for(&[r3_1, r3_2, r3_3], &FxMap::default(), &esc, &|_| None);
        assert!(
            !ret[&Name::from_dotted("T.r3_1")].is_unique(),
            "R3-1: stale isShared after Inc(p) must NOT upgrade p to UNIQUE"
        );
        assert_eq!(
            ret[&Name::from_dotted("T.r3_2")].fields_of_tag[0] & 0b01,
            0,
            "R3-2: double Inc + single Dec on proj[0] p must keep slot 0 masked on p"
        );
        assert_eq!(
            ret[&Name::from_dotted("T.r3_3")].fields_of_tag[0] & 0b01,
            0,
            "R3-3: Set(v1, ...) between Set(x, 0, v1) and Set(x, 1, ...) must clear written_slots[x]"
        );
    }

    #[test]
    fn r4_call_site_sensitive_uniq_known_scalar_must_shared_and_jp_splitting() {
        let node = CtorInfo {
            name: Name::from_dotted("Tree.node"),
            cidx: 0,
            size: 2,
            usize: 0,
            ssize: 0,
        };
        let leaf = CtorInfo {
            name: Name::from_dotted("Tree.leaf"),
            cidx: 1,
            size: 0,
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

        // 1. Call-site-sensitive `_slean_uniq`: `T.f` is called by BOTH a unique caller (`T.u`)
        //    and a shared caller (`T.s`). `T.f._slean_uniq` must be created, `T.u` redirected, and
        //    `T.s` kept on original `T.f`!
        let f = mk_fdecl(
            "T.f",
            vec![Param {
                x: 1,
                borrow: false,
                ty: IrType::TObject,
            }],
            IrType::TObject,
            FnBody {
                instrs: Vec::new(),
                term: Terminal::Case {
                    tid: Name::from_dotted("Tree"),
                    x: 1,
                    x_ty: IrType::TObject,
                    alts: vec![
                        Alt::Ctor(
                            node.clone(),
                            FnBody {
                                instrs: vec![
                                    Instr::Vdecl(2, IrType::UInt8, Expr::IsShared(1)),
                                    Instr::Jdecl(
                                        1,
                                        vec![
                                            Param {
                                                x: 3,
                                                borrow: false,
                                                ty: IrType::TObject,
                                            },
                                            Param {
                                                x: 4,
                                                borrow: false,
                                                ty: IrType::UInt8,
                                            },
                                        ],
                                        FnBody {
                                            instrs: Vec::new(),
                                            term: Terminal::Case {
                                                tid: Name::from_dotted("Bool"),
                                                x: 4,
                                                x_ty: IrType::UInt8,
                                                alts: vec![
                                                    Alt::Ctor(
                                                        bf.clone(),
                                                        FnBody {
                                                            instrs: Vec::new(),
                                                            term: Terminal::Ret(Arg::Var(3)),
                                                        },
                                                    ),
                                                    Alt::Ctor(
                                                        bt.clone(),
                                                        FnBody {
                                                            instrs: vec![Instr::Vdecl(
                                                                5,
                                                                IrType::TObject,
                                                                Expr::Ctor(leaf.clone(), vec![]),
                                                            )],
                                                            term: Terminal::Ret(Arg::Var(5)),
                                                        },
                                                    ),
                                                ],
                                            },
                                        },
                                    ),
                                ],
                                term: Terminal::Case {
                                    tid: Name::from_dotted("Bool"),
                                    x: 2,
                                    x_ty: IrType::UInt8,
                                    alts: vec![
                                        Alt::Ctor(
                                            bf.clone(),
                                            FnBody {
                                                instrs: Vec::new(),
                                                term: Terminal::Jmp(
                                                    1,
                                                    vec![Arg::Var(1), Arg::Var(2)],
                                                ),
                                            },
                                        ),
                                        Alt::Ctor(
                                            bt.clone(),
                                            FnBody {
                                                instrs: vec![Instr::Dec {
                                                    x: 1,
                                                    n: 1,
                                                    check: true,
                                                    persistent: true,
                                                }],
                                                term: Terminal::Jmp(
                                                    1,
                                                    vec![Arg::Erased, Arg::Var(2)],
                                                ),
                                            },
                                        ),
                                    ],
                                },
                            },
                        ),
                        Alt::Ctor(
                            leaf.clone(),
                            FnBody {
                                // `known_scalar`: `inc[2] 1` on `Tree.leaf` must be a no-op so
                                // returning `ctor_0[node] 1 1` keeps BOTH slots unique!
                                instrs: vec![
                                    Instr::Inc {
                                        x: 1,
                                        n: 2,
                                        check: true,
                                        persistent: false,
                                    },
                                    Instr::Vdecl(
                                        6,
                                        IrType::TObject,
                                        Expr::Ctor(node.clone(), vec![Arg::Var(1), Arg::Var(1)]),
                                    ),
                                ],
                                term: Terminal::Ret(Arg::Var(6)),
                            },
                        ),
                    ],
                },
            },
        );
        let caller_uniq = mk_fdecl(
            "T.u",
            vec![],
            IrType::TObject,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(1, IrType::TObject, Expr::Ctor(leaf.clone(), vec![])),
                    Instr::Vdecl(
                        2,
                        IrType::TObject,
                        Expr::Ctor(node.clone(), vec![Arg::Var(1), Arg::Var(1)]),
                    ),
                    Instr::Vdecl(
                        3,
                        IrType::TObject,
                        Expr::Fap(Name::from_dotted("T.f"), vec![Arg::Var(2)]),
                    ),
                ],
                term: Terminal::Ret(Arg::Var(3)),
            },
        );
        let caller_shared = mk_fdecl(
            "T.s",
            vec![Param {
                x: 1,
                borrow: false,
                ty: IrType::TObject,
            }],
            IrType::TObject,
            FnBody {
                instrs: vec![Instr::Vdecl(
                    2,
                    IrType::TObject,
                    Expr::Fap(Name::from_dotted("T.f"), vec![Arg::Var(1)]),
                )],
                term: Terminal::Ret(Arg::Var(2)),
            },
        );
        let esc = EscapeSummary::default();
        let funcs = vec![f.clone(), caller_uniq, caller_shared];
        let plan = specialize_unique_module(&funcs, &esc, &|_| None);
        assert!(
            plan.clones
                .iter()
                .any(|c| *c.name() == Name::from_dotted("T.f._slean_uniq")),
            "mixed unique + shared callers must still specialize T.f._slean_uniq for unique caller T.u"
        );
        let u_rw = plan
            .rewritten
            .get(&Name::from_dotted("T.u"))
            .expect("T.u rewritten");
        let mut u_callees = Vec::new();
        if let Decl::Fdecl { body, .. } = u_rw {
            body.callees(&mut u_callees);
        }
        assert!(u_callees.contains(&Name::from_dotted("T.f._slean_uniq")));
        assert!(
            !plan.rewritten.contains_key(&Name::from_dotted("T.s")),
            "shared caller T.s MUST stay on original T.f"
        );

        // 2. Pure jump threading (`split_const_bool_jps`) on original shared `T.f` splits `jp 1`
        //    on `is_shared` flag `x_4`, eliminating the `case x_4` dispatch while passing SSA check!
        let (opt_f, _) = optimize_rc(&f, None, &FxMap::default(), &esc, &|_| None);
        let Decl::Fdecl {
            params: fp,
            body: fb,
            ..
        } = &opt_f
        else {
            panic!("expected Fdecl");
        };
        assert!(crate::opt::verify_vars_defined(fp, fb).is_ok());
        // No `Jdecl` with a `UInt8` flag parameter remains after split + single-use threading!
        let has_jp = format!("{fb:?}").contains("Jdecl(");
        assert!(
            !has_jp,
            "split_const_bool_jps + single-use threading should fully inline both Bool.false/Bool.true arms: {fb:?}"
        );

        // 3. `pre_simplify_dead_shared_rc` folds `inc x; jmp jp { isShared x; dec x }` and cancels
        //    the balanced `inc x` + `dec x` pair!
        let mut dead_shared = vec![mk_fdecl(
            "T.dead_shared",
            vec![Param {
                x: 1,
                borrow: false,
                ty: IrType::TObject,
            }],
            IrType::TObject,
            FnBody {
                instrs: Vec::new(),
                term: Terminal::Case {
                    tid: Name::from_dotted("Tree"),
                    x: 1,
                    x_ty: IrType::TObject,
                    alts: vec![
                        Alt::Ctor(
                            node.clone(),
                            FnBody {
                                instrs: vec![
                                    Instr::Inc {
                                        x: 1,
                                        n: 1,
                                        check: true,
                                        persistent: false,
                                    },
                                    Instr::Jdecl(
                                        1,
                                        vec![Param {
                                            x: 2,
                                            borrow: false,
                                            ty: IrType::TObject,
                                        }],
                                        FnBody {
                                            instrs: vec![Instr::Vdecl(
                                                3,
                                                IrType::UInt8,
                                                Expr::IsShared(1),
                                            )],
                                            term: Terminal::Case {
                                                tid: Name::from_dotted("Bool"),
                                                x: 3,
                                                x_ty: IrType::UInt8,
                                                alts: vec![
                                                    Alt::Ctor(
                                                        bf,
                                                        FnBody {
                                                            instrs: Vec::new(),
                                                            term: Terminal::Ret(Arg::Var(1)),
                                                        },
                                                    ),
                                                    Alt::Ctor(
                                                        bt,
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
                                                ],
                                            },
                                        },
                                    ),
                                    Instr::Vdecl(
                                        4,
                                        IrType::TObject,
                                        Expr::Ctor(node, vec![Arg::Var(1), Arg::Var(1)]),
                                    ),
                                ],
                                term: Terminal::Jmp(1, vec![Arg::Var(4)]),
                            },
                        ),
                        Alt::Ctor(
                            leaf,
                            FnBody {
                                instrs: Vec::new(),
                                term: Terminal::Ret(Arg::Var(1)),
                            },
                        ),
                    ],
                },
            },
        )];
        assert!(pre_simplify_dead_shared_rc(&mut dead_shared, &esc, &|_| {
            None
        }));
        let dbg_str = format!("{:?}", dead_shared[0]);
        assert!(
            !dbg_str.contains("IsShared")
                && !dbg_str.contains("Inc {")
                && !dbg_str.contains("Dec {"),
            "must_shared + Jdecl cancellation must eliminate IsShared, Inc, and Dec: {dbg_str}"
        );
    }

    /// Regression (Cedar `prog-cedar-authorize` SIGSEGV in `findOrErr._slean_uniq`):
    /// A function parameter with `UniqFact::SCALAR` or `UniqFact::REC` (e.g. polymorphic
    /// `err = Error.entityDoesNotExist = 0x1` or `List.nil = 0x1`) MUST NOT be seeded into
    /// `RcCleanCtx::non_persistent`, so `Inc`/`Dec` keep `check: true` (the bit-0 scalar test!).
    #[test]
    fn unique_param_keeps_scalar_check_on_inc_and_dec() {
        let f = mk_fdecl(
            "Test.dropUniqueParam",
            vec![Param {
                x: 1,
                borrow: false,
                ty: IrType::TObject,
            }],
            IrType::UInt8,
            FnBody {
                instrs: vec![
                    Instr::Dec {
                        x: 1,
                        n: 1,
                        check: true,
                        persistent: true,
                    },
                    Instr::Vdecl(
                        2,
                        IrType::UInt8,
                        Expr::Lit(LitVal::Num(Nat::Small(0)), LitObj(0)),
                    ),
                ],
                term: Terminal::Ret(Arg::Var(2)),
            },
        );
        let esc = EscapeSummary::default();
        let ret_facts = FxMap::default();
        for pf in [
            UniqFact::SCALAR,
            UniqFact::SHALLOW,
            UniqFact::from_ctor(0, &[UniqFact::SCALAR]),
        ] {
            let (opt, _ann) = optimize_rc(&f, Some(&[pf]), &ret_facts, &esc, &|_| None);
            let Decl::Fdecl { body, .. } = opt else {
                panic!();
            };
            assert!(
                body.instrs.iter().any(|i| matches!(
                    i,
                    Instr::Dec {
                        x: 1,
                        check: true,
                        ..
                    }
                )),
                "param with fact {pf:?} may be a tagged scalar and MUST keep `check: true` on Dec: {body:?}"
            );
        }
    }

    /// Round 6 (spec 015 FR23): `pre_sink_incs` sinks speculative `Inc(v, 1)` across pure
    /// `Nat.mul` + `Nat.decLt` + `Dec(fresh_nat, 1)` (as in `Std.DTreeMap.Internal.Impl.insert`)
    /// and cancels `Inc(v, 1)` + `Dec(v, 1)` on the no-rotation arm, while refusing to sink across
    /// an opaque `Fap` or a `Dec` on a non-fresh variable (negative control).
    #[test]
    fn pre_sink_incs_cancels_across_pure_nat_check_and_respects_opaque_barrier() {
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
        let mut funcs = vec![good, bad];
        let esc = EscapeSummary::default();
        pre_sink_incs(&mut funcs, &esc, &|_| None);

        let Decl::Fdecl {
            body: good_body, ..
        } = &*funcs[0]
        else {
            panic!();
        };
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

        let Decl::Fdecl { body: bad_body, .. } = &*funcs[1] else {
            panic!();
        };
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
        let mut s_funcs = vec![shadowed];
        pre_sink_incs(&mut s_funcs, &esc, &|_| None);
        let Decl::Fdecl { body: sb, .. } = &*s_funcs[0] else {
            panic!();
        };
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
        let esc = EscapeSummary::default();
        let ret_facts = FxMap::default();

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
        let (opt_case, _) = optimize_rc(&f_case, None, &ret_facts, &esc, &|_| None);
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
        let (opt_mis, _) = optimize_rc(&f_mismatch, None, &ret_facts, &esc, &|_| None);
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
        let (opt_nu, _) = optimize_rc(&f_nounbox, None, &ret_facts, &esc, &|_| None);
        assert!(
            !format!("{opt_nu:?}").contains("SSet("),
            "un-unboxed object parameter MUST NOT assume heap UInt64 box: {opt_nu:?}"
        );
    }
}
