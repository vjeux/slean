//! Thread-local flat-arena E-graph store behind `GoalState` (spec 027 FR26).
//!
//! Each `Goal` created by `mk_goal_core` stores a tiny 16-byte `ExternalClass<EGraphToken>`
//! inside `GoalState.enode_map` (`Send + Sync + 'static`, holding zero `Obj`s). All `ENodeData`,
//! congruence spines, parent lists, and the congruence table live in a flat `EGraphSlot`
//! (`slean_meta_arena::grind::egraph::EGraphCore` + parallel `Vec`s for `Expr`, proof edges,
//! `SolverTerms`, and `EMatchDiagSource`) inside a thread-local `Kept<EGraphPool>` (obeying
//! spec 003 FR17 region safety and spec 010 FR24 worker-idle / thread-exit cleanup).
//!
//! Copy-on-write branching is exact and O(1) on the linear path:
//! - While `Goal` is uniquely owned (`enode_map.is_exclusive()`), every mutation updates
//!   `EGraphSlot` in place with zero `PersistentHashMap` / `PersistentArray` / `ENode` `Obj`
//!   allocations.
//! - When `splitNext` / `cases` / `Action.orElse` / `saveState` clones a `Goal`, `enode_map`'s
//!   refcount rises above 1 (`!is_exclusive()`), so the first mutation on either branch clones the
//!   flat `EGraphSlot` into a fresh slot before mutating, preserving 100% persistent value
//!   semantics.
//! - When the last `Goal` referencing a token is freed, `EGraphToken::drop` queues its slot id
//!   for deferred recycling (never touching Lean `Obj`s or panicking inside the finalizer).

use crate::grind::goal_types::{gs_field, modify_goal_state};
use crate::name;
use crate::sym::expr_match::safe::app_args;
use lean_obj::external::{ExternalClass, ExternalValue};
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::lean::expr::{Expr, ExprApi as _, ExprView};
use lean_types::lean::head_index::HeadIndex;
use lean_types::lean::meta::tactic::grind::types::{
    EMatchDiagSource, ENode, ENodeApi as _, Goal, GoalApi as _, GoalState, GoalStateApi, ParentSet,
    ParentSetApi as _, SolverTerms, SolverTermsApi as _,
};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use rustc_hash::{FxHashMap, FxHashSet};
use slean_meta_arena::grind::NodeId;
use slean_meta_arena::grind::egraph::{CongrArg, CongrKind, EGraphCore, ENodeData, node_flag};
use slean_rt::containers::regions::Kept;
use smallvec::SmallVec;
use std::cell::{Cell, RefCell};
use std::hash::{Hash, Hasher};
use std::mem::ManuallyDrop;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

/// `HeadIndex` wrapper hashed with Lean's `HeadIndex.hash` and compared with `HeadIndex.beq`.
#[derive(Clone)]
pub(crate) struct HeadIndexKey {
    pub(crate) key: HeadIndex,
    hash: u64,
}

impl HeadIndexKey {
    #[inline(always)]
    pub(crate) fn new(key: HeadIndex) -> Self {
        let hash = crate::core::head_index::hash(&key);
        Self { key, hash }
    }
}

impl PartialEq for HeadIndexKey {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        self.key.as_obj().addr() == other.key.as_obj().addr()
            || (self.hash == other.hash && crate::core::head_index::beq(&self.key, &other.key))
    }
}

impl Eq for HeadIndexKey {}

impl Hash for HeadIndexKey {
    #[inline(always)]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.hash.hash(state);
    }
}

/// Compact pointer-keyed `PreInstance` key (`proof_addr`, `[arg_addr, ...]`), eliminating
/// `PreInstance` `Obj` boxing and 32-way `PersistentHashSet` tries in `markTheoremInstance`.
#[derive(Clone, PartialEq, Eq, Hash)]
struct PreInstanceKey {
    proof_addr: usize,
    args: SmallVec<[usize; 4]>,
}

/// App entry in `EGraphSlot::app_map`: dense `NodeId` when internalized, fallback `Expr` otherwise.
#[derive(Clone)]
enum AppEntry {
    Node(NodeId),
    Unint(Expr),
}

name! {
    NESTED_PROOF = "Lean.Grind.nestedProof",
    NESTED_DECIDABLE = "Lean.Grind.nestedDecidable",
    EQ = "Eq",
    OPT_PARAM = "optParam",
    OUT_PARAM = "outParam",
    AUTO_PARAM = "autoParam",
}

static NEXT_POOL_ID: AtomicU64 = AtomicU64::new(1);

/// External token stored in `GoalState.enode_map` (`Send + Sync + 'static`, zero `Obj`).
/// Carries its owning pool's `pending_frees` queue so even a cross-thread drop routes slot
/// reclamation safely back to the owning thread without touching non-MT `Obj`s on the wrong thread.
struct EGraphToken {
    slot: u32,
    pool_id: u64,
    pending_frees: Arc<Mutex<Vec<u32>>>,
}

impl ExternalValue for EGraphToken {}

impl Drop for EGraphToken {
    fn drop(&mut self) {
        // Never drop `Obj`s or panic inside Lean's finalizer (spec 003 FR15).
        if let Ok(mut q) = self.pending_frees.lock() {
            q.push(self.slot);
        }
    }
}

fn token_class() -> ExternalClass<EGraphToken> {
    static CLASS: OnceLock<ExternalClass<EGraphToken>> = OnceLock::new();
    *CLASS.get_or_init(ExternalClass::<EGraphToken>::of)
}

/// Complete flat-arena E-graph state for one `Goal` (pure Rust `EGraphCore` + parallel `Obj`
/// side-tables indexed by `NodeId.0`).
#[derive(Clone)]
pub(crate) struct EGraphSlot {
    pub(crate) core: EGraphCore,
    pub(crate) exprs: Vec<Expr>,
    pub(crate) proofs: Vec<Option<Expr>>,
    pub(crate) solver_terms: Vec<SolverTerms>,
    pub(crate) diags: Vec<EMatchDiagSource>,
    pub(crate) indices_found: FxHashSet<HeadIndexKey>,
    app_map: FxHashMap<HeadIndexKey, SmallVec<[AppEntry; 8]>>,
    pre_instances: FxHashSet<PreInstanceKey>,
    kept_pre_objs: Vec<Obj>,
    hom_internalized: FxHashSet<usize>,
}

impl EGraphSlot {
    fn new() -> Self {
        Self {
            core: EGraphCore::new(),
            exprs: Vec::new(),
            proofs: Vec::new(),
            solver_terms: Vec::new(),
            diags: Vec::new(),
            indices_found: FxHashSet::default(),
            app_map: FxHashMap::default(),
            pre_instances: FxHashSet::default(),
            kept_pre_objs: Vec::new(),
            hom_internalized: FxHashSet::default(),
        }
    }

    /// Reconstructs a full Lean `ENode` object for `id` (only for cold/external `getENode` callers).
    pub(crate) fn materialize_enode(&self, id: NodeId) -> ENode {
        let i = id.0 as usize;
        let d = &self.core.nodes[i];
        let self_e = self.exprs[i].clone();
        let next_e = self.exprs[d.next.0 as usize].clone();
        let root_e = self.exprs[d.root.0 as usize].clone();
        let congr_e = self.exprs[d.congr.0 as usize].clone();
        let target_q = if d.target.is_some() {
            LOption::some(self.exprs[d.target.0 as usize].clone())
        } else {
            LOption::none()
        };
        let proof_q = LOption::from_option(self.proofs[i].clone());
        ENode::mk(
            self_e,
            next_e,
            root_e,
            congr_e,
            target_q,
            proof_q,
            d.has_flag(node_flag::FLIPPED),
            Nat::from_u64(d.size as u64),
            d.has_flag(node_flag::INTERPRETED),
            d.has_flag(node_flag::CTOR),
            d.has_flag(node_flag::HAS_LAMBDAS),
            d.has_flag(node_flag::HEQ_PROOFS),
            Nat::from_u64(id.0 as u64),
            Nat::from_u64(d.generation as u64),
            Nat::from_u64(d.mt as u64),
            self.solver_terms[i].clone(),
            d.has_flag(node_flag::FUN_CC),
            self.diags[i].clone(),
        )
    }

    /// Materializes the `ParentSet` (`List<Expr>`) of `id` (or `addr` if not yet internalized).
    pub(crate) fn materialize_parents(&self, addr: usize) -> ParentSet {
        let slice: Option<&[NodeId]> = match self.core.find(addr) {
            Some(id) => Some(&self.core.parents[id.0 as usize]),
            None => self.core.unint_parents.get(&addr).map(|v| v.as_slice()),
        };
        let Some(ps) = slice else {
            return ParentSet::mk(List::nil());
        };
        if ps.is_empty() {
            return ParentSet::mk(List::nil());
        }
        // Build `List<Expr>` with the most recently added parent at the head (matching
        // `ParentSet.insert`'s `List.cons`).
        let mut list = List::nil();
        for &pid in ps {
            list = List::cons(self.exprs[pid.0 as usize].clone(), list);
        }
        ParentSet::mk(list)
    }

    /// Appends a fresh singleton node to this slot and returns its [`NodeId`].
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn mk_node(
        &mut self,
        e: Expr,
        interpreted: bool,
        ctor: bool,
        generation: u32,
        gmt: u32,
        fun_cc: bool,
        diag: EMatchDiagSource,
    ) -> NodeId {
        let addr = e.as_obj().addr();
        let expr_hash = e.data() as u32;
        let (congr_kind, congr_args, is_eq3) = classify_congr(&self.core, &e, fun_cc);
        let is_congr_rel = crate::grind::core::is_congr_relevant(&e);
        let mut flags = 0u16;
        if interpreted {
            flags |= node_flag::INTERPRETED;
        }
        if ctor {
            flags |= node_flag::CTOR;
        }
        if matches!(e.view(), ExprView::Lam { .. }) {
            flags |= node_flag::HAS_LAMBDAS;
        }
        if fun_cc {
            flags |= node_flag::FUN_CC;
        }
        if is_eq3 {
            flags |= node_flag::IS_EQ3;
        }
        if is_congr_rel {
            flags |= node_flag::IS_CONGR_RELEVANT;
        }
        let id = self.core.mk_node(
            addr,
            expr_hash,
            generation,
            gmt,
            flags,
            congr_kind,
            &congr_args,
        );
        self.exprs.push(e);
        self.proofs.push(None);
        self.solver_terms.push(SolverTerms::nil());
        self.diags.push(diag);
        id
    }

    /// Writes back all fields from a Lean `ENode` object (cold `setENode` entry).
    /// Returns any replaced `Obj`s so the caller drops them outside the `POOL` borrow.
    pub(crate) fn overwrite_from_enode(
        &mut self,
        id: NodeId,
        n: &ENode,
    ) -> (Option<Expr>, SolverTerms, EMatchDiagSource) {
        let i = id.0 as usize;
        let next_id = self.core.find(n.next().as_obj().addr()).unwrap_or(id);
        let root_id = self.core.find(n.root().as_obj().addr()).unwrap_or(id);
        let congr_id = self.core.find(n.congr().as_obj().addr()).unwrap_or(id);
        let target_id = n
            .target_q()
            .get()
            .and_then(|t| self.core.find(t.as_obj().addr()))
            .unwrap_or(NodeId::NONE);
        let new_proof = n.proof_q().get().cloned();
        let has_proof = new_proof.is_some();
        let d = &mut self.core.nodes[i];
        d.next = next_id;
        d.root = root_id;
        d.congr = congr_id;
        d.target = target_id;
        d.size = n.size().to_u64().unwrap_or(u32::MAX as u64) as u32;
        d.generation = n.generation().to_u64().unwrap_or(u32::MAX as u64) as u32;
        d.mt = n.mt().to_u64().unwrap_or(u32::MAX as u64) as u32;
        d.set_flag(node_flag::FLIPPED, n.flipped());
        d.set_flag(node_flag::INTERPRETED, n.interpreted());
        d.set_flag(node_flag::CTOR, n.ctor());
        d.set_flag(node_flag::HAS_LAMBDAS, n.has_lambdas());
        d.set_flag(node_flag::HEQ_PROOFS, n.heq_proofs());
        d.set_flag(node_flag::FUN_CC, n.fun_cc());
        d.set_flag(node_flag::HAS_PROOF, has_proof);
        let old_proof = std::mem::replace(&mut self.proofs[i], new_proof);
        let old_st = std::mem::replace(&mut self.solver_terms[i], n.s_terms().clone());
        let old_diag = std::mem::replace(&mut self.diags[i], n.ematch_diag_source().clone());
        (old_proof, old_st, old_diag)
    }

    /// Reverses the proof-forest path from `start` to its tree root in both `core` and `proofs`.
    /// Returns any overwritten proof to drop outside the borrow.
    pub(crate) fn invert_trans(&mut self, start: NodeId) -> Option<Expr> {
        let chain = self.core.invert_trans(start);
        if chain.len() <= 1 {
            return self.proofs[start.0 as usize].take();
        }
        // Shift `proofs[chain[i]] = proofs[chain[i - 1]]` back-to-front, leaving `chain[0]` None.
        let mut dropped = self.proofs[chain[chain.len() - 1].0 as usize].take();
        for i in (1..chain.len()).rev() {
            let p = self.proofs[chain[i - 1].0 as usize].take();
            let prev = std::mem::replace(&mut self.proofs[chain[i].0 as usize], p);
            if dropped.is_none() {
                dropped = prev;
            }
        }
        dropped
    }

    /// Registers `parent` as a parent of `child_addr`'s root, deduplicating via `NodeId` and
    /// `expr_hash` + `lean_expr_eqv` (exact `ParentSet.insert` semantics).
    pub(crate) fn register_parent(&mut self, parent: NodeId, child_addr: usize) {
        let exprs = &self.exprs;
        self.core.register_parent(parent, child_addr, |a, b| {
            lean_glue::instances::lean_expr_eqv(
                exprs[a.0 as usize].obj(),
                exprs[b.0 as usize].obj(),
            )
        });
    }

    /// Copies `parents` into `dst_root`'s parent list.
    pub(crate) fn copy_parents_to(&mut self, parents: &[NodeId], dst_root: NodeId) {
        let exprs = &self.exprs;
        self.core.copy_parents_to(parents, dst_root, |a, b| {
            lean_glue::instances::lean_expr_eqv(
                exprs[a.0 as usize].obj(),
                exprs[b.0 as usize].obj(),
            )
        });
    }
}

struct EGraphPool {
    pool_id: u64,
    slots: Vec<Option<EGraphSlot>>,
    free_slots: Vec<u32>,
    live_count: usize,
    pending_frees: Arc<Mutex<Vec<u32>>>,
}

impl EGraphPool {
    fn new() -> Self {
        Self {
            pool_id: NEXT_POOL_ID.fetch_add(1, Ordering::Relaxed),
            slots: Vec::new(),
            free_slots: Vec::new(),
            live_count: 0,
            pending_frees: Arc::new(Mutex::new(Vec::new())),
        }
    }

    fn alloc(&mut self, slot_val: EGraphSlot) -> (u32, u64, Arc<Mutex<Vec<u32>>>) {
        let idx = if let Some(free) = self.free_slots.pop() {
            self.slots[free as usize] = Some(slot_val);
            free
        } else {
            let idx = self.slots.len() as u32;
            self.slots.push(Some(slot_val));
            idx
        };
        self.live_count += 1;
        (idx, self.pool_id, Arc::clone(&self.pending_frees))
    }
}

thread_local! {
    static POOL: ManuallyDrop<RefCell<Kept<EGraphPool>>> =
        const { ManuallyDrop::new(RefCell::new(Kept::empty())) };
    static AT_THREAD_END: Cell<bool> = const { Cell::new(false) };
}

/// spec 010 FR24, spec 044 FR3: drains dropped E-graph slots on worker idle / session switch, and
/// releases this thread's pool only when zero live tokens remain (`live_count == 0`). Never drops
/// live slots while an outer `grind` call on this thread is suspended across a stolen task.
pub fn release() {
    drain_deferred_frees();
    let taken = POOL
        .try_with(|cell| {
            let Ok(mut k) = cell.try_borrow_mut() else {
                return Kept::empty();
            };
            let can_drop = k.get_mut().is_none_or(|pool| pool.live_count == 0);
            if can_drop {
                std::mem::take(&mut *k)
            } else {
                Kept::empty()
            }
        })
        .unwrap_or_default();
    drop(taken);
}

extern "C" fn release_at_thread_end(_: *mut core::ffi::c_void) {
    drain_deferred_frees();
    let taken = POOL
        .try_with(|cell| {
            cell.try_borrow_mut()
                .map(|mut k| std::mem::take(&mut *k))
                .unwrap_or_default()
        })
        .unwrap_or_default();
    drop(taken);
}

fn ensure_cleanup_registered() {
    static IDLE: std::sync::Once = std::sync::Once::new();
    IDLE.call_once(|| slean_rt::task::on_worker_idle(release));
    if let Ok(false) = AT_THREAD_END.try_with(|c| c.replace(true)) {
        slean_rt::init::register_thread_finalizer(release_at_thread_end, std::ptr::null_mut());
    }
}

/// Drains slots whose `EGraphToken`s were dropped, dropping their `EGraphSlot`s OUTSIDE any
/// `POOL` borrow so Lean RC decrements cannot re-enter `POOL`.
fn drain_deferred_frees() {
    let freed: Vec<EGraphSlot> = POOL
        .try_with(|cell| {
            let Ok(mut k) = cell.try_borrow_mut() else {
                return Vec::new();
            };
            let Some(pool) = k.get_mut() else {
                return Vec::new();
            };
            let pending = {
                let Ok(mut q) = pool.pending_frees.lock() else {
                    return Vec::new();
                };
                if q.is_empty() {
                    return Vec::new();
                }
                std::mem::take(&mut *q)
            };
            let mut out = Vec::with_capacity(pending.len());
            for idx in pending {
                if let Some(slot_opt) = pool.slots.get_mut(idx as usize)
                    && let Some(s) = slot_opt.take()
                {
                    pool.live_count -= 1;
                    pool.free_slots.push(idx);
                    out.push(s);
                }
            }
            out
        })
        .unwrap_or_default();
    drop(freed);
}

/// Test probe verifying `release()` never wipes live slots across `on_session_switch` and that
/// cross-thread token drops reclaim slots on the owning thread (`spec 027 FR26`, `spec 044 FR3`).
#[doc(hidden)]
pub fn assert_pool_survives_idle_and_cross_thread_drop() {
    release();
    let tok_a = new_egraph_token();
    let (slot_a, pid_a) = {
        let t = token_class().get(&tok_a).expect("EGraphToken A");
        (t.slot, t.pool_id)
    };
    // Simulate `on_session_switch` -> `run_idle_hooks()` while `tok_a` is live on the stack.
    release();
    POOL.with(|cell| {
        let mut k = cell.borrow_mut();
        let pool = k.get_mut().expect("pool must survive release while live");
        assert_eq!(pool.pool_id, pid_a);
        assert_eq!(pool.live_count, 1);
        assert!(pool.slots[slot_a as usize].is_some());
    });
    // Interleaved session allocates a distinct slot without touching `slot_a`.
    let tok_b = new_egraph_token();
    let (slot_b, pid_b) = {
        let t = token_class().get(&tok_b).expect("EGraphToken B");
        (t.slot, t.pool_id)
    };
    assert_eq!(pid_b, pid_a);
    assert_ne!(slot_b, slot_a);
    drop(tok_b);
    release();
    POOL.with(|cell| {
        let mut k = cell.borrow_mut();
        let pool = k.get_mut().expect("pool must survive while tok_a lives");
        assert_eq!(pool.pool_id, pid_a);
        assert_eq!(pool.live_count, 1);
        assert!(pool.slots[slot_a as usize].is_some());
        assert!(pool.slots[slot_b as usize].is_none());
    });
    // Drop `tok_a` on another OS thread; owning thread reclaims it and drops the empty pool.
    let shared_a = lean_obj::Shared::new(tok_a);
    std::thread::spawn(move || drop(shared_a)).join().unwrap();
    release();
    POOL.with(|cell| {
        let k = cell.borrow();
        assert!(
            k.current().is_none(),
            "empty pool must be released once all tokens drop"
        );
    });
}
/// Allocates a fresh empty flat-arena E-graph and returns its external token object to store in
/// `GoalState.enode_map` (`mk_goal_core`).
pub(crate) fn new_egraph_token() -> Obj {
    ensure_cleanup_registered();
    drain_deferred_frees();
    let (slot, pool_id, pending_frees, stale) = POOL.with(|cell| {
        let mut k = cell.borrow_mut();
        let stale = k.get_mut().is_none().then(|| k.replace(EGraphPool::new()));
        let pool = k.get_mut().expect("just initialized");
        let (slot, pid, pf) = pool.alloc(EGraphSlot::new());
        (slot, pid, pf, stale)
    });
    drop(stale);
    token_class().wrap(EGraphToken {
        slot,
        pool_id,
        pending_frees,
    })
}

/// Runs `f` with a shared borrow of `goal`'s `EGraphSlot`, returning `None` if `goal` does not
/// carry an `EGraphToken` (legacy fallback).
#[inline]
pub(crate) fn with_egraph_ref<R>(goal: &Goal, f: impl FnOnce(&EGraphSlot) -> R) -> Option<R> {
    let gs = goal.to_goal_state();
    // Fast path: `EGraphToken` sits in `enode_map`. While a user-registered `SolverExtension`
    // (`slean-ir` bytecode) is executing, `enode_map` temporarily holds a materialized Lean
    // `PersistentHashMap<ExprPtr, ENode>` and the token is parked in `congr_table`.
    let tok = token_class()
        .get(gs.enode_map())
        .or_else(|| token_class().get(gs.congr_table()))?;
    let slot = tok.slot as usize;
    let pid = tok.pool_id;
    POOL.with(|cell| {
        let mut k = cell.borrow_mut();
        let pool = k.get_mut()?;
        debug_assert_eq!(
            pool.pool_id, pid,
            "EGraphToken used after pool reset / across threads"
        );
        if pool.pool_id != pid {
            return None;
        }
        let eg = pool.slots.get(slot)?.as_ref()?;
        Some(f(eg))
    })
}

/// Runs `f` with a shared borrow of the current `GoalM`'s `EGraphSlot`.
#[inline]
pub(crate) fn with_goal_egraph_ref<R>(
    g: &mut GoalM<'_>,
    f: impl FnOnce(&EGraphSlot) -> R,
) -> Option<R> {
    g.with_state(|goal| with_egraph_ref(goal, f))
}

/// Materializes every node of `eg` into a genuine Lean `PersistentHashMap<ExprPtr, ENode>` so
/// user-compiled `.ir` (`SolverExtension` callbacks executing in `slean-ir`) can inspect
/// `goal.enodeMap` (e.g. `s.enodeMap.contains { expr := e }`) with exact Lean ABI compatibility.
fn materialize_enode_map(eg: &EGraphSlot) -> Obj {
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi as _};
    use slean_rt::containers::PersistentHashMapExt as _;
    let mut map = PersistentHashMap::<ExprPtr, ENode>::empty();
    for i in 0..eg.exprs.len() {
        let id = NodeId(i as u32);
        let enode = eg.materialize_enode(id);
        map = map.insert(ExprPtr::mk(eg.exprs[i].clone()), enode);
    }
    map.into_obj()
}

/// Non-monadic variant of [`enter_user_solver`] for `Action` chains when any user-registered
/// `SolverExtension` is present: returns `goal` with a materialized Lean
/// `PersistentHashMap<ExprPtr, ENode>` in `GoalState.enode_map` and its `EGraphToken` parked in
/// `GoalState.congr_table`.
pub(crate) fn materialize_goal_for_user_solver(goal: Goal) -> Goal {
    use lean_types::lean::meta::tactic::grind::types::GoalApi as _;
    let gs = goal.to_goal_state();
    if token_class().get(gs.enode_map()).is_none() {
        return goal;
    }
    let Some(phm) = with_egraph_ref(&goal, materialize_enode_map) else {
        return goal;
    };
    let tok = gs.enode_map().clone();
    let new_gs = gs.clone().with_enode_map(phm).with_congr_table(tok);
    goal.with_to_goal_state(new_gs)
}

/// Prepares `g` for invoking a user-registered `SolverExtension` (`slean-ir` bytecode): parks
/// `EGraphToken` in `GoalState.congr_table` and installs a materialized Lean
/// `PersistentHashMap<ExprPtr, ENode>` in `GoalState.enode_map`. Returns `true` if `g` was already
/// in user-solver mode (nested call), so only the outermost caller runs [`leave_user_solver`].
pub(crate) fn enter_user_solver(g: &mut GoalM<'_>) -> bool {
    let already_materialized = g.with_state(|goal| {
        let gs = goal.to_goal_state();
        token_class().get(gs.enode_map()).is_none() && token_class().get(gs.congr_table()).is_some()
    });
    if already_materialized {
        return true;
    }
    let Some(phm) = with_goal_egraph_ref(g, materialize_enode_map) else {
        return true;
    };
    let mut tok_obj: Option<Obj> = None;
    let mut dropped: Option<Obj> = None;
    modify_goal_state(g, |gs| {
        gs.modify_field(
            gs_field::ENODE_MAP,
            <GoalState as GoalStateApi>::enode_map,
            |v| {
                tok_obj = Some(v);
                phm
            },
        );
        if let Some(tok) = tok_obj.take() {
            gs.modify_field(
                gs_field::CONGR_TABLE,
                <GoalState as GoalStateApi>::congr_table,
                |old| {
                    dropped = Some(old);
                    tok
                },
            );
        }
    });
    drop(dropped);
    false
}

/// Restores `EGraphToken` from `GoalState.congr_table` back to `GoalState.enode_map` after a
/// user-registered `SolverExtension` callback finishes. Any `Goal` snapshot captured inside the user
/// callback keeps its immutable `PersistentHashMap<ExprPtr, ENode>` untouched.
pub(crate) fn leave_user_solver(g: &mut GoalM<'_>) {
    use slean_rt::containers::PersistentHashSetExt as _;
    let has_parked = g.with_state(|goal| {
        token_class()
            .get(goal.to_goal_state().congr_table())
            .is_some()
    });
    if !has_parked {
        return;
    }
    let empty_congr = lean_types::lean::data::persistent_hash_set::PersistentHashSet::<
        lean_types::lean::meta::sym::expr_ptr::ExprPtr,
    >::empty()
    .into_obj();
    let mut tok_obj: Option<Obj> = None;
    let mut dropped: Option<Obj> = None;
    modify_goal_state(g, |gs| {
        gs.modify_field(
            gs_field::CONGR_TABLE,
            <GoalState as GoalStateApi>::congr_table,
            |v| {
                tok_obj = Some(v);
                empty_congr
            },
        );
        if let Some(tok) = tok_obj.take() {
            gs.modify_field(
                gs_field::ENODE_MAP,
                <GoalState as GoalStateApi>::enode_map,
                |old| {
                    dropped = Some(old);
                    tok
                },
            );
        }
    });
    drop(dropped);
}

/// Mutates an `EGraphToken` object in place when uniquely owned, or COW-clones its slot when
/// shared, returning `(new_token_obj, Option<old_token_to_drop>, Option<result>, Option<mirrored_phm>)`.
fn mutate_token_obj<R>(
    v: Obj,
    mirror_enode_map: bool,
    f: impl FnOnce(&mut EGraphSlot) -> R,
) -> (Obj, Option<Obj>, Option<R>, Option<Obj>) {
    if let Some(tok) = token_class().get(&v) {
        let (slot, pid) = (tok.slot as usize, tok.pool_id);
        if v.is_exclusive() {
            // Fast path (99.9% of calls): mutate in place with ZERO cloning!
            let (res, phm) = POOL.with(|cell| {
                let mut k = cell.borrow_mut();
                let pool = k.get_mut().expect("live EGraphToken pool");
                assert_eq!(
                    pool.pool_id, pid,
                    "EGraphToken used on wrong thread or after pool reset"
                );
                let eg = pool.slots[slot].as_mut().expect("live EGraphSlot");
                let r = f(eg);
                let phm = mirror_enode_map.then(|| materialize_enode_map(eg));
                (r, phm)
            });
            (v, None, Some(res), phm)
        } else {
            // Copy-on-write split: drain any freed slots, clone flat `EGraphSlot`, mutate.
            drain_deferred_frees();
            let (new_slot, new_pid, pf, res, phm) = POOL.with(|cell| {
                let mut k = cell.borrow_mut();
                let pool = k.get_mut().expect("live EGraphToken pool");
                assert_eq!(
                    pool.pool_id, pid,
                    "EGraphToken used on wrong thread or after pool reset"
                );
                let mut cloned = pool.slots[slot].as_ref().expect("live EGraphSlot").clone();
                let r = f(&mut cloned);
                let phm = mirror_enode_map.then(|| materialize_enode_map(&cloned));
                let (ns, np, pf) = pool.alloc(cloned);
                (ns, np, pf, r, phm)
            });
            (
                token_class().wrap(EGraphToken {
                    slot: new_slot,
                    pool_id: new_pid,
                    pending_frees: pf,
                }),
                Some(v),
                Some(res),
                phm,
            )
        }
    } else {
        ensure_cleanup_registered();
        drain_deferred_frees();
        let (new_slot, new_pid, pf, stale, res, phm) = POOL.with(|cell| {
            let mut k = cell.borrow_mut();
            let stale = k.get_mut().is_none().then(|| k.replace(EGraphPool::new()));
            let pool = k.get_mut().expect("just initialized");
            let mut fresh = EGraphSlot::new();
            let r = f(&mut fresh);
            let phm = mirror_enode_map.then(|| materialize_enode_map(&fresh));
            let (s, p, pf) = pool.alloc(fresh);
            (s, p, pf, stale, r, phm)
        });
        drop(stale);
        (
            token_class().wrap(EGraphToken {
                slot: new_slot,
                pool_id: new_pid,
                pending_frees: pf,
            }),
            Some(v),
            Some(res),
            phm,
        )
    }
}

/// Runs `f` with an exclusive mutable borrow of `GoalM`'s `EGraphSlot`, performing O(1) in-place
/// mutation when the `Goal` is uniquely owned and copy-on-write slot cloning on the first mutation
/// after a branch/split (`!enode_map.is_exclusive()`). Lazily installs a fresh `EGraphToken` if
/// `Goal` was created from `GoalState::default()`. While a user-registered `SolverExtension` is
/// active (`EGraphToken` parked in `congr_table`), updates both the parked token and the
/// materialized `enode_map`.
pub(crate) fn with_egraph_mut<R>(
    g: &mut GoalM<'_>,
    f: impl FnOnce(&mut EGraphSlot) -> R,
) -> Option<R> {
    let parked_in_congr = g.with_state(|goal| {
        let gs = goal.to_goal_state();
        token_class().get(gs.enode_map()).is_none() && token_class().get(gs.congr_table()).is_some()
    });
    let mut dropped_old: Option<Obj> = None;
    let mut dropped_phm: Option<Obj> = None;
    let mut out: Option<R> = None;
    if !parked_in_congr {
        modify_goal_state(g, |gs| {
            gs.modify_field(
                gs_field::ENODE_MAP,
                <GoalState as GoalStateApi>::enode_map,
                |v| {
                    let (nv, old, r, _) = mutate_token_obj(v, false, f);
                    dropped_old = old;
                    out = r;
                    nv
                },
            );
        });
    } else {
        let mut new_phm: Option<Obj> = None;
        modify_goal_state(g, |gs| {
            gs.modify_field(
                gs_field::CONGR_TABLE,
                <GoalState as GoalStateApi>::congr_table,
                |v| {
                    let (nv, old, r, phm) = mutate_token_obj(v, true, f);
                    dropped_old = old;
                    out = r;
                    new_phm = phm;
                    nv
                },
            );
            if let Some(phm) = new_phm.take() {
                gs.modify_field(
                    gs_field::ENODE_MAP,
                    <GoalState as GoalStateApi>::enode_map,
                    |old| {
                        dropped_phm = Some(old);
                        phm
                    },
                );
            }
        });
    }
    drop(dropped_old);
    drop(dropped_phm);
    out
}

/// Resolves an expression reference into a [`CongrArg`] using `core.by_addr`.
#[inline(always)]
fn arg_of(core: &EGraphCore, e: &Expr) -> CongrArg {
    let addr = e.as_obj().addr();
    match core.find(addr) {
        Some(nid) => CongrArg::Node(nid),
        None => CongrArg::Addr(addr),
    }
}

/// Classifies `e` into `(CongrKind, congr_args, is_eq3)` matching Lean's `congrHash`/`isCongruent`
/// (`ports/slean-lean/src/grind/congr.rs`) bit-for-bit, with zero heap allocations on the 99.9%
/// clean-spine path.
pub(crate) fn classify_congr(
    core: &EGraphCore,
    e: &Expr,
    fun_cc: bool,
) -> (CongrKind, SmallVec<[CongrArg; 8]>, bool) {
    let mut args = SmallVec::<[CongrArg; 8]>::new();
    match e.view() {
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            args.push(arg_of(core, binder_type));
            args.push(arg_of(core, body));
            (CongrKind::Arrow, args, false)
        }
        ExprView::App { r#fn, arg } => {
            // Walk the raw `App` spine without allocating; check if any annotation wrapper sits on
            // the spine so we only invoke `app_args` on the rare annotated case.
            let mut raw_args: SmallVec<[&Expr; 8]> = SmallVec::new();
            raw_args.push(arg);
            let mut head = r#fn;
            let mut saw_ann = false;
            loop {
                match head.view() {
                    ExprView::App { r#fn: hf, arg: ha } => {
                        raw_args.push(ha);
                        head = hf;
                    }
                    ExprView::Mdata { .. } => {
                        saw_ann = true;
                        break;
                    }
                    _ => break,
                }
            }
            let n = raw_args.len();
            let is_eq3 = !saw_ann
                && n == 3
                && matches!(head.view(), ExprView::Const { decl_name, .. } if decl_name == EQ.get());
            if !saw_ann {
                if let ExprView::Const { decl_name, .. } = head.view() {
                    if decl_name == OPT_PARAM.get()
                        || decl_name == OUT_PARAM.get()
                        || decl_name == AUTO_PARAM.get()
                    {
                        saw_ann = true;
                    } else if n == 2 && decl_name == NESTED_PROOF.get() {
                        args.push(arg_of(core, raw_args[1]));
                        return (CongrKind::NestedProof, args, false);
                    } else if n == 2 && decl_name == NESTED_DECIDABLE.get() {
                        args.push(arg_of(core, raw_args[1]));
                        return (CongrKind::NestedDecidable, args, false);
                    } else if n == 3 && decl_name == EQ.get() {
                        // `raw_args` is right-to-left: `[rhs, lhs, alpha]`.
                        args.push(arg_of(core, raw_args[1]));
                        args.push(arg_of(core, raw_args[0]));
                        return (CongrKind::Eq, args, true);
                    }
                }
            }
            if saw_ann {
                if let Some(a) = app_args(e, NESTED_PROOF.get(), 2) {
                    args.push(arg_of(core, &a[0]));
                    return (CongrKind::NestedProof, args, false);
                }
                if let Some(a) = app_args(e, NESTED_DECIDABLE.get(), 2) {
                    args.push(arg_of(core, &a[0]));
                    return (CongrKind::NestedDecidable, args, false);
                }
                if let Some(a) = app_args(e, EQ.get(), 3) {
                    args.push(arg_of(core, &a[1]));
                    args.push(arg_of(core, &a[2]));
                    return (CongrKind::Eq, args, is_eq3);
                }
            }
            if fun_cc {
                args.push(arg_of(core, r#fn));
                args.push(arg_of(core, arg));
                return (CongrKind::FunCC, args, is_eq3);
            }
            // Right-to-left arguments followed by head, matching `congrHash.go` / `isCongruent.go`.
            for &a in &raw_args {
                args.push(arg_of(core, a));
            }
            args.push(arg_of(core, head));
            (CongrKind::App, args, is_eq3)
        }
        ExprView::Mdata { .. } => {
            // `congr.rs`'s `match_app` unwraps top-level `MData` for the three special heads.
            if let Some(a) = app_args(e, NESTED_PROOF.get(), 2) {
                args.push(arg_of(core, &a[0]));
                return (CongrKind::NestedProof, args, false);
            }
            if let Some(a) = app_args(e, NESTED_DECIDABLE.get(), 2) {
                args.push(arg_of(core, &a[0]));
                return (CongrKind::NestedDecidable, args, false);
            }
            if let Some(a) = app_args(e, EQ.get(), 3) {
                args.push(arg_of(core, &a[1]));
                args.push(arg_of(core, &a[2]));
                return (CongrKind::Eq, args, false);
            }
            (CongrKind::Other, args, false)
        }
        _ => (CongrKind::Other, args, false),
    }
}

/// Fast zero-ENode query for `congr_table_find` (handles both internalized nodes and ad-hoc
/// non-internalized queries such as `Diseq.getDiseqFor?`).
pub(crate) fn congr_find(g: &mut GoalM<'_>, e: &Expr) -> Option<Option<Expr>> {
    with_goal_egraph_ref(g, |eg| {
        let addr = e.as_obj().addr();
        let found = if let Some(id) = eg.core.find(addr) {
            eg.core.congr_find_node(id)
        } else {
            let (kind, args, _) = classify_congr(&eg.core, e, false);
            eg.core.congr_find_query(kind, &args, addr)
        };
        found.map(|id| eg.exprs[id.0 as usize].clone())
    })
}

/// Fast zero-ENode `goal_has_same_root` for `Goal`.
#[inline]
pub(crate) fn goal_has_same_root(goal: &Goal, a: &Expr, b: &Expr) -> Option<bool> {
    if a.ptr_eq(b) {
        return Some(true);
    }
    with_egraph_ref(goal, |eg| {
        eg.core
            .has_same_root_addrs(a.as_obj().addr(), b.as_obj().addr())
    })
}

/// Fast zero-ENode `goal_is_congruent` for `Goal`.
#[inline]
pub(crate) fn goal_is_congruent(goal: &Goal, a: &Expr, b: &Expr) -> Option<bool> {
    with_egraph_ref(goal, |eg| {
        let aa = a.as_obj().addr();
        let ba = b.as_obj().addr();
        match (eg.core.find(aa), eg.core.find(ba)) {
            (Some(na), Some(nb)) => eg.core.is_congruent_nodes(na, nb),
            (None, Some(nb)) => {
                let (kind, args, _) = classify_congr(&eg.core, a, false);
                eg.core.is_congruent_query(kind, &args, nb)
            }
            (Some(na), None) => {
                let (kind, args, _) = classify_congr(&eg.core, b, false);
                eg.core.is_congruent_query(kind, &args, na)
            }
            (None, None) => {
                // Rare: both uninternalized — compare classified spines directly.
                let (ka, aa_args, _) = classify_congr(&eg.core, a, false);
                let (kb, bb_args, _) = classify_congr(&eg.core, b, false);
                if ka != kb {
                    return false;
                }
                match ka {
                    CongrKind::Other => false,
                    CongrKind::Arrow => {
                        eg.core.root_addr_of_arg(aa_args[0]) == eg.core.root_addr_of_arg(bb_args[0])
                            && eg.core.root_addr_of_arg(aa_args[1])
                                == eg.core.root_addr_of_arg(bb_args[1])
                    }
                    CongrKind::NestedProof | CongrKind::NestedDecidable => {
                        eg.core.root_addr_of_arg(aa_args[0]) == eg.core.root_addr_of_arg(bb_args[0])
                    }
                    CongrKind::Eq => {
                        let l1 = eg.core.root_addr_of_arg(aa_args[0]);
                        let r1 = eg.core.root_addr_of_arg(aa_args[1]);
                        let l2 = eg.core.root_addr_of_arg(bb_args[0]);
                        let r2 = eg.core.root_addr_of_arg(bb_args[1]);
                        (l1 == l2 && r1 == r2) || (l1 == r2 && r1 == l2)
                    }
                    CongrKind::FunCC => {
                        eg.core.root_addr_of_arg(aa_args[1]) == eg.core.root_addr_of_arg(bb_args[1])
                            && eg.core.root_addr_of_arg(aa_args[0])
                                == eg.core.root_addr_of_arg(bb_args[0])
                    }
                    CongrKind::App => {
                        aa_args.len() == bb_args.len()
                            && aa_args.iter().zip(bb_args.iter()).all(|(&x, &y)| {
                                eg.core.root_addr_of_arg(x) == eg.core.root_addr_of_arg(y)
                            })
                    }
                }
            }
        }
    })
}

/// Snapshot of a node's scalar flags needed by `add_eq_step` without allocating an `ENode` `Obj`.
#[derive(Clone, Copy)]
pub(crate) struct NodeMeta {
    pub(crate) id: NodeId,
    pub(crate) size: u32,
    pub(crate) interpreted: bool,
    pub(crate) ctor: bool,
    pub(crate) has_lambdas: bool,
    pub(crate) heq_proofs: bool,
}

impl NodeMeta {
    pub(crate) fn from_data(id: NodeId, d: &ENodeData) -> Self {
        Self {
            id,
            size: d.size,
            interpreted: d.has_flag(node_flag::INTERPRETED),
            ctor: d.has_flag(node_flag::CTOR),
            has_lambdas: d.has_flag(node_flag::HAS_LAMBDAS),
            heq_proofs: d.has_flag(node_flag::HEQ_PROOFS),
        }
    }
}

/// Cold-path helper: returns all internalized `Expr`s in creation order.
pub(crate) fn goal_exprs_vec(goal: &Goal) -> Option<Vec<Expr>> {
    with_egraph_ref(goal, |eg| eg.exprs.clone())
}

/// Cold-path helper: returns whether `e` is internalized in `goal`.
#[inline]
pub(crate) fn goal_contains_expr(goal: &Goal, e: &Expr) -> Option<bool> {
    with_egraph_ref(goal, |eg| eg.core.find(e.as_obj().addr()).is_some())
}

/// Cold-path helper: returns all `Expr`s currently in `congr_table`.
pub(crate) fn goal_congr_table_exprs(g: &mut GoalM<'_>) -> Option<Vec<Expr>> {
    with_goal_egraph_ref(g, |eg| {
        let mut ids = Vec::new();
        eg.core.congr_table_entries(&mut ids);
        ids.into_iter()
            .map(|id| eg.exprs[id.0 as usize].clone())
            .collect()
    })
}

/// Cold-path helper: returns `ParentSet` for `e` on a borrowed `Goal`.
pub(crate) fn goal_get_parents(goal: &Goal, e: &Expr) -> Option<ParentSet> {
    with_egraph_ref(goal, |eg| eg.materialize_parents(e.as_obj().addr()))
}

/// Fast zero-ENode helper: returns `(root_expr, solver_terms)` for `e`'s equivalence class root.
pub(crate) fn root_solver_terms(
    g: &mut GoalM<'_>,
    e: &Expr,
) -> Option<Option<(Expr, SolverTerms)>> {
    with_goal_egraph_ref(g, |eg| {
        let id = eg.core.find(e.as_obj().addr())?;
        let r = eg.core.root_of(id);
        Some((
            eg.exprs[r.0 as usize].clone(),
            eg.solver_terms[r.0 as usize].clone(),
        ))
    })
}

/// Fast zero-ENode helper: sets `solver_terms` on node `e` (if internalized).
pub(crate) fn set_solver_terms(g: &mut GoalM<'_>, e: &Expr, terms: SolverTerms) -> Option<()> {
    let addr = e.as_obj().addr();
    let mut dropped = None;
    let res = with_egraph_mut(g, |eg| {
        if let Some(id) = eg.core.find(addr) {
            dropped = Some(std::mem::replace(
                &mut eg.solver_terms[id.0 as usize],
                terms,
            ));
        }
    });
    drop(dropped);
    res
}

/// Fast zero-ENode helper: returns `(target?, proof?, flipped)` for `proof.rs` path walks.
pub(crate) fn proof_step(
    g: &mut GoalM<'_>,
    e: &Expr,
) -> Option<Option<(Option<Expr>, Option<Expr>, bool)>> {
    with_goal_egraph_ref(g, |eg| {
        let id = eg.core.find(e.as_obj().addr())?;
        let d = eg.core.node(id);
        let target = d
            .target
            .is_some()
            .then(|| eg.exprs[d.target.0 as usize].clone());
        let proof = eg.proofs[id.0 as usize].clone();
        Some((target, proof, d.has_flag(node_flag::FLIPPED)))
    })
}

// -----------------------------------------------------------------------------
// Flat-arena `indices_found`, `app_map`, `pre_instances`, and zero-ENode E-matching
// (Slice 4, spec 027 FR26)
// -----------------------------------------------------------------------------

#[inline(always)]
fn app_fn_ref(e: &Expr) -> &Expr {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    f
}

#[inline(always)]
fn app_num_args_ref(e: &Expr) -> usize {
    let mut f = e;
    let mut k = 0;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
        k += 1;
    }
    k
}

/// Inserts `k` into `indices_found` in the flat arena (no-op if already present).
#[inline]
pub(crate) fn update_indices_found(g: &mut GoalM<'_>, k: HeadIndex) -> Option<()> {
    let hk = HeadIndexKey::new(k);
    if with_goal_egraph_ref(g, |eg| eg.indices_found.contains(&hk))? {
        return Some(());
    }
    with_egraph_mut(g, |eg| {
        eg.indices_found.insert(hk);
    })
}

/// Checks whether `sym` is in `indices_found` in the flat arena.
#[inline]
pub(crate) fn indices_found_contains(g: &mut GoalM<'_>, sym: &HeadIndex) -> Option<bool> {
    let hk = HeadIndexKey::new(sym.clone());
    with_goal_egraph_ref(g, |eg| eg.indices_found.contains(&hk))
}

/// Records `e` under `key` in the flat-arena `app_map` (stores dense `NodeId` when internalized).
#[inline]
pub(crate) fn update_app_map(g: &mut GoalM<'_>, key: HeadIndex, e: Expr) -> Option<()> {
    let hk = HeadIndexKey::new(key);
    let addr = e.as_obj().addr();
    with_egraph_mut(g, |eg| {
        let entry = match eg.core.find(addr) {
            Some(id) => AppEntry::Node(id),
            None => AppEntry::Unint(e),
        };
        eg.app_map.entry(hk).or_default().push(entry);
    })
}

/// Returns all `Expr`s recorded under `key` in `app_map`, newest-first (matching Lean `List::cons`
/// order).
pub(crate) fn app_map_exprs(g: &mut GoalM<'_>, key: &HeadIndex) -> Option<Vec<Expr>> {
    let hk = HeadIndexKey::new(key.clone());
    with_goal_egraph_ref(g, |eg| {
        let Some(entries) = eg.app_map.get(&hk) else {
            return Vec::new();
        };
        entries
            .iter()
            .rev()
            .map(|ent| match ent {
                AppEntry::Node(id) => eg.exprs[id.0 as usize].clone(),
                AppEntry::Unint(e) => e.clone(),
            })
            .collect()
    })
}

/// Returns `Some(List<Expr>)` of apps under `key` in `app_map` (newest-first), or `None` if absent.
pub(crate) fn app_map_list(g: &mut GoalM<'_>, key: &HeadIndex) -> Option<Option<List<Expr>>> {
    let hk = HeadIndexKey::new(key.clone());
    with_goal_egraph_ref(g, |eg| {
        let entries = eg.app_map.get(&hk)?;
        if entries.is_empty() {
            return None;
        }
        let mut list = List::nil();
        for ent in entries.iter() {
            let e = match ent {
                AppEntry::Node(id) => eg.exprs[id.0 as usize].clone(),
                AppEntry::Unint(e) => e.clone(),
            };
            list = List::cons(e, list);
        }
        Some(list)
    })
}

/// Flat-arena `markTheoremInstance`: O(1) pointer-keyed `FxHashSet` lookup/insert with zero
/// `PreInstance` boxing and zero 32-way `PersistentHashSet` path-copies.
#[inline]
pub(crate) fn mark_theorem_instance(
    g: &mut GoalM<'_>,
    proof: Expr,
    assignment: LArray<Expr>,
) -> Option<bool> {
    let mut args: SmallVec<[usize; 4]> = SmallVec::with_capacity(assignment.len());
    for a in assignment.iter() {
        args.push(a.as_obj().addr());
    }
    let key = PreInstanceKey {
        proof_addr: proof.as_obj().addr(),
        args,
    };
    if with_goal_egraph_ref(g, |eg| eg.pre_instances.contains(&key))? {
        return Some(false);
    }
    with_egraph_mut(g, |eg| {
        if eg.pre_instances.insert(key) {
            eg.kept_pre_objs.push(proof.into_obj());
            eg.kept_pre_objs.push(assignment.into_obj());
            true
        } else {
            false
        }
    })
}

/// Zero-`ENode`, zero-`List` candidate filter for `EMatch.main`: returns `(app, generation)` for
/// every app matching `p`'s head with `(heqProofs || self == congr) && (!useMT || mt == gmt)` in
/// newest-first order.
pub(crate) fn ematch_main_candidates(
    g: &mut GoalM<'_>,
    p: &Expr,
    use_mt: bool,
    gmt: u32,
) -> Option<Vec<(Expr, u32)>> {
    if matches!(p.view(), ExprView::Const { .. }) {
        let addr = p.as_obj().addr();
        return with_goal_egraph_ref(g, |eg| {
            let Some(id) = eg.core.find(addr) else {
                return Vec::new();
            };
            let d = eg.core.node(id);
            if (d.has_flag(node_flag::HEQ_PROOFS) || d.congr == id) && (!use_mt || d.mt == gmt) {
                vec![(eg.exprs[id.0 as usize].clone(), d.generation)]
            } else {
                Vec::new()
            }
        });
    }
    let hk = HeadIndexKey::new(crate::core::head_index::to_head_index(p.clone()));
    with_goal_egraph_ref(g, |eg| {
        let Some(entries) = eg.app_map.get(&hk) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for ent in entries.iter().rev() {
            let id = match ent {
                AppEntry::Node(id) => *id,
                AppEntry::Unint(e) => match eg.core.find(e.as_obj().addr()) {
                    Some(id) => id,
                    None => continue,
                },
            };
            let d = eg.core.node(id);
            if (d.has_flag(node_flag::HEQ_PROOFS) || d.congr == id) && (!use_mt || d.mt == gmt) {
                out.push((eg.exprs[id.0 as usize].clone(), d.generation));
            }
        }
        out
    })
}

/// Zero-`ENode`, zero-`List` candidate filter for `EMatch.processContinue`: returns
/// `(app, generation)` for apps matching `p`'s head with `generation < max_gen` and
/// `(heqProofs || self == congr)` in newest-first order.
pub(crate) fn ematch_continue_candidates(
    g: &mut GoalM<'_>,
    p: &Expr,
    max_gen: u32,
) -> Option<Vec<(Expr, u32)>> {
    if matches!(p.view(), ExprView::Const { .. }) {
        let addr = p.as_obj().addr();
        return with_goal_egraph_ref(g, |eg| {
            let Some(id) = eg.core.find(addr) else {
                return Vec::new();
            };
            let d = eg.core.node(id);
            if d.generation < max_gen && (d.has_flag(node_flag::HEQ_PROOFS) || d.congr == id) {
                vec![(eg.exprs[id.0 as usize].clone(), d.generation)]
            } else {
                Vec::new()
            }
        });
    }
    let hk = HeadIndexKey::new(crate::core::head_index::to_head_index(p.clone()));
    with_goal_egraph_ref(g, |eg| {
        let Some(entries) = eg.app_map.get(&hk) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for ent in entries.iter().rev() {
            let id = match ent {
                AppEntry::Node(id) => *id,
                AppEntry::Unint(e) => match eg.core.find(e.as_obj().addr()) {
                    Some(id) => id,
                    None => continue,
                },
            };
            let d = eg.core.node(id);
            if d.generation < max_gen && (d.has_flag(node_flag::HEQ_PROOFS) || d.congr == id) {
                out.push((eg.exprs[id.0 as usize].clone(), d.generation));
            }
        }
        out
    })
}

/// Zero-`ENode` equivalence-class candidate scan for `EMatch.processMatch`: walks `e`'s circular
/// `next` ring in pure `u32`s and returns only nodes matching `isCandidate(n, p_fn, num_args, max_gen)`.
pub(crate) fn ematch_eqc_candidates(
    g: &mut GoalM<'_>,
    e: &Expr,
    p_fn: &Expr,
    num_args: usize,
    max_gen: u32,
) -> Option<SmallVec<[(Expr, u32); 4]>> {
    let addr = e.as_obj().addr();
    with_goal_egraph_ref(g, |eg| {
        let mut out = SmallVec::new();
        let Some(start) = eg.core.find(addr) else {
            return out;
        };
        let mut cur = start;
        loop {
            let d = eg.core.node(cur);
            if d.generation < max_gen && (d.has_flag(node_flag::HEQ_PROOFS) || d.congr == cur) {
                let expr = &eg.exprs[cur.0 as usize];
                if app_num_args_ref(expr) == num_args
                    && crate::grind::e_match::eqv_functions(p_fn, app_fn_ref(expr))
                {
                    out.push((expr.clone(), d.generation));
                }
            }
            cur = d.next;
            if cur == start {
                break;
            }
        }
        out
    })
}

/// Zero-`ENode` equivalence-class scan for `EMatch.processOffset`: walks `e`'s circular `next` ring
/// and returns `(expr, generation)` for every node with `generation < max_gen`.
pub(crate) fn ematch_offset_candidates(
    g: &mut GoalM<'_>,
    e: &Expr,
    max_gen: u32,
) -> Option<SmallVec<[(Expr, u32); 8]>> {
    let addr = e.as_obj().addr();
    with_goal_egraph_ref(g, |eg| {
        let mut out = SmallVec::new();
        let Some(start) = eg.core.find(addr) else {
            return out;
        };
        let mut cur = start;
        loop {
            let d = eg.core.node(cur);
            if d.generation < max_gen {
                out.push((eg.exprs[cur.0 as usize].clone(), d.generation));
            }
            cur = d.next;
            if cur == start {
                break;
            }
        }
        out
    })
}

/// Zero-`ENode` scan of `false`'s equivalence class for `EMatch.matchEqBwdPat`: returns
/// `(expr, generation)` for every node with `(heqProofs || self == congr) && (!useMT || mt == gmt)`.
pub(crate) fn ematch_bwd_eq_candidates(
    g: &mut GoalM<'_>,
    false_e: &Expr,
    use_mt: bool,
    gmt: u32,
) -> Option<Vec<(Expr, u32)>> {
    let addr = false_e.as_obj().addr();
    with_goal_egraph_ref(g, |eg| {
        let mut out = Vec::new();
        let Some(start) = eg.core.find(addr) else {
            return out;
        };
        let mut cur = start;
        loop {
            let d = eg.core.node(cur);
            if (d.has_flag(node_flag::HEQ_PROOFS) || d.congr == cur) && (!use_mt || d.mt == gmt) {
                let expr = &eg.exprs[cur.0 as usize];
                if app_num_args_ref(expr) == 3 {
                    out.push((expr.clone(), d.generation));
                }
            }
            cur = d.next;
            if cur == start {
                break;
            }
        }
        out
    })
}

/// Flat-arena `Homo.State.internalized` check-and-insert: returns `Some(true)` if `e` was newly
/// marked, `Some(false)` if already internalized by the homomorphism solver, or `None` on legacy
/// goals.
#[inline]
pub(crate) fn hom_mark_internalized(g: &mut GoalM<'_>, e: &Expr) -> Option<bool> {
    let addr = e.as_obj().addr();
    if with_goal_egraph_ref(g, |eg| eg.hom_internalized.contains(&addr))? {
        return Some(false);
    }
    with_egraph_mut(g, |eg| {
        if eg.hom_internalized.insert(addr) {
            if eg.core.find(addr).is_none() {
                eg.kept_pre_objs.push(e.as_obj().clone());
            }
            true
        } else {
            false
        }
    })
}
