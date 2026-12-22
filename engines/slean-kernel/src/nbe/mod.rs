//! The evaluation-based checker: normalization by evaluation over hash-consed values.
//!
//! The kernel's logic is Lean 4's (lean4 `src/kernel/type_checker.cpp`, `inductive.cpp`,
//! v4.36.0); what changes is the representation. Terms are never built:
//! a term is evaluated in an environment of values into a weak-head form (a value), with
//! closures for binders, so beta reduction is an environment push and universe
//! instantiation is a substitution carried by the closure. Values, environments and
//! substitutions are hash-consed per worker, so the same computation is the same id, and
//! weak head normal forms and types are memoized on values, for one declaration's check (a
//! session): the next starts from an empty state, as Lean's does (spec 014 FR85).
//!
//! The design follows the fastest kernels of the Lean Kernel Arena: nano-lean (Stephen
//! Diehl, MIT) and Gruszka (jasisz, MIT/Apache-2.0), whose documentation describes the
//! value representation used here; no code is copied from them.

#![deny(clippy::indexing_slicing)] // spec 014 FR82: an index the kernel reads from its input is checked

/// Counts an event in the worker's statistics, only in builds with the `nbe-stats`
/// feature (the counters cost instructions on the hottest paths).
macro_rules! stat {
    ($s:ident . $f:ident) => {
        #[cfg(feature = "nbe-stats")]
        {
            $s.stats.$f += 1;
        }
    };
    ($s:ident . $f:ident += $n:expr) => {
        #[cfg(feature = "nbe-stats")]
        {
            $s.stats.$f += $n as u64;
        }
    };
    ($s:ident . $f:ident [ $i:expr ]) => {
        #[cfg(feature = "nbe-stats")]
        {
            $s.stats.$f[$i] += 1;
        }
    };
}

mod arena;
mod bind;
mod conv;
mod decl;
pub(crate) use decl::decl_terms;
mod block;
mod check;
mod eval;
mod hash;
mod heavy;
pub mod inductive;
mod infer;
mod locals;
mod memomap;
mod prelude;
mod quot;
mod rules;
mod same;
mod slots;
mod terms;
mod value;
mod whnf;

pub use self::Buffers as WorkerBuffers;
pub use decl::{Worker, check_export_nbe, check_nbe_with_env, check_nbe_with_loader};
pub use terms::{Query, QueryAnswer, QueryTerms, Stranger};

use hashbrown::HashTable;
use rustc_hash::FxHashMap;
use slean_term::decl::*;
use slean_term::*;
use smallvec::SmallVec;

use crate::env::Env;
use crate::error::{R, decline, reject};
use crate::names::Names;
use memomap::MemoMap;
use slean_term::IdTable;
use slots::Slots;
use value::*;

/// Runs `$e` with `$label` on the diagnostic context stack (`SLEAN_DEBUG=unfold`).
macro_rules! dbg_scope {
    ($self:ident, $label:expr, $e:expr) => {{
        if $self.debug {
            $self.debug_ctx.push($label);
        }
        let r = $e;
        if $self.debug {
            $self.debug_ctx.pop();
        }
        r
    }};
}
pub(crate) use dbg_scope;

/// Room kept free below the recursion limit.
const STACK_MARGIN: usize = 32 << 20;

/// Sessions started so far, by every worker ([`Vk::session_key`]).
static SESSIONS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);

/// The declarations this process rejected, then accepted when it checked them again for their
/// exception (`Vk::check_constant_part`, spec 014 FR31).
static REVERSED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// How many declarations this process rejected, then accepted when it checked them again for their
/// exception: both checks start from nothing, so one of the two was wrong (spec 014 FR31). Each is
/// named on standard error as it happens.
pub fn reversed_checks() -> u64 {
    REVERSED.load(std::sync::atomic::Ordering::Relaxed)
}

/// What bounds a check ([`Vk::set_limits`]). One that runs out of steps or is stopped declines, and the
/// kernel on `addDecl` reports the limit as Lean's kernel does (spec 014 FR15, FR31).
#[derive(Clone, Copy)]
pub struct Limits {
    /// The most counted steps it takes: whnf, unfolding, definitional-equality and inference misses.
    pub steps: Option<u64>,
    /// Asked at each poll whether the check stops, and why ([`CANCELLED`], [`OUT_OF_MEMORY`]).
    pub stop: Option<fn() -> Option<&'static str>>,
    /// The counted steps from one poll to the next ([`Vk::poll`]).
    pub poll_every: u32,
}

impl Default for Limits {
    fn default() -> Self {
        Limits {
            steps: None,
            stop: None,
            poll_every: 4096,
        }
    }
}

/// Operation counts of a worker (printed with `SLEAN_LOG=nbe-stats`).
#[derive(Default, Clone, Copy, Debug)]
pub(crate) struct Stats {
    pub evals: u64,
    pub eval_misses: u64,
    pub interns: u64,
    pub new_values: u64,
    pub pushes: u64,
    pub new_envs: u64,
    pub infers: u64,
    pub infer_misses: u64,
    pub key_misses: u64,
    pub key_closures: u64,
    pub key_twins: u64,
    pub key_other: u64,
    pub key_values: u64,
    pub key_terms: u64,
    pub key_fixed: u64,
    /// Inferences answered by the projected table.
    pub whnfs: u64,
    pub whnf_misses: u64,
    pub def_eqs: u64,
    pub def_eq_misses: u64,
    pub unfolds: u64,
    pub sessions: u64,
    /// Declarations the block checker checked, and the nanoseconds it took.
    pub ref_decls: u64,
    pub ref_ns: u64,
    /// Instantiations of closures, and those answered by the instantiation cache.
    pub insts: u64,
    pub inst_hits: u64,
    /// Evaluations and misses by term kind (`ExprKind` order).
    pub evals_by_kind: [u64; 16],
    pub misses_by_kind: [u64; 16],
    /// `Nat` operations computed on big numbers, by operation (`nat_op` order).
    pub nat_big_ops: [u64; 14],
    pub frames: u64,
    pub trim_builds: u64,
    pub trim_pushes: u64,
    /// Support queries past the node's mask, and the masks computed for them.
    pub support_slow: u64,
    pub support_computed: u64,
    /// New values by tag (Sort, Nat, NatBig, Str, Pi, PiTyped, Lam, Const, FVar, Proj, App).
    pub new_by_tag: [u64; 14],
}

impl Stats {
    pub(crate) fn add(&mut self, o: &Stats) {
        self.evals += o.evals;
        self.eval_misses += o.eval_misses;
        self.interns += o.interns;
        self.new_values += o.new_values;
        self.pushes += o.pushes;
        self.new_envs += o.new_envs;
        self.infers += o.infers;
        self.infer_misses += o.infer_misses;
        self.key_misses += o.key_misses;
        self.key_closures += o.key_closures;
        self.key_twins += o.key_twins;
        self.key_other += o.key_other;
        self.key_values += o.key_values;
        self.key_terms += o.key_terms;
        self.key_fixed += o.key_fixed;
        self.whnfs += o.whnfs;
        self.whnf_misses += o.whnf_misses;
        self.def_eqs += o.def_eqs;
        self.def_eq_misses += o.def_eq_misses;
        self.unfolds += o.unfolds;
        self.sessions += o.sessions;
        self.ref_decls += o.ref_decls;
        self.ref_ns += o.ref_ns;
        self.insts += o.insts;
        self.inst_hits += o.inst_hits;
        for (a, b) in self.evals_by_kind.iter_mut().zip(&o.evals_by_kind) {
            *a += b;
        }
        for (a, b) in self.misses_by_kind.iter_mut().zip(&o.misses_by_kind) {
            *a += b;
        }
        for (a, b) in self.nat_big_ops.iter_mut().zip(&o.nat_big_ops) {
            *a += b;
        }
        self.frames += o.frames;
        self.trim_builds += o.trim_builds;
        self.trim_pushes += o.trim_pushes;
        self.support_slow += o.support_slow;
        self.support_computed += o.support_computed;
        for (a, b) in self.new_by_tag.iter_mut().zip(&o.new_by_tag) {
            *a += b;
        }
    }
}

/// Values a worker keeps before starting a new session. Small sessions are faster: a
/// worker's tables (values, their memos, the hash-consing indexes, the memo maps) take
/// about 250 bytes a value, and past what the caches hold their misses cost more than the
/// facts they keep save. At 2^16 against 2^18 (Dec 20, one machine, user CPU time, peak memory):
/// the arena Mathlib export at -j 1 85.0 against 92.4 s; p11 at -j 1 7.3-7.6 against 7.7-8.2 s
/// (376 against 410 MB) and at -j 4 8.3-8.6 against 8.8 s (430-450 against 574 MB); 2^20 is
/// slower still and holds more (p11 -j 4: 860 MB); 2^15 about as fast as 2^16.
const SESSION_VALUES: usize = 1 << 16;

/// The values all the workers of one check keep together before their sessions restart: each
/// worker's session is this split across the workers, so that many workers do not each hold a
/// full session, and smaller sessions of several workers are faster too (Dec 20, the arena
/// Mathlib export, user CPU time and peak memory: -j 4, 2^15 against 2^16 100.6-101.0 against
/// 104.2-106.1 s, 2.57 against 2.65 GB; -j 8, 2^14 against 2^15 113.9-114.4 against 116.8-119.9
/// s; -j 64, 2^14 against 2^16 118 against 126-134 s, 3.95 against 4.4 GB; while one worker is
/// faster at 2^16: lp -j 1 22.6 against 23.1 s at 2^15).
const SESSION_BUDGET: usize = 1 << 17;

/// Appends `args` to the spine arena: a spine's few arguments one by one, where a call to
/// `memcpy` cost more than the copy (1.3% of p11's instructions went to `memcpy`, a third of
/// them from spines).
#[inline(always)]
fn push_spine(spine: &mut Vec<V>, args: &[V]) {
    match *args {
        [a] => spine.push(a),
        [a, b] => {
            spine.push(a);
            spine.push(b);
        }
        [a, b, c] => {
            spine.push(a);
            spine.push(b);
            spine.push(c);
        }
        _ => spine.extend_from_slice(args),
    }
}

/// The entries of [`Vk::level_ok`].
const LEVEL_OK: usize = 1 << 10;

/// The slots of [`Vk::decl_cache`]: 64 KiB a worker.
const DECL_CACHE: usize = 1 << 12;
/// The lookups a worker makes before it makes itself that table: one that checks a small declaration makes
/// fewer, and takes less time over them than over the table.
const DECL_CACHE_FROM: u32 = 512;

/// The smallest session a worker gets, however many check.
const MIN_SESSION_VALUES: usize = 1 << 14;

/// `SLEAN_TUNE=nbe-session-log2`: a session of 2^k values for every worker, for experiments.
fn tuned_session() -> Option<usize> {
    static S: slean_base::sync::OnceLock<Option<usize>> = slean_base::sync::OnceLock::new();
    *S.get_or_init(|| slean_base::tune::<u32>("nbe-session-log2").map(|k| 1usize << k.min(30)))
}

/// The session of each of `workers` workers (spec 014 FR17): [`SESSION_BUDGET`] split across
/// them, as a power of two from [`MIN_SESSION_VALUES`] to [`SESSION_VALUES`] (one or two workers
/// keep 2^16, three or four, the arena's, 2^15, from five 2^14);
/// `SLEAN_TUNE=nbe-session-log2` overrides it.
pub fn session_values_for(workers: usize) -> usize {
    session_values_within(workers, SESSION_BUDGET, MIN_SESSION_VALUES)
}

/// The smallest session a worker gets within a budget of a check's own
/// ([`crate::CheckOptions::session_budget`]).
const MIN_BUDGETED_SESSION_VALUES: usize = 1 << 12;

/// The session of each of `workers` workers keeping `budget` values together (spec 014
/// FR17): the budget split across them, as a power of two from `min` to [`SESSION_VALUES`];
/// `SLEAN_TUNE=nbe-session-log2` overrides it.
pub fn session_values_within(workers: usize, budget: usize, min: usize) -> usize {
    if let Some(v) = tuned_session() {
        return v;
    }
    let share = budget / workers.max(1);
    let pow = if share == 0 {
        1
    } else {
        1usize << share.ilog2()
    };
    pow.clamp(min, SESSION_VALUES)
}

/// The session of a lone worker.
fn session_values() -> usize {
    session_values_for(1)
}

/// A memo key: a term, an environment and a substitution.
type MemoKey = (u32, u32, u32);

/// The constants each expression names, as one more than the largest declaration order
/// among them (1: none; 0 in the table: not computed yet), shared by the workers. A
/// worker that checks a declaration after a later one keeps what it learnt only if the
/// declaration names no constant from its own position on ([`check_export_nbe`]). A literal
/// names its type, `Nat` or `String`, which its declaration must see (spec 014 FR20).
pub struct ConstOrders {
    /// By expression id; empty for [`ConstOrders::sparse`].
    table: Vec<std::sync::atomic::AtomicU32>,
    nat: NameId,
    string: NameId,
}

/// What [`ConstOrders::walk`] keeps of the expressions it walked: their order, 0 for none yet.
trait OrderMemo {
    fn get(&self, e: ExprId) -> u32;
    /// Keeps `e`'s order; `false` for an expression it cannot keep (outside the table).
    fn set(&mut self, e: ExprId, order: u32) -> bool;
}

impl OrderMemo for &[std::sync::atomic::AtomicU32] {
    fn get(&self, e: ExprId) -> u32 {
        <[_]>::get(self, e.0 as usize).map_or(0, |a| a.load(std::sync::atomic::Ordering::Relaxed))
    }
    fn set(&mut self, e: ExprId, order: u32) -> bool {
        match <[_]>::get(self, e.0 as usize) {
            Some(a) => {
                a.store(order, std::sync::atomic::Ordering::Relaxed);
                true
            }
            None => false,
        }
    }
}

impl OrderMemo for FxHashMap<u32, u32> {
    fn get(&self, e: ExprId) -> u32 {
        FxHashMap::get(self, &e.0).copied().unwrap_or(0)
    }
    fn set(&mut self, e: ExprId, order: u32) -> bool {
        self.insert(e.0, order);
        true
    }
}

impl ConstOrders {
    /// An empty table for the expressions of `store`.
    pub fn new(store: &Frozen) -> ConstOrders {
        Self::with_table(store, store.expr_capacity() as usize)
    }

    /// No table, for a check that knows its declarations name only constants before them, but
    /// an inductive block its own (`CheckOptions::names_only_earlier`, spec 014 FR57): only a
    /// block's terms are looked up then, each walked on its own ([`ConstOrders::of`]). A table of
    /// every expression is written up front (`zeroed_atomics`): 428 MB on the Mathlib export,
    /// resident for the run, for a few blocks' terms.
    pub fn sparse(store: &Frozen) -> ConstOrders {
        Self::with_table(store, 0)
    }

    fn with_table(store: &Frozen, n: usize) -> ConstOrders {
        let mut l = slean_term::Local::new(store);
        ConstOrders {
            table: slean_term::zeroed_atomics(n),
            nat: l.mk_name_from_dotted("Nat"),
            string: l.mk_name_from_dotted("String"),
        }
    }

    /// Fills the table in id order (a node's children have lower ids): one sequential pass,
    /// run beside the workers, so that their lookups mostly find the entry.
    pub fn fill(&self, store: &Frozen, env: &crate::env::Env) {
        // Read straight from the store's block when it has one.
        let exprs = store.expr_table();
        match exprs.flat() {
            Some(flat) => self.fill_from(store, |e| flat.get(e), env),
            None => self.fill_from(store, |e| exprs.get(e), env),
        }
    }

    /// [`ConstOrders::fill`] with the nodes `node` reads. An entry a worker filled meanwhile
    /// ([`ConstOrders::of`]) is written again with the same order.
    #[inline(always)]
    fn fill_from<'a>(
        &self,
        store: &Frozen,
        node: impl Fn(ExprId) -> &'a ExprNode,
        env: &crate::env::Env,
    ) {
        use std::sync::atomic::Ordering::Relaxed;
        let t = &self.table;
        let order = |c: NameId| env.get(c).map_or(u32::MAX, |c| c.order.saturating_add(1));
        let get = |x: ExprId| t.get(x.0 as usize).map_or(u32::MAX, |a| a.load(Relaxed));
        for (i, slot) in t.iter().enumerate() {
            let node = node(ExprId(i as u32));
            // Applications and binders (nine nodes in ten) read their children off the node.
            let m = match node.kind() {
                ExprKind::App => get(node.app_fn()).max(get(node.app_arg())),
                ExprKind::Lam | ExprKind::Pi => {
                    get(node.binder_type()).max(get(node.binder_body()))
                }
                _ if node.is_hole() => continue,
                _ => match node.shape() {
                    Shape::Const(c, _) => order(c),
                    Shape::Let(ty, v) => {
                        let b = store.let_body(ExprId(i as u32));
                        get(ty).max(get(v)).max(get(b))
                    }
                    Shape::Proj(_, y) => order(store.proj_struct(ExprId(i as u32))).max(get(y)),
                    Shape::MData(_, y) => get(y),
                    Shape::NatSmall(_) | Shape::NatBig(_) => order(self.nat),
                    Shape::Str(_) => order(self.string),
                    _ => 1,
                },
            };
            // Children come first in id order, so none is unfilled (0) here.
            slot.store(m.max(1), Relaxed);
        }
    }

    /// spec 014 FR57: whether no declaration's terms name a constant declared at or after it,
    /// but for an inductive block's terms its own constants (which [`ConstOrders::of`] still
    /// checks): then a worker checking any other declaration after a later one keeps what it
    /// learnt without the table. One pass over the store's nodes in id order finds the first
    /// node naming each constant (a literal names its type, a projection its structure), and a
    /// declaration's terms hold no node past the largest of their roots (a node's children come
    /// before it): a constant first named past every root of the declarations up to its own (for
    /// a block's, up to the one before) is named by none of them. A fifth of what filling the
    /// table costs (spec 014 FR20's pass).
    pub fn names_only_earlier(
        &self,
        store: &Frozen,
        env: &crate::env::Env,
        decls: &[slean_term::decl::ExportDecl],
    ) -> bool {
        let exprs = store.expr_table();
        let first = match exprs.flat() {
            Some(flat) => self.first_named(store, |e| flat.get(e)),
            None => self.first_named(store, |e| exprs.get(e)),
        };
        let Some(first) = first else {
            return false;
        };
        let first_of = |c: NameId| first.get(c.0 as usize).copied().unwrap_or(u32::MAX);
        // The largest root of the declarations so far.
        let mut upto = 0u32;
        for d in decls {
            let roots = crate::nbe::decl::decl_terms(d);
            let before = upto;
            for e in roots {
                if e.0 & LOCAL_BIT != 0 {
                    return false;
                }
                upto = upto.max(e.0);
            }
            match d {
                slean_term::decl::ExportDecl::Constant(c) => {
                    if first_of(c.name()) <= upto {
                        return false;
                    }
                }
                slean_term::decl::ExportDecl::Inductive { types, ctors, recs } => {
                    let names = types
                        .iter()
                        .map(|t| t.cval.name)
                        .chain(ctors.iter().map(|c| c.cval.name))
                        .chain(recs.iter().map(|r| r.cval.name));
                    for n in names {
                        if first_of(n) <= before {
                            return false;
                        }
                    }
                }
            }
        }
        // Every constant named is declared.
        first
            .iter()
            .enumerate()
            .all(|(c, &i)| i == u32::MAX || env.get(NameId(c as u32)).is_some())
    }

    /// The id of the first node naming each constant, by name id (`u32::MAX`: none); `None`
    /// for a name past the dense ids.
    #[inline(always)]
    #[allow(clippy::indexing_slicing)] // positions of the names this table was built from
    fn first_named<'a>(
        &self,
        store: &Frozen,
        node: impl Fn(ExprId) -> &'a ExprNode,
    ) -> Option<Vec<u32>> {
        let mut first: Vec<u32> = Vec::new();
        let mut note = |c: NameId, i: u32| -> bool {
            let c = c.0 as usize;
            if c >= FIRST_NAMED_MAX {
                return false;
            }
            if c >= first.len() {
                first.resize((c + 1).next_power_of_two(), u32::MAX);
            }
            if first[c] == u32::MAX {
                first[c] = i;
            }
            true
        };
        for i in 0..self.table.len() as u32 {
            let n = node(ExprId(i));
            // Applications and binders (nine nodes in ten) name nothing themselves.
            let named = match n.kind() {
                ExprKind::App | ExprKind::Lam | ExprKind::Pi | ExprKind::BVar => continue,
                _ if n.is_hole() => continue,
                _ => match n.shape() {
                    Shape::Const(c, _) => c,
                    Shape::Proj(..) => store.proj_struct(ExprId(i)),
                    Shape::NatSmall(_) | Shape::NatBig(_) => self.nat,
                    Shape::Str(_) => self.string,
                    _ => continue,
                },
            };
            if !note(named, i) {
                return None;
            }
        }
        Some(first)
    }

    /// One more than the largest order of a constant `e` names (1: none), `u32::MAX` for
    /// an unknown constant.
    pub fn of(&self, store: &Frozen, env: &crate::env::Env, e: ExprId) -> u32 {
        if e == ExprId::NONE {
            return u32::MAX;
        }
        if self.table.is_empty() {
            return self.walk(store, env, e, &mut FxHashMap::<u32, u32>::default());
        }
        self.walk(store, env, e, &mut &self.table[..])
    }

    /// [`ConstOrders::of`] with what it walked kept in `memo`.
    fn walk(
        &self,
        store: &Frozen,
        env: &crate::env::Env,
        e: ExprId,
        memo: &mut impl OrderMemo,
    ) -> u32 {
        if memo.get(e) != 0 {
            return memo.get(e);
        }
        let order = |n: NameId| env.get(n).map_or(u32::MAX, |c| c.order.saturating_add(1));
        let mut stack = vec![e];
        while let Some(&x) = stack.last() {
            if memo.get(x) != 0 {
                stack.pop();
                continue;
            }
            let (own, kids): (u32, [Option<ExprId>; 3]) = match store.expr_view(x) {
                ExprView::Const(n, _) => (order(n), [None; 3]),
                ExprView::App(f, a) => (1, [Some(f), Some(a), None]),
                ExprView::Lam(_, ty, b, _) | ExprView::Pi(_, ty, b, _) => {
                    (1, [Some(ty), Some(b), None])
                }
                ExprView::Let(_, ty, v, b, _) => (1, [Some(ty), Some(v), Some(b)]),
                ExprView::Proj(s, _, y) => (order(s), [Some(y), None, None]),
                ExprView::MData(_, y) => (1, [Some(y), None, None]),
                ExprView::NatSmall(_) | ExprView::NatBig(_) => (order(self.nat), [None; 3]),
                ExprView::Str(_) => (order(self.string), [None; 3]),
                _ => (1, [None; 3]),
            };
            let mut pending = false;
            let mut m = own;
            for k in kids.into_iter().flatten() {
                let v = memo.get(k);
                if v == 0 {
                    stack.push(k);
                    pending = true;
                } else {
                    m = m.max(v);
                }
            }
            if !pending {
                // A term outside the table (none in a frozen export): unknown.
                if !memo.set(x, m) {
                    return u32::MAX;
                }
                stack.pop();
            }
        }
        memo.get(e)
    }
}

/// Entries of the direct-mapped cache in front of the support memos ([`Vk::support`]).
const SUPPORT_CACHE: usize = 1 << 10;

/// The name ids [`ConstOrders::names_only_earlier`] indexes (a store's are dense).
const FIRST_NAMED_MAX: usize = 1 << 26;

/// Entries of the direct-mapped cache of trimmed environments.
const TRIM_CACHE: usize = 1 << 13;

/// The longest run of environment nodes over a frame: a longer one becomes a frame. A node
/// carries its run's values ([`EnvNode::run`]), so a lookup reads one node (spec 014 FR56: six,
/// with seven the fewest instructions on Mathlib, and less memory than seven).
pub(super) const ENV_RUN: usize = 6;

/// The most values a frame holds itself (spec 014 FR88): one of more goes on in the frame it was made
/// over, so that binding one value after another copies few of them again.
const FRAME_PART: usize = 256;

/// The most variables of a context a closure's environment is trimmed in ([`Vk::trim_wide`]).
const TRIM_MAX: u32 = 1 << 14;

/// The most arguments an application value holds itself (spec 014 FR88): one of more names the
/// application of its first ones, a multiple of so many, and holds the others.
const SPINE_PART: u32 = 32;

/// How many arguments an application of `n` holds itself.
const fn own_args(n: u32) -> u32 {
    (n - 1) % SPINE_PART + 1
}

/// The most binders before a recursor's major premise, or rules, that a step of a recursion
/// reads off the recursor itself; past them, what it reads is kept for the session
/// ([`Vk::major_induct`], [`Vk::rule_index`]).
const RECURSOR_SCAN: usize = 16;

/// The hash a value is indexed by: an application's spine hash (kept in its `d`), or its
/// fields' hash.
#[inline(always)]
fn val_hash32(n: &Node) -> u32 {
    if n.tag == Tag::App { n.d } else { n.hash32() }
}

/// The hash of a frame's values (slot 0 first).
#[inline(always)]
fn frame_hash(vals: &[V]) -> u32 {
    let mut h = FrameHasher::new(vals.len() as u32);
    for &v in vals {
        h.add(v);
    }
    h.finish()
}

/// [`frame_hash`] of `len` values, as they come.
struct FrameHasher(u64);

impl FrameHasher {
    const K: u64 = 0xf135_7aea_2e62_a9c5;

    #[inline(always)]
    fn new(len: u32) -> FrameHasher {
        FrameHasher((0x9e37_79b9_0000_0000 | u64::from(len)).wrapping_mul(Self::K))
    }

    #[inline(always)]
    fn add(&mut self, v: V) {
        self.0 = (self.0.rotate_left(26) ^ u64::from(v.0)).wrapping_mul(Self::K);
    }

    #[inline(always)]
    fn finish(self) -> u32 {
        (self.0 >> 32) as u32
    }
}

/// The hash of a sparse frame of `len` slots holding `live` in the slots of support set `set`.
#[inline(always)]
fn sparse_frame_hash(set: u32, len: u32, live: &[V]) -> u32 {
    const K: u64 = 0xf135_7aea_2e62_a9c5;
    let mut x = (0x5bd1_e995_0000_0000 ^ (u64::from(set) << 16) ^ u64::from(len)).wrapping_mul(K);
    for &v in live {
        x = (x.rotate_left(26) ^ u64::from(v.0)).wrapping_mul(K);
    }
    (x >> 32) as u32
}

/// The hash of a frame that goes on in `tail`, its own values' hash being `h`.
#[inline(always)]
fn long_frame_hash(h: u32, tail: EnvId) -> u32 {
    (mix2(u64::from(h) | 1 << 32, u64::from(tail.0)) >> 32) as u32
}

/// Adds to the bit set `to` the set `b`, seen from outside a binder if `crossed` (its variable 0 is
/// the binder's, and the others one less).
#[allow(clippy::indexing_slicing)] // `to` is made as long as `b`
fn wide_union(to: &mut SmallVec<[u64; 4]>, b: &[u64], crossed: bool) {
    if to.len() < b.len() {
        to.resize(b.len(), 0);
    }
    for (i, &w) in b.iter().enumerate() {
        to[i] |= if crossed {
            (w >> 1) | b.get(i + 1).map_or(0, |&n| n << 63)
        } else {
            w
        };
    }
}

/// The hash an environment is indexed by: a frame's values' (a sparse frame's with its set and
/// length, one that goes on in another's with that), or a node's value and tail's.
#[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
fn env_hash32(n: &EnvNode, fv: &[V]) -> u32 {
    if n.frame && n.sparse {
        let at = n.head.0 as usize;
        sparse_frame_hash(n.base.0, n.len, &fv[at..at + usize::from(n.depth)])
    } else if n.frame {
        let h = frame_hash(&fv[n.head.0 as usize..(n.head.0 + n.own()) as usize]);
        if n.tail == EnvId::EMPTY {
            h
        } else {
            long_frame_hash(h, n.tail)
        }
    } else {
        (mix2(u64::from(n.head.0), u64::from(n.tail.0)) >> 32) as u32
    }
}

/// The 32-bit hash of an application spine: its head's, then one multiply per argument
/// (FxHash's step on 32 bits), so that the hash of a spine extended by more arguments goes on
/// from the hash of the spine it extends ([`spine_hash_from`]); the tables spread the 32 bits
/// again.
#[inline(always)]
fn spine_hash<'a>(head: V, args: impl Iterator<Item = &'a V>) -> u32 {
    spine_hash_from(head.0.wrapping_mul(0x27d4_eb2f) ^ 0x1656_67b1, args)
}

/// [`spine_hash`] of a spine extended by `args` from the hash `h` of the spine it extends.
#[inline(always)]
fn spine_hash_from<'a>(mut h: u32, args: impl Iterator<Item = &'a V>) -> u32 {
    for &a in args {
        h = (h.rotate_left(5) ^ a.0).wrapping_mul(0x9e37_79b9);
    }
    h
}

/// An entry of [`Vk::decl_cache`]: a name, and the environment's constant of it with its order.
type FoundDecl<'a> = std::cell::Cell<(u32, u32, Option<&'a ConstantInfo>)>;

/// One worker of the evaluation-based checker. With `FLAT`, its store's expressions are in
/// one contiguous block and are read from it with no test of the table's layout.
pub(crate) struct Vk<
    'a,
    const OVERLAY: bool = false,
    const FLAT: bool = false,
    L: crate::loader::EnvLoader = crate::loader::NoLoader,
> {
    /// Where the constants `env` does not hold come from ([`Worker::with_loader`]), and what
    /// this session loaded (`None`: no such constant).
    loading: Option<&'a crate::loader::Loading<L>>,
    loaded_consts: FxHashMap<NameId, Option<&'a ConstantInfo>>,
    /// Constants `env` holds whose related constants this session made sure of.
    related_done: rustc_hash::FxHashSet<NameId>,
    /// The declarations [`Worker::check_decoded`] decoded into this session's overlay, by name,
    /// with their order.
    own_consts: FxHashMap<NameId, (&'a ConstantInfo, u32)>,
    /// Those of their names the environment has already ([`Vk::set_own`]).
    own_taken: SmallVec<[NameId; 2]>,
    /// The built-ins the environment holds, found once a session (spec 014 FR20).
    builtins: Option<crate::builtins::Builtins>,
    /// The native operations' verdicts, kept across sessions and, with the buffers, across checks
    /// (spec 014 FR63).
    verified: Option<prelude::Verified>,
    /// Whether [`Vk::verify_builtins_first`] ran.
    verified_first: bool,
    /// Tests: the native operations are the built-ins whatever their definitions.
    #[cfg(test)]
    trusted: bool,
    /// Tests: a declaration's first check rejects it, whatever it found.
    #[cfg(test)]
    first_rejects: bool,
    /// Sessions started (a decoded declaration's terms last until the next).
    pub(crate) epoch: u64,
    /// This session's number, no other session's (of any worker): theorem value sources key what
    /// they keep for a session by it ([`crate::TheoremValues::value_in_session`]).
    session_key: u64,
    /// A lookup found no constant where a loader may have had one: a rejection that follows
    /// is no verdict.
    missed: std::cell::Cell<bool>,
    /// The names of those lookups, for the check to run again with them loaded
    /// ([`Worker::check_decoded`]).
    missed_names: std::cell::RefCell<Vec<NameId>>,
    base: &'a Frozen,
    /// `base`'s expressions, read without synchronization.
    exprs: ExprTable<'a>,
    /// The same, read straight from the block (`FLAT`; a table of one unused slot otherwise).
    flat: FlatExprTable<'a>,
    /// Levels, level lists and big numerals made by the checker.
    st: Local<'a>,
    env: &'a Env<'a>,
    /// The environment's constants by name, as [`Vk::decl`] last found them (spec 014 FR74): a
    /// direct-mapped cache of (name, order, constant) in front of the environment's index.
    decl_cache: std::cell::OnceCell<Box<[FoundDecl<'a>]>>,
    /// The lookups made without it ([`DECL_CACHE_FROM`]).
    decl_lookups: std::cell::Cell<u32>,
    /// Constants of order `< limit` are visible.
    limit: u32,
    /// The inductive types of the declaration of this order are visible too (`u32::MAX`:
    /// none): an inductive block's constructor types see its types, not its constructors
    /// or recursors.
    block_types: u32,
    /// An unsafe or partial definition and the definitions of its block, visible while its
    /// value is checked (Lean's `add_mutual`; spec 014 FR15), and the constants an inductive
    /// block declared so far, while it is checked ([`block::BlockTc`]).
    block_defs: smallvec::SmallVec<[NameId; 4]>,
    /// The safety mode of the declaration being checked: which constants its terms may use.
    safety: DefinitionSafety,
    /// Bumped by a use of a constant only the declaration's safety mode or block allows: a
    /// check that made one holds for that declaration alone.
    mode_uses: u64,
    names: Names,
    // Values.
    vals: arena::Values,
    memo: arena::Memos,
    /// The arguments of application values (`Tag::App`: `b` = start, `c` = count; past
    /// [`SPINE_PART`] arguments, its last part's, after the application it goes on from).
    spine: Vec<V>,
    /// The big natural numbers of the session's values (`Tag::NatBig`: `a` indexes them),
    /// hash-consed by value.
    big_nats: Vec<num_bigint::BigUint>,
    /// The bytes of `big_nats`' digits (spec 014 FR28: a CFSG check's workers held 40 GiB of them,
    /// against 24 GiB of values, gruszka-verify).
    big_bytes: usize,
    /// Their hashes ([`Vk::big_hash`]).
    big_hashes: Vec<u64>,
    big_index: HashTable<u32>,
    /// Value ids with the high half of their hash.
    val_index: IdTable,
    envs: arena::Envs,
    /// The values of frame environments.
    frame_vals: arena::FrameVals,
    /// Pushes that collapsed a run of nodes into a frame, by value and environment.
    collapsed: FxHashMap<(u32, u32), EnvId>,
    env_index: IdTable,
    sub_index: FxHashMap<SubEntry, u32>,
    /// Each substitution's parameter names and values, so that instantiating a level reads
    /// neither list back from the store.
    sub_args: Vec<(SmallVec<[NameId; 4]>, SmallVec<[LevelId; 4]>)>,
    /// Each constant's universe parameters as a list of `Param` levels.
    lparams: FxHashMap<NameId, LevelsId>,
    // Free variables.
    lctx: locals::Locals,
    /// Steps left to the innermost [`Vk::probe`] (`u64::MAX` outside one), and whether
    /// one ran out.
    budget: u64,
    budget_hit: bool,
    // Memos.
    eval_memo: MemoMap<MemoKey, V>,
    /// Open evaluations ([`eval::EVAL_OPEN`] direct-mapped entries: term, environment,
    /// substitution, value). The direct-mapped tables are fixed-size arrays: a slot masked
    /// to their length needs no bounds check.
    eval_open: Slots<(u32, u32, u32, u32), { eval::EVAL_OPEN }>,
    /// Closed evaluations, direct-mapped by term ([`eval::EVAL_CLOSED`]): term,
    /// substitution, value.
    eval_closed: Slots<(u32, u32, u32), { eval::EVAL_CLOSED }>,
    /// Closure instantiations, direct-mapped by (closure, argument): result.
    inst_cache: Slots<(u32, u32, u32), { eval::INST_CACHE }>,
    /// The entries each array of the check may hold in a test, for [`MOST`].
    #[cfg(test)]
    most: u32,
    /// The size the value and environment indexes go back to between sessions ([`Buffers`]).
    keep: usize,
    /// The values a session holds before the next one starts ([`Buffers`]).
    session: usize,
    /// The pairs compared before: found equal, which Lean's kernel never forgets in a check
    /// (`m_success`), under the smaller key first; or not, under the two as they were asked, and the
    /// turn it was ([`Vk::remembered`]).
    deq_memo: MemoMap<(u32, u32), u32>,
    /// The lambdas found equal to the eta-expansion of another value, with that value and the domain
    /// it was expanded over: a pair found equal like any other ([`Vk::eta`]).
    eta_equal: rustc_hash::FxHashSet<(V, V, V)>,
    /// What [`Vk::whnf_core_cheap`] makes of a value a projection stops it on ([`CHEAP`]), by the
    /// value, and the turn it was found in (spec 014 FR37, FR85).
    cheap_core: MemoMap<u32, (V, u32)>,
    /// Whether a projection stopped the [`Vk::whnf_core_cheap`] under way.
    cheap_left: bool,
    /// The `whnf_core` that just ended is a K-like recursor's application left as it was because its
    /// major premise's type was not found equal to the constructor's: not kept (Lean keeps the form
    /// of no recursor's application, type_checker.cpp, v4.36.0, lines 520 to 532), as the two may be
    /// found equal later in the declaration, under `eagerReduce`.
    k_refused: bool,
    /// Moves when a comparison made before may now find otherwise (spec 014 FR85): a value it met
    /// stopped at a projection has been reduced in full since, or a pair has been found equal under
    /// `eagerReduce`. What depends on neither is remembered with its turn, and answers in it alone.
    turn: u32,
    /// The values made before the question under way of an inductive block's checker
    /// ([`Vk::forget_answers`]), 0 for any other check, and those of them it found something about.
    asked_vals: u32,
    asked: Vec<u32>,
    /// The loose bound variables of the terms whose node does not keep them ([`Vk::support`]):
    /// the store's (keyed by [`BaseExprId`] so overlay terms cannot enter at compile time), kept
    /// for the worker's life, and the overlay's (theorem values decoded into it), dropped with
    /// them at each session; a direct-mapped cache in front of both.
    support_memo: FxHashMap<BaseExprId, u64>,
    support_local: FxHashMap<u32, u64>,
    support_cache: Slots<(u32, u64), SUPPORT_CACHE>,
    /// The loose bound variables of terms a 64-bit mask does not hold (a variable past 63 in
    /// them or in a subterm: [`Vk::support_wide`]), as bit sets interned for the session
    /// (`wide_sets[i]`, with no trailing zero word), by term (`wide_of`).
    wide_sets: Vec<Box<[u64]>>,
    wide_index: FxHashMap<Box<[u64]>, u32>,
    wide_of: FxHashMap<u32, u32>,
    /// Trimmed environments by environment and support ([`Vk::trim_node`]), direct-mapped.
    trim_cache: Slots<(u32, u64, u32), TRIM_CACHE>,
    /// Same-head applications whose arguments were found different (lazy delta), which Lean's kernel
    /// never compares again in a check (`m_failure`).
    deq_fail: MemoMap<(u32, u32), ()>,
    /// One value of each binder's and `let`'s term, by the term's hash ([`Vk::key`]).
    keys: HashTable<(u64, V)>,
    /// The session's metadata that holds syntax, each with the first met of its content ([`Vk::metadata`]).
    syntax_data: Vec<(MDataId, MDataId)>,
    /// The hashes of the values' terms ([`Vk::hash_of`]), of height 0 where not asked for, and those of written
    /// terms but for their variables.
    hashes: Vec<hash::Hash>,
    linears: hash::Linears,
    /// Where theorem values left out of the store come from, and those loaded into the
    /// overlay this session (spec 014 FR12).
    theorem_values: Option<crate::TheoremSource>,
    loaded: FxHashMap<NameId, ExprId>,
    const_ty: FxHashMap<(NameId, LevelsId), V>,
    delta: FxHashMap<(NameId, LevelsId), V>,
    rules: FxHashMap<(NameId, u32, LevelsId), V>,
    /// The inductive type of the major premise of a recursor of more than [`RECURSOR_SCAN`]
    /// binders before it, by the recursor's name ([`Vk::major_induct`]).
    rec_majors: FxHashMap<NameId, Option<NameId>>,
    /// The position of a constructor's rule among those of a recursor of more than
    /// [`RECURSOR_SCAN`] rules ([`Vk::rule_index`]).
    rec_rules: FxHashMap<(NameId, NameId), Option<u32>>,
    sub_level: FxHashMap<(u32, LevelId), LevelId>,
    sub_levels: FxHashMap<(u32, LevelsId), LevelsId>,
    level_eq: FxHashMap<(LevelId, LevelId), bool>,
    // The declaration being checked.
    /// Its universe parameters as `Param` levels.
    uparams: LevelsId,
    uparam_names: Vec<NameId>,
    /// Answering a query (spec 014 FR29, [`Worker::query`]): universe parameters no declaration
    /// declares are accepted (`Kernel.check`'s `check_ignore_undefined_universes`).
    query: bool,
    /// Whether the session served a check or a query (spec 014 FR85): it serves one
    /// ([`Vk::begin_session`]).
    used: bool,
    /// A query's read-back state while it runs ([`Vk::answer`]), for the terms of its exceptions.
    query_rb: Option<terms::ReadBack>,
    /// Whether rejections carry Lean's exceptions (spec 014 FR31): in a query, and in an inductive
    /// block's checks ([`block::BlockTc`]), whose binders' names are kept for them.
    exceptions: bool,
    /// Every binder opens a local ([`Vk::open_binder_var`]): the check that builds an exception again.
    holes_off: bool,
    /// A binder was checked under the placeholder since [`Vk::check_constant`] started.
    holed: bool,
    /// The locals of a query that have no type ([`Vk::stranger`]).
    strangers: Vec<(V, Stranger)>,
    /// Bumped when a check depends on the universe parameters in scope.
    scoped: u64,
    /// The levels [`Vk::check_level`] found to name only universe parameters of the list it
    /// was given (its pairs `(uparams, level)`, direct-mapped): a declaration's checks meet the
    /// same levels again and again.
    level_ok: Slots<(u32, u32), LEVEL_OK>,
    /// Lean's `eager_reduce` mode (an argument `eagerReduce _ _` is being checked).
    eager: bool,
    debug_unfolds: u64,
    /// Under Lean's `diagnostics`, the definitions unfolded, by constant (spec 014 FR15):
    /// `Some` while counting ([`Worker::count_unfolds`]).
    diag_unfolds: Option<FxHashMap<NameId, u64>>,
    /// Unfoldings by constant (`SLEAN_DEBUG=unfold`), printed after each declaration.
    debug_unfold_counts: FxHashMap<NameId, u64>,
    /// Counters for `SLEAN_LOG=nbe-stats`.
    pub(crate) stats: Stats,
    /// Diagnostics (`SLEAN_DEBUG=unfold`): the values being brought to whnf, and the
    /// operations in progress.
    debug: bool,
    debug_stack: Vec<V>,
    debug_ctx: Vec<&'static str>,
    debug_pairs: Vec<(V, V)>,
    // Well-known values.
    w: WellKnown,
    /// The lowest stack address a recursion may reach ([`Vk::set_stack_room`]; 0: no bound).
    stack_floor: usize,
    /// Counted steps left before the next poll, the steps from the last one to it, the steps counted
    /// at the polls so far, and what bounds the check ([`Vk::set_limits`]).
    poll_left: u32,
    poll_interval: u32,
    steps: u64,
    limits: Limits,
    /// The session about to start keeps the overlay's universe levels and their caches.
    keep_levels: bool,
    /// The run's heavy-declaration gate and this worker's claim on it (spec 014 FR28).
    heavy: Option<Box<heavy::Claim>>,
    /// The ticket and bytes of the declaration whose check the gate deferred.
    heavy_deferred: Option<(u64, usize)>,
}

/// Values the checker refers to.
struct WellKnown {
    nat: V,
    nat_zero: V,
    nat_succ: V,
    string: V,
    bool_true: V,
    bool_false: V,
    /// A placeholder for arguments nothing reads.
    dummy: V,
    sort0: V,
    sort1: V,
}

/// A check's decline past its step budget ([`Worker::set_limits`]), which Lean's kernel reports as a
/// deterministic timeout where its heartbeats run out (spec 014 FR31, spec 001 DEC-6).
pub const OUT_OF_STEPS: &str = "step budget exhausted";
/// A cancelled check's decline ([`Worker::set_limits`]).
pub const CANCELLED: &str = "cancelled";
/// A check's decline in a process past its memory limit ([`Worker::set_limits`]), which Lean's
/// kernel reports as `excessiveMemory` (spec 014 FR31).
pub const OUT_OF_MEMORY: &str = "out of memory";
/// A check's decline at its stack room ([`Worker::set_stack_room`]), which Lean's kernel reports
/// as `deepRecursion` where its stack runs out.
pub const OUT_OF_STACK: &str = "deep recursion";
/// The decline of a check that holds more values, arguments, environments or their slots than have
/// numbers ([`Vk::number`], spec 014 FR82), which Lean's kernel, whose terms are pointers, has no
/// limit for: reported as its `excessiveMemory`.
pub const OUT_OF_NUMBERS: &str = "excessive memory";

/// The entries an array a check only adds to may hold ([`Vk::most`]): their numbers are 32 bits,
/// and the last of those are no entry's ([`V::NONE`], [`NO_UNFOLD`], an empty cache slot's).
const MOST: u32 = u32::MAX - 2;

/// The decline [`OUT_OF_NUMBERS`], out of the way of the code that makes a number.
#[cold]
#[inline(never)]
fn out_of_numbers<T>() -> R<T> {
    decline(OUT_OF_NUMBERS)
}

/// The bytes of a long copy that count as a step towards the next poll (about what a step's values
/// take).
const STEP_BYTES: usize = 256;

/// The number of entry `at` of an array of at most `most`; the process ends from there on.
#[inline(always)]
fn number_below(at: usize, most: u32) -> u32 {
    slean_term::number(at, most).expect("a check holds more than 32 bits can number")
}

/// The large allocations of a worker ([`Vk`]): its value, spine and environment arenas, their
/// indexes and its direct-mapped caches, handed from one worker to the next
/// ([`Vk::into_buffers`], [`Vk::with_buffers`]) where workers are made per declaration.
pub struct Buffers {
    /// The store ([`Frozen::id`]) whose terms and constants `support_cache`, `linears`, `names` and
    /// `verified` are about (0: none).
    store: u64,
    /// The buffers of the worker's block checker ([`Worker::blk`]), once it had one.
    block: Option<Box<Buffers>>,
    /// The size the value and environment indexes go back to between sessions.
    keep: usize,
    /// The values a session holds before the next one starts ([`session_values_for`]).
    session: usize,
    vals: arena::Values,
    memo: arena::Memos,
    spine: Vec<V>,
    big_index: HashTable<u32>,
    val_index: IdTable,
    envs: arena::Envs,
    frame_vals: arena::FrameVals,
    env_index: IdTable,
    eval_open: Slots<(u32, u32, u32, u32), { eval::EVAL_OPEN }>,
    eval_closed: Slots<(u32, u32, u32), { eval::EVAL_CLOSED }>,
    inst_cache: Slots<(u32, u32, u32), { eval::INST_CACHE }>,
    support_cache: Slots<(u32, u64), SUPPORT_CACHE>,
    level_ok: Slots<(u32, u32), LEVEL_OK>,
    trim_cache: Slots<(u32, u64, u32), TRIM_CACHE>,
    linears: hash::Linears,
    /// The memo maps, emptied by the next session rather than made again for each worker (spec
    /// 014 FR60).
    memos: MemoMaps,
    /// The kernel's own names, when the store has them all.
    names: Option<Names>,
    /// The native operations' verdicts kept from one check to the next (spec 014 FR63).
    verified: Option<prelude::Verified>,
}

/// A worker's memo maps ([`Buffers::memos`]).
struct MemoMaps {
    eval: MemoMap<MemoKey, V>,
    deq: MemoMap<(u32, u32), u32>,
    deq_fail: MemoMap<(u32, u32), ()>,
    cheap_core: MemoMap<u32, (V, u32)>,
}

impl MemoMaps {
    fn new() -> MemoMaps {
        MemoMaps {
            eval: MemoMap::with_capacity(1 << 10),
            deq: MemoMap::unbounded(1 << 10),
            deq_fail: MemoMap::unbounded(1 << 8),
            cheap_core: MemoMap::with_capacity(1 << 8),
        }
    }
}

impl Default for Buffers {
    fn default() -> Self {
        Buffers::new()
    }
}

impl Buffers {
    /// Fresh buffers for a lone worker.
    pub fn new() -> Buffers {
        Buffers::for_workers(1)
    }

    /// Fresh buffers for one of `workers` workers checking together: its sessions and indexes
    /// sized to its share of [`SESSION_BUDGET`] ([`session_values_for`], spec 014 FR17).
    pub fn for_workers(workers: usize) -> Buffers {
        Buffers::for_workers_within(workers, None)
    }

    /// [`Buffers::for_workers`] with the workers keeping `budget` values together, when given
    /// ([`crate::CheckOptions::session_budget`]).
    pub fn for_workers_within(workers: usize, budget: Option<usize>) -> Buffers {
        let session = match budget {
            None => session_values_for(workers),
            Some(b) => session_values_within(workers, b, MIN_BUDGETED_SESSION_VALUES),
        };
        // Room for a session up front (its tables grow from there): room for 2^20 values, which a
        // worker's first session end gave back past four sessions' (`give_back`), was memory
        // made only to be freed.
        Buffers {
            store: 0,
            block: None,
            keep: session,
            session,
            vals: arena::Values::with_capacity(session),
            memo: arena::Memos::with_capacity(session),
            spine: Vec::with_capacity(session),
            big_index: HashTable::with_capacity(1 << 16),
            val_index: IdTable::with_capacity(session),
            envs: arena::Envs::with_capacity(session / 2),
            frame_vals: arena::FrameVals::with_capacity(session),
            env_index: IdTable::with_capacity(session),
            eval_open: Slots::new((u32::MAX, 0, 0, 0)),
            eval_closed: Slots::new((u32::MAX, 0, 0)),
            inst_cache: Slots::new((u32::MAX, 0, 0)),
            support_cache: Slots::new((u32::MAX, 0)),
            level_ok: Slots::new((u32::MAX, u32::MAX)),
            trim_cache: Slots::new((u32::MAX, 0, 0)),
            linears: hash::Linears::new(),
            memos: MemoMaps::new(),
            names: None,
            verified: None,
        }
    }

    /// Buffers for workers made per declaration (the kernel on `addDecl`, spec 014 FR15): small
    /// indexes, kept small between sessions, so that starting a session for a small declaration
    /// clears kilobytes rather than megabytes; a large check grows them as it needs. (Not built
    /// from [`Buffers::new`]: its arrays, megabytes each, were made and dropped for every one.)
    pub fn small() -> Buffers {
        Buffers {
            store: 0,
            block: None,
            keep: SMALL_VALUES,
            session: session_values(),
            vals: arena::Values::with_capacity(SMALL_VALUES),
            memo: arena::Memos::with_capacity(SMALL_VALUES),
            spine: Vec::with_capacity(SMALL_VALUES),
            big_index: HashTable::with_capacity(1 << 8),
            val_index: IdTable::with_capacity(SMALL_VALUES),
            envs: arena::Envs::with_capacity(SMALL_VALUES / 2),
            frame_vals: arena::FrameVals::with_capacity(SMALL_VALUES),
            env_index: IdTable::with_capacity(SMALL_VALUES / 2),
            eval_open: Slots::new((u32::MAX, 0, 0, 0)),
            eval_closed: Slots::new((u32::MAX, 0, 0)),
            inst_cache: Slots::new((u32::MAX, 0, 0)),
            support_cache: Slots::new((u32::MAX, 0)),
            level_ok: Slots::new((u32::MAX, u32::MAX)),
            trim_cache: Slots::new((u32::MAX, 0, 0)),
            linears: hash::Linears::new(),
            memos: MemoMaps::new(),
            names: None,
            verified: None,
        }
    }

    /// Gives back what a check grew these buffers to past [`Buffers::small`]'s sizes (spec 014
    /// FR15): a worker made per declaration hands its buffers to the next, and one large check's
    /// arrays (hundreds of megabytes) were otherwise kept by its thread for every check after it.
    /// Their contents go: the next worker's session starts by clearing them.
    pub fn trim(&mut self) {
        fn trim_vec<T>(v: &mut Vec<T>, n: usize) {
            if v.capacity() > 4 * n {
                *v = Vec::with_capacity(n);
            }
        }
        self.vals.shrink_past(SMALL_VALUES, true);
        self.memo.shrink_past(SMALL_VALUES, true);
        trim_vec(&mut self.spine, SMALL_VALUES);
        self.envs.shrink_past(SMALL_VALUES / 2, true);
        self.frame_vals.shrink_past(SMALL_VALUES, true);
        if self.big_index.capacity() > 1 << 10 {
            self.big_index = HashTable::with_capacity(1 << 8);
        }
        self.val_index.shrink_to(self.keep);
        self.env_index.shrink_to(self.keep / 2);
        if let Some(b) = &mut self.block {
            b.trim();
        }
    }
}

/// The values [`Buffers::small`] has room for.
const SMALL_VALUES: usize = 1 << 12;

impl<'a, const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader>
    Vk<'a, OVERLAY, FLAT, L>
{
    /// A worker for the declarations of `env`, whose terms are in `base`.
    #[cfg(test)]
    pub fn new(base: &'a Frozen, env: &'a Env) -> Vk<'a, OVERLAY, FLAT, L> {
        Self::with_buffers(base, env, Buffers::new())
    }

    /// [`Vk::new`] over the buffers of an earlier worker ([`Vk::into_buffers`]): their memory is
    /// already the process's, so a worker for one declaration does not fault in megabytes of
    /// fresh pages (spec 014 FR15).
    pub fn with_buffers(
        base: &'a Frozen,
        env: &'a Env,
        mut b: Buffers,
    ) -> Vk<'a, OVERLAY, FLAT, L> {
        if b.store != 0 && b.store != base.id() {
            // Another store's terms have these ids.
            b.support_cache.clear_all();
            b.linears.clear();
            b.names = None;
            b.verified = None;
        }
        let mut st = base.local();
        let names = b.names.unwrap_or_else(|| Names::new(&mut st));
        let exprs = base.expr_table();
        let flat = if FLAT {
            exprs
                .flat()
                .expect("a flat worker's store has its expressions in one block")
        } else {
            FlatExprTable::none()
        };
        let mut vk = Vk {
            base,
            exprs,
            flat,
            st,
            env,
            decl_cache: std::cell::OnceCell::new(),
            decl_lookups: std::cell::Cell::new(0),
            limit: u32::MAX,
            block_types: u32::MAX,
            names,
            vals: b.vals,
            memo: b.memo,
            spine: b.spine,
            big_nats: Vec::new(),
            big_bytes: 0,
            big_hashes: Vec::new(),
            big_index: b.big_index,
            val_index: b.val_index,
            envs: b.envs,
            frame_vals: b.frame_vals,
            collapsed: FxHashMap::default(),
            env_index: b.env_index,
            sub_index: FxHashMap::default(),
            sub_args: Vec::new(),
            lparams: FxHashMap::default(),
            lctx: locals::Locals::default(),
            budget: u64::MAX,
            budget_hit: false,
            eval_memo: b.memos.eval,
            eval_open: b.eval_open,
            eval_closed: b.eval_closed,
            inst_cache: b.inst_cache,
            #[cfg(test)]
            most: MOST,
            keep: b.keep,
            session: b.session,
            deq_memo: b.memos.deq,
            eta_equal: Default::default(),
            support_memo: FxHashMap::default(),
            support_local: FxHashMap::default(),
            wide_sets: Vec::new(),
            wide_index: FxHashMap::default(),
            wide_of: FxHashMap::default(),
            support_cache: b.support_cache,
            trim_cache: b.trim_cache,
            deq_fail: b.memos.deq_fail,
            hashes: Vec::new(),
            linears: b.linears,
            keys: HashTable::new(),
            syntax_data: Vec::new(),
            theorem_values: None,
            loaded: FxHashMap::default(),
            const_ty: FxHashMap::default(),
            delta: FxHashMap::default(),
            rules: FxHashMap::default(),
            rec_majors: FxHashMap::default(),
            rec_rules: FxHashMap::default(),
            sub_level: FxHashMap::default(),
            sub_levels: FxHashMap::default(),
            level_eq: FxHashMap::default(),
            uparams: LevelsId::EMPTY,
            uparam_names: Vec::new(),
            query: false,
            used: false,
            query_rb: None,
            exceptions: false,
            holes_off: false,
            holed: false,
            strangers: Vec::new(),
            block_defs: smallvec::SmallVec::new(),
            safety: DefinitionSafety::Safe,
            mode_uses: 0,
            scoped: 0,
            level_ok: b.level_ok,
            eager: false,
            debug_unfolds: 0,
            diag_unfolds: None,
            debug_unfold_counts: FxHashMap::default(),
            stats: Stats::default(),
            debug: slean_base::debug("unfold"),
            debug_stack: Vec::new(),
            debug_ctx: Vec::new(),
            debug_pairs: Vec::new(),
            w: WellKnown {
                nat: V::NONE,
                nat_zero: V::NONE,
                nat_succ: V::NONE,
                string: V::NONE,
                bool_true: V::NONE,
                bool_false: V::NONE,
                dummy: V::NONE,
                sort0: V::NONE,
                sort1: V::NONE,
            },
            stack_floor: 0,
            loading: None,
            loaded_consts: FxHashMap::default(),
            related_done: Default::default(),
            own_consts: FxHashMap::default(),
            own_taken: SmallVec::new(),
            builtins: None,
            verified: b.verified,
            verified_first: false,
            #[cfg(test)]
            trusted: false,
            #[cfg(test)]
            first_rejects: false,
            epoch: 0,
            session_key: 0,
            missed: std::cell::Cell::new(false),
            missed_names: std::cell::RefCell::new(Vec::new()),
            poll_left: Limits::default().poll_every,
            poll_interval: Limits::default().poll_every,
            steps: 0,
            limits: Limits::default(),
            keep_levels: false,
            heavy: None,
            heavy_deferred: None,
            cheap_core: b.memos.cheap_core,
            cheap_left: false,
            k_refused: false,
            turn: 0,
            asked_vals: 0,
            asked: Vec::new(),
        };
        vk.start_session();
        vk.set_stack_room(4 << 20);
        vk
    }

    /// Drops every value and memo.
    pub fn reset_session(&mut self) {
        stat!(self.sessions);
        self.epoch += 1;
        // A session's terms go; its universe levels (and their substitution caches) are mostly
        // the next session's, and stay until the overlay holds a session's count of them (its
        // values'). An overlay a session grew past four normal sessions' terms gives its room
        // back (spec 014 FR17).
        let values = self.session;
        if self.st.num_local_exprs() > 4 * values {
            self.st.clear_and_shrink(values);
        } else if self.st.num_local_levels() < values {
            self.st.clear_terms();
            self.keep_levels = true;
        } else {
            self.st.clear();
        }
        self.names = Names::new(&mut self.st);
        if L::LOADS || OVERLAY {
            // Loaded constants' and own constants' terms were overlay terms.
            self.loaded_consts.clear();
            self.related_done.clear();
            self.own_consts.clear();
        }
        self.start_session();
        self.heavy_release();
    }

    /// Drops every value and memo of the check under way, keeping the overlay's terms: an
    /// inductive block's, which the constants it replaces for its nested occurrences must not be
    /// cached across (spec 014 FR9), and a definition's whose value Lean checks with another
    /// `type_checker` than its type.
    pub(super) fn forget_values(&mut self) {
        stat!(self.sessions);
        self.epoch += 1;
        self.start_session();
        self.used = true;
    }

    /// The session a declaration's check or a query runs in: an empty one (spec 014 FR85). Lean's
    /// kernel makes a `type_checker`, its caches empty, for each, and what a check has reduced or
    /// found equal decides comparisons after it (`whnf_core`'s cache answers with `cheap_proj` too,
    /// a pair found equal under `eagerReduce` stays equal): kept for another declaration, it would
    /// make that one's verdict depend on what its thread checked before.
    pub(crate) fn begin_session(&mut self) {
        if self.used {
            self.reset_session();
        }
        self.verify_builtins_first();
        self.used = true;
    }

    /// Starts a question of an inductive block's checker from nothing (spec 014 FR85): Lean's
    /// `add_inductive_fn` makes a `type_checker` for each (`tc()`, inductive.cpp, v4.36.0, line 202).
    /// The block's values stay, as its terms do in Lean, and what was found about them goes.
    pub(super) fn forget_answers(&mut self) {
        // A value's key is its term's, no answer.
        let forget = |m: &mut Memo| {
            *m = Memo {
                key: m.key,
                ..Memo::EMPTY
            };
        };
        for v in std::mem::take(&mut self.asked) {
            forget(self.memo.memo_mut(V::of_field(v)));
        }
        if let Some(made) = self.memo.get_mut(self.asked_vals as usize..) {
            made.iter_mut().for_each(forget);
        }
        self.asked_vals = self.vals.len() as u32;
        self.deq_memo.reset(self.keep / 2);
        self.eta_equal.clear();
        self.deq_fail.reset(self.keep / 4);
        self.cheap_core.reset(self.keep / 4);
    }

    fn start_session(&mut self) {
        self.used = false;
        self.turn = 0;
        self.cheap_left = false;
        self.k_refused = false;
        self.asked_vals = 0;
        self.asked.clear();
        self.session_key = SESSIONS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let keep_levels = std::mem::take(&mut self.keep_levels);
        // An exception's terms are read back by value and local ids, which are handed out again.
        if let Some(rb) = self.query_rb.as_mut() {
            rb.forget();
        }
        self.builtins = None;
        self.vals.clear();
        self.memo.clear();
        self.spine.clear();
        self.big_nats.clear();
        self.big_bytes = 0;
        self.big_hashes.clear();
        self.big_index.clear();
        self.envs.clear();
        self.frame_vals.clear();
        self.collapsed.clear();
        if !keep_levels {
            self.sub_index.clear();
            self.sub_args.clear();
        }
        // By the constant's name, and another session's constant of the name may have others.
        self.lparams.clear();
        self.lctx.restart();
        self.budget = u64::MAX;
        self.budget_hit = false;
        self.eval_open.clear();
        self.eval_closed.clear();
        self.inst_cache.clear();
        self.deq_fail.reset(self.keep / 4);
        self.hashes.clear();
        self.linears.forget();
        self.keys.clear();
        self.syntax_data.clear();
        self.cheap_core.reset(self.keep / 4);
        self.loaded.clear();
        // The overlay's ids are handed out again from the first.
        self.support_local.clear();
        self.wide_sets.clear();
        self.wide_index.clear();
        self.wide_of.clear();
        self.support_cache.clear();
        // Tables grown by a large session go back to the size of a normal one: a probe
        // into a sparse table of many megabytes misses the caches however few its entries.
        let keep = self.keep;
        self.val_index.reset(keep);
        self.env_index.reset(keep);
        self.eval_memo.reset(keep / 2);
        self.deq_memo.reset(keep / 2);
        self.eta_equal.clear();
        self.trim_cache.clear();
        self.const_ty.clear();
        self.delta.clear();
        self.rules.clear();
        self.rec_majors.clear();
        self.rec_rules.clear();
        if !keep_levels {
            self.sub_level.clear();
            // The levels' ids are handed out again.
            self.level_ok.clear();
            self.sub_levels.clear();
            self.level_eq.clear();
        }
        self.give_back(keep_levels);
        self.envs.push(EnvNode {
            head: V::NONE,
            tail: EnvId::EMPTY,
            len: 0,
            base: EnvId::EMPTY,
            run: [V::NONE; ENV_RUN - 1],
            depth: 0,
            open: false,
            frame: false,
            sparse: false,
        });
        if !keep_levels {
            self.sub_args.push((SmallVec::new(), SmallVec::new()));
        }
        let n = self.names.clone();
        self.w.nat = self.mk_const(n.nat, LevelsId::EMPTY);
        self.w.nat_zero = self.mk_const(n.nat_zero, LevelsId::EMPTY);
        self.w.nat_succ = self.mk_const(n.nat_succ, LevelsId::EMPTY);
        self.w.string = self.mk_const(n.string, LevelsId::EMPTY);
        self.w.bool_true = self.mk_const(n.bool_true, LevelsId::EMPTY);
        self.w.bool_false = self.mk_const(n.bool_false, LevelsId::EMPTY);
        // A placeholder no declaration can be: the anonymous name, which the checkers refuse to
        // declare, never resolves, never reduces and is defeq only to itself (spec 014 FR20).
        self.w.dummy = self.mk_const(NameId::ANONYMOUS, LevelsId::EMPTY);
        self.w.sort0 = self.mk_sort(LevelId::ZERO);
        let one = self.st.mk_succ(LevelId::ZERO);
        self.w.sort1 = self.mk_sort(one);
    }

    /// Gives back what a session grew past a normal one's size (spec 014 FR17): the arrays and
    /// maps a session clears keep their capacity, so a worker that once checked a heavy
    /// declaration held its memory for the rest of the run (gruszka-verify, FLT at 32 workers:
    /// 75 of slean-kcheck's 101.5 GiB), and the caches kept across sessions (the store terms'
    /// support masks, universe substitutions) grew without
    /// bound. Called once the session's contents are cleared.
    fn give_back(&mut self, keep_levels: bool) {
        fn vec<T>(v: &mut Vec<T>, n: usize) {
            if v.capacity() > 4 * n {
                v.shrink_to(n);
            }
        }
        fn map<K: Eq + std::hash::Hash, T>(m: &mut FxHashMap<K, T>, n: usize) {
            if m.capacity() > 4 * n {
                m.shrink_to(n);
            }
        }
        let values = self.session;
        self.vals.shrink_past(values, false);
        self.memo.shrink_past(values, false);
        vec(&mut self.spine, values);
        self.frame_vals.shrink_past(values, false);
        self.envs.shrink_past(values / 2, false);
        vec(&mut self.big_nats, 1 << 10);
        vec(&mut self.big_hashes, 1 << 10);
        vec(&mut self.hashes, values);
        self.lctx.shrink(1 << 10);
        if self.big_index.capacity() > 1 << 18 {
            self.big_index = HashTable::with_capacity(1 << 16);
        }
        let entries = self.session / 4;
        map(&mut self.collapsed, entries);
        map(&mut self.const_ty, entries);
        map(&mut self.delta, entries);
        map(&mut self.rules, entries);
        map(&mut self.rec_majors, entries);
        map(&mut self.rec_rules, entries);
        map(&mut self.loaded, entries);
        map(&mut self.support_local, entries);
        map(&mut self.wide_index, entries);
        map(&mut self.wide_of, entries);
        vec(&mut self.wide_sets, entries);
        map(&mut self.loaded_consts, entries);
        map(&mut self.own_consts, entries);
        if self.related_done.capacity() > 4 * entries {
            self.related_done.shrink_to(entries);
        }
        // Kept across sessions: dropped past a session's count of entries (its values'), as an
        // evaluation recomputes them. With 2^20 entries each, the masks and the universe caches
        // held 0.45 GB of the arena Mathlib export's peak at -j 64 (Dec 20), for no less time.
        if self.support_memo.len() > values {
            self.support_memo = FxHashMap::default();
        }
        if self.sub_level.len() + self.sub_levels.len() + self.level_eq.len() > values {
            self.sub_level = FxHashMap::default();
            self.sub_levels = FxHashMap::default();
            self.level_eq = FxHashMap::default();
        }
        if !keep_levels {
            map(&mut self.sub_index, entries);
            map(&mut self.lparams, entries);
            vec(&mut self.sub_args, entries);
        }
    }

    /// The worker's large allocations, for the next worker ([`Vk::with_buffers`]).
    pub fn into_buffers(self) -> Buffers {
        Buffers {
            store: self.base.id(),
            block: None,
            vals: self.vals,
            memo: self.memo,
            spine: self.spine,
            big_index: self.big_index,
            val_index: self.val_index,
            envs: self.envs,
            frame_vals: self.frame_vals,
            env_index: self.env_index,
            eval_open: self.eval_open,
            eval_closed: self.eval_closed,
            inst_cache: self.inst_cache,
            keep: self.keep,
            session: self.session,
            support_cache: self.support_cache,
            level_ok: self.level_ok,
            linears: self.linears,
            trim_cache: self.trim_cache,
            memos: MemoMaps {
                eval: self.eval_memo,
                deq: self.deq_memo,
                deq_fail: self.deq_fail,
                cheap_core: self.cheap_core,
            },
            names: self.names.in_base().then_some(self.names),
            verified: self.verified,
        }
    }

    /// Whether the session holds enough values to start a new one.
    pub fn session_full(&self) -> bool {
        let limit = self.session;
        self.vals.len() > limit || self.st.num_local_exprs() > limit
    }

    /// About the heap bytes the worker holds, from the capacities, by kind: its values (with
    /// their memo, spines and index), environments (with their frames and index), overlay
    /// terms and caches (`SLEAN_LOG=nbe-heavy`, spec 014 FR17).
    pub fn held_bytes(&self) -> [usize; 4] {
        fn vec<T>(v: &Vec<T>) -> usize {
            v.capacity() * std::mem::size_of::<T>()
        }
        fn map<K, T>(m: &FxHashMap<K, T>) -> usize {
            m.capacity() * (std::mem::size_of::<(K, T)>() + 1)
        }
        let values = self.vals.bytes()
            + self.memo.bytes()
            + vec(&self.spine)
            + self.val_index.bytes()
            + vec(&self.big_nats)
            + self.big_bytes
            + vec(&self.big_hashes)
            + self.big_index.capacity() * 4;
        let envs = self.envs.bytes()
            + self.frame_vals.bytes()
            + self.env_index.bytes()
            + map(&self.collapsed);
        let overlay = self.st.local_bytes() + self.lctx.bytes();
        let caches = self.eval_memo.bytes()
            + self.deq_memo.bytes()
            + self.deq_fail.bytes()
            + self.hashes.capacity() * std::mem::size_of::<hash::Hash>()
            + self.linears.bytes()
            + self.cheap_core.bytes()
            + map(&self.sub_index)
            + map(&self.support_memo)
            + map(&self.support_local)
            + map(&self.wide_of)
            + map(&self.const_ty)
            + map(&self.delta)
            + map(&self.rules)
            + map(&self.rec_majors)
            + map(&self.rec_rules);
        [values, envs, overlay, caches]
    }

    /// The kinds of values the session holds most of, with their counts (`SLEAN_LOG=nbe-heavy-kinds`):
    /// a neutral application by its head constant and arity, a projection by its field, other
    /// values by their tag.
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    pub fn value_kinds(&self, top: usize) -> String {
        let mut by: FxHashMap<(u8, u32, u32), usize> = FxHashMap::default();
        for n in self.vals.iter() {
            let key = match n.tag {
                Tag::App => {
                    let h = self.vals[n.a as usize];
                    match h.tag {
                        Tag::Const => (0, h.a, n.c),
                        Tag::Proj => (1, h.b, n.c),
                        t => (2 + t as u8, 0, n.c),
                    }
                }
                Tag::Proj => (20, n.a, n.b),
                t => (32 + t as u8, 0, 0),
            };
            *by.entry(key).or_default() += 1;
        }
        let mut v: Vec<_> = by.into_iter().collect();
        v.sort_by_key(|&(k, c)| (std::cmp::Reverse(c), k));
        v.iter()
            .take(top)
            .map(|&((kind, a, b), c)| match kind {
                0 => format!("{} {b} {c}", self.st.name_to_string(NameId(a))),
                1 => format!("(projection {a}) {b} {c}"),
                20 => format!("{}.{b} {c}", self.st.name_to_string(NameId(a))),
                k if k < 20 => format!("({} head) {b} {c}", tag_name(k - 2)),
                k => format!("{} {c}", tag_name(k - 32)),
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    /// The three largest of [`Vk::held_bytes`]'s caches, with their MiB (`SLEAN_LOG=nbe-heavy`).
    pub fn largest_caches(&self) -> String {
        fn map<K, T>(m: &FxHashMap<K, T>) -> usize {
            m.capacity() * (std::mem::size_of::<(K, T)>() + 1)
        }
        let mut all = [
            ("eval", self.eval_memo.bytes()),
            ("def-eq", self.deq_memo.bytes()),
            ("def-eq-fail", self.deq_fail.bytes()),
            ("whnf-core-cheap", self.cheap_core.bytes()),
            ("subst", map(&self.sub_index)),
            ("support", map(&self.support_memo)),
            ("support-local", map(&self.support_local)),
            ("wide", map(&self.wide_of)),
            ("const-type", map(&self.const_ty)),
            ("delta", map(&self.delta)),
            ("rules", map(&self.rules)),
            ("recursors", map(&self.rec_majors) + map(&self.rec_rules)),
        ];
        all.sort_by_key(|&(_, b)| std::cmp::Reverse(b));
        all[..3]
            .iter()
            .map(|(n, b)| format!("{n} {}", b >> 20))
            .collect::<Vec<_>>()
            .join(", ")
    }

    /// The values and overlay terms the worker holds.
    pub fn held(&self) -> (usize, usize) {
        (self.vals.len(), self.st.num_local_exprs())
    }

    /// Bounds the checks that follow.
    pub fn set_limits(&mut self, limits: Limits) {
        self.steps = 0;
        self.limits = limits;
        self.next_poll();
    }

    /// The counted steps a check may take.
    fn step_budget(&self) -> u64 {
        self.limits.steps.unwrap_or(u64::MAX)
    }

    /// Sets the steps to the next poll: `poll_every`, or fewer to stop right past the budget.
    fn next_poll(&mut self) {
        let room = self
            .step_budget()
            .saturating_sub(self.steps)
            .saturating_add(1);
        self.poll_interval = room.min(u64::from(self.limits.poll_every)) as u32;
        self.poll_left = self.poll_interval;
    }

    /// The entries each array of the check may hold.
    #[inline(always)]
    fn most(&self) -> u32 {
        #[cfg(test)]
        return self.most;
        #[cfg(not(test))]
        MOST
    }

    /// The number of entry `at` of an array the check only adds to: a decline from [`Vk::most`] on,
    /// where 32 bits would give it another entry's, and a term another's value (spec 014 FR82).
    #[inline(always)]
    fn number(&self, at: usize) -> R<u32> {
        match slean_term::number(at, self.most()) {
            Some(n) => Ok(n),
            None => out_of_numbers(),
        }
    }

    /// [`Vk::number`] where no error can be returned: the process ends (a check is declined long
    /// before, [`Vk::poll`]).
    #[inline(always)]
    fn number_of(&self, at: usize) -> u32 {
        number_below(at, self.most())
    }

    /// Starts a new [`Vk::turn`].
    fn next_turn(&mut self) {
        self.turn = self.number_of(self.turn as usize + 1);
    }

    /// One counted step: every `poll_every` of them, a poll of the budget and the `stop` callback.
    #[inline(always)]
    pub(super) fn count_step(&mut self) -> R<()> {
        self.poll_left -= 1;
        if self.poll_left == 0 {
            return self.poll();
        }
        Ok(())
    }

    /// Counts a copy of `bytes`: the next poll comes sooner, so that what a check adds between two
    /// is bounded.
    fn copies(&mut self, bytes: usize) {
        let sooner = (bytes / STEP_BYTES).min(self.poll_left as usize - 1) as u32;
        self.poll_left -= sooner;
        self.poll_interval -= sooner;
    }

    #[cold]
    #[inline(never)]
    fn poll(&mut self) -> R<()> {
        self.steps = self.steps.saturating_add(u64::from(self.poll_interval));
        self.next_poll();
        if let Some(why) = self.limits.stop.and_then(|stop| stop()) {
            return decline(why);
        }
        if self.steps > self.step_budget() {
            return decline(OUT_OF_STEPS);
        }
        // With an eighth of an array's numbers left, not at the last of them, where what cannot
        // decline ends the process ([`Vk::number_of`]).
        let held = (self.vals.len().max(self.spine.len()))
            .max(self.envs.len())
            .max(self.frame_vals.len());
        if held > (self.most() - self.most() / 8) as usize {
            return out_of_numbers();
        }
        // A worker of under 2^18 values (its session's, when more), environment nodes and overlay
        // terms, and of big numbers of under [`heavy::HEAVY_STEP`] bytes, holds well under its
        // heavy threshold ([`heavy::heavy_from`]).
        if self.heavy.is_some()
            && ((self.vals.len() | self.envs.len() | self.st.num_local_exprs())
                >= self.session.max(1 << 18)
                || self.big_bytes >= heavy::HEAVY_STEP)
        {
            self.heavy_poll()?;
        }
        Ok(())
    }

    /// spec 014 FR28: registers this worker's growth past its heavy threshold
    /// ([`heavy::heavy_from`] of its session) with the run's
    /// gate, in steps of [`heavy::HEAVY_STEP`]; declines, deferring the declaration, when the
    /// run's heavy workers then hold more than its budget and this declaration is not the
    /// oldest of theirs.
    #[cold]
    #[inline(never)]
    fn heavy_poll(&mut self) -> R<()> {
        let held: usize = self.held_bytes().iter().sum();
        let from = heavy::heavy_from(self.session);
        let Some(claim) = self.heavy.as_deref_mut() else {
            return Ok(());
        };
        if held < from || held < claim.held + heavy::HEAVY_STEP {
            return Ok(());
        }
        let more = held - claim.held;
        // Registered at once: the worker holds those bytes already.
        claim.held = held;
        if claim.gate.grow(&mut claim.ticket, more) {
            return Ok(());
        }
        // Past the budget: this check stops, its session gives its bytes back, and the
        // declaration is checked again when there is room for them (`Worker::check`'s caller).
        let (used, n) = claim.gate.held();
        slean_base::logln!(
            "nbe-heavy",
            "nbe-heavy: a worker holding {} MiB defers its declaration ({} of {} MiB, {n} heavy declarations)",
            held >> 20,
            used >> 20,
            claim.gate.budget() >> 20
        );
        self.heavy_deferred = Some((claim.ticket, held));
        decline("deferred: the run's heavy declarations hold its memory budget")
    }

    /// The ticket and bytes of the declaration whose check [`Vk::heavy_poll`] deferred.
    pub(crate) fn take_deferral(&mut self) -> Option<(u64, usize)> {
        self.heavy_deferred.take()
    }

    /// Resumes, for a deferred declaration checked again, the claim of `ticket` whose `bytes`
    /// the gate reserved ([`heavy::HeavyGate::try_reserve`]).
    pub(crate) fn heavy_resume(&mut self, ticket: u64, bytes: usize) {
        self.heavy_release();
        if let Some(claim) = self.heavy.as_deref_mut() {
            claim.ticket = ticket;
            claim.held = bytes;
        }
    }

    /// The run's heavy-declaration gate, if any.
    pub(crate) fn heavy_gate(&self) -> Option<&heavy::HeavyGate> {
        self.heavy.as_deref().map(|c| &*c.gate)
    }

    /// Whether this worker holds room of its run's heavy gate (spec 014 FR28).
    pub(crate) fn holds_heavy(&self) -> bool {
        self.heavy.as_deref().is_some_and(|c| c.ticket != 0)
    }

    /// Gives back what this worker registered with the run's heavy-declaration gate (spec 014
    /// FR28): its session was reset, its room given back.
    #[cold]
    #[inline(never)]
    pub(crate) fn heavy_release(&mut self) {
        if let Some(claim) = self.heavy.as_deref_mut() {
            claim.release();
        }
    }

    /// Makes this worker one of a run whose heavy declarations share `gate` (spec 014 FR28).
    #[cold]
    #[inline(never)]
    pub(crate) fn set_heavy_gate(&mut self, gate: Option<std::sync::Arc<heavy::HeavyGate>>) {
        self.heavy_release();
        self.heavy = gate.map(|gate| {
            Box::new(heavy::Claim {
                gate,
                held: 0,
                ticket: 0,
            })
        });
    }

    /// Declares that the current thread's stack has `bytes` of room left.
    pub fn set_stack_room(&mut self, bytes: usize) {
        let marker = 0u8;
        let base = std::hint::black_box(&marker) as *const u8 as usize;
        self.stack_floor = base.saturating_sub(bytes.saturating_sub(STACK_MARGIN).max(1 << 20));
    }

    #[inline(always)]
    pub(super) fn guard(&self) -> R<()> {
        // The address of a local of the caller's frame (`guard` is inlined) says where the
        // stack is; nothing is written there.
        let marker = 0u8;
        let sp = &marker as *const u8 as usize;
        if sp < self.stack_floor {
            return decline(OUT_OF_STACK);
        }
        Ok(())
    }

    // -------------------------------------------------------------------------------------
    // Terms and constants
    // -------------------------------------------------------------------------------------

    /// The node of term `e`: the store's, or the overlay's for a term decoded into it (a
    /// theorem value left out of the store, spec 014 FR12).
    #[inline(always)]
    fn ex(&self, e: ExprId) -> ExprRef<'a> {
        if OVERLAY && e.0 & LOCAL_BIT != 0 {
            ExprRef::Overlay(*self.st.expr(e))
        } else {
            ExprRef::Store(if FLAT {
                self.flat.get(e)
            } else {
                self.exprs.get(e)
            })
        }
    }

    /// Uses `values` for the theorem values left out of the store.
    pub(crate) fn set_theorem_values(&mut self, values: Option<crate::TheoremSource>) {
        self.theorem_values = values;
    }

    /// The value `v` of theorem `name`, or, when the store left it out (`ExprId::NONE`), its
    /// value loaded into the overlay (once a session).
    pub(crate) fn theorem_value(&mut self, name: NameId, v: ExprId) -> R<ExprId> {
        if v != ExprId::NONE {
            return Ok(v);
        }
        if let Some(&e) = self.loaded.get(&name) {
            return Ok(e);
        }
        let Some(src) = self.theorem_values.clone() else {
            // A theorem a loader returned without its value.
            if L::LOADS && self.loading.is_some() {
                return self.load_value(name);
            }
            return decline("the value of a theorem is not available");
        };
        if !OVERLAY {
            // This checker reads only the store's nodes ([`Vk::ex`]).
            return decline(
                "the value of a theorem outside the store needs a checker that reads overlay terms",
            );
        }
        let e = match src.0.value_in_session(name, &mut self.st, self.session_key) {
            Ok(e) => e,
            Err(m) => return decline(format!("the value of a theorem could not be loaded: {m}")),
        };
        if self.st.expr(e).loose_bvar_range() == u32::MAX {
            return decline(crate::TOO_DEEP);
        }
        self.loaded.insert(name, e);
        Ok(e)
    }

    /// The value `v` of the definition, theorem or opaque constant `name`, or, when its loader
    /// left it out (`ExprId::NONE`, [`crate::EnvLoader::value`]), its value loaded into the
    /// overlay (once a session). A theorem's goes through [`Vk::theorem_value`].
    pub(crate) fn def_value(&mut self, name: NameId, v: ExprId) -> R<ExprId> {
        if v != ExprId::NONE {
            return Ok(v);
        }
        if let Some(&e) = self.loaded.get(&name) {
            return Ok(e);
        }
        self.load_value(name)
    }

    /// [`Vk::def_value`] of a value not loaded yet.
    #[cold]
    #[inline(never)]
    fn load_value(&mut self, name: NameId) -> R<ExprId> {
        let Some(loading) = self.loading.filter(|_| L::LOADS) else {
            return decline("the value of a definition is not available");
        };
        let e = match loading.loader().value(name, &mut self.st) {
            Ok(e) => e,
            Err(m) => {
                return decline(format!(
                    "the value of '{}' could not be loaded: {m}",
                    self.name_str(name)
                ));
            }
        };
        if self.st.expr(e).loose_bvar_range() == u32::MAX {
            return decline(crate::TOO_DEEP);
        }
        self.loaded.insert(name, e);
        Ok(e)
    }

    /// The constant named `n`, if visible.
    #[inline]
    fn decl(&self, n: NameId) -> Option<&'a ConstantInfo> {
        if (L::LOADS || OVERLAY)
            && !self.own_consts.is_empty()
            && let Some(&(c, order)) = self.own_consts.get(&n)
        {
            return (order < self.limit
                || (order == self.block_types && matches!(c, ConstantInfo::Induct(_)))
                || self.block_defs.contains(&n))
            .then_some(c);
        }
        match self.env_entry(n) {
            Some((info, order)) if order < self.limit => Some(info),
            Some((info, order))
                if order == self.block_types && matches!(info, ConstantInfo::Induct(_)) =>
            {
                Some(info)
            }
            // An unsafe or partial definition's block, while its value is checked.
            Some((info, _)) => self.block_defs.contains(&n).then_some(info),
            None if L::LOADS => self.loaded_decl(n),
            None => None,
        }
    }

    /// The environment's constant named `n` and its order, through [`Vk::decl_cache`].
    #[inline(always)]
    #[allow(clippy::indexing_slicing)] // slots are hashes masked to the table's size
    fn env_entry(&self, n: NameId) -> Option<(&'a ConstantInfo, u32)> {
        let slot = (n.0.wrapping_mul(0x9e37_79b9) >> (32 - DECL_CACHE.ilog2())) as usize;
        let cache = self.decl_cache.get();
        if let Some(c) = cache
            && let (name, order, Some(info)) = c[slot].get()
            && name == n.0
        {
            return Some((info, order));
        }
        let env: &'a Env<'a> = self.env;
        let e = env.get(n)?;
        match cache {
            Some(c) => c[slot].set((n.0, e.order, Some(e.info))),
            None => self.count_decl_lookup(),
        }
        Some((e.info, e.order))
    }

    /// Counts a lookup made without [`Vk::decl_cache`], and makes the table past [`DECL_CACHE_FROM`].
    #[inline(never)]
    fn count_decl_lookup(&self) {
        let n = self.decl_lookups.get() + 1;
        self.decl_lookups.set(n);
        if n == DECL_CACHE_FROM {
            let empty = std::cell::Cell::new((0, 0, None));
            let _ = self.decl_cache.set(vec![empty; DECL_CACHE].into());
        }
    }

    /// [`Vk::decl`] of a constant the environment does not hold: the one this session loaded
    /// ([`Vk::ensure_const`]). A name never asked for is a lookup the loader did not answer.
    /// `NameId::ANONYMOUS` is the checker's own dummy placeholder (spec 014 FR20) and never
    /// resolves, so looking it up must not mark the check as having missed a loadable constant.
    fn loaded_decl(&self, n: NameId) -> Option<&'a ConstantInfo> {
        if n == NameId::ANONYMOUS {
            return None;
        }
        match self.loaded_consts.get(&n) {
            Some(c) => *c,
            None => {
                self.missed.set(true);
                self.missed_names.borrow_mut().push(n);
                None
            }
        }
    }

    /// Loads constant `n` ([`Worker::with_loader`]) unless the environment holds it or this
    /// session asked for it already. Compiled out without a loader.
    #[inline(always)]
    fn ensure_const(&mut self, n: NameId) -> R<()> {
        if !L::LOADS || self.loaded_consts.contains_key(&n) || self.related_done.contains(&n) {
            return Ok(());
        }
        self.ensure_slow(n)
    }

    /// Constant `n`, whatever its order: the check's own, the environment's or a loaded one.
    fn decl_any(&self, n: NameId) -> Option<&'a ConstantInfo> {
        if (L::LOADS || OVERLAY)
            && let Some(&(c, _)) = self.own_consts.get(&n)
        {
            return Some(c);
        }
        if let Some((info, _)) = self.env_entry(n) {
            return Some(info);
        }
        if L::LOADS {
            return self.loaded_consts.get(&n).copied().flatten();
        }
        None
    }

    /// The built-ins the environment holds (spec 014 FR20), found once a session.
    #[cold]
    fn find_builtins(&mut self) -> crate::builtins::Builtins {
        let n = self.names.clone();
        let mut names = vec![
            n.nat,
            n.nat_zero,
            n.nat_succ,
            n.bool_,
            n.bool_false,
            n.bool_true,
            n.string,
            n.string_of_list,
            n.string_of_byte_array,
            n.byte_array,
            n.byte_array_mk,
            n.byte_array_is_valid_utf8,
            n.byte_array_is_valid_utf8_intro,
            n.nat_pred,
            n.char_,
            n.char_of_nat,
            n.list,
            n.list_nil,
            n.list_cons,
        ];
        names.extend(crate::builtins::nat_ops(&n));
        let mut found: FxHashMap<NameId, ConstantInfo> = FxHashMap::default();
        for c in names {
            // A constant the loader cannot bring is not a built-in.
            if self.ensure_const(c).is_ok()
                && let Some(ci) = self.decl_any(c)
            {
                found.insert(c, ci.clone());
            }
        }
        let b = crate::builtins::Builtins::of(&self.st, &n, &|c| found.get(&c).cloned());
        // spec 014 FR63: a native operation only once its definition is checked to be Lean's.
        let b = self.verify_builtins(b, &found);
        self.builtins = Some(b);
        b
    }

    /// [`Vk::find_builtins`], once a session.
    #[inline]
    pub(super) fn builtins(&mut self) -> crate::builtins::Builtins {
        match self.builtins {
            Some(b) => b,
            None => self.find_builtins(),
        }
    }

    /// Holds the declarations `1..` of `decls`, decoded into this session's overlay
    /// ([`Worker::check_decoded`]), as the check's own constants, each at its order.
    ///
    /// One whose name the environment has is refused where Lean's `check_name` looks for it
    /// ([`Vk::own_taken`]); until then the name means the environment's constant.
    pub(crate) fn set_own(
        &mut self,
        decls: &[ExportDecl],
        loading: &'a crate::loader::Loading<L>,
    ) -> R<()> {
        self.clear_own();
        for (k, d) in decls.iter().enumerate().skip(1) {
            for c in crate::loader::constants_of(d) {
                let n = c.name();
                // The anonymous name never resolves (spec 014 FR20, [`crate::Env::add`]).
                if n == NameId::ANONYMOUS {
                    continue;
                }
                let held = self.env.get(n).is_some()
                    || match loading.loader().load(n, &mut self.st) {
                        Ok(c) => c.is_some(),
                        Err(m) => {
                            let n = self.name_str(n);
                            return decline(format!("constant '{n}' could not be loaded: {m}"));
                        }
                    };
                if held {
                    self.own_taken.push(n);
                } else {
                    let order = number_below(k, MOST);
                    self.own_consts.insert(n, (loading.hold(c), order));
                }
            }
        }
        Ok(())
    }

    /// Forgets the own constants of the last [`Vk::set_own`].
    pub(crate) fn clear_own(&mut self) {
        self.own_consts.clear();
        self.own_taken.clear();
    }

    /// [`Vk::ensure_const`] of a name this session has not seen: a constant `env` holds brings
    /// the constants its record names (a loader may have stored it alone), any other is loaded.
    #[cold]
    #[inline(never)]
    fn ensure_slow(&mut self, n: NameId) -> R<()> {
        let env: &'a Env<'a> = self.env;
        let held = match self.own_consts.get(&n) {
            Some(&(c, _)) => Some(c),
            None => env.get(n).map(|e| e.info),
        };
        if let Some(c) = held {
            self.related_done.insert(n);
            for m in crate::loader::related(c) {
                self.ensure_const(m)?;
            }
            return Ok(());
        }
        self.load_const(n)
    }

    /// [`Vk::ensure_const`]'s load, with the constants the record names (an inductive's
    /// constructors and block, a constructor's inductive, a recursor's block and its rules'
    /// constructors), which later lookups reach from it.
    #[cold]
    #[inline(never)]
    fn load_const(&mut self, n: NameId) -> R<()> {
        let loading = match self.loading {
            // The anonymous name never resolves (spec 014 FR20, [`crate::Env::add`]).
            Some(l) if n != NameId::ANONYMOUS => Some(l),
            _ => None,
        };
        let Some(loading) = loading else {
            self.loaded_consts.insert(n, None);
            return Ok(());
        };
        let c = match loading.load(n, &mut self.st) {
            Ok(c) => c,
            Err(m) => {
                return decline(format!(
                    "constant '{}' could not be loaded: {m}",
                    self.name_str(n)
                ));
            }
        };
        self.loaded_consts.insert(n, c);
        let Some(c) = c else {
            return Ok(());
        };
        let mut terms: SmallVec<[ExprId; 4]> = SmallVec::new();
        terms.push(c.cval().ty);
        match c {
            ConstantInfo::Defn(d) => terms.push(d.value),
            ConstantInfo::Thm(t) => terms.push(t.value),
            ConstantInfo::Opaque(o) => terms.push(o.value),
            ConstantInfo::Rec(r) => terms.extend(r.rules.iter().map(|x| x.rhs)),
            _ => {}
        }
        for e in terms {
            if e != ExprId::NONE && self.st.expr(e).loose_bvar_range() == u32::MAX {
                return decline(crate::TOO_DEEP);
            }
        }
        for m in crate::loader::related(c) {
            self.ensure_const(m)?;
        }
        Ok(())
    }

    fn name_str(&self, n: NameId) -> String {
        self.st.name_to_string(n)
    }

    // -------------------------------------------------------------------------------------
    // Values
    // -------------------------------------------------------------------------------------

    #[inline(always)]
    fn node(&self, v: V) -> Node {
        self.vals.node(v)
    }

    #[inline(always)]
    fn tag(&self, v: V) -> Tag {
        self.node(v).tag
    }

    #[inline(always)]
    fn open(&self, v: V) -> bool {
        self.node(v).open
    }

    #[inline(always)]
    fn memo(&self, v: V) -> &Memo {
        self.memo.memo(v)
    }

    #[inline(always)]
    fn memo_mut(&mut self, v: V) -> &mut Memo {
        if v.0 < self.asked_vals {
            self.asked.push(v.0);
        }
        self.memo.memo_mut(v)
    }

    /// The unique value with this content.
    #[inline(always)]
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn intern(&mut self, n: Node) -> V {
        stat!(self.interns);
        let h32 = n.hash32();
        let vals = &self.vals;
        match self
            .val_index
            .find_or_vacant(h32, |id| vals[id as usize] == n)
        {
            Ok(id) => V::of_field(id),
            Err(slot) => self.intern_new(n, h32, slot),
        }
    }

    #[inline(never)]
    fn intern_new(&mut self, n: Node, h32: u32, slot: usize) -> V {
        stat!(self.new_values);
        stat!(self.new_by_tag[n.tag as usize]);
        let id = self.number_of(self.vals.len());
        let v = self.vals.push(n);
        debug_assert_eq!(v.0, id);
        self.memo.push(Memo::EMPTY);
        debug_assert_eq!(val_hash32(&n), h32);
        self.val_index.insert_at(slot, h32, v.0);
        v
    }

    fn mk_sort(&mut self, l: LevelId) -> V {
        self.intern(Node::new(Tag::Sort, false, l.0, 0, 0, 0))
    }

    #[inline(always)]
    fn mk_const(&mut self, c: NameId, ls: LevelsId) -> V {
        self.intern(Node::new(Tag::Const, false, c.0, ls.0, 0, 0))
    }

    fn mk_nat_small(&mut self, v: u64) -> V {
        self.intern(Node::new(Tag::Nat, false, v as u32, (v >> 32) as u32, 0, 0))
    }

    fn mk_nat(&mut self, v: &num_bigint::BigUint) -> V {
        let mut digits = v.iter_u64_digits();
        if digits.len() <= 1 {
            return self.mk_nat_small(digits.next().unwrap_or(0));
        }
        let id = self.intern_big(v, |v| v.clone());
        self.intern(Node::new(Tag::NatBig, false, id, 0, 0, 0))
    }

    /// [`Vk::mk_nat`] of an owned number (no copy of a big one).
    fn mk_nat_owned(&mut self, v: num_bigint::BigUint) -> V {
        let mut digits = v.iter_u64_digits();
        if digits.len() <= 1 {
            return self.mk_nat_small(digits.next().unwrap_or(0));
        }
        let h = Self::big_hash(&v);
        let id = match self.find_big(&v, h) {
            Some(i) => i,
            None => self.push_big(v, h),
        };
        self.intern(Node::new(Tag::NatBig, false, id, 0, 0, 0))
    }

    /// The hash of a big number's digits.
    fn big_hash(v: &num_bigint::BigUint) -> u64 {
        const K: u64 = 0xf135_7aea_2e62_a9c5;
        let mut x = 0x2545_f491_4f6c_dd1du64;
        for d in v.iter_u64_digits() {
            x = (x.rotate_left(26) ^ d).wrapping_mul(K);
        }
        x
    }

    /// The index of `v` (of hash `h`, [`Vk::big_hash`]) in the session's big numbers, if it is
    /// there.
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn find_big(&self, v: &num_bigint::BigUint, h: u64) -> Option<u32> {
        let nats = &self.big_nats;
        self.big_index.find(h, |&i| nats[i as usize] == *v).copied()
    }

    /// Adds `v` (of hash `h`, not there yet) to the session's big numbers. Each keeps its hash,
    /// so neither this nor the index's growth hashes a number of thousands of digits again
    /// (5 G instructions of the arena's perf/gf3-matrix-product, 609,961-bit numbers).
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn push_big(&mut self, v: num_bigint::BigUint, h: u64) -> u32 {
        let i = self.number_of(self.big_nats.len());
        self.big_bytes += (v.bits() as usize).div_ceil(8) + 16;
        self.big_nats.push(v);
        self.big_hashes.push(h);
        let hashes = &self.big_hashes;
        self.big_index.insert_unique(h, i, |&j| hashes[j as usize]);
        i
    }

    /// The index of `v` in the session's big numbers, added (made by `make`) if new.
    fn intern_big(
        &mut self,
        v: &num_bigint::BigUint,
        make: impl FnOnce(&num_bigint::BigUint) -> num_bigint::BigUint,
    ) -> u32 {
        let h = Self::big_hash(v);
        match self.find_big(v, h) {
            Some(i) => i,
            None => {
                let owned = make(v);
                self.push_big(owned, h)
            }
        }
    }

    /// The value of a `Tag::NatBig` value.
    #[inline]
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn big(&self, i: u32) -> &num_bigint::BigUint {
        &self.big_nats[i as usize]
    }

    fn mk_str(&mut self, s: StrId) -> V {
        self.intern(Node::new(Tag::Str, false, s.0, 0, 0, 0))
    }

    /// The value of a variable just made: there is one for each.
    fn mk_fvar(&mut self, x: locals::New, open: bool) -> V {
        self.intern(Node::new(Tag::FVar, open, x.number(), 0, 0, 0))
    }

    /// The value of a term with metadata `m` around it, whose value is `x`.
    fn mk_mdata(&mut self, m: MDataId, x: V) -> V {
        let n = self.node(x);
        self.intern(Node::new(Tag::MData, n.open, m.0, 0, x.0, 0).with_binds(n.binds))
    }

    /// `v` without the metadata around it, as Lean's `whnf_core` and `whnf` start.
    #[inline(always)]
    fn bare(&self, mut v: V) -> V {
        loop {
            let n = self.node(v);
            if n.tag != Tag::MData {
                return v;
            }
            v = V::of_field(n.c);
        }
    }

    /// `f a` for a neutral `f` (a constant, free variable, projection or application of one).
    fn mk_app(&mut self, f: V, a: V) -> V {
        self.mk_apps(f, &[a])
    }

    /// `f a₁ … aₙ` for a neutral `f`: one application node with all the arguments of the
    /// spine (an application of an application extends the spine), up to [`SPINE_PART`] of them.
    #[inline]
    fn mk_apps(&mut self, f: V, args: &[V]) -> V {
        if args.is_empty() {
            return f;
        }
        let n = self.node(f);
        let of = if n.tag == Tag::App { n.c as usize } else { 0 };
        if of + args.len() > SPINE_PART as usize {
            return self.mk_long_spine(f, args);
        }
        self.mk_short_spine(f, &n, args)
    }

    /// [`Vk::mk_apps`] of `f` (`n`) to `args`, some, where the application has at most [`SPINE_PART`]
    /// arguments in all.
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn mk_short_spine(&mut self, f: V, n: &Node, args: &[V]) -> V {
        if n.tag != Tag::App {
            return self.mk_spine(f, args);
        }
        // `f`'s arguments then `args`, hashed and compared where they are: the joined spine
        // is copied only for a new value.
        stat!(self.interns);
        let (head, lo, m) = (V::of_field(n.a), n.b as usize, n.c as usize);
        let len = m + args.len();
        // `f` keeps the hash of its own spine in `d`: only `args` are hashed.
        let h32 = spine_hash_from(n.d, args.iter());
        let (vals, spine) = (&self.vals, &self.spine);
        let slot = match self.val_index.find_or_vacant(h32, |id| {
            // An application keeps its spine's hash in `d`.
            let c = vals[id as usize];
            c.tag == Tag::App && c.d == h32 && c.a == head.0 && c.c as usize == len && {
                let s = &spine[c.b as usize..(c.b + c.c) as usize];
                s[..m] == spine[lo..lo + m] && s[m..] == *args
            }
        }) {
            Ok(id) => return V::of_field(id),
            Err(slot) => slot,
        };
        // A new value: the joined spine is copied into the arena once.
        let (mut open, mut binds) = (n.open, n.binds);
        for &a in args {
            let a = self.node(a);
            open |= a.open;
            binds |= a.binds;
        }
        // (Its end has a number, so its start and its length have.)
        self.number_of(self.spine.len() + len);
        let start = self.spine.len() as u32;
        self.spine.extend_from_within(lo..lo + m);
        push_spine(&mut self.spine, args);
        self.intern_new(
            Node::new(Tag::App, open, head.0, start, len as u32, h32).with_binds(binds),
            h32,
            slot,
        )
    }

    /// [`Vk::mk_apps`] past [`SPINE_PART`] arguments (spec 014 FR88): the application of the first
    /// ones, then of each [`SPINE_PART`] more, each naming the one it goes on from. So the forms of a
    /// term that takes one argument after another share their arguments, as Lean's do.
    #[cold]
    #[inline(never)]
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn mk_long_spine(&mut self, f: V, args: &[V]) -> V {
        self.copies(std::mem::size_of_val(args));
        let (mut f, mut args) = (f, args);
        while !args.is_empty() {
            let n = self.node(f);
            let of = if n.tag == Tag::App { n.c } else { 0 };
            let room = SPINE_PART - of % SPINE_PART;
            let (now, later) = args.split_at(args.len().min(room as usize));
            f = if of < SPINE_PART {
                self.mk_short_spine(f, &n, now)
            } else {
                self.mk_part(f, &n, now)
            };
            args = later;
        }
        f
    }

    /// The application `f` (`n`, of [`SPINE_PART`] arguments or more) to `args`, which its last part has
    /// room for, or a new part when that is full.
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn mk_part(&mut self, f: V, n: &Node, args: &[V]) -> V {
        stat!(self.interns);
        // What `f`'s last part holds, unless it is full.
        let (lo, m) = (n.b as usize, (n.c % SPINE_PART) as usize);
        let before = if m == 0 { f } else { self.spine[lo - 1] };
        let len = self.number_of(n.c as usize + args.len());
        let h32 = spine_hash_from(n.d, args.iter());
        let (vals, spine) = (&self.vals, &self.spine);
        let slot = match self.val_index.find_or_vacant(h32, |id| {
            let c = vals[id as usize];
            c.tag == Tag::App && c.d == h32 && c.a == n.a && c.c == len && {
                let s = &spine[c.b as usize..(c.b + own_args(len)) as usize];
                spine[c.b as usize - 1] == before && s[..m] == spine[lo..lo + m] && s[m..] == *args
            }
        }) {
            Ok(id) => return V::of_field(id),
            Err(slot) => slot,
        };
        let (mut open, mut binds) = (n.open, n.binds);
        for &a in args {
            let a = self.node(a);
            open |= a.open;
            binds |= a.binds;
        }
        // (Its end has a number, so its start has.)
        self.number_of(self.spine.len() + 1 + m + args.len());
        self.spine.push(before);
        let start = self.spine.len() as u32;
        self.spine.extend_from_within(lo..lo + m);
        push_spine(&mut self.spine, args);
        self.intern_new(
            Node::new(Tag::App, open, n.a, start, len, h32).with_binds(binds),
            h32,
            slot,
        )
    }

    /// The application of `head` (not an application) to `args` (not empty), hash-consed by
    /// content: the arguments live in the spine arena, and equal spines are one value.
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn mk_spine(&mut self, head: V, args: &[V]) -> V {
        stat!(self.interns);
        let h32 = spine_hash(head, args.iter());
        let (vals, spine) = (&self.vals, &self.spine);
        match self.val_index.find_or_vacant(h32, |id| {
            let n = vals[id as usize];
            n.tag == Tag::App
                && n.d == h32
                && n.a == head.0
                && n.c as usize == args.len()
                && spine[n.b as usize..(n.b + n.c) as usize] == *args
        }) {
            Ok(id) => V::of_field(id),
            Err(slot) => self.mk_spine_new(head, args, h32, slot),
        }
    }

    #[inline(never)]
    fn mk_spine_new(&mut self, head: V, args: &[V], h32: u32, slot: usize) -> V {
        let n = self.node(head);
        let (mut open, mut binds) = (n.open, n.binds);
        for &a in args {
            let a = self.node(a);
            open |= a.open;
            binds |= a.binds;
        }
        // (Its end has a number, so its start and its length have.)
        self.number_of(self.spine.len() + args.len());
        let start = self.spine.len() as u32;
        push_spine(&mut self.spine, args);
        self.intern_new(
            Node::new(Tag::App, open, head.0, start, args.len() as u32, h32).with_binds(binds),
            h32,
            slot,
        )
    }

    /// The head of a neutral value and the number of its arguments.
    #[inline]
    fn head(&self, v: V) -> (V, u32) {
        let n = self.node(v);
        if n.tag == Tag::App {
            (V::of_field(n.a), n.c)
        } else {
            (v, 0)
        }
    }

    /// Argument `i` of an application.
    #[inline]
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn arg(&self, v: V, i: u32) -> V {
        let mut n = self.node(v);
        debug_assert!(n.tag == Tag::App && i < n.c);
        // The part it is in.
        while n.c > SPINE_PART && i < n.c - own_args(n.c) {
            n = self.node(self.spine[n.b as usize - 1]);
        }
        self.spine[(n.b + i % SPINE_PART) as usize]
    }

    /// The arguments the application `v` holds itself, its last ones: all of them, or those past the
    /// ones of the application it goes on from ([`Vk::part_before`]).
    #[inline]
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn last_args(&self, v: V) -> &[V] {
        let n = self.node(v);
        debug_assert!(n.tag == Tag::App);
        &self.spine[n.b as usize..(n.b + own_args(n.c)) as usize]
    }

    /// The application that `v`, one of more than [`SPINE_PART`] arguments, goes on from.
    #[inline]
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn part_before(&self, v: V) -> Option<V> {
        let n = self.node(v);
        (n.tag == Tag::App && n.c > SPINE_PART).then(|| self.spine[n.b as usize - 1])
    }

    /// The arguments of a neutral value (empty for anything but an application).
    #[inline]
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn args(&self, v: V) -> smallvec::SmallVec<[V; 16]> {
        let n = self.node(v);
        if n.tag != Tag::App {
            smallvec::SmallVec::new()
        } else if n.c <= SPINE_PART {
            smallvec::SmallVec::from_slice(&self.spine[n.b as usize..(n.b + n.c) as usize])
        } else {
            self.long_args(n)
        }
    }

    /// [`Vk::args`] of an application (`n`) of more than [`SPINE_PART`] arguments.
    #[cold]
    #[inline(never)]
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn long_args(&self, mut n: Node) -> smallvec::SmallVec<[V; 16]> {
        let mut args = smallvec::SmallVec::from_elem(V::NONE, n.c as usize);
        // Its parts, the last one first.
        loop {
            let (end, own) = (n.c as usize, own_args(n.c) as usize);
            let at = n.b as usize;
            args[end - own..end].copy_from_slice(&self.spine[at..at + own]);
            if end == own {
                return args;
            }
            n = self.node(self.spine[at - 1]);
        }
    }

    /// The constant at the head of a value, with its levels and number of arguments.
    #[inline]
    fn const_head(&self, v: V) -> Option<(NameId, LevelsId, u32)> {
        let (h, k) = self.head(v);
        let n = self.node(h);
        (n.tag == Tag::Const).then_some((NameId(n.a), LevelsId(n.b), k))
    }

    /// Whether `v` is the constant `c` without universe levels.
    fn is_const0(&self, v: V, c: NameId) -> bool {
        let n = self.node(v);
        n.tag == Tag::Const && n.a == c.0 && self.st.levels(LevelsId(n.b)).is_empty()
    }

    // -------------------------------------------------------------------------------------
    // Environments
    // -------------------------------------------------------------------------------------

    #[inline(always)]
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn push(&mut self, env: EnvId, v: V) -> R<EnvId> {
        stat!(self.pushes);
        let h32 = (mix2(u64::from(v.0), u64::from(env.0)) >> 32) as u32;
        let envs = &self.envs;
        match self.env_index.find_or_vacant(h32, |id| {
            let n = &envs[id as usize];
            n.head == v && n.tail == env && !n.frame
        }) {
            Ok(id) => Ok(EnvId::of_field(id)),
            Err(slot) => self.push_new(env, v, h32, slot),
        }
    }

    /// `env` with `vals` pushed in order, the last one in slot 0: the environment [`Vk::push`]
    /// of each one after the other makes, without the frames it makes on the way. A run of nodes
    /// past [`ENV_RUN`] becomes a frame ([`Vk::frame_over_run`]), so binding the 352
    /// lambdas of the `casesOn` of a type of 350 constructors one by one copied its environment
    /// 39 times, each time longer; here the values up to the last such frame go into it at once,
    /// the frame `push` made last (frames are hash-consed by their values), and the others are
    /// pushed onto it as `push` pushed them.
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    pub(super) fn push_all(&mut self, env: EnvId, vals: &[V]) -> R<EnvId> {
        let t = self.envs[env.0 as usize];
        let depth = if t.frame || t.len == 0 {
            0
        } else {
            usize::from(t.depth)
        };
        // `push` makes a frame at the push that would make a run of `ENV_RUN + 1` nodes.
        let run = ENV_RUN + 1;
        let first = run - depth;
        let framed = if vals.len() < first {
            0
        } else {
            first + run * ((vals.len() - first) / run)
        };
        let mut e = env;
        if framed > 0 {
            e = self.frame_over_run(env, &vals[..framed])?;
        }
        for &v in &vals[framed..] {
            e = self.push(e, v)?;
        }
        Ok(e)
    }

    /// The frame that `env`'s run and `vals`, pushed onto it, become, where they end one: each
    /// [`ENV_RUN`]` + 1` values go into the frame under them, copied, while it holds [`FRAME_PART`]
    /// values or fewer itself, then into one of their own over it (spec 014 FR88). So a term under
    /// 100,000 binders holds an environment of as many values once, as Lean holds its variables,
    /// not once for every seven of them.
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas; the run's slots below its depth
    fn frame_over_run(&mut self, env: EnvId, vals: &[V]) -> R<EnvId> {
        let t = self.envs[env.0 as usize];
        // Nearly always one frame takes them all: the new values, the run's and the frame's under it.
        let (run, under) = if t.frame || t.len == 0 {
            (&[][..], env)
        } else {
            (&t.run[..usize::from(t.depth) - 1], t.base)
        };
        let b = self.envs[under.0 as usize];
        if !b.sparse && (t.len - b.len) as usize + vals.len() + b.own() as usize <= FRAME_PART {
            let start = self.frame_vals.len();
            self.frame_vals.extend(vals.iter().rev().copied());
            if !t.frame && t.len > 0 {
                self.frame_vals.push(t.head);
                self.frame_vals.extend(run.iter().copied());
            }
            if b.len > 0 {
                let at = b.head.0 as usize;
                self.frame_vals
                    .extend_from_within(at..at + b.own() as usize);
            }
            let h32 = frame_hash(&self.frame_vals[start..]);
            return self.frame_at_hashed(start, h32, b.tail);
        }
        self.long_frame_over_run(env, vals)
    }

    /// [`Vk::frame_over_run`] where one frame does not hold them all, or the one under them is sparse.
    #[cold]
    #[inline(never)]
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas; the run's slots below its depth
    fn long_frame_over_run(&mut self, env: EnvId, vals: &[V]) -> R<EnvId> {
        self.copies(std::mem::size_of_val(vals));
        let t = self.envs[env.0 as usize];
        // The run's values, the oldest first, and the frame under them.
        let mut new: SmallVec<[V; 64]> = SmallVec::new();
        let mut under = env;
        if !t.frame && t.len > 0 {
            new.extend(t.run[..usize::from(t.depth) - 1].iter().rev().copied());
            new.push(t.head);
            under = t.base;
        }
        new.extend_from_slice(vals);
        let b = self.envs[under.0 as usize];
        // The frame being made: its own values, the oldest first, over `tail`; `made`: it is `under`.
        let mut own: SmallVec<[V; 64]> = SmallVec::new();
        let (mut tail, mut made) = (EnvId::EMPTY, true);
        if b.sparse && b.len as usize + ENV_RUN + 1 > FRAME_PART {
            tail = under;
            made = false;
        } else {
            let mut c = (under, 0);
            let held = if b.sparse { b.len } else { b.own() };
            while own.len() < held as usize
                && let Some((v, next)) = self.env_next(c)
            {
                own.push(v);
                c = next;
            }
            own.reverse();
            if !b.sparse {
                tail = b.tail;
            }
        }
        for run in new.chunks(ENV_RUN + 1) {
            if own.len() + run.len() > FRAME_PART {
                tail = if made {
                    under
                } else {
                    self.mk_frame(&own, tail)?
                };
                own.clear();
            }
            own.extend_from_slice(run);
            made = false;
        }
        let e = self.mk_frame(&own, tail)?;
        debug_assert_eq!(
            self.envs[e.0 as usize].len as usize,
            t.len as usize + vals.len()
        );
        Ok(e)
    }

    #[inline(never)]
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn push_new(&mut self, env: EnvId, v: V, h32: u32, slot: usize) -> R<EnvId> {
        let t = self.envs[env.0 as usize];
        let (base, depth, run) = if t.frame || t.len == 0 {
            (env, 1, [V::NONE; ENV_RUN - 1])
        } else {
            let mut run = [V::NONE; ENV_RUN - 1];
            run[0] = t.head;
            run[1..].copy_from_slice(&t.run[..ENV_RUN - 2]);
            (t.base, t.depth + 1, run)
        };
        if usize::from(depth) > ENV_RUN {
            // A run this long becomes a frame, so lookups stay within a run of one.
            if let Some(&r) = self.collapsed.get(&(v.0, env.0)) {
                return Ok(r);
            }
            let r = self.frame_over_run(env, &[v])?;
            self.collapsed.insert((v.0, env.0), r);
            return Ok(r);
        }
        self.number(self.envs.len())?;
        stat!(self.new_envs);
        let e = self.envs.push(EnvNode {
            head: v,
            tail: env,
            len: self.number(t.len as usize + 1)?,
            base,
            run,
            depth,
            open: t.open || self.open(v),
            frame: false,
            sparse: false,
        });
        debug_assert_eq!(env_hash32(&self.envs[e.0 as usize], &self.frame_vals), h32);
        self.env_index.insert_at(slot, h32, e.0);
        Ok(e)
    }

    /// The frame environment holding `vals` (the oldest, the highest slot, first), then what `tail`
    /// holds, hash-consed by content.
    #[allow(clippy::indexing_slicing)] // `start` is the arena's length
    fn mk_frame(&mut self, vals: &[V], tail: EnvId) -> R<EnvId> {
        let start = self.frame_vals.len();
        self.frame_vals.extend(vals.iter().rev().copied());
        let h32 = frame_hash(&self.frame_vals[start..]);
        self.frame_at_hashed(start, h32, tail)
    }

    /// The frame environment holding the values appended to the frame arena from `start` on, whose
    /// [`frame_hash`] is `h32`, then what `tail` holds: an existing frame with those values (the
    /// appended ones are then dropped), or a new frame over them, where they are.
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn frame_at_hashed(&mut self, start: usize, h32: u32, tail: EnvId) -> R<EnvId> {
        let own = self.frame_vals.len() - start;
        if own == 0 {
            return Ok(tail);
        }
        // (Its end has a number, so its start and its own length have.)
        self.number(self.frame_vals.len())?;
        stat!(self.frames);
        let (mut h32, mut len, mut open) = (h32, own as u32, false);
        let mut run = [V::NONE; ENV_RUN - 1];
        if tail != EnvId::EMPTY {
            let t = self.envs[tail.0 as usize];
            h32 = long_frame_hash(h32, tail);
            len = self.number(own + t.len as usize)?;
            open = t.open;
            // Past two steps of one length from `tail` on, both at once (Myers' skip links).
            let (mut to, mut past) = (tail, own as u32);
            if t.tail != EnvId::EMPTY {
                let (next, d) = t.skip();
                let n = &self.envs[next.0 as usize];
                if n.tail != EnvId::EMPTY && n.skip().1 == d {
                    (to, past) = (n.skip().0, own as u32 + 2 * d);
                }
            }
            (run[0], run[1]) = (V::of_field(to.0), V::of_field(past));
        }
        let (envs, fv) = (&self.envs, &self.frame_vals);
        let slot = match self.env_index.find_or_vacant(h32, |id| {
            let n = &envs[id as usize];
            n.frame
                && !n.sparse
                && n.len == len
                && n.tail == tail
                && fv[n.head.0 as usize..n.head.0 as usize + own] == fv[start..]
        }) {
            Ok(id) => {
                self.frame_vals.truncate(start);
                return Ok(EnvId::of_field(id));
            }
            Err(slot) => slot,
        };
        self.number(self.envs.len())?;
        stat!(self.new_envs);
        open |= self.frame_vals[start..].iter().any(|&v| self.open(v));
        let e = self.envs.push(EnvNode {
            head: V::of_field(start as u32),
            tail,
            len,
            base: EnvId::of_field(own as u32),
            run,
            depth: 0,
            open,
            frame: true,
            sparse: false,
        });
        debug_assert_eq!(env_hash32(&self.envs[e.0 as usize], &self.frame_vals), h32);
        self.env_index.insert_at(slot, h32, e.0);
        Ok(e)
    }

    /// The value in slot `k` (below its length) of sparse frame `n`: its value if the frame's
    /// support set has the slot, else the placeholder.
    #[cold]
    #[inline(never)]
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn sparse_get(&self, n: &EnvNode, k: u32) -> V {
        let words = &self.wide_sets[n.base.0 as usize];
        let (w, b) = ((k / 64) as usize, k % 64);
        match words.get(w) {
            Some(&word) if word >> b & 1 == 1 => {
                let below: u32 = words[..w].iter().map(|x| x.count_ones()).sum();
                let rank = below + (word & ((1u64 << b) - 1)).count_ones();
                self.frame_vals[(n.head.0 + rank) as usize]
            }
            _ => self.w.dummy,
        }
    }

    /// The sparse frame of `len` slots whose support set `set` has its values appended to the
    /// frame arena from `start` on, in slot order (spec 014 FR24): an existing one with those
    /// values (the appended ones are then dropped), or a new one over them, where they are.
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn sparse_frame_at(&mut self, set: u32, len: u32, start: usize) -> R<EnvId> {
        let count = self.frame_vals.len() - start;
        // (Its end has a number, so its start has.)
        self.number(self.frame_vals.len())?;
        debug_assert!(count <= usize::from(u8::MAX));
        stat!(self.frames);
        let h32 = sparse_frame_hash(set, len, &self.frame_vals[start..]);
        let (envs, fv) = (&self.envs, &self.frame_vals);
        let slot = match self.env_index.find_or_vacant(h32, |id| {
            let n = &envs[id as usize];
            n.frame
                && n.sparse
                && n.base.0 == set
                && n.len == len
                && usize::from(n.depth) == count
                && fv[n.head.0 as usize..n.head.0 as usize + count] == fv[start..]
        }) {
            Ok(id) => {
                self.frame_vals.truncate(start);
                return Ok(EnvId::of_field(id));
            }
            Err(slot) => slot,
        };
        self.number(self.envs.len())?;
        stat!(self.new_envs);
        let open = self.frame_vals[start..].iter().any(|&v| self.open(v));
        let e = self.envs.push(EnvNode {
            head: V::of_field(start as u32),
            tail: EnvId::EMPTY,
            len,
            base: EnvId::of_field(set),
            run: [V::NONE; ENV_RUN - 1],
            depth: count as u8,
            open,
            frame: true,
            sparse: true,
        });
        debug_assert_eq!(env_hash32(&self.envs[e.0 as usize], &self.frame_vals), h32);
        self.env_index.insert_at(slot, h32, e.0);
        Ok(e)
    }

    /// The first value of an environment and the rest of it, from a cursor (an environment
    /// and an offset into it when it is a frame).
    #[inline]
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn env_next(&self, (mut e, mut off): (EnvId, u32)) -> Option<(V, (EnvId, u32))> {
        let mut n = &self.envs[e.0 as usize];
        if n.frame && !n.sparse && off == n.own() {
            // The rest of a long frame.
            (e, off) = (n.tail, 0);
            n = &self.envs[e.0 as usize];
        }
        if n.frame {
            (off < n.len).then(|| {
                let v = if n.sparse {
                    self.sparse_get(n, off)
                } else {
                    self.frame_vals[(n.head.0 + off) as usize]
                };
                (v, (e, off + 1))
            })
        } else if n.len == 0 {
            None
        } else {
            Some((n.head, (n.tail, 0)))
        }
    }

    /// The value of bound variable `i`.
    #[inline(always)]
    #[allow(clippy::indexing_slicing)] // a run's slots below its depth, of an environment this checker minted
    fn env_get(&self, env: EnvId, i: u32) -> R<V> {
        let envs = self.envs.view();
        let n = envs.get(env);
        // Every environment refers only to older ones (`push_new` and `frame_at_hashed` make a
        // new id from existing ones).
        let older = |e: EnvId| {
            debug_assert!(e.0 <= env.0);
            envs.older(e)
        };
        let (mut e, mut k) = (env, i);
        if !n.frame {
            if k < u32::from(n.depth) {
                // In the run of nodes: its top node holds its values.
                return Ok(if k == 0 {
                    n.head
                } else {
                    n.run[(k - 1) as usize]
                });
            }
            // Below the run of nodes: index its frame.
            k -= u32::from(n.depth);
            e = n.base;
        }
        loop {
            let n = older(e);
            if n.frame {
                if !n.sparse && k < n.own() {
                    // A frame's own values `head..head + own` were appended to `frame_vals` when
                    // it was made (sessions clear both together), and `k < own`.
                    return Ok(self.frame_vals.at((n.head.0 + k) as usize));
                }
                if k >= n.len {
                    return reject("unexpected loose bound variable");
                }
                if n.sparse {
                    return Ok(self.sparse_get(n, k));
                }
                // In the rest of a long frame.
                let (to, past) = n.skip();
                (k, e) = if k >= past {
                    (k - past, to)
                } else {
                    (k - n.own(), n.tail)
                };
                continue;
            }
            if n.len == 0 {
                return reject("unexpected loose bound variable");
            }
            if k == 0 {
                return Ok(n.head);
            }
            k -= 1;
            e = n.tail;
        }
    }

    #[inline]
    #[allow(clippy::indexing_slicing)] // ids this checker minted index its own arenas
    fn env_open(&self, env: EnvId) -> bool {
        self.envs[env.0 as usize].open
    }

    /// The loose bound variables `e` reads, as a bit mask; `u64::MAX` (unknown) when one of
    /// them, or of its subterms', is beyond 62.
    #[inline]
    fn support(&mut self, e: ExprId) -> u64 {
        let n = self.ex(e);
        self.support_node(e, &n)
    }

    /// [`Vk::support`] of `e`, whose node `n` the caller has read.
    #[inline]
    fn support_node(&mut self, e: ExprId, n: &ExprNode) -> u64 {
        // A closed term, and one of range at most `SUPPORT_MAX_RANGE` without a `let`, keep
        // their support in their node.
        if let Some(m) = n.support_mask() {
            return u64::from(m);
        }
        let k = n.loose_bvar_range();
        if k <= 1 {
            // No loose variable, or only the innermost one.
            return u64::from(k);
        }
        self.support_slow(e, n, k)
    }

    /// [`Vk::support`] of a term whose node does not keep it.
    #[inline(never)]
    #[allow(clippy::indexing_slicing)] // wide sets are ids this checker minted
    fn support_slow(&mut self, e: ExprId, n: &ExprNode, k: u32) -> u64 {
        const UNKNOWN: u64 = u64::MAX;
        if k > 63 {
            return UNKNOWN;
        }
        stat!(self.support_slow);
        let slot = e.0 as usize;
        let (id, m) = self.support_cache.get(slot);
        if id == e.0 {
            return m;
        }
        let base_e = BaseExprId::new(e);
        let cached = match base_e {
            Some(be) => self.support_memo.get(&be).copied(),
            None => self.support_local.get(&e.0).copied(),
        };
        if let Some(m) = cached {
            self.keep_support(e, m);
            return m;
        }
        let or = |a: u64, b: u64| {
            if a == UNKNOWN || b == UNKNOWN {
                UNKNOWN
            } else {
                a | b
            }
        };
        let under = |b: u64| if b == UNKNOWN { UNKNOWN } else { b >> 1 };
        let m = match n.shape() {
            Shape::BVar(i) => 1u64 << i,
            Shape::App(f, a) => {
                let (x, y) = (self.support(f), self.support(a));
                or(x, y)
            }
            Shape::Lam(t, b) | Shape::Pi(t, b) => {
                let (x, y) = (self.support(t), self.support(b));
                or(x, under(y))
            }
            Shape::Let(t, v) => {
                let b = self.st.let_body(e);
                let (x, y, z) = (self.support(t), self.support(v), self.support(b));
                or(or(x, y), under(z))
            }
            Shape::Proj(_, x) | Shape::MData(_, x) => self.support(x),
            _ => 0,
        };
        // A subterm past 63 variables (under binders) made it unknown: its exact set fits a
        // mask (spec 014 FR24).
        let m = if m == UNKNOWN {
            let s = self.support_wide(e);
            self.wide_sets[s as usize].first().copied().unwrap_or(0)
        } else {
            m
        };
        stat!(self.support_computed);
        match base_e {
            Some(be) => {
                self.support_memo.insert(be, m);
            }
            None => {
                self.support_local.insert(e.0, m);
            }
        }
        self.keep_support(e, m);
        m
    }

    /// Puts `e`'s support in its slot: a store's term's stays, the overlay's ids are given out again.
    fn keep_support(&mut self, e: ExprId, m: u64) {
        let slot = e.0 as usize;
        if e.is_local() {
            self.support_cache.put(slot, (e.0, m));
        } else {
            self.support_cache.keep(slot, (e.0, m));
        }
    }

    /// The environment a closure of `e` (whose node `n` the caller has read) keeps: the slots
    /// `e` reads, with a placeholder in the others and nothing beyond, so closures of the same
    /// term over the same values are the same value.
    #[allow(clippy::indexing_slicing)] // environments are ids this checker minted
    pub(super) fn trim_node(&mut self, env: EnvId, e: ExprId, n: &ExprNode) -> R<EnvId> {
        if n.is_closed() {
            return Ok(EnvId::EMPTY);
        }
        let mask = self.support_node(e, n);
        let k = n.loose_bvar_range();
        if mask == u64::MAX {
            return self.trim_wide(env, e, k);
        }
        let full = (1u64 << k) - 1;
        let n0 = self.envs[env.0 as usize];
        if n0.len == k && mask == full {
            return Ok(env);
        }
        let slot = mix2(u64::from(env.0), mask) as usize;
        let (ce, cm, cr) = self.trim_cache.get(slot);
        if ce == env.0 && cm == mask {
            return Ok(EnvId::of_field(cr));
        }
        // The trimmed environment is a frame: one hash-consed node however many slots,
        // and the one representation of its contents, so closures over equal contents
        // are one value.
        if n0.len < k {
            // A loose variable beyond the environment: keep it so the error surfaces.
            return Ok(env);
        }
        // The values go straight to the frame arena ([`Vk::frame_at_hashed`]), and into their
        // `frame_hash` as they are pushed: the run's, then those of the frames under it.
        let start = self.frame_vals.len();
        let mut h = FrameHasher::new(k);
        let dummy = self.w.dummy;
        let (mut i, mut e) = (0, env);
        if !n0.frame {
            for j in 0..u32::from(n0.depth).min(k) {
                let v = if j == 0 {
                    n0.head
                } else {
                    n0.run[j as usize - 1]
                };
                let x = if mask >> j & 1 == 1 { v } else { dummy };
                h.add(x);
                self.frame_vals.push(x);
            }
            i = u32::from(n0.depth).min(k);
            e = n0.base;
        }
        while i < k {
            let f = self.envs[e.0 as usize];
            let own = if f.sparse { f.len } else { f.own() }.min(k - i);
            for j in 0..own {
                let x = if mask >> (i + j) & 1 == 0 {
                    dummy
                } else if f.sparse {
                    self.sparse_get(&f, j)
                } else {
                    self.frame_vals[(f.head.0 + j) as usize]
                };
                h.add(x);
                self.frame_vals.push(x);
            }
            i += own;
            e = f.tail;
        }
        stat!(self.trim_builds);
        stat!(self.trim_pushes += k as usize);
        let out = self.frame_at_hashed(start, h.finish(), EnvId::EMPTY)?;
        self.trim_cache.put(slot, (env.0, mask, out.0));
        Ok(out)
    }

    /// [`Vk::trim_node`] of a term a 64-bit mask does not hold the support of (spec 014 FR24): from
    /// its bit set ([`Vk::support_wide`]). Kept whole, such a closure's environment made the
    /// closures of a term in a context of many binders (64 to 200 in the RH and FLT exports)
    /// distinct values over every slot they do not read, and their values grew tenfold and more.
    #[inline(never)]
    #[allow(clippy::indexing_slicing)] // environments and wide sets are ids this checker minted
    fn trim_wide(&mut self, env: EnvId, e: ExprId, k: u32) -> R<EnvId> {
        // Past so many variables, or a term that reads more than a sparse frame counts, the
        // environment stays whole: the sets of the terms in such a context, and a frame for each
        // closure of one, held its variables once for each other (spec 014 FR88). (A term's range is
        // exact below 65,535.)
        if k > TRIM_MAX {
            return Ok(env);
        }
        let s = self.support_wide(e);
        let set: SmallVec<[u64; 4]> = SmallVec::from_slice(&self.wide_sets[s as usize]);
        let read: u32 = set.iter().map(|w| w.count_ones()).sum();
        if read > u32::from(u8::MAX) || read == k && self.envs[env.0 as usize].len == k {
            return Ok(env);
        }
        // A key no 64-bit mask has (theirs leave bit 63 clear: their terms read under 64 slots).
        let key = (1u64 << 63) | u64::from(s);
        let slot = mix2(u64::from(env.0), key) as usize;
        let (ce, cm, cr) = self.trim_cache.get(slot);
        if ce == env.0 && cm == key {
            return Ok(EnvId::of_field(cr));
        }
        // The frame holds the values of the slots the term reads alone, its others the
        // placeholder (a sparse frame): one of all `k` slots was built for each closure
        // (lean-bench recursion-match: 575 k frames of about 162 slots holding 8 values; on the
        // RH export a declaration's environments reached 1 GiB, spec 014 FR24).
        let start = self.frame_vals.len();
        for (w, &word) in set.iter().enumerate() {
            let mut m = word;
            while m != 0 {
                let i = (w as u32) * 64 + m.trailing_zeros();
                m &= m - 1;
                match self.env_get(env, i) {
                    Ok(v) => self.frame_vals.push(v),
                    // A loose variable beyond the environment: keep it so the error surfaces.
                    Err(_) => {
                        self.frame_vals.truncate(start);
                        return Ok(env);
                    }
                }
            }
        }
        stat!(self.trim_builds);
        let out = self.sparse_frame_at(s, k, start)?;
        self.trim_cache.put(slot, (env.0, key, out.0));
        Ok(out)
    }

    /// The loose bound variables of `e` as a bit set of any width, interned for the session
    /// ([`Vk::wide_sets`]): for the terms [`Vk::support`]'s 64-bit masks do not hold. (No recursion:
    /// such a term can be nested deep.)
    #[allow(clippy::indexing_slicing)] // wide sets are ids this checker minted, a word per 64 variables of the set; a term's parts have theirs when it is computed
    fn support_wide(&mut self, root: ExprId) -> u32 {
        let mut stack: SmallVec<[ExprId; 32]> = SmallVec::from_slice(&[root]);
        while let Some(&e) = stack.last() {
            if self.wide_of.contains_key(&e.0) {
                stack.pop();
                continue;
            }
            let n = self.ex(e);
            let shape = n.shape();
            let mut words: SmallVec<[u64; 4]> = SmallVec::new();
            if let Some(m) = n.support_mask() {
                words.push(u64::from(m));
            } else if let Shape::BVar(i) = shape {
                words.resize((i / 64 + 1) as usize, 0);
                words[(i / 64) as usize] = 1 << (i % 64);
            } else {
                // A term's parts, and whether the last is under its binder.
                let (parts, under): (SmallVec<[ExprId; 3]>, bool) = match shape {
                    Shape::App(f, a) => (smallvec::smallvec![f, a], false),
                    Shape::Lam(t, b) | Shape::Pi(t, b) => (smallvec::smallvec![t, b], true),
                    Shape::Let(t, v) => (smallvec::smallvec![t, v, self.st.let_body(e)], true),
                    Shape::Proj(_, x) | Shape::MData(_, x) => (smallvec::smallvec![x], false),
                    _ => (SmallVec::new(), false),
                };
                let waiting = stack.len();
                stack.extend((parts.iter().copied()).filter(|x| !self.wide_of.contains_key(&x.0)));
                if stack.len() > waiting {
                    continue;
                }
                for (i, x) in parts.iter().enumerate() {
                    let set = &self.wide_sets[self.wide_of[&x.0] as usize];
                    let crossed = under && i + 1 == parts.len();
                    wide_union(&mut words, set, crossed);
                }
            }
            let s = self.intern_wide(words);
            self.wide_of.insert(e.0, s);
            stack.pop();
        }
        self.wide_of[&root.0]
    }

    /// How many loose bound variables `e` reads, whose node is `n`.
    #[allow(clippy::indexing_slicing)] // wide sets are ids this checker minted
    fn count_support(&mut self, e: ExprId, n: &ExprNode) -> u32 {
        match self.support_node(e, n) {
            u64::MAX => {
                let set = self.support_wide(e);
                self.wide_sets[set as usize]
                    .iter()
                    .map(|w| w.count_ones())
                    .sum()
            }
            m => m.count_ones(),
        }
    }

    /// Set `w` interned (its trailing zero words dropped).
    fn intern_wide(&mut self, mut w: SmallVec<[u64; 4]>) -> u32 {
        while w.last() == Some(&0) {
            w.pop();
        }
        if let Some(&s) = self.wide_index.get(&w[..]) {
            return s;
        }
        let s = self.number_of(self.wide_sets.len());
        let b: Box<[u64]> = w.into_vec().into_boxed_slice();
        self.wide_sets.push(b.clone());
        self.wide_index.insert(b, s);
        s
    }

    // -------------------------------------------------------------------------------------
    // Universe levels
    // -------------------------------------------------------------------------------------

    /// The substitution of constant `c`'s universe parameters `params` by `values`.
    /// Validates `values.len() == params.len()` before constructing `Sub` so `subst_level`
    /// can never index `vs[i]` out of bounds on a malformed export or term (spec 014 FR20).
    fn mk_sub(&mut self, c: NameId, params: &[NameId], values: LevelsId) -> R<Sub> {
        let nls = self.st.levels(values).len();
        if params.len() != nls {
            return reject(format!(
                "incorrect number of universe levels parameters for '{}', #{} expected, #{nls} provided",
                self.name_str(c),
                params.len(),
            ));
        }
        if params.is_empty() {
            return Ok(Sub::ID);
        }
        let ps = match self.lparams.get(&c) {
            Some(&ps) => ps,
            None => {
                let ps: SmallVec<[LevelId; 4]> =
                    params.iter().map(|&p| self.st.mk_param(p)).collect();
                let ps = self.st.intern_levels(&ps);
                self.lparams.insert(c, ps);
                ps
            }
        };
        // A constant used at its own parameters is substituted too: Lean's `instantiate_lparams` makes
        // its `max`es and `imax`es again, simplified (`update_max`, level.cpp).
        let e = SubEntry { params: ps, values };
        if let Some(&s) = self.sub_index.get(&e) {
            return Ok(Sub(s));
        }
        let s = self.number(self.sub_args.len())?;
        let vs = SmallVec::from_slice(self.st.levels(values));
        self.sub_args.push((SmallVec::from_slice(params), vs));
        self.sub_index.insert(e, s);
        Ok(Sub(s))
    }

    #[allow(clippy::indexing_slicing)] // a substitution is an id this checker minted (its arity checked when made, `Sub::new`)
    fn subst_level(&mut self, sub: Sub, l: LevelId) -> LevelId {
        if sub == Sub::ID || !self.st.level(l).has_param() {
            return l;
        }
        // A parameter (the common case): its value, without a memo.
        if let LevelView::Param(p) = self.st.level_view(l) {
            let (ps, vs) = &self.sub_args[sub.0 as usize];
            debug_assert_eq!(ps.len(), vs.len());
            return ps
                .iter()
                .position(|&q| q == p)
                .and_then(|i| vs.get(i).copied())
                .unwrap_or(l);
        }
        if let Some(&r) = self.sub_level.get(&(sub.0, l)) {
            return r;
        }
        let (ps, vs) = self.sub_args[sub.0 as usize].clone();
        let r = crate::level::LevelOps::instantiate_level(&mut self.st, l, &ps, &vs, false);
        self.sub_level.insert((sub.0, l), r);
        r
    }

    fn subst_levels(&mut self, sub: Sub, ls: LevelsId) -> LevelsId {
        if sub == Sub::ID || ls == LevelsId::EMPTY {
            return ls;
        }
        if let Some(&r) = self.sub_levels.get(&(sub.0, ls)) {
            return r;
        }
        let old: SmallVec<[LevelId; 4]> = SmallVec::from_slice(self.st.levels(ls));
        let new: SmallVec<[LevelId; 4]> = old.iter().map(|&l| self.subst_level(sub, l)).collect();
        let r = self.st.intern_levels(&new);
        self.sub_levels.insert((sub.0, ls), r);
        r
    }

    fn level_equiv(&mut self, a: LevelId, b: LevelId) -> bool {
        if a == b {
            return true;
        }
        let key = if a.0 <= b.0 { (a, b) } else { (b, a) };
        if let Some(&r) = self.level_eq.get(&key) {
            return r;
        }
        let r = crate::level::LevelOps::level_equiv(&mut self.st, a, b);
        self.level_eq.insert(key, r);
        r
    }

    fn levels_equiv(&mut self, a: LevelsId, b: LevelsId) -> bool {
        if a == b {
            return true;
        }
        let la: SmallVec<[LevelId; 4]> = SmallVec::from_slice(self.st.levels(a));
        let lb: SmallVec<[LevelId; 4]> = SmallVec::from_slice(self.st.levels(b));
        la.len() == lb.len() && la.iter().zip(&lb).all(|(&x, &y)| self.level_equiv(x, y))
    }

    /// Rejects a level that mentions a universe parameter the declaration does not have.
    fn check_level(&mut self, l: LevelId) -> R<()> {
        if !self.st.level(l).has_param() || self.query {
            return Ok(());
        }
        self.scoped += 1;
        let key = (self.uparams.0, l.0);
        let slot = mix2(u64::from(key.0), u64::from(key.1)) as usize;
        if self.level_ok.get(slot) == key {
            return Ok(());
        }
        if let Some(p) = crate::level::LevelOps::undef_param(&self.st, l, &self.uparam_names) {
            return reject(format!(
                "invalid reference to undefined universe level parameter '{}'",
                self.name_str(p)
            ));
        }
        self.level_ok.put(slot, key);
        Ok(())
    }

    // -------------------------------------------------------------------------------------
    // Free variables
    // -------------------------------------------------------------------------------------

    /// Runs `f` with a local variable of type `ty` (and optional `let` value `val`) open in scope,
    /// closing it unconditionally when `f` returns (on both `Ok` and `Err`).
    /// Prevents premature closing while the variable is still referenced inside `f` (spec 014 FR20).
    #[inline(always)]
    pub(super) fn with_local<T>(&mut self, ty: V, val: V, f: impl FnOnce(&mut Self, V) -> T) -> T {
        let x = self.open_local(ty, val);
        let r = f(self, x);
        self.close(x);
        r
    }

    /// A free variable of type `ty` (and value `val` for a `let`), a new one each time, as Lean's
    /// kernel makes one for each binder it goes under (`mk_local_decl` with a fresh name): nothing
    /// found about another variable answers for it (spec 014 FR85). Close it with [`Vk::close`]
    /// (prefer [`Vk::with_local`] for single-variable scopes).
    fn open_local(&mut self, ty: V, val: V) -> V {
        self.open_variable(ty, val, true)
    }

    /// [`Vk::open_local`] of a variable that Lean's `has_fvar` finds in a term, or of a query's term that
    /// is no variable to it ([`Stranger::is_fvar`]).
    fn open_variable(&mut self, ty: V, val: V, fvar: bool) -> V {
        // A term read back names it by its number past `LOCAL_FVAR_BASE`, in 32 bits too.
        let most = self.most().min(u32::MAX - terms::LOCAL_FVAR_BASE);
        let new = self.lctx.add(ty, val, most);
        let fv = self.mk_fvar(new, fvar);
        self.lctx.open(fv);
        fv
    }

    fn close(&mut self, fv: V) {
        self.lctx.close(fv);
    }

    /// One step of a bounded computation ([`Vk::probe`]), and a counted step
    /// ([`Vk::count_step`]).
    #[inline(always)]
    fn tick(&mut self) -> R<()> {
        self.count_step()?;
        if self.budget != u64::MAX {
            if self.budget == 0 {
                self.budget_hit = true;
                return decline("probe budget exhausted");
            }
            self.budget -= 1;
        }
        Ok(())
    }

    /// Runs `f` with at most `ticks` steps (and no more than an enclosing probe has
    /// left): `None` when they run out. Everything `f` learnt before that stays true;
    /// the locals it opened are closed.
    fn probe<T>(&mut self, ticks: u64, f: impl FnOnce(&mut Self) -> R<T>) -> R<Option<T>> {
        let outer = self.budget;
        let mine = ticks.min(outer);
        let (depth, eager) = (self.lctx.opened().len(), self.eager);
        self.budget = mine;
        let r = f(self);
        let used = mine - self.budget;
        self.budget = if outer == u64::MAX {
            u64::MAX
        } else {
            outer - used
        };
        match r {
            Ok(v) => Ok(Some(v)),
            Err(e) if self.budget_hit => {
                while let Some(&fv) = self.lctx.opened().get(depth..).and_then(<[V]>::last) {
                    self.close(fv);
                }
                self.eager = eager;
                if mine < outer {
                    self.budget_hit = false;
                    Ok(None)
                } else {
                    Err(e)
                }
            }
            Err(e) => Err(e),
        }
    }

    /// A short rendering of a value, for messages (`depth` limits nesting).
    pub(crate) fn pp(&self, v: V, depth: u32) -> String {
        if depth == 0 {
            return "…".into();
        }
        let n = self.node(v);
        match n.tag {
            Tag::Sort => format!("Sort#{}", n.a),
            Tag::Nat => format!("{}", u64::from(n.a) | (u64::from(n.b) << 32)),
            Tag::NatBig => format!("{}", self.big(n.a)),
            Tag::Str => format!("{:?}", self.st.str(StrId(n.a))),
            Tag::Pi | Tag::PiTyped => format!("(Π {} …)", self.pp(V::of_field(n.d), depth - 1)),
            Tag::Lam => "(fun …)".into(),
            Tag::Let | Tag::LetTyped => "(let …)".into(),
            Tag::Const => self.name_str(NameId(n.a)),
            Tag::FVar => format!("x{}", n.a),
            Tag::Proj => format!("{}.{}", self.pp(V::of_field(n.c), depth - 1), n.b + 1),
            Tag::MData => format!("[{}]", self.pp(V::of_field(n.c), depth)),
            Tag::App => {
                let (h, _) = self.head(v);
                let mut s = format!("({}", self.pp(h, depth));
                for a in self.args(v) {
                    s.push(' ');
                    s.push_str(&self.pp(a, depth - 1));
                }
                s.push(')');
                s
            }
        }
    }
}

/// A term's node as the evaluation-based checker reads it: the store's in place, or a copy of
/// an overlay term's (a theorem value decoded into the overlay, spec 014 FR12). A checker
/// without overlay terms (`Vk<'_, false>`) only ever makes the first, so reading a node costs
/// what reading the store's does.
#[derive(Clone, Copy)]
pub(crate) enum ExprRef<'a> {
    Store(&'a ExprNode),
    Overlay(ExprNode),
}

impl std::ops::Deref for ExprRef<'_> {
    type Target = ExprNode;
    #[inline(always)]
    fn deref(&self) -> &ExprNode {
        match self {
            ExprRef::Store(n) => n,
            ExprRef::Overlay(n) => n,
        }
    }
}

#[cfg(test)]
#[allow(clippy::indexing_slicing)] // tests index what they built
mod buffers_tests {
    use super::*;

    /// spec 014 FR24: a closure's environment keeps only the slots its term reads, past 64 slots
    /// too: closures of one term over environments that differ only in slots it does not read
    /// have one environment, and those that differ in a slot it reads do not.
    #[test]
    fn environments_past_sixty_four_slots_are_trimmed() {
        let store = slean_term::Store::new();
        let body = {
            let mut b = store.builder();
            let x0 = b.intern_expr(ExprView::BVar(0));
            let x69 = b.intern_expr(ExprView::BVar(69));
            b.intern_expr(ExprView::App(x69, x0))
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let (a, b) = (w.w.sort0, w.w.sort1);
        // Slot `i` of 70: the last pushed is slot 0.
        let mut envs = [EnvId::EMPTY; 3];
        for i in (0..70u32).rev() {
            envs[0] = w.push(envs[0], a).expect("room");
            envs[1] = w.push(envs[1], if i == 5 { b } else { a }).expect("room");
            envs[2] = w.push(envs[2], if i == 69 { b } else { a }).expect("room");
        }
        let n = w.ex(body);
        let [t0, t1, t2] = envs.map(|e| w.trim_node(e, body, &n).expect("room"));
        assert_eq!(t0, t1, "slot 5 is not read");
        assert_ne!(t0, t2, "slot 69 is read");
        assert_ne!(t0, envs[0], "a trimmed environment");
    }

    /// spec 014 FR74: every constant of an environment of more constants than the constants'
    /// cache has slots is found as itself, the first time and from the cache, whatever names share
    /// its slot.
    #[test]
    fn every_constant_is_found_through_the_cache_as_itself() {
        use slean_term::{NameView, TermsMut};
        let store = slean_term::Store::new();
        let decls: Vec<ExportDecl> = {
            let mut b = store.builder();
            let ty = b.intern_expr(ExprView::Sort(LevelId::ZERO));
            (0..3 * DECL_CACHE)
                .map(|i| {
                    let s = b.intern_str(&format!("c{i}"));
                    let name = b.intern_name(NameView::Str(NameId::ANONYMOUS, s));
                    ExportDecl::Constant(ConstantInfo::Axiom(AxiomVal {
                        cval: ConstantVal {
                            name,
                            level_params: Vec::new(),
                            ty,
                        },
                        is_unsafe: false,
                    }))
                })
                .collect()
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &decls).expect("an environment of axioms");
        let w: Vk<'_> = Vk::new(&store, &env);
        for _ in 0..2 {
            for d in &decls {
                let ExportDecl::Constant(c) = d else {
                    unreachable!()
                };
                let n = c.name();
                assert_eq!(w.decl(n).map(|c| c.name()), Some(n));
            }
        }
        assert!(
            w.decl(NameId::ANONYMOUS).is_none(),
            "the placeholder never resolves"
        );
    }

    /// spec 014 FR56: pushing many values keeps every run of nodes over a frame at most
    /// `ENV_RUN` long, and each slot reads back the value pushed there.
    #[test]
    fn environment_runs_stay_short_and_read_back() {
        let store = slean_term::Store::new().freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let vals: Vec<V> = (0..50).map(|i| w.mk_nat_small(i)).collect();
        let mut e = EnvId::EMPTY;
        for (n, &v) in vals.iter().enumerate() {
            e = w.push(e, v).expect("room");
            let node = w.envs[e.0 as usize];
            assert!(
                node.frame || usize::from(node.depth) <= ENV_RUN,
                "a run of {} nodes after {} pushes",
                node.depth,
                n + 1
            );
            for i in 0..=n {
                let got = w.env_get(e, i as u32).expect("a slot of the environment");
                assert_eq!(got, vals[n - i], "slot {i} after {} pushes", n + 1);
            }
        }
    }

    /// spec 014 FR44: binding many values at once ([`Vk::push_all`], a closure applied to many
    /// arguments) makes the environment that pushing them one by one makes: onto the empty
    /// environment, onto frames and onto runs of every depth, for counts on both sides of each
    /// frame the pushes make.
    #[test]
    fn binding_many_values_makes_the_environment_their_pushes_make() {
        let store = slean_term::Store::new().freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let vals: Vec<V> = (0..40).map(|i| w.mk_nat_small(i)).collect();
        let mut bases = vec![EnvId::EMPTY];
        for &v in &vals[..20] {
            let last = *bases.last().expect("a base");
            bases.push(w.push(last, v).expect("room"));
        }
        for base in bases {
            for n in 0..vals.len() {
                let at_once = w.push_all(base, &vals[..n]).expect("room");
                let mut one_by_one = base;
                for &v in &vals[..n] {
                    one_by_one = w.push(one_by_one, v).expect("room");
                }
                assert_eq!(at_once, one_by_one, "{n} values onto {base:?}");
            }
        }
    }

    /// spec 014 FR88: an environment of many values holds each a few times, not once for every
    /// [`ENV_RUN`]` + 1` pushed after it, and reads as the values pushed, by index and in order, onto
    /// the empty environment and onto a sparse frame, one by one and at once.
    #[test]
    fn a_long_environment_holds_its_values_once() {
        let store = slean_term::Store::new();
        // Reads slots 0 and 299 of 300.
        let far = {
            let mut b = store.builder();
            let [x, y] = [0, 299].map(|i| b.intern_expr(ExprView::BVar(i)));
            b.intern_expr(ExprView::App(x, y))
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let vals: Vec<V> = (0..3_000).map(|i| w.mk_nat_small(i)).collect();
        let e = w.push_all(EnvId::EMPTY, &vals[..300]).expect("room");
        let sparse = w.trim_node(e, far, &w.ex(far)).expect("room");
        assert!(w.envs[sparse.0 as usize].sparse);
        let mut held = vec![w.w.dummy; 300];
        (held[0], held[299]) = (vals[0], vals[299]);
        for (base, below) in [(EnvId::EMPTY, Vec::new()), (sparse, held)] {
            let before = w.frame_vals.len();
            let all: Vec<V> = below.iter().chain(&vals).copied().collect();
            let mut envs = vec![base];
            for &v in &vals {
                let e = envs[envs.len() - 1];
                envs.push(w.push(e, v).expect("room"));
            }
            let slots = w.frame_vals.len() - before;
            assert!(slots < 25 * vals.len(), "{slots} slots");
            // The frames a lookup reads: of the 12 or 13, at most twice the logarithm of so many.
            let mut top = w.envs[envs[vals.len()].0 as usize];
            if !top.frame {
                top = w.envs[top.base.0 as usize];
            }
            assert!(top.len as usize > all.len() - ENV_RUN - 1);
            for i in 0..top.len {
                let (mut n, mut k, mut read) = (top, i, 1);
                while !n.sparse && k >= n.own() {
                    let (to, past) = n.skip();
                    let (e, d) = if k >= past {
                        (to, past)
                    } else {
                        (n.tail, n.own())
                    };
                    (n, k, read) = (w.envs[e.0 as usize], k - d, read + 1);
                }
                assert!(read <= 8, "{read} frames for slot {i}");
            }
            for n in [0, 1, 6, 7, 8, 251, 252, 253, 259, 260, 1_000, 3_000] {
                let (e, len) = (envs[n], below.len() + n);
                assert_eq!(w.envs[e.0 as usize].len as usize, len);
                let mut c = (e, 0);
                for i in 0..len {
                    let v = all[len - 1 - i];
                    assert_eq!(w.env_get(e, i as u32).expect("a slot"), v, "{i} of {len}");
                    let (x, next) = w.env_next(c).expect("a slot");
                    assert_eq!(x, v, "{i} of {len}, in order");
                    c = next;
                }
                assert!(w.env_next(c).is_none());
                assert!(w.env_get(e, len as u32).is_err());
                for m in [0, 1, 7, 100, 250, 400, 2_000] {
                    if m <= n {
                        let at_once = w.push_all(envs[m], &vals[m..n]).expect("room");
                        assert_eq!(at_once, e, "from {m} on");
                    }
                }
            }
        }
    }

    /// spec 014 FR88: the forms of a stuck application that takes one argument after another share
    /// their arguments, and each is the value of its head and arguments however it was made: read
    /// whole and one by one, and extended in two ways.
    #[test]
    fn a_long_spine_is_shared_by_its_forms() {
        let store = slean_term::Store::new().freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let args: Vec<V> = (0..20_000).map(|i| w.mk_nat_small(i % 7 + 1)).collect();
        let before = w.spine.len();
        let mut forms = vec![w.w.nat_succ];
        for &a in &args {
            let f = forms[forms.len() - 1];
            forms.push(w.mk_app(f, a));
        }
        let slots = w.spine.len() - before;
        assert!(slots < 18 * args.len(), "{slots} slots");
        let part = SPINE_PART as usize;
        for n in [1, part - 1, part, part + 1, 2 * part, 2 * part + 1, 1_000] {
            let f = forms[n];
            assert_eq!(w.head(f), (w.w.nat_succ, n as u32));
            assert_eq!(w.args(f)[..], args[..n], "{n} arguments");
            for i in 0..n {
                assert_eq!(w.arg(f, i as u32), args[i], "argument {i} of {n}");
            }
            let before = w.part_before(f).map_or(0, |p| w.head(p).1 as usize);
            assert_eq!(before, (n - 1) / part * part);
            assert_eq!(w.last_args(f), &args[before..n]);
            // Made in two steps, wherever they meet.
            for m in 0..n {
                let g = w.mk_apps(w.w.nat_succ, &args[..m]);
                assert_eq!(w.mk_apps(g, &args[m..n]), f, "{m} of {n} arguments first");
            }
            let zero = w.w.nat_zero;
            let other = w.mk_app(f, zero);
            assert_eq!(w.args(other)[..n], args[..n]);
            assert_eq!(w.arg(other, n as u32), zero);
            assert_ne!(other, forms[n + 1]);
        }
        let last = forms[args.len()];
        assert_eq!(w.args(last)[..], args[..]);
        assert_eq!(w.mk_apps(w.w.nat_succ, &args), last);
    }

    /// spec 014 FR24: a closure's frame past 63 slots holds the values of the slots its term
    /// reads alone (a sparse frame), and reads as the frame of all its slots would: those
    /// values where its term reads, the placeholder elsewhere, by index and in order.
    #[test]
    fn a_sparse_frame_reads_as_its_whole_frame() {
        let store = slean_term::Store::new();
        let body = {
            let mut b = store.builder();
            let [x0, x3, x64, x69] = [0, 3, 64, 69].map(|i| b.intern_expr(ExprView::BVar(i)));
            let f = b.intern_expr(ExprView::App(x69, x64));
            let f = b.intern_expr(ExprView::App(f, x3));
            b.intern_expr(ExprView::App(f, x0))
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        // Slot `i` of 70 holds the literal `i` (the last pushed is slot 0).
        let mut e = EnvId::EMPTY;
        for i in (0..70u64).rev() {
            let v = w.mk_nat_small(i);
            e = w.push(e, v).expect("room");
        }
        let bn = w.ex(body);
        let t = w.trim_node(e, body, &bn).expect("room");
        let n = w.envs[t.0 as usize];
        assert!(n.frame && n.sparse && n.len == 70 && n.depth == 4, "{n:?}");
        let mut c = (t, 0);
        for i in 0..70u32 {
            let want = if [0, 3, 64, 69].contains(&i) {
                w.env_get(e, i).expect("a slot")
            } else {
                w.w.dummy
            };
            assert_eq!(w.env_get(t, i).expect("a slot"), want, "slot {i}");
            let (v, next) = w.env_next(c).expect("a slot");
            assert_eq!(v, want, "slot {i} in order");
            c = next;
        }
        assert!(w.env_next(c).is_none());
        assert!(w.env_get(t, 70).is_err());
        let again = w.trim_node(e, body, &bn).expect("room");
        assert_eq!(again, t, "found again by its values");
    }

    /// spec 014 FR17: `SLEAN_LOG=nbe-heavy-kinds` counts a session's values by kind, the most
    /// first: applications by head and arity, other values by tag.
    #[test]
    fn a_sessions_values_are_counted_by_kind() {
        let store = slean_term::Store::new().freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        // Past the session's 7 well-known constants.
        for i in 0..10 {
            let n = w.mk_nat_small(i);
            let f = w.w.nat_succ;
            w.mk_app(f, n);
        }
        let kinds = w.value_kinds(3);
        assert_eq!(kinds, "Nat.succ 1 10, Nat 10, Const 7");
    }

    /// spec 014 FR82, FR24: the environment of a closure that reads a variable past the ranges a node
    /// keeps (65,534) has as many slots as it reads: what is pushed on it is found, and so is each
    /// value below.
    #[test]
    fn an_environment_past_a_node_s_range_has_its_own_length() {
        const N: u32 = 70_000;
        let store = slean_term::Store::new();
        let body = {
            let mut b = store.builder();
            let (x, y) = (b.mk_bvar(0), b.mk_bvar(N - 1));
            b.mk_app(x, y)
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let [first, last, a, b] = [w.w.nat, w.w.nat_zero, w.w.nat_succ, w.w.string];
        let mut vals = vec![w.w.dummy; N as usize];
        (vals[0], vals[N as usize - 1]) = (first, last);
        let e =
            (w.push_all(EnvId::EMPTY, &vals.into_iter().rev().collect::<Vec<V>>())).expect("room");
        let n = w.ex(body);
        assert_eq!(n.loose_bvar_range(), u32::MAX, "saturated");
        let t = w.trim_node(e, body, &n).expect("room");
        assert_eq!(w.envs[t.0 as usize].len, N);
        let t = w.push(t, a).expect("room");
        let t = w.push(t, b).expect("room");
        for (i, v) in [(0, b), (1, a), (2, first), (N + 1, last)] {
            assert_eq!(w.env_get(t, i).expect("a slot"), v, "{i}");
        }
        assert!(w.env_get(t, N + 2).is_err());
    }

    /// spec 014 FR82: the arrays a check only adds to give out the numbers they have and no more: at
    /// the last one an entry is its own, and past it adding one is an error, never another entry's
    /// number. An environment, a slot of a frame and a substitution decline the check; a value, an
    /// argument, a big number, a free variable and a set of variables end the process, long after the
    /// check's poll has declined it.
    #[test]
    fn an_array_out_of_numbers_is_an_error_never_another_entry() {
        assert_eq!(slean_term::number(MOST as usize - 1, MOST), Some(MOST - 1));
        for past in [MOST as usize, 1 << 32, (1 << 32) + 5, usize::MAX] {
            assert_eq!(slean_term::number(past, MOST), None, "{past}");
        }
        let store = slean_term::Store::new().freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        // A checker whose arrays hold at most `most` entries, of the size it gives.
        let worker = |most: &dyn Fn(&Vk<'_>) -> usize| {
            let mut w: Vk<'_> = Vk::new(&store, &env);
            w.most = u32::try_from(most(&w)).expect("a small number");
            let vals = [w.w.nat, w.w.nat_zero, w.w.nat_succ, w.w.string];
            (w, vals)
        };
        let declines = |e: Box<crate::error::KernelError>| {
            e.failure == crate::error::Failure::Decline && e.msg == OUT_OF_NUMBERS
        };
        // The process ends: here, a panic.
        fn ends<T>(f: impl FnOnce() -> T) -> bool {
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).is_err()
        }

        // Environments: room for three.
        let (mut w, vals) = worker(&|w| w.envs.len() + 3);
        for &v in &vals[..3] {
            let e = w.push(EnvId::EMPTY, v).expect("room");
            assert_eq!(w.env_get(e, 0).expect("its slot"), v);
        }
        assert!(declines(w.push(EnvId::EMPTY, vals[3]).expect_err("full")));
        w.push(EnvId::EMPTY, vals[0]).expect("one it has");

        // The slots of frames: one frame takes all but the last.
        let (mut w, vals) = worker(&|w| w.frame_vals.len() + w.envs.len() + 40);
        let room = w.most as usize - 1 - w.frame_vals.len();
        let many: Vec<V> = (0..room).map(|i| vals[i % 3]).collect();
        let e = w.mk_frame(&many, EnvId::EMPTY).expect("room");
        for (i, &v) in many.iter().rev().enumerate() {
            assert_eq!(w.env_get(e, i as u32).expect("a slot"), v);
        }
        for tail in [EnvId::EMPTY, e] {
            assert!(declines(w.mk_frame(&vals[3..], tail).expect_err("full")));
        }

        // Substitutions: room for two.
        let (mut w, _) = worker(&|w| w.sub_args.len() + 2);
        let u = w.st.mk_name_str(NameId::ANONYMOUS, "u");
        let levels = [LevelId::ZERO, w.st.mk_succ(LevelId::ZERO), w.st.mk_param(u)]
            .map(|l| w.st.mk_succ(l))
            .map(|l| w.st.intern_levels(&[l]));
        let [a, b, c] = levels.map(|ls| w.mk_sub(NameId::ANONYMOUS, &[u], ls));
        let (a, b) = (a.expect("room"), b.expect("room"));
        assert_ne!(a, b);
        assert!(declines(c.expect_err("full")));
        assert_eq!(
            w.mk_sub(NameId::ANONYMOUS, &[u], levels[0]).ok(),
            Some(a),
            "one it has"
        );

        // Values: room for two.
        let (mut w, _) = worker(&|w| w.vals.len() + 2);
        assert_ne!(w.mk_nat_small(50), w.mk_nat_small(51));
        assert!(ends(|| w.mk_nat_small(52)));

        // Arguments: one application takes all but the last, of one part or more (each after the first
        // takes a slot for the one before it).
        for size in [20, 32, 33, 34, 35, 36, 66, 67, 68, 69, 90] {
            let (mut w, vals) = worker(&|w| w.spine.len() + w.vals.len() + size);
            let room = w.most as usize - 1 - w.spine.len();
            let slots = |args: usize| args + (args - 1) / SPINE_PART as usize;
            let fit = (1..).take_while(|&n| slots(n) <= room).last();
            let many: Vec<V> = (0..room + 1).map(|i| vals[i % 3]).collect();
            let args = &many[..fit.expect("one")];
            let f = w.mk_apps(vals[2], args);
            assert_eq!(w.args(f)[..], *args);
            assert!(ends(|| w.mk_apps(vals[2], &vals)), "{size}: another");
            assert!(ends(|| w.mk_app(f, vals[0])), "{size}: one more");
            let (mut w, vals) = worker(&|w| w.spine.len() + w.vals.len() + size);
            let more = &many[..args.len() + 1];
            assert!(ends(|| w.mk_apps(vals[2], more)), "{size}: at once");
        }

        // Big numbers, free variables, and sets of variables.
        let (mut w, _) = worker(&|w| w.vals.len() + 5);
        for i in 0..w.most {
            assert_eq!(w.push_big(num_bigint::BigUint::from(i), u64::from(i)), i);
        }
        assert!(ends(|| w.push_big(num_bigint::BigUint::from(1u8), 1)));
        w.lctx.fill(w.most);
        assert!(ends(|| w.open_local(V::NONE, V::NONE)));
        w.wide_sets.resize(w.most as usize, Box::new([]));
        assert!(ends(|| w.intern_wide(smallvec::smallvec![1, 1])));

        // Turns: none is the mark of a pair found equal.
        w.turn = w.most - 2;
        w.next_turn();
        assert_eq!(w.turn, w.most - 1);
        assert!(ends(|| w.next_turn()));

        // The poll: seven eighths of the numbers are the most a check goes on with.
        let (mut w, _) = worker(&|w| w.vals.len().next_multiple_of(7) / 7 * 8);
        assert!(w.poll().is_ok());
        w.most -= 8;
        assert!(declines(w.poll().expect_err("past seven eighths")));
    }

    /// spec 014 FR85: buffers a worker of one store leaves tell nothing to a worker of another, whose terms
    /// and names have the same ids: which variables a term reads, what it adds to a hash and the kernel's
    /// own names, kept from check to check, are asked again. (A variable taken for one the term does not read
    /// was the placeholder.)
    #[test]
    fn buffers_of_another_store_s_worker_know_none_of_its_terms() {
        let store = |i: u32| {
            let store = slean_term::Store::new();
            let e = {
                let mut b = store.builder();
                for k in 0..u64::from(i) {
                    b.mk_name_num(NameId::ANONYMOUS, k);
                }
                Names::new(&mut b);
                let (x, far) = (b.mk_bvar(i), b.mk_bvar(40));
                let e = b.mk_app(x, far);
                let prop = b.mk_sort(LevelId::ZERO);
                (e, b.mk_lam(NameId::ANONYMOUS, prop, e, BinderInfo::Default))
            };
            (store.freeze(), e)
        };
        let ((a, (e, lam)), (b, f)) = (store(1), store(2));
        assert_eq!((e, lam), f, "the same ids");
        assert_ne!(a.id(), b.id());
        let env = crate::env::Env::new();
        let mut bufs = Buffers::small();
        let hash = |w: &mut Vk<'_>| {
            let vals: Vec<V> = (0..40).map(|i| w.mk_nat_small(i)).collect();
            let env = w.push_all(EnvId::EMPTY, &vals).expect("room");
            let v = w.eval(lam, env, Sub::ID).expect("a value");
            w.hash_of(v).expect("a hash")
        };
        for (base, i) in [(&a, 1), (&b, 2), (&b, 2), (&a, 1)] {
            let mut w: Vk<'_> = Vk::with_buffers(base, &env, bufs);
            assert_eq!(w.support(e), 1 << i | 1 << 40);
            assert_eq!(w.names, Names::new(&mut base.local()));
            assert_eq!(hash(&mut w), hash(&mut Vk::new(base, &env)));
            bufs = w.into_buffers();
            assert!(bufs.names.is_some(), "the store has them all");
        }
        // A store thawed and frozen again is the same one.
        let id = a.id();
        let again = a.thaw().ok().expect("a store in memory").freeze();
        assert_eq!(again.id(), id);
    }

    /// spec 014 FR28: a worker holding room of the heavy gate (a deferred declaration checked
    /// again) gives it back with its session.
    #[test]
    fn a_resumed_declaration_gives_its_room_back_with_its_session() {
        let store = slean_term::Store::new().freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let gate = std::sync::Arc::new(super::heavy::HeavyGate::new(1 << 30));
        w.set_heavy_gate(Some(gate.clone()));
        assert!(!w.holds_heavy());
        assert!(gate.try_reserve(7, 64 << 20));
        w.heavy_resume(7, 64 << 20);
        assert!(w.holds_heavy());
        w.reset_session();
        assert!(!w.holds_heavy());
        assert_eq!(gate.held(), (0, 0), "its room is back");
    }

    /// spec 014 FR28: a session's big numbers count in its bytes by their digits, until the
    /// session ends.
    #[test]
    fn big_numbers_count_by_their_digits() {
        let store = slean_term::Store::new().freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let before = w.held_bytes()[0];
        // A number of 8 Mbit: 1 MiB of digits.
        let big = num_bigint::BigUint::from(1u8) << (8u32 << 20);
        w.mk_nat(&big);
        assert!(
            w.held_bytes()[0] >= before + (1 << 20),
            "its digits are counted"
        );
        w.reset_session();
        assert_eq!(w.big_bytes, 0);
    }

    /// spec 014 FR17: a worker's session is its share of the budget: 2^16 values alone and for two
    /// workers, 2^15 for three or four (the arena's), 2^14 from five down to the floor, and its
    /// buffers are sized to it.
    #[test]
    fn sessions_are_sized_to_the_worker_count() {
        if tuned_session().is_some() {
            return; // SLEAN_TUNE=nbe-session-log2 sizes every worker's session
        }
        let cases = [
            (0, 16),
            (1, 16),
            (2, 16),
            (3, 15),
            (4, 15),
            (5, 14),
            (8, 14),
            (16, 14),
            (40, 14),
            (64, 14),
            (192, 14),
        ];
        for (workers, log2) in cases {
            assert_eq!(session_values_for(workers), 1 << log2, "{workers} workers");
        }
        assert_eq!(session_values_for(100_000), 1 << 14);
        assert_eq!(Buffers::for_workers(40).session, 1 << 14);
        assert_eq!(Buffers::new().session, 1 << 16);
        assert_eq!(Buffers::small().session, 1 << 16);
        // Room for one session up front, not for 2^20 values its first end gives back.
        let b = Buffers::for_workers(64);
        for cap in [b.vals.capacity(), b.memo.capacity()] {
            assert!((1 << 14..1 << 15).contains(&cap), "room for {cap} values");
        }
    }

    /// spec 014 FR17: a check's own budget (`CheckOptions::session_budget`, an `.olean`
    /// closure's 2^20) splits the same way, down to sessions of 2^12 values.
    #[test]
    fn a_budget_of_its_own_sizes_the_sessions() {
        if tuned_session().is_some() {
            return; // SLEAN_TUNE=nbe-session-log2 sizes every worker's session
        }
        for (workers, log2) in [
            (1, 16),
            (4, 16),
            (16, 16),
            (40, 14),
            (192, 12),
            (100_000, 12),
        ] {
            let s = Buffers::for_workers_within(workers, Some(1 << 20)).session;
            assert_eq!(s, 1 << log2, "{workers} workers");
        }
        assert_eq!(Buffers::for_workers_within(40, None).session, 1 << 14);
    }

    /// spec 014 FR15: a worker made per declaration hands its buffers to the next: `small` builds
    /// none of `new`'s large arrays, and `trim` gives back what one large check grew them to.
    #[test]
    fn buffers_are_trimmed_back_to_small_ones() {
        let mut b = Buffers::small();
        assert!(b.vals.capacity() <= 4 * SMALL_VALUES);
        assert!(b.memo.capacity() <= 4 * SMALL_VALUES);
        b.vals.reserve(1 << 20);
        b.memo.reserve(1 << 20);
        b.spine.reserve(1 << 20);
        b.trim();
        assert!(b.vals.capacity() <= 4 * SMALL_VALUES);
        assert!(b.memo.capacity() <= 4 * SMALL_VALUES);
        assert!(b.spine.capacity() <= 4 * SMALL_VALUES);
    }

    /// spec 014 FR17: a session gives back what it grew past a normal one's size, and the
    /// caches a worker keeps across sessions are bounded: a worker that checked a heavy
    /// declaration held its arrays for the rest of the run (FLT at 32 workers: 75 of 101.5 GiB).
    #[test]
    fn a_session_gives_back_what_it_grew() {
        let store = slean_term::Store::new().freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let values = w.session;
        w.vals.reserve(16 * values);
        w.memo.reserve(16 * values);
        w.envs.reserve(16 * values);
        w.const_ty.reserve(16 * w.session);
        w.support_memo.extend(
            (0..=w.session as u32)
                .map(|i| (BaseExprId::new(ExprId(i)).expect("base expr"), u64::from(i))),
        );
        w.reset_session();
        assert!(w.vals.capacity() <= 4 * values, "{}", w.vals.capacity());
        assert!(w.memo.capacity() <= 4 * values);
        assert!(w.envs.capacity() <= 4 * values);
        assert!(w.const_ty.capacity() <= w.session);
        assert!(w.support_memo.is_empty(), "past the bound: dropped");
    }

    /// spec 014 FR20, FR85: cross-session cache keys (`BaseNameId`, `BaseExprId`) reject overlay
    /// `LOCAL_BIT` ids at construction, making overlay leaks into cross-session caches a compile
    /// error.
    #[test]
    fn base_id_newtypes_reject_overlay_and_own_consts() {
        let base_n = NameId(42);
        let local_n = NameId(42 | LOCAL_BIT);
        assert_eq!(BaseNameId::new(base_n).map(BaseNameId::get), Some(base_n));
        assert_eq!(BaseNameId::new(local_n), None);

        let base_e = ExprId(99);
        let local_e = ExprId(99 | LOCAL_BIT);
        assert_eq!(BaseExprId::new(base_e).map(BaseExprId::get), Some(base_e));
        assert_eq!(BaseExprId::new(local_e), None);
        assert_eq!(BaseExprId::new(ExprId::NONE), None);
    }
}

/// A tag's name, by its number ([`Vk::value_kinds`]).
fn tag_name(t: u8) -> &'static str {
    const NAMES: [&str; 13] = [
        "Sort", "Nat", "NatBig", "Str", "Pi", "PiTyped", "Lam", "Const", "FVar", "Proj", "App",
        "Let", "LetTyped",
    ];
    NAMES.get(usize::from(t)).copied().unwrap_or("?")
}
