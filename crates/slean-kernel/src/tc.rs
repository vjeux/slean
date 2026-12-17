//! The type checker: type inference, weak head normalization and definitional equality.
//!
//! A port of Lean 4's `src/kernel/type_checker.cpp` (v4.36.0), with the recursor and
//! quotient reduction of `inductive.h` and `quot.h`, on hash-consed terms: caches are
//! keyed by 32-bit ids and structural equality is id equality.

use std::ops::Deref;
use std::rc::Rc;

use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use rustc_hash::{FxHashMap, FxHashSet};
use slean_term::decl::*;
use slean_term::*;

use crate::builtins::STRING_EXPANSION;
use crate::ctx::{FOREIGN_FVAR, Kernel, ReduceCtx};
use crate::env::Env;
use crate::expr::*;
use crate::level::LevelOps;
use crate::names::Names;

/// What a checker's session loaded that a later session on the same overlay and environment may
/// keep ([`Checker::take_session`], [`Checker::put_session`]): the constants and values its
/// loader decoded into the overlay, and the constants' values at universe levels (closed terms,
/// whatever the rules). Its caches of reduction facts are not kept: a fact about a term with a
/// free variable may have read a metavariable's value through a `let` variable's.
#[derive(Default)]
pub struct Session {
    loaded: FxHashMap<NameId, ExprId>,
    loaded_consts: FxHashMap<NameId, Option<Rc<ConstantInfo>>>,
    related_done: FxHashSet<NameId>,
    unfold: FxHashMap<u32, ExprId>,
}

impl Session {
    /// Forgets the names it found no constant for: another environment may declare them.
    pub fn forget_missing(&mut self) {
        self.loaded_consts.retain(|_, c| c.is_some());
    }
}

/// A set of the checker's caches of reduction facts ([`Checker::swap_caches`]).
#[derive(Default)]
pub struct Caches {
    infer: [FxHashMap<u32, ExprId>; 2],
    whnf_core: FxHashMap<u32, ExprId>,
    whnf: FxHashMap<u32, ExprId>,
    success: FxHashSet<u64>,
    failure: FxHashSet<u64>,
    unit_like: FxHashMap<ExprId, bool>,
}

impl Caches {
    /// Empties them, their room kept (a set reused by the next session instead of grown again).
    pub fn clear(&mut self) {
        self.infer[0].clear();
        self.infer[1].clear();
        self.whnf_core.clear();
        self.whnf.clear();
        self.success.clear();
        self.failure.clear();
        self.unit_like.clear();
    }

    /// Keeps only the facts about closed terms (no free variable, no metavariable of either
    /// kind): what a later session on the same overlay, environment and settings may still
    /// read (free variables are numbered per session, metavariables get assigned).
    pub fn retain_closed(&mut self, st: &impl slean_term::Terms) {
        let closed = |raw: u32| {
            let n = st.expr(ExprId(raw));
            !n.has_fvar() && !n.has_mvar()
        };
        self.infer[0].retain(|&k, _| closed(k));
        self.infer[1].retain(|&k, _| closed(k));
        self.whnf_core.retain(|&k, _| closed(k));
        self.whnf.retain(|&k, _| closed(k));
        self.success
            .retain(|&k| closed((k >> 32) as u32) && closed(k as u32));
        self.failure
            .retain(|&k| closed((k >> 32) as u32) && closed(k as u32));
        self.unit_like.retain(|&k, _| closed(k.raw()));
    }

    /// The most entries one of them has room for.
    pub fn room(&self) -> usize {
        [
            self.infer[0].capacity(),
            self.infer[1].capacity(),
            self.whnf_core.capacity(),
            self.whnf.capacity(),
            self.success.capacity(),
            self.failure.capacity(),
            self.unit_like.capacity(),
        ]
        .into_iter()
        .max()
        .unwrap_or(0)
    }
}

/// How a check failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    /// The input is wrong: Lean's kernel throws an exception.
    Reject,
    /// slean cannot decide (a resource limit); never a verdict.
    Decline,
}

/// What Lean's kernel exception holds for a rejection (spec 014 FR31): its kind and its terms, in the
/// checker's store.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Detail {
    /// `unknownConstant`: the constant.
    UnknownConstant(NameId),
    /// `alreadyDeclared`: the name.
    AlreadyDeclared(NameId),
    /// `declTypeMismatch`: the declaration's value has this type.
    DeclTypeMismatch(ExprId),
    /// `declHasMVars`: the declaration, the term with a metavariable.
    DeclHasMVars(NameId, ExprId),
    /// `declHasFVars`: the declaration, the term with a free variable.
    DeclHasFVars(NameId, ExprId),
    /// `funExpected`: the application whose function's type is not a function's.
    FunExpected(ExprId),
    /// `typeExpected`: the term whose type is not a sort.
    TypeExpected(ExprId),
    /// `letTypeMismatch`: the variable, its value's type, its declared type.
    LetTypeMismatch(NameId, ExprId, ExprId),
    /// `exprTypeMismatch`: the term, its expected type.
    ExprTypeMismatch(ExprId, ExprId),
    /// `appTypeMismatch`: the application, its function's type, its argument's type.
    AppTypeMismatch(ExprId, ExprId, ExprId),
    /// `invalidProj`: the projection.
    InvalidProj(ExprId),
    /// `thmTypeIsNotProp`: the theorem, its type.
    ThmTypeIsNotProp(NameId, ExprId),
    /// `other`: the message (the error's) as Lean's kernel words it.
    Other,
}

/// A rejection as Lean's kernel reports it (spec 014 FR31).
#[derive(Clone, Debug)]
pub struct Rejection {
    /// The exception's kind and terms.
    pub detail: Detail,
    /// The local context then: the variables of the binders being checked, outermost first.
    pub lctx: Vec<(u32, LocalDecl)>,
    /// Raised while a value was checked with its own declaration visible (an unsafe definition,
    /// a mutual block): Lean's exception then holds the environment with the declaration.
    pub in_value: bool,
    /// The constants an inductive block had declared by then (its types, those of its auxiliary
    /// block for nested occurrences, its constructors): Lean's exception holds the environment
    /// with them, where the names it prints are resolved.
    pub declared: Vec<ConstantInfo>,
}

/// A kernel error.
#[derive(Clone, Debug)]
pub struct KernelError {
    /// Rejection or decline.
    pub failure: Failure,
    /// What went wrong.
    pub msg: String,
    /// Lean's exception for a rejection whose report is Lean's (spec 014 FR31); `None` when the
    /// rejection is slean's own or not yet reported as Lean reports it.
    pub detail: Option<Box<Rejection>>,
}

impl std::fmt::Display for KernelError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.msg)
    }
}

/// Result of a kernel operation.
pub type R<T> = Result<T, Box<KernelError>>;

/// A rejection.
pub fn reject<T>(msg: impl Into<String>) -> R<T> {
    Err(Box::new(KernelError {
        failure: Failure::Reject,
        msg: msg.into(),
        detail: None,
    }))
}

/// A rejection Lean's kernel reports as `Kernel.Exception.other msg`, with this message (spec 014
/// FR31).
pub fn reject_other<T>(msg: impl Into<String>) -> R<T> {
    Err(Box::new(KernelError {
        failure: Failure::Reject,
        msg: msg.into(),
        detail: Some(Box::new(Rejection {
            detail: Detail::Other,
            lctx: Vec::new(),
            in_value: false,
            declared: Vec::new(),
        })),
    }))
}

/// A decline.
pub fn decline<T>(msg: impl Into<String>) -> R<T> {
    Err(Box::new(KernelError {
        failure: Failure::Decline,
        msg: msg.into(),
        detail: None,
    }))
}

/// Upper bound on the bytes of numerals the kernel computes: Lean's `LEAN_NAT_MAX_SIZE`
/// (read once; 128 MiB by default, as in Lean).
pub(crate) fn nat_max_size() -> usize {
    static N: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *N.get_or_init(|| {
        std::env::var("LEAN_NAT_MAX_SIZE")
            .ok()
            .and_then(|s| s.parse::<u64>().ok())
            .map_or(128 * 1024 * 1024, |v| v as usize)
    })
}

/// Room a checker assumes it has on a thread it did not set up (see `set_stack_room`).
const DEFAULT_STACK_ROOM: usize = 4 << 20;
/// The stack size kernel threads should get (virtual memory; pages are committed as used).
pub const STACK_SIZE: usize = 4 << 30;
/// Stack kept free below the recursion limit.
pub const STACK_MARGIN: usize = 32 << 20;

/// A local declaration (free variable).
#[derive(Clone, Copy, Debug)]
pub struct LocalDecl {
    /// User-facing name.
    pub name: NameId,
    /// Type.
    pub ty: ExprId,
    /// Value of a `let` variable.
    pub value: Option<ExprId>,
    /// Binder info.
    pub bi: BinderInfo,
}

/// A constant found in the environment or in the overlay of an inductive block being
/// added.
pub enum CRef<'e> {
    /// From the shared environment.
    Env(&'e ConstantInfo),
    /// From the overlay.
    Over(Rc<ConstantInfo>),
}

impl Deref for CRef<'_> {
    type Target = ConstantInfo;
    fn deref(&self) -> &ConstantInfo {
        match self {
            CRef::Env(c) => c,
            CRef::Over(c) => c,
        }
    }
}

enum Status {
    Continue,
    Unknown,
    Equal,
    Diff,
}

/// Lean's `compare` on reducibility hints: negative unfolds the left side.
fn compare_hints(h1: ReducibilityHints, h2: ReducibilityHints) -> i32 {
    use ReducibilityHints::*;
    match (h1, h2) {
        (Regular(a), Regular(b)) => {
            if a == b {
                0
            } else if a > b {
                -1
            } else {
                1
            }
        }
        (Opaque, Opaque) | (Abbrev, Abbrev) => 0,
        (Opaque, _) => 1,
        (_, Opaque) => -1,
        (Abbrev, _) => -1,
        (_, Abbrev) => 1,
    }
}

fn hints_of(c: &ConstantInfo) -> ReducibilityHints {
    match c {
        ConstantInfo::Defn(d) => d.hints,
        _ => ReducibilityHints::Opaque,
    }
}

#[inline]
fn pair_key(a: ExprId, b: ExprId) -> u64 {
    let (x, y) = if a.raw() <= b.raw() {
        (a.raw(), b.raw())
    } else {
        (b.raw(), a.raw())
    };
    (u64::from(x) << 32) | u64::from(y)
}

/// The size in bytes of a natural number, as Lean's `lean_nat_size_in_bytes` bounds it.
/// The bytes Lean counts for a numeral (`lean_nat_size_in_bytes`): eight per 64-bit limb, eight
/// for a small one.
/// Lean's kernel's refusal of a numeral past `LEAN_NAT_MAX_SIZE` (spec 014 FR31: its words).
pub(crate) const NAT_TOO_BIG: &str = "the kernel refused a `Nat` numeral because its size exceeds the maximum; increase the LEAN_NAT_MAX_SIZE environment variable to allow it";

/// Lean's kernel's refusal of a `Nat.pow` whose result would be past `LEAN_NAT_MAX_SIZE` (spec 014
/// FR31: its words).
pub(crate) const POW_TOO_BIG: &str = "the kernel refused to evaluate `Nat.pow` because the result would exceed the maximum numeral size; increase the LEAN_NAT_MAX_SIZE environment variable to allow it";

pub(crate) fn nat_bytes(v: &BigUint) -> usize {
    (v.bits() as usize).div_ceil(64).max(1) * 8
}

/// One kernel worker: a term store overlay, caches and a local context. Its reductions are
/// generic over their context `C` (spec 014 FR18, [`crate::ctx`]); the kernel's is [`Kernel`].
pub struct Checker<'a, C = Kernel> {
    /// The context of the reductions.
    pub ctx: C,
    /// The term store.
    pub st: Local<'a>,
    /// The shared environment.
    pub env: &'a Env,
    /// Well-known names.
    pub names: Names,
    /// Constants of order `< limit` are visible.
    pub limit: u32,
    /// Constants of the inductive block being added.
    pub overlay: FxHashMap<NameId, Rc<ConstantInfo>>,
    /// Free variables, indexed by their id.
    pub lctx: Vec<LocalDecl>,
    /// For each free variable: its expression and whether a binder scope has it open.
    fvar_exprs: Vec<(ExprId, bool)>,
    /// The free variables binder scopes have open, outermost first: the local context Lean's kernel
    /// reports with a rejection (spec 014 FR31).
    open: Vec<u32>,
    /// The variables an inductive block's check made (its parameters, indices, fields), outermost
    /// first: Lean's inductive module keeps them in the local context it checks with (spec 014 FR31).
    pub ambient: Vec<u32>,
    /// A value is being checked with its own declaration visible ([`Rejection::in_value`]).
    pub in_value: bool,
    /// Canonical free variables by (binder node, instantiated domain).
    fvar_cache: FxHashMap<(u32, u32), u32>,
    /// Universe parameters allowed in the declaration being checked (`None`: any).
    pub lparams: Option<Vec<NameId>>,
    /// Safety of the declaration being checked.
    pub safety: DefinitionSafety,
    /// Lean v4.36.0's order in `inductive_reduce_rec`, the major premise reduced before structure
    /// eta, for the terms a query returns (spec 014 FR29); otherwise eta first, as Lean's master.
    pub v4_36_rec_order: bool,
    /// Lean's kernel's heartbeats (`check_system`'s ticks: one per `whnf_core`, `infer_type_core`
    /// and `is_def_eq_core`), the count so far and the limit past which the check stops with a
    /// deterministic timeout (0: none), as Lean's kernel counts them (spec 014 FR31).
    pub ticks: u64,
    /// The heartbeat limit (0: none).
    pub max_ticks: u64,
    /// The check stopped past `max_ticks`.
    pub timed_out: bool,
    /// Lean's kernel's recursion depth ([`Checker::lean_enter`]) and its limit (0: none).
    pub lean_depth: u32,
    /// The recursion depth past which the check stops with `deepRecursion` (0: none).
    pub max_lean_depth: u32,
    /// The check stopped past `max_lean_depth`.
    pub deep: bool,
    /// Lean v4.37.0's kernel rules where they differ from v4.36's (spec 036 FR2): proof
    /// irrelevance before `whnf_core`, structure eta against a constructor applied to fewer than
    /// all its arguments, a recursor's major premise left as it is when a proof and eta-expanded
    /// only for a recursor eliminating into all universes, an inductive block's types refused
    /// with loose bound variables.
    pub v4_37: bool,
    /// Under `diagnostics`, the unfoldings, by constant, as Lean's kernel counts them
    /// (`record_unfold`: a definition unfolded, a recursor or the quotient package reduced).
    pub unfolds: Option<FxHashMap<NameId, u64>>,
    eager_reduce: bool,
    infer_cache: [FxHashMap<u32, ExprId>; 2],
    whnf_core_cache: FxHashMap<u32, ExprId>,
    whnf_cache: FxHashMap<u32, ExprId>,
    unfold_cache: FxHashMap<u32, ExprId>,
    /// Where theorem values left out of the store come from, and those loaded into `st` this
    /// session (spec 014 FR12).
    theorem_values: Option<crate::TheoremSource>,
    loaded: FxHashMap<NameId, ExprId>,
    /// Where the constants `env` does not hold come from ([`Checker::set_loader`]), and what
    /// this session loaded (`None`: no such constant).
    pub(crate) loader: Option<&'a dyn crate::loader::DynLoading>,
    loaded_consts: FxHashMap<NameId, Option<Rc<ConstantInfo>>>,
    /// Constants held (by `env` or the block) whose related constants this session made sure of.
    related_done: FxHashSet<NameId>,
    /// The built-ins the environment holds, found once a session (spec 014 FR20).
    builtins: Option<crate::builtins::Builtins>,
    /// The declarations decoded into this session's overlay for a check
    /// ([`crate::nbe::Worker::check_decoded`]), by name, with their order.
    own_consts: FxHashMap<NameId, (Rc<ConstantInfo>, u32)>,
    /// Lean 4.38's flags of the inductive types of the block being added (spec 014 FR27),
    /// auxiliary ones for nested occurrences included, which the environment's table lacks.
    pub(crate) block_flags: FxHashMap<NameId, IndFlags>,
    /// `is_unit_like` of the types asked (spec 014 FR27), a cache like the others.
    unit_like: FxHashMap<ExprId, bool>,
    /// Sessions started (a decoded declaration's terms last until the next).
    pub(crate) epoch: u64,
    /// A lookup found no constant where the loader may have had one: a rejection that follows
    /// is no verdict.
    missed: std::cell::Cell<bool>,
    success: FxHashSet<u64>,
    failure: FxHashSet<u64>,
    depth: u32,
    stack_base: usize,
    stack_limit: usize,
    /// A theorem's value could not be loaded where the check would have unfolded it (spec 014
    /// FR15): a rejection after that is no verdict ([`Checker::settle`]).
    pub(crate) value_missing: bool,
    e: WellKnown,
}

/// The ids a checker interns in its overlay for itself (its names, its well-known terms): valid
/// as long as the overlay is ([`Checker::into_local`], [`Checker::with_ctx_on`]).
#[derive(Clone)]
pub struct CheckerSeed {
    names: Names,
    e: WellKnown,
}

/// Well-known expressions of the current store view.
#[derive(Clone)]
struct WellKnown {
    nat: ExprId,
    nat_zero: ExprId,
    nat_succ: ExprId,
    string: ExprId,
    string_of_list: ExprId,
    char_of_nat: ExprId,
    list_nil_char: ExprId,
    list_cons_char: ExprId,
    bool_true: ExprId,
    bool_false: ExprId,
    dont_care: ExprId,
}

impl WellKnown {
    fn new(st: &mut Local<'_>, n: &Names) -> WellKnown {
        let c = |st: &mut Local<'_>, name: NameId| st.mk_const(name, LevelsId::EMPTY);
        let zero_list = st.intern_levels(&[LevelId::ZERO]);
        let char_ty = c(st, n.char_);
        let nil = st.mk_const(n.list_nil, zero_list);
        let cons = st.mk_const(n.list_cons, zero_list);
        WellKnown {
            nat: c(st, n.nat),
            nat_zero: c(st, n.nat_zero),
            nat_succ: c(st, n.nat_succ),
            string: c(st, n.string),
            string_of_list: c(st, n.string_of_list),
            char_of_nat: c(st, n.char_of_nat),
            list_nil_char: st.mk_app(nil, char_ty),
            list_cons_char: st.mk_app(cons, char_ty),
            bool_true: c(st, n.bool_true),
            bool_false: c(st, n.bool_false),
            // A placeholder no declaration can be (the anonymous name: spec 014 FR20).
            dont_care: c(st, NameId::ANONYMOUS),
        }
    }
}

impl<'a> Checker<'a, Kernel> {
    /// A kernel checker over `base` and `env`.
    pub fn new(base: &'a Frozen, env: &'a Env) -> Checker<'a> {
        Checker::with_ctx(base, env, Kernel)
    }

    /// [`Checker::new`] with a loader ([`Checker::set_loader`]).
    pub fn with_loader<L: crate::loader::EnvLoader + 'a>(
        base: &'a Frozen,
        env: &'a Env,
        loading: &'a crate::loader::Loading<L>,
    ) -> Checker<'a> {
        let mut c = Checker::new(base, env);
        c.set_loader(loading);
        c
    }

    /// The declarations `decode` writes into this checker's overlay (at orders 1.., index 0 never
    /// checked), checked one after another by the reference port alone: the check whose rejection
    /// the bridge reports as Lean's kernel does (spec 014 FR31).
    pub fn check_own_decoded(
        &mut self,
        decode: impl FnOnce(&mut Local<'a>) -> Vec<ExportDecl>,
    ) -> R<()> {
        let decls = decode(&mut self.st);
        self.set_own(&decls);
        let mut r = Ok(());
        for k in 1..decls.len() {
            r = crate::check_decl(self, &decls, k);
            if r.is_err() {
                break;
            }
        }
        self.clear_own();
        r
    }

    /// [`Checker::add_inductive`] of the block `decode` writes into this checker's overlay (its
    /// terms dropped with the session; spec 014 FR15).
    pub fn add_inductive_decoded(
        &mut self,
        decode: impl FnOnce(&mut Local<'a>) -> crate::inductive::IndDecl,
    ) -> R<Vec<ConstantInfo>> {
        let d = decode(&mut self.st);
        self.add_inductive(&d)
    }
}

impl<'a, C: ReduceCtx> Checker<'a, C> {
    /// A checker over `base` and `env` whose reductions ask `ctx` (spec 014 FR18).
    pub fn with_ctx(base: &'a Frozen, env: &'a Env, ctx: C) -> Checker<'a, C> {
        Self::with_ctx_on(base.local(), env, ctx, None)
    }

    /// The checker's overlay, with the ids it interned there for itself, for a later session
    /// ([`Checker::with_ctx_on`]).
    pub fn into_local(self) -> (slean_term::Local<'a>, CheckerSeed) {
        let seed = CheckerSeed {
            names: self.names,
            e: self.e,
        };
        (self.st, seed)
    }

    /// [`Checker::with_ctx`] on the overlay `st` kept from an earlier session on the same store,
    /// with the ids that session's checker interned there (`seed`: interned again when `None`).
    pub fn with_ctx_on(
        st: slean_term::Local<'a>,
        env: &'a Env,
        ctx: C,
        seed: Option<CheckerSeed>,
    ) -> Checker<'a, C> {
        let mut st = st;
        let (names, e) = match seed {
            Some(s) => (s.names, s.e),
            None => {
                let names = Names::new(&mut st);
                let e = WellKnown::new(&mut st, &names);
                (names, e)
            }
        };
        let mut c = Checker {
            ctx,
            st,
            env,
            names,
            limit: u32::MAX,
            overlay: FxHashMap::default(),
            lctx: Vec::new(),
            fvar_exprs: Vec::new(),
            open: Vec::new(),
            ambient: Vec::new(),
            in_value: false,
            fvar_cache: FxHashMap::default(),
            lparams: None,
            safety: DefinitionSafety::Safe,
            v4_36_rec_order: false,
            v4_37: false,
            ticks: 0,
            max_ticks: 0,
            timed_out: false,
            lean_depth: 0,
            max_lean_depth: 0,
            deep: false,
            unfolds: None,
            eager_reduce: false,
            infer_cache: [FxHashMap::default(), FxHashMap::default()],
            whnf_core_cache: FxHashMap::default(),
            whnf_cache: FxHashMap::default(),
            unfold_cache: FxHashMap::default(),
            theorem_values: None,
            loaded: FxHashMap::default(),
            loader: None,
            loaded_consts: FxHashMap::default(),
            related_done: FxHashSet::default(),
            builtins: None,
            own_consts: FxHashMap::default(),
            block_flags: FxHashMap::default(),
            unit_like: FxHashMap::default(),
            epoch: 0,
            missed: std::cell::Cell::new(false),
            success: FxHashSet::default(),
            failure: FxHashSet::default(),
            depth: 0,
            stack_base: 0,
            stack_limit: 0,
            value_missing: false,
            e,
        };
        c.set_stack_room(DEFAULT_STACK_ROOM);
        c
    }

    /// Uses `values` for the theorem values left out of the store.
    pub fn set_theorem_values(&mut self, values: Option<crate::TheoremSource>) {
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
            if self.loader.is_some() {
                return self.load_value(name);
            }
            return decline("the value of a theorem is not available");
        };
        let e = match src.0.value(name, &mut self.st) {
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
    /// overlay (once a session).
    pub(crate) fn def_value(&mut self, name: NameId, v: ExprId) -> R<ExprId> {
        if v != ExprId::NONE {
            return Ok(v);
        }
        if let Some(&e) = self.loaded.get(&name) {
            return Ok(e);
        }
        self.load_value(name)
    }

    #[cold]
    #[inline(never)]
    fn load_value(&mut self, name: NameId) -> R<ExprId> {
        let Some(loader) = self.loader else {
            return decline("the value of a definition is not available");
        };
        let e = match loader.load_value(name, &mut self.st) {
            Ok(e) => e,
            Err(m) => {
                return decline(format!(
                    "the value of '{}' could not be loaded: {m}",
                    self.st.name_to_string(name)
                ));
            }
        };
        if self.st.expr(e).loose_bvar_range() == u32::MAX {
            return decline(crate::TOO_DEEP);
        }
        self.loaded.insert(name, e);
        Ok(e)
    }

    /// Drops every local term and every cache (local ids become invalid).
    pub fn reset_session(&mut self) {
        self.reset(None);
    }

    /// [`Checker::reset_session`] for a checker reused declaration after declaration (a native
    /// Meta core's, spec 014 FR19): its overlay and caches also give back the room a large
    /// declaration grew them to past `keep` entries ([`Local::clear_and_shrink`]).
    pub fn reset_declaration(&mut self, keep: usize) {
        self.reset(Some(keep));
    }

    fn reset(&mut self, shrink: Option<usize>) {
        self.clear_caches();
        self.builtins = None;
        self.lctx.clear();
        self.fvar_exprs.clear();
        self.open.clear();
        self.ambient.clear();
        self.in_value = false;
        self.fvar_cache.clear();
        self.overlay.clear();
        self.loaded.clear();
        self.loaded_consts.clear();
        self.related_done.clear();
        self.own_consts.clear();
        self.epoch += 1;
        match shrink {
            None => self.st.clear(),
            Some(keep) => {
                self.st.clear_and_shrink(keep);
                self.shrink_tables(keep.max(1));
            }
        }
        self.names = Names::new(&mut self.st);
        self.e = WellKnown::new(&mut self.st, &self.names);
    }

    /// Makes again, empty, every cleared table with room for more than `4 * keep` entries.
    fn shrink_tables(&mut self, keep: usize) {
        fn map<K, V>(m: &mut FxHashMap<K, V>, keep: usize) {
            if m.capacity() > 4 * keep {
                *m = FxHashMap::default();
            }
        }
        fn set<K>(s: &mut FxHashSet<K>, keep: usize) {
            if s.capacity() > 4 * keep {
                *s = FxHashSet::default();
            }
        }
        fn vec<T>(v: &mut Vec<T>, keep: usize) {
            if v.capacity() > 4 * keep {
                *v = Vec::new();
            }
        }
        for m in &mut self.infer_cache {
            map(m, keep);
        }
        map(&mut self.whnf_core_cache, keep);
        map(&mut self.whnf_cache, keep);
        map(&mut self.unfold_cache, keep);
        map(&mut self.fvar_cache, keep);
        set(&mut self.success, keep);
        set(&mut self.failure, keep);
        vec(&mut self.lctx, keep);
        vec(&mut self.fvar_exprs, keep);
    }

    /// What the session loaded, for a later session ([`Checker::put_session`]).
    pub fn take_session(&mut self) -> Session {
        Session {
            loaded: std::mem::take(&mut self.loaded),
            loaded_consts: std::mem::take(&mut self.loaded_consts),
            related_done: std::mem::take(&mut self.related_done),
            unfold: std::mem::take(&mut self.unfold_cache),
        }
    }

    /// Continues with what `s` loaded ([`Checker::take_session`]).
    pub fn put_session(&mut self, s: Session) {
        self.loaded = s.loaded;
        self.loaded_consts = s.loaded_consts;
        self.related_done = s.related_done;
        self.unfold_cache = s.unfold;
    }

    /// Exchanges the checker's caches of reduction facts with `c`'s: a context whose rules
    /// change (Meta's transparency, its configuration) keeps a set per rule set instead of
    /// clearing them. The constants' values at universe levels do not depend on the rules: they
    /// stay.
    pub fn swap_caches(&mut self, c: &mut Caches) {
        std::mem::swap(&mut self.infer_cache, &mut c.infer);
        std::mem::swap(&mut self.whnf_core_cache, &mut c.whnf_core);
        std::mem::swap(&mut self.whnf_cache, &mut c.whnf);
        std::mem::swap(&mut self.success, &mut c.success);
        std::mem::swap(&mut self.failure, &mut c.failure);
        std::mem::swap(&mut self.unit_like, &mut c.unit_like);
    }

    /// Clears the caches (but keeps local terms).
    pub fn clear_caches(&mut self) {
        self.infer_cache[0].clear();
        self.infer_cache[1].clear();
        self.whnf_core_cache.clear();
        self.whnf_cache.clear();
        self.unfold_cache.clear();
        self.success.clear();
        self.failure.clear();
        self.unit_like.clear();
    }

    /// Clears the caches whose entries depend on the declaration being checked.
    pub fn begin_declaration(&mut self, lparams: Option<Vec<NameId>>, safety: DefinitionSafety) {
        self.infer_cache[0].clear();
        self.lparams = lparams;
        self.safety = safety;
        self.eager_reduce = false;
    }

    // -----------------------------------------------------------------------------
    // Environment access
    // -----------------------------------------------------------------------------

    /// The constant named `n`, if visible.
    #[inline]
    pub fn find_const(&self, n: NameId) -> Option<CRef<'a>> {
        if !self.overlay.is_empty()
            && let Some(c) = self.overlay.get(&n)
        {
            return Some(CRef::Over(c.clone()));
        }
        // A check's own constants, after the block being added (which holds the block's).
        if !self.own_consts.is_empty()
            && let Some((c, order)) = self.own_consts.get(&n)
        {
            return (*order < self.limit).then(|| CRef::Over(c.clone()));
        }
        let env: &'a Env = self.env;
        match env.get(n) {
            Some(e) if e.order < self.limit => Some(CRef::Env(&e.info)),
            Some(_) => None,
            None if self.loader.is_some() => match self.loaded_consts.get(&n) {
                Some(c) => c.clone().map(CRef::Over),
                None => {
                    self.missed.set(true);
                    None
                }
            },
            None => None,
        }
    }

    /// Loads the constants this checker's environment does not hold from `loading` (spec 014
    /// FR15): each the first time a check needs it in a session, its terms in `st`, with
    /// order 0. A rejection that follows a lookup no load answered declines
    /// ([`Checker::loaded_verdict`]).
    pub fn set_loader<L: crate::loader::EnvLoader + 'a>(
        &mut self,
        loading: &'a crate::loader::Loading<L>,
    ) {
        if L::LOADS {
            self.loader = Some(loading);
        }
    }

    /// Loads constant `n` unless the environment, the block or this session has it already
    /// (nothing without a loader), with the constants its record names (an inductive's
    /// constructors and block, a constructor's inductive, a recursor's block and its rules'
    /// constructors).
    #[inline]
    pub(crate) fn ensure(&mut self, n: NameId) -> R<()> {
        if self.loader.is_none()
            || self.loaded_consts.contains_key(&n)
            || self.related_done.contains(&n)
        {
            return Ok(());
        }
        let env: &'a Env = self.env;
        let held = match self
            .overlay
            .get(&n)
            .or_else(|| self.own_consts.get(&n).map(|x| &x.0))
        {
            Some(c) => Some(crate::loader::related(c)),
            None => env.get(n).map(|e| crate::loader::related(&e.info)),
        };
        match held {
            // Held, but perhaps without what its record names.
            Some(related) => {
                self.related_done.insert(n);
                for m in related {
                    self.ensure(m)?;
                }
                Ok(())
            }
            None => self.load_const(n),
        }
    }

    #[cold]
    #[inline(never)]
    fn load_const(&mut self, n: NameId) -> R<()> {
        let Some(loader) = self.loader else {
            return Ok(());
        };
        // The anonymous name never resolves (spec 014 FR20, [`crate::Env::add`]).
        if n == NameId::ANONYMOUS {
            self.loaded_consts.insert(n, None);
            return Ok(());
        }
        let c = match loader.load_info(n, &mut self.st) {
            Ok(c) => c.map(Rc::new),
            Err(m) => {
                return decline(format!(
                    "constant '{}' could not be loaded: {m}",
                    self.st.name_to_string(n)
                ));
            }
        };
        self.loaded_consts.insert(n, c.clone());
        let Some(c) = c else {
            return Ok(());
        };
        let mut terms = vec![c.cval().ty];
        match &*c {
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
        for m in crate::loader::related(&c) {
            self.ensure(m)?;
        }
        Ok(())
    }

    /// [`Checker::ensure`] of the constant at the head of `e`'s application spine, if any.
    pub(crate) fn ensure_head(&mut self, e: ExprId) -> R<()> {
        if self.loader.is_none() {
            return Ok(());
        }
        let mut f = e;
        while let ExprView::App(g, _) = self.st.expr_view(f) {
            f = g;
        }
        match self.st.expr_view(f) {
            ExprView::Const(n, _) => self.ensure(n),
            _ => Ok(()),
        }
    }

    /// Holds the declarations `1..` of `decls`, decoded into this session's overlay, as the
    /// check's own constants, each at its order.
    pub(crate) fn set_own(&mut self, decls: &[ExportDecl]) {
        self.own_consts.clear();
        for (k, d) in decls.iter().enumerate().skip(1) {
            for c in crate::loader::constants_of(d) {
                // The anonymous name never resolves (spec 014 FR20, [`crate::Env::add`]).
                if c.name() != NameId::ANONYMOUS {
                    self.own_consts.insert(c.name(), (Rc::new(c), k as u32));
                }
            }
        }
    }

    /// Forgets the own constants of the last [`Checker::set_own`].
    pub(crate) fn clear_own(&mut self) {
        self.own_consts.clear();
    }

    /// The constant named `n` among the check's own constants or the environment's, whatever
    /// its order.
    pub(crate) fn own_or_env(&self, n: NameId) -> Option<ConstantInfo> {
        match self.own_consts.get(&n) {
            Some((c, _)) => Some((**c).clone()),
            None => self.env.get(n).map(|e| e.info.clone()),
        }
    }

    /// `r` as a verdict: with a loader, a rejection after a lookup no load answered is a
    /// decline. Clears the mark.
    pub(crate) fn loaded_verdict<T>(&self, r: R<T>) -> R<T> {
        let missed = self.missed.replace(false);
        match r {
            Err(mut e) if missed && e.failure != Failure::Decline => {
                e.failure = Failure::Decline;
                Err(e)
            }
            r => r,
        }
    }

    /// The constant named `n`, or an "unknown constant" rejection.
    pub fn get_const(&self, n: NameId) -> R<CRef<'a>> {
        match self.find_const(n) {
            Some(c) => Ok(c),
            None => self.reject_at(
                format!("unknown constant '{}'", self.st.name_to_string(n)),
                Detail::UnknownConstant(n),
            ),
        }
    }

    /// Whether `n` is a visible constructor.
    fn is_constructor(&self, n: NameId) -> bool {
        matches!(self.find_const(n).as_deref(), Some(ConstantInfo::Ctor(_)))
    }

    /// Lean 4.38's flags of inductive type `n` (spec 014 FR27): the block being added's, or the
    /// export's; none from Lean v4.36.
    pub fn flags_of(&self, n: NameId) -> Option<IndFlags> {
        if !self.env.renovated() {
            return None;
        }
        self.block_flags
            .get(&n)
            .copied()
            .or_else(|| self.env.ind_flags(n))
    }

    /// Lean's `is_non_rec_structure`.
    pub fn is_non_rec_structure(&self, n: NameId) -> bool {
        match self.find_const(n).as_deref() {
            Some(ConstantInfo::Induct(v)) => v.ctors.len() == 1 && v.num_indices == 0 && !v.is_rec,
            _ => false,
        }
    }

    fn quot_initialized(&self) -> bool {
        matches!(
            self.find_const(self.names.quot).as_deref(),
            Some(ConstantInfo::Quot(_))
        )
    }

    /// Whether `c` is the quotient package's constant of kind `k`.
    fn is_quot_const(&self, c: NameId, k: QuotKind) -> bool {
        matches!(self.find_const(c).as_deref(), Some(ConstantInfo::Quot(q)) if q.kind == k)
    }

    /// Constant `n`, whatever its order: the environment's, the check's own or a loaded one
    /// (not a block being added).
    fn find_const_any(&self, n: NameId) -> Option<ConstantInfo> {
        if let Some((c, _)) = self.own_consts.get(&n) {
            return Some((**c).clone());
        }
        if let Some(e) = self.env.get(n) {
            return Some(e.info.clone());
        }
        self.loaded_consts
            .get(&n)
            .and_then(|c| c.as_deref().cloned())
    }

    /// The built-ins the environment holds (spec 014 FR20), found once a session.
    fn builtins(&mut self) -> crate::builtins::Builtins {
        if let Some(b) = self.builtins {
            return b;
        }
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
            if self.ensure(c).is_ok()
                && let Some(ci) = self.find_const_any(c)
            {
                found.insert(c, ci);
            }
        }
        let b = crate::builtins::Builtins::of(&self.st, &n, &|c| found.get(&c).cloned());
        self.builtins = Some(b);
        b
    }

    /// Whether the `Nat` operation named `c` is the built-in the kernel computes.
    fn builtin_nat_op(&mut self, c: NameId) -> bool {
        let ops = crate::builtins::nat_ops(&self.names);
        let b = self.builtins();
        ops.iter()
            .position(|&x| x == c)
            .is_some_and(|i| b.nat_op(i))
    }

    /// A literal's type, `Nat` or `String` (spec 014 FR20): a use of that constant as one
    /// written (declared before the declaration, safe for it), which must be the built-in.
    fn lit_type(&mut self, nat: bool, infer_only: bool) -> R<ExprId> {
        let c = if nat { self.e.nat } else { self.e.string };
        self.infer_constant(c, infer_only)?;
        let b = self.builtins();
        if !(if nat { b.nat } else { b.string }) {
            return reject(format!(
                "'{}' is not the built-in type a literal needs",
                if nat { "Nat" } else { "String" }
            ));
        }
        Ok(c)
    }

    // -----------------------------------------------------------------------------
    // Small helpers on terms
    // -----------------------------------------------------------------------------

    /// A short rendering of `e` for error messages (depth-limited).
    pub fn pp(&self, e: ExprId) -> String {
        let mut s = String::new();
        self.pp_into(e, 12, &mut s);
        shorten(&mut s, 2000);
        s
    }

    fn pp_into(&self, e: ExprId, depth: u32, out: &mut String) {
        use std::fmt::Write;
        if depth == 0 {
            out.push('…');
            return;
        }
        match self.view(e) {
            ExprView::BVar(i) => {
                let _ = write!(out, "#{i}");
            }
            ExprView::FVar(FVarId(i)) => {
                let n = self
                    .lctx
                    .get(i as usize)
                    .map_or_else(|| "?".into(), |d| self.st.name_to_string(d.name));
                let _ = write!(out, "{n}@{i}");
            }
            ExprView::MVar(n) => {
                let _ = write!(out, "?{}", self.st.name_to_string(n));
            }
            ExprView::Sort(l) => {
                let _ = write!(out, "Sort({})", self.pp_level(l));
            }
            ExprView::Const(c, ls) => {
                out.push_str(&self.st.name_to_string(c));
                let ls = self.st.levels(ls);
                if !ls.is_empty() {
                    out.push_str(".{");
                    for (i, &l) in ls.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        out.push_str(&self.pp_level(l));
                    }
                    out.push('}');
                }
            }
            ExprView::App(..) => {
                let (f, args) = self.spine(e);
                out.push('(');
                self.pp_into(f, depth - 1, out);
                for a in args {
                    out.push(' ');
                    self.pp_into(a, depth - 1, out);
                }
                out.push(')');
            }
            ExprView::Lam(n, t, b, _) | ExprView::Pi(n, t, b, _) => {
                let lam = self.kind(e) == ExprKind::Lam;
                let _ = write!(
                    out,
                    "{}({} : ",
                    if lam { "fun " } else { "Π " },
                    self.st.name_to_string(n)
                );
                self.pp_into(t, depth - 1, out);
                out.push_str(if lam { ") => " } else { ") → " });
                self.pp_into(b, depth - 1, out);
            }
            ExprView::Let(n, t, v, b, _) => {
                let _ = write!(out, "let {} : ", self.st.name_to_string(n));
                self.pp_into(t, depth - 1, out);
                out.push_str(" := ");
                self.pp_into(v, depth - 1, out);
                out.push_str("; ");
                self.pp_into(b, depth - 1, out);
            }
            ExprView::NatSmall(v) => {
                let _ = write!(out, "{v}");
            }
            ExprView::NatBig(n) => {
                let _ = write!(out, "{}", self.st.nat(n));
            }
            ExprView::Str(s) => {
                let _ = write!(out, "{:?}", self.st.str(s));
            }
            ExprView::MData(_, x) => self.pp_into(x, depth, out),
            ExprView::Proj(s, i, x) => {
                self.pp_into(x, depth - 1, out);
                let _ = write!(out, ".{}[{}]", i + 1, self.st.name_to_string(s));
            }
        }
    }

    fn pp_level(&self, l: LevelId) -> String {
        match self.st.level_view(l) {
            LevelView::Zero => "0".into(),
            LevelView::Succ(_) => {
                let (b, k) = self.st.to_offset(l);
                if b == LevelId::ZERO {
                    format!("{k}")
                } else {
                    format!("{}+{k}", self.pp_level(b))
                }
            }
            LevelView::Max(a, b) => format!("max({}, {})", self.pp_level(a), self.pp_level(b)),
            LevelView::IMax(a, b) => format!("imax({}, {})", self.pp_level(a), self.pp_level(b)),
            LevelView::Param(n) | LevelView::MVar(n) => self.st.name_to_string(n),
        }
    }

    #[inline]
    fn kind(&self, e: ExprId) -> ExprKind {
        self.st.expr(e).kind()
    }

    #[inline]
    fn view(&self, e: ExprId) -> ExprView {
        self.st.expr_view(e)
    }

    fn is_const_named(&self, e: ExprId, n: NameId) -> bool {
        matches!(self.view(e), ExprView::Const(c, _) if c == n)
    }

    /// Whether `e` is the constant `n` without universe levels, compared by name and levels (a
    /// bulk-loaded store can hold one term under several ids).
    fn is_const0(&self, e: ExprId, n: NameId) -> bool {
        matches!(self.view(e), ExprView::Const(c, ls) if c == n && self.st.levels(ls).is_empty())
    }

    fn spine(&self, e: ExprId) -> (ExprId, Vec<ExprId>) {
        let mut args = Vec::new();
        let f = self.st.app_spine(e, &mut args);
        (f, args)
    }

    /// A fresh free variable.
    pub fn mk_local_decl(&mut self, name: NameId, ty: ExprId, bi: BinderInfo) -> ExprId {
        let id = self.lctx.len() as u32;
        self.lctx.push(LocalDecl {
            name,
            ty,
            value: None,
            bi,
        });
        let fv = self.st.mk_fvar(FVarId(id));
        self.fvar_exprs.push((fv, false));
        fv
    }

    /// A fresh `let` variable.
    pub fn mk_let_decl(&mut self, name: NameId, ty: ExprId, value: ExprId) -> ExprId {
        let id = self.lctx.len() as u32;
        self.lctx.push(LocalDecl {
            name,
            ty,
            value: Some(value),
            bi: BinderInfo::Default,
        });
        let fv = self.st.mk_fvar(FVarId(id));
        self.fvar_exprs.push((fv, false));
        fv
    }

    /// The free variable that opens the binder node `binder` (a `fun`, `Pi` or `let`)
    /// whose instantiated domain is `dom` (and value `value` for a `let`).
    ///
    /// The variable is canonical: opening the same binder with the same domain again
    /// gives the same variable, so the instantiated bodies are the same terms and every
    /// cache keyed by them hits. Its type is part of the key, so cached facts stay true.
    /// A variable already open in an enclosing scope is never handed out twice (that
    /// would capture); a fresh one is used instead. Close it with `close_fvars`.
    fn open_binder(
        &mut self,
        binder: ExprId,
        name: NameId,
        dom: ExprId,
        bi: BinderInfo,
        value: Option<ExprId>,
    ) -> ExprId {
        let key = (binder.raw(), dom.raw());
        if let Some(&i) = self.fvar_cache.get(&key) {
            let i = i as usize;
            if !self.fvar_exprs[i].1 && self.lctx[i].value == value {
                self.fvar_exprs[i].1 = true;
                self.open.push(i as u32);
                return self.fvar_exprs[i].0;
            }
            let fv = match value {
                Some(v) => self.mk_let_decl(name, dom, v),
                None => self.mk_local_decl(name, dom, bi),
            };
            self.fvar_exprs.last_mut().expect("pushed").1 = true;
            self.open.push((self.fvar_exprs.len() - 1) as u32);
            return fv;
        }
        let fv = match value {
            Some(v) => self.mk_let_decl(name, dom, v),
            None => self.mk_local_decl(name, dom, bi),
        };
        let i = self.fvar_exprs.len() - 1;
        self.fvar_exprs[i].1 = true;
        self.open.push(i as u32);
        self.fvar_cache.insert(key, i as u32);
        fv
    }

    /// `e` with the free variables `fvars` replaced by loose bound variables, the last one
    /// `#0` (a context building `fun fvars => e`, Meta's `mkLambdaFVars`).
    pub fn abstract_fvars(&mut self, e: ExprId, fvars: &[ExprId]) -> ExprId {
        abstract_fvars(&mut self.st, e, fvars)
    }

    /// The value of the definition, theorem or opaque constant `c` (loaded when the store
    /// deferred it).
    pub fn constant_value(&mut self, c: NameId) -> Option<ExprId> {
        let d = self.find_or_load_const(c)?;
        let v = d.value()?;
        let n = d.name();
        self.def_value(n, v).ok()
    }

    /// `e.instantiateRev subst`: loose bound variable `i` becomes `subst[n - 1 - i]` (Meta's
    /// telescopes, type class resolution's `getSubgoals`).
    pub fn instantiate_rev(&mut self, e: ExprId, subst: &[ExprId]) -> ExprId {
        instantiate_rev(&mut self.st, e, subst)
    }

    /// `e.hasLooseBVar i`.
    pub fn has_loose_bvar(&self, e: ExprId, i: u32) -> bool {
        has_loose_bvar(&self.st, e, i)
    }

    /// `e.lowerLooseBVars s d`.
    pub fn lower_loose_bvars(&mut self, e: ExprId, s: u32, d: u32) -> ExprId {
        lower_loose_bvars(&mut self.st, e, s, d)
    }

    /// One delta step at the head of `e` under the context's rules ([`ReduceCtx::delta`], else
    /// the kernel's unfolding when [`ReduceCtx::unfold_ok`] allows it): Meta's
    /// `unfoldDefinition?` for a context that implements Meta's delta.
    pub fn unfold_definition_ctx(&mut self, e: ExprId) -> R<Option<ExprId>> {
        Ok(match C::delta(self, e)? {
            crate::ctx::Delta::Kernel => self.unfold_definition(e),
            crate::ctx::Delta::To(next) => Some(next),
            crate::ctx::Delta::Stop => None,
        })
    }

    /// Ends the scopes of free variables opened by `open_binder`.
    fn close_fvars(&mut self, fvars: &[ExprId]) {
        for &fv in fvars {
            if let ExprView::FVar(FVarId(i)) = self.view(fv)
                && let Some(slot) = self.fvar_exprs.get_mut(i as usize)
            {
                slot.1 = false;
                if let Some(p) = self.open.iter().rposition(|&j| j == i) {
                    self.open.remove(p);
                }
            }
        }
    }

    /// A rejection Lean's kernel reports as `detail` says, with the local context of the binders
    /// being checked (spec 014 FR31).
    pub fn reject_at<T>(&self, msg: impl Into<String>, detail: Detail) -> R<T> {
        Err(Box::new(KernelError {
            failure: Failure::Reject,
            msg: msg.into(),
            detail: Some(Box::new(Rejection {
                detail,
                lctx: self
                    .ambient
                    .iter()
                    .chain(&self.open)
                    .map(|&i| (i, self.lctx[i as usize]))
                    .collect(),
                in_value: self.in_value,
                declared: self.overlay.values().map(|c| (**c).clone()).collect(),
            })),
        }))
    }

    /// The local declaration of a free variable expression: the checker's own, or with
    /// [`FOREIGN_FVAR`] the context's ([`ReduceCtx::foreign_local_decl`]).
    pub fn local_decl(&self, fvar: ExprId) -> Option<LocalDecl> {
        match self.view(fvar) {
            ExprView::FVar(FVarId(i)) => {
                if C::FOREIGN_FVARS && i & FOREIGN_FVAR != 0 {
                    return self.ctx.foreign_local_decl(FVarId(i));
                }
                self.lctx.get(i as usize).copied()
            }
            _ => None,
        }
    }

    fn is_let_fvar(&self, e: ExprId) -> bool {
        self.local_decl(e).is_some_and(|d| d.value.is_some())
    }

    /// `local_ctx::mk_binding`: abstracts `fvars` out of `b`, as `Pi`s (or `fun`s) and
    /// `let`s for `let` variables.
    pub fn mk_binding(
        &mut self,
        fvars: &[ExprId],
        b: ExprId,
        lambda: bool,
        remove_dead_let: bool,
    ) -> ExprId {
        let mut r = abstract_fvars(&mut self.st, b, fvars);
        let mut i = fvars.len();
        while i > 0 {
            i -= 1;
            let decl = self
                .local_decl(fvars[i])
                .expect("a free variable of this checker");
            if let Some(val) = decl.value {
                if !remove_dead_let || has_loose_bvar(&self.st, r, 0) {
                    let ty = abstract_fvars(&mut self.st, decl.ty, &fvars[..i]);
                    let value = abstract_fvars(&mut self.st, val, &fvars[..i]);
                    r = self.st.mk_let(decl.name, ty, value, r, false);
                } else {
                    r = lower_loose_bvars(&mut self.st, r, 1, 1);
                }
            } else {
                let ty = abstract_fvars(&mut self.st, decl.ty, &fvars[..i]);
                r = if lambda {
                    self.st.mk_lam(decl.name, ty, r, decl.bi)
                } else {
                    self.st.mk_pi(decl.name, ty, r, decl.bi)
                };
            }
        }
        r
    }

    /// `Pi fvars, e`
    pub fn mk_pi(&mut self, fvars: &[ExprId], e: ExprId) -> ExprId {
        self.mk_binding(fvars, e, false, false)
    }

    /// `fun fvars => e`
    pub fn mk_lambda(&mut self, fvars: &[ExprId], e: ExprId) -> ExprId {
        self.mk_binding(fvars, e, true, false)
    }

    fn enter(&mut self) -> R<()> {
        self.depth += 1;
        let marker = 0u8;
        let sp = std::hint::black_box(&marker) as *const u8 as usize;
        if self.stack_base.saturating_sub(sp) > self.stack_limit {
            self.depth -= 1;
            return decline("deep recursion");
        }
        Ok(())
    }

    /// One level of Lean's kernel's recursion depth (`RecDepthGuard`), then one of its heartbeats
    /// ([`Checker::tick`]), at the entry of `whnf_core`, `infer_type_core` and `is_def_eq_core`:
    /// past `max_lean_depth`, `deepRecursion`, the check declined ([`Checker::deep`]).
    #[inline]
    fn lean_enter(&mut self) -> R<()> {
        self.lean_depth += 1;
        if self.max_lean_depth > 0 && self.lean_depth > self.max_lean_depth {
            self.lean_depth -= 1;
            self.deep = true;
            return decline("deep recursion");
        }
        if let Err(e) = self.tick() {
            self.lean_depth -= 1;
            return Err(e);
        }
        Ok(())
    }

    /// One of Lean's kernel's heartbeats (`check_system`): past `max_ticks`, a deterministic
    /// timeout, the check declined ([`Checker::timed_out`]).
    #[inline]
    fn tick(&mut self) -> R<()> {
        self.ticks += 1;
        if self.max_ticks > 0 && self.ticks > self.max_ticks {
            self.timed_out = true;
            return decline("deterministic timeout");
        }
        Ok(())
    }

    /// Where Lean's kernel makes a new `type_checker` (`add_inductive_fn::tc()`, the final checks of
    /// `add_inductive`), its caches start empty: with unfoldings counted, so do these, and the counts
    /// under `diagnostics` are Lean's (spec 014 FR15). Otherwise they stay, as they change no verdict.
    pub fn fresh_for_counts(&mut self) {
        if self.unfolds.is_none() {
            return;
        }
        for c in &mut self.infer_cache {
            c.clear();
        }
        self.whnf_core_cache.clear();
        self.whnf_cache.clear();
        self.unfold_cache.clear();
        self.unit_like.clear();
        self.success.clear();
        self.failure.clear();
    }

    /// Declares that the current thread's stack has `bytes` of room left for this
    /// checker; deeper recursion declines instead of overflowing.
    pub fn set_stack_room(&mut self, bytes: usize) {
        let marker = 0u8;
        self.stack_base = std::hint::black_box(&marker) as *const u8 as usize;
        self.stack_limit = bytes;
    }

    // -----------------------------------------------------------------------------
    // Type inference
    // -----------------------------------------------------------------------------

    /// Infers the type of `e` without checking it (`infer_type`).
    pub fn infer(&mut self, e: ExprId) -> R<ExprId> {
        self.infer_core(e, true)
    }

    /// Checks `e` and returns its type, with `lparams` as the allowed universe
    /// parameters (`check`).
    pub fn check(&mut self, e: ExprId, lparams: &[NameId]) -> R<ExprId> {
        let saved = self.lparams.replace(lparams.to_vec());
        let r = self.infer_core(e, false);
        self.lparams = saved;
        r
    }

    /// `check_ignore_undefined_universes` (`Kernel.check`, spec 014 FR29): checks `e` and returns its
    /// type, with every universe parameter allowed.
    pub fn check_ignore_undefined_universes(&mut self, e: ExprId) -> R<ExprId> {
        let saved = self.lparams.take();
        let r = self.infer_core(e, false);
        self.lparams = saved;
        r
    }

    fn check_level(&self, l: LevelId) -> R<()> {
        if let Some(ps) = &self.lparams
            && let Some(p) = self.st.undef_param(l, ps)
        {
            return reject_other(format!(
                "invalid reference to undefined universe level parameter '{}'",
                self.st.name_to_string(p)
            ));
        }
        Ok(())
    }

    /// `ensure_sort_core`
    pub fn ensure_sort(&mut self, e: ExprId) -> R<ExprId> {
        if self.kind(e) == ExprKind::Sort {
            return Ok(e);
        }
        let n = self.whnf(e)?;
        if self.kind(n) == ExprKind::Sort {
            Ok(n)
        } else {
            reject("type expected")
        }
    }

    /// `ensure_pi_core`
    pub fn ensure_pi(&mut self, e: ExprId) -> R<ExprId> {
        if self.kind(e) == ExprKind::Pi {
            return Ok(e);
        }
        let n = self.whnf(e)?;
        if self.kind(n) == ExprKind::Pi {
            Ok(n)
        } else {
            reject("function expected")
        }
    }

    /// [`Checker::ensure_sort`] of the type of `s`: Lean's `typeExpected` names `s` (spec 014 FR31).
    pub fn ensure_sort_for(&mut self, e: ExprId, s: ExprId) -> R<ExprId> {
        if self.kind(e) == ExprKind::Sort {
            return Ok(e);
        }
        let n = self.whnf(e)?;
        if self.kind(n) == ExprKind::Sort {
            Ok(n)
        } else {
            self.reject_at("type expected", Detail::TypeExpected(s))
        }
    }

    /// [`Checker::ensure_pi`] of the type of the term `s` makes: Lean's `funExpected` names it (spec 014
    /// FR31).
    fn ensure_pi_or(&mut self, e: ExprId, s: impl FnOnce(&mut Self) -> ExprId) -> R<ExprId> {
        if self.kind(e) == ExprKind::Pi {
            return Ok(e);
        }
        let n = self.whnf(e)?;
        if self.kind(n) == ExprKind::Pi {
            Ok(n)
        } else {
            let s = s(self);
            self.reject_at("function expected", Detail::FunExpected(s))
        }
    }

    /// `ensure_type`: the sort of the type of `e`.
    pub fn ensure_type(&mut self, e: ExprId) -> R<ExprId> {
        let t = self.infer(e)?;
        self.ensure_sort_for(t, e)
    }

    fn sort_level(&self, s: ExprId) -> LevelId {
        match self.view(s) {
            ExprView::Sort(l) => l,
            _ => unreachable!("sort expected"),
        }
    }

    fn infer_core(&mut self, e: ExprId, infer_only: bool) -> R<ExprId> {
        let node = *self.st.expr(e);
        if node.loose_bvar_range() > 0 {
            return reject_other(
                "type checker does not support loose bound variables, replace them with free variables before invoking it",
            );
        }
        self.lean_enter()?;
        let r = self.infer_core_entered(e, node, infer_only);
        self.lean_depth -= 1;
        r
    }

    fn infer_core_entered(&mut self, e: ExprId, node: ExprNode, infer_only: bool) -> R<ExprId> {
        let cacheable = self.cacheable(e);
        if cacheable && let Some(&r) = self.infer_cache[infer_only as usize].get(&e.raw()) {
            return Ok(r);
        }
        self.enter()?;
        let r = self.infer_uncached(e, node, infer_only);
        self.depth -= 1;
        let r = r?;
        if cacheable && self.ctx.caches_reliable() {
            self.infer_cache[infer_only as usize].insert(e.raw(), r);
        }
        Ok(r)
    }

    fn infer_uncached(&mut self, e: ExprId, node: ExprNode, infer_only: bool) -> R<ExprId> {
        match node.view() {
            // `infer_lit`: a numeral's size is checked as it enters the kernel.
            ExprView::NatSmall(v) => {
                self.check_nat_size(nat_bytes(&BigUint::from(v)))?;
                self.lit_type(true, infer_only)
            }
            ExprView::NatBig(n) => {
                self.check_nat_size(nat_bytes(self.st.nat(n)))?;
                self.lit_type(true, infer_only)
            }
            ExprView::Str(_) => self.lit_type(false, infer_only),
            ExprView::MData(_, x) => self.infer_core(x, infer_only),
            ExprView::Proj(..) => self.infer_proj(e, infer_only),
            ExprView::FVar(_) => match self.local_decl(e) {
                Some(d) => Ok(d.ty),
                None => reject_other("unknown free variable"),
            },
            ExprView::MVar(_) => {
                if C::MVARS
                    && let Some(t) = self.ctx.mvar_type(&mut self.st, e)
                {
                    return Ok(t);
                }
                reject_other("kernel type checker does not support meta variables")
            }
            ExprView::BVar(_) => unreachable!("loose bound variables are rejected above"),
            ExprView::Sort(l) => {
                if !infer_only {
                    self.check_level(l)?;
                }
                let sl = self.st.mk_succ(l);
                Ok(self.st.mk_sort(sl))
            }
            ExprView::Const(..) => self.infer_constant(e, infer_only),
            ExprView::Lam(..) => self.infer_lambda(e, infer_only),
            ExprView::Pi(..) => self.infer_pi(e, infer_only),
            ExprView::App(..) => self.infer_app(e, infer_only),
            ExprView::Let(..) => self.infer_let(e, infer_only),
        }
    }

    fn infer_constant(&mut self, e: ExprId, infer_only: bool) -> R<ExprId> {
        let ExprView::Const(c, us) = self.view(e) else {
            unreachable!()
        };
        self.ensure(c)?;
        let info = self.get_const(c)?;
        let ls: Vec<LevelId> = self.st.levels(us).to_vec();
        let cv = info.cval();
        if cv.level_params.len() != ls.len() {
            return reject_other(format!(
                "incorrect number of universe levels parameters for '{}', #{} expected, #{} provided",
                self.st.name_to_string(c),
                cv.level_params.len(),
                ls.len()
            ));
        }
        if !infer_only {
            if info.is_unsafe() && self.safety != DefinitionSafety::Unsafe {
                return reject_other(format!(
                    "invalid declaration, it uses unsafe declaration '{}'",
                    self.st.name_to_string(c)
                ));
            }
            if let ConstantInfo::Defn(d) = &*info
                && d.safety == DefinitionSafety::Partial
                && self.safety == DefinitionSafety::Safe
            {
                return reject_other(format!(
                    "invalid declaration, safe declaration must not contain partial declaration '{}'",
                    self.st.name_to_string(c)
                ));
            }
            for &l in &ls {
                self.check_level(l)?;
            }
        }
        let (ty, ps) = (cv.ty, cv.level_params.clone());
        Ok(instantiate_lparams(
            &mut self.st,
            ty,
            &ps,
            &ls,
            C::META_LEVELS,
        ))
    }

    fn infer_lambda(&mut self, e: ExprId, infer_only: bool) -> R<ExprId> {
        let mut fvars = Vec::new();
        let r = self.infer_lambda_in(e, infer_only, &mut fvars);
        self.close_fvars(&fvars);
        r
    }

    fn infer_lambda_in(
        &mut self,
        e: ExprId,
        infer_only: bool,
        fvars: &mut Vec<ExprId>,
    ) -> R<ExprId> {
        let mut cur = e;
        while let ExprView::Lam(n, d, b, bi) = self.view(cur) {
            let d = instantiate_rev(&mut self.st, d, fvars);
            if !infer_only {
                let t = self.infer_core(d, infer_only)?;
                self.ensure_sort_for(t, d)?;
            }
            let fv = self.open_binder(cur, n, d, bi, None);
            fvars.push(fv);
            cur = b;
        }
        let body = instantiate_rev(&mut self.st, cur, fvars);
        let r = self.infer_core(body, infer_only)?;
        let r = cheap_beta_reduce(&mut self.st, r);
        Ok(self.mk_pi(fvars, r))
    }

    fn infer_pi(&mut self, e: ExprId, infer_only: bool) -> R<ExprId> {
        let mut fvars = Vec::new();
        let r = self.infer_pi_in(e, infer_only, &mut fvars);
        self.close_fvars(&fvars);
        r
    }

    fn infer_pi_in(&mut self, e: ExprId, infer_only: bool, fvars: &mut Vec<ExprId>) -> R<ExprId> {
        let mut us = Vec::new();
        let mut cur = e;
        while let ExprView::Pi(n, d, b, bi) = self.view(cur) {
            let d = instantiate_rev(&mut self.st, d, fvars);
            let t = self.infer_core(d, infer_only)?;
            let t1 = self.ensure_sort_for(t, d)?;
            us.push(self.sort_level(t1));
            let fv = self.open_binder(cur, n, d, bi, None);
            fvars.push(fv);
            cur = b;
        }
        let body = instantiate_rev(&mut self.st, cur, fvars);
        let t = self.infer_core(body, infer_only)?;
        let s = self.ensure_sort_for(t, body)?;
        let mut r = self.sort_level(s);
        for &u in us.iter().rev() {
            r = self.st.mk_imax_simp(u, r);
        }
        Ok(self.st.mk_sort(r))
    }

    fn is_eager_reduce(&self, e: ExprId) -> bool {
        let (f, args) = self.spine(e);
        args.len() == 2 && self.is_const_named(f, self.names.eager_reduce)
    }

    fn infer_app(&mut self, e: ExprId, infer_only: bool) -> R<ExprId> {
        if !infer_only {
            // Lean checks `f a₁ … aₙ` one application at a time, instantiating the rest
            // of the function's type after each argument. Here the type keeps its
            // pending arguments, and only the domains compared with the arguments' types
            // are instantiated: the same terms are compared, without materializing the
            // telescope n times.
            let (f, args) = self.spine(e);
            let mut cur = self.infer_core(f, false)?;
            let mut j = 0;
            for i in 0..args.len() {
                if self.kind(cur) != ExprKind::Pi {
                    cur = instantiate_rev(&mut self.st, cur, &args[j..i]);
                    cur = self.ensure_pi_or(cur, |tc| tc.st.mk_apps(f, &args[..=i]))?;
                    j = i;
                }
                let ExprView::Pi(_, dom, body, _) = self.view(cur) else {
                    unreachable!()
                };
                let d_type = instantiate_rev(&mut self.st, dom, &args[j..i]);
                let a = args[i];
                let a_type = self.infer_core(a, false)?;
                let ok = if self.is_eager_reduce(a) {
                    let saved = std::mem::replace(&mut self.eager_reduce, true);
                    let r = self.is_def_eq(a_type, d_type);
                    self.eager_reduce = saved;
                    r?
                } else {
                    self.is_def_eq(a_type, d_type)?
                };
                if !ok {
                    let app = self.st.mk_apps(f, &args[..=i]);
                    // Lean's `appTypeMismatch` holds the function's type, instantiated.
                    let f_type = instantiate_rev(&mut self.st, cur, &args[j..i]);
                    return self.reject_at(
                        format!(
                            "application type mismatch: {}\nargument has type {}\nbut is expected to have type {}",
                            self.pp(app),
                            self.pp(a_type),
                            self.pp(d_type)
                        ),
                        Detail::AppTypeMismatch(app, f_type, a_type),
                    );
                }
                cur = body;
            }
            Ok(instantiate_rev(&mut self.st, cur, &args[j..]))
        } else {
            let (f, args) = self.spine(e);
            let mut f_type = self.infer_core(f, true)?;
            let mut j = 0;
            for i in 0..args.len() {
                if let ExprView::Pi(_, _, b, _) = self.view(f_type) {
                    f_type = b;
                } else {
                    f_type = instantiate_rev(&mut self.st, f_type, &args[j..i]);
                    f_type = self.ensure_pi(f_type)?;
                    f_type = self.st.expr(f_type).binder_body();
                    j = i;
                }
            }
            Ok(instantiate_rev(&mut self.st, f_type, &args[j..]))
        }
    }

    fn infer_let(&mut self, e: ExprId, infer_only: bool) -> R<ExprId> {
        let mut fvars = Vec::new();
        let r = self.infer_let_in(e, infer_only, &mut fvars);
        self.close_fvars(&fvars);
        r
    }

    fn infer_let_in(&mut self, e: ExprId, infer_only: bool, fvars: &mut Vec<ExprId>) -> R<ExprId> {
        let mut cur = e;
        while let ExprView::Let(n, t, v, b, _) = self.view(cur) {
            let ty = instantiate_rev(&mut self.st, t, fvars);
            let val = instantiate_rev(&mut self.st, v, fvars);
            if !infer_only {
                let tt = self.infer_core(ty, infer_only)?;
                self.ensure_sort_for(tt, ty)?;
                let vt = self.infer_core(val, infer_only)?;
                if !self.is_def_eq(vt, ty)? {
                    return self.reject_at(
                        format!(
                            "type mismatch at let-declaration '{}'",
                            self.st.name_to_string(n)
                        ),
                        Detail::LetTypeMismatch(n, vt, ty),
                    );
                }
            }
            let fv = self.open_binder(cur, n, ty, BinderInfo::Default, Some(val));
            fvars.push(fv);
            cur = b;
        }
        let body = instantiate_rev(&mut self.st, cur, fvars);
        let r = self.infer_core(body, infer_only)?;
        let r = cheap_beta_reduce(&mut self.st, r);
        Ok(self.mk_binding(fvars, r, false, true))
    }

    fn infer_proj(&mut self, e: ExprId, infer_only: bool) -> R<ExprId> {
        let ExprView::Proj(sname, idx, x) = self.view(e) else {
            unreachable!()
        };
        let xt = self.infer_core(x, infer_only)?;
        let ty = self.whnf(xt)?;
        let (i_head, args) = self.spine(ty);
        let ExprView::Const(i_name, i_levels) = self.view(i_head) else {
            return self.reject_at("invalid projection", Detail::InvalidProj(e));
        };
        if i_name != sname {
            return self.reject_at("invalid projection", Detail::InvalidProj(e));
        }
        self.ensure(i_name)?;
        let i_info = self.get_const(i_name)?;
        let ConstantInfo::Induct(i_val) = &*i_info else {
            return self.reject_at("invalid projection", Detail::InvalidProj(e));
        };
        // Lean 4.38 (spec 014 FR27): only a type declaring projections has them, and its
        // fields are no larger than it (an impredicative type cannot declare them).
        let renovated = self.flags_of(i_name);
        if renovated.is_some_and(|f| !f.has_projections) {
            return self.reject_at("invalid projection", Detail::InvalidProj(e));
        }
        if i_val.ctors.len() != 1 || args.len() != (i_val.num_params + i_val.num_indices) as usize {
            return self.reject_at("invalid projection", Detail::InvalidProj(e));
        }
        let nparams = i_val.num_params as usize;
        let c_info = self.get_const(i_val.ctors[0])?;
        let ls: Vec<LevelId> = self.st.levels(i_levels).to_vec();
        let (cty, cps) = (c_info.cval().ty, c_info.cval().level_params.clone());
        let mut r = instantiate_lparams(&mut self.st, cty, &cps, &ls, C::META_LEVELS);
        for &arg in args.iter().take(nparams) {
            r = self.whnf(r)?;
            let ExprView::Pi(_, _, b, _) = self.view(r) else {
                return self.reject_at("invalid projection", Detail::InvalidProj(e));
            };
            r = instantiate1(&mut self.st, b, arg);
        }
        let is_prop_type = renovated.is_none() && self.is_prop(ty)?;
        for i in 0..idx {
            r = self.whnf(r)?;
            let ExprView::Pi(_, d, b, _) = self.view(r) else {
                return self.reject_at("invalid projection", Detail::InvalidProj(e));
            };
            if self.st.expr(b).loose_bvar_range() > 0 {
                if is_prop_type && !self.is_prop(d)? {
                    return self.reject_at("invalid projection", Detail::InvalidProj(e));
                }
                let p = self.st.mk_proj(i_name, i, x);
                r = instantiate1(&mut self.st, b, p);
            } else {
                r = b;
            }
        }
        r = self.whnf(r)?;
        let ExprView::Pi(_, d, _, _) = self.view(r) else {
            return self.reject_at("invalid projection", Detail::InvalidProj(e));
        };
        if is_prop_type && !self.is_prop(d)? {
            return self.reject_at("invalid projection", Detail::InvalidProj(e));
        }
        Ok(d)
    }

    /// Whether `e` is a proposition (its type normalizes to `Prop`).
    pub fn is_prop(&mut self, e: ExprId) -> R<bool> {
        let t = self.infer(e)?;
        let s = self.ensure_sort_for(t, t)?;
        let l = self.sort_level(s);
        Ok(self.st.normalizes_to_zero(l))
    }

    // -----------------------------------------------------------------------------
    // Weak head normal form
    // -----------------------------------------------------------------------------

    /// Weak head normal form without delta reduction (`whnf_core`).
    pub fn whnf_core(&mut self, e: ExprId, cheap_rec: bool, cheap_proj: bool) -> R<ExprId> {
        self.lean_enter()?;
        let r = self.whnf_core_entered(e, cheap_rec, cheap_proj);
        self.lean_depth -= 1;
        r
    }

    fn whnf_core_entered(&mut self, e: ExprId, cheap_rec: bool, cheap_proj: bool) -> R<ExprId> {
        match self.view(e) {
            ExprView::BVar(_)
            | ExprView::Sort(_)
            | ExprView::Pi(..)
            | ExprView::Const(..)
            | ExprView::Lam(..)
            | ExprView::NatSmall(_)
            | ExprView::NatBig(_)
            | ExprView::Str(_) => return Ok(e),
            ExprView::MVar(_) => {
                if C::MVARS
                    && let Some(v) = self.ctx.mvar_value(&mut self.st, e)
                {
                    return self.whnf_core(v, cheap_rec, cheap_proj);
                }
                return Ok(e);
            }
            ExprView::MData(_, x) => return self.whnf_core(x, cheap_rec, cheap_proj),
            ExprView::FVar(fv) => {
                if !self.is_let_fvar(e) || !self.ctx.zeta_delta_fvar(fv) {
                    return Ok(e);
                }
            }
            ExprView::Let(..) if !self.ctx.zeta() => return Ok(e),
            ExprView::Proj(..) if !self.ctx.proj() => return Ok(e),
            ExprView::App(..) | ExprView::Let(..) | ExprView::Proj(..) => {}
        }
        let cacheable = self.cacheable(e);
        if cacheable && let Some(&r) = self.whnf_core_cache.get(&e.raw()) {
            return Ok(r);
        }
        self.enter()?;
        let r = self.whnf_core_uncached(e, cheap_rec, cheap_proj);
        self.depth -= 1;
        let (r, cache) = r?;
        if cacheable && cache && !cheap_rec && !cheap_proj && self.ctx.caches_reliable() {
            self.whnf_core_cache.insert(e.raw(), r);
        }
        Ok(r)
    }

    /// Whether a fact about `e` may be cached by `e` alone: always without metavariables;
    /// with them ([`ReduceCtx::MVARS`]), not for a term with an expression metavariable,
    /// which an assignment can change.
    #[inline(always)]
    fn cacheable(&self, e: ExprId) -> bool {
        !C::MVARS || !self.st.expr(e).has_expr_mvar()
    }

    /// Whether a fact about the pair `t`, `s` may be cached: always without metavariables;
    /// with them, only for terms with none (expression or universe ones).
    #[inline(always)]
    fn cacheable_pair(&self, t: ExprId, s: ExprId) -> bool {
        !C::MVARS || !(self.st.expr(t).has_mvar() || self.st.expr(s).has_mvar())
    }

    /// Returns the result and whether it may be cached.
    fn whnf_core_uncached(
        &mut self,
        e: ExprId,
        cheap_rec: bool,
        cheap_proj: bool,
    ) -> R<(ExprId, bool)> {
        match self.view(e) {
            ExprView::FVar(_) => {
                let v = self
                    .local_decl(e)
                    .and_then(|d| d.value)
                    .expect("let variable");
                Ok((self.whnf_core(v, cheap_rec, cheap_proj)?, false))
            }
            ExprView::Proj(..) => {
                let r = if let Some(m) = self.reduce_proj(e, cheap_rec, cheap_proj)? {
                    self.whnf_core(m, cheap_rec, cheap_proj)?
                } else {
                    e
                };
                Ok((r, true))
            }
            ExprView::App(..) => {
                let (f0, args) = self.spine(e);
                let f = self.whnf_core(f0, cheap_rec, cheap_proj)?;
                if self.ctx.beta() && self.kind(f) == ExprKind::Lam {
                    let mut m = 1;
                    let mut body = self.st.expr(f).binder_body();
                    while self.kind(body) == ExprKind::Lam && m < args.len() {
                        body = self.st.expr(body).binder_body();
                        m += 1;
                    }
                    let inst = instantiate_rev(&mut self.st, body, &args[..m]);
                    let r = self.st.mk_apps(inst, &args[m..]);
                    Ok((self.whnf_core(r, cheap_rec, cheap_proj)?, true))
                } else if f == f0 {
                    if !self.ctx.iota() {
                        Ok((e, false))
                    } else if let Some(r) = C::reduce_app(self, e)? {
                        Ok((self.whnf_core(r, cheap_rec, cheap_proj)?, false))
                    } else if !C::KERNEL_RECURSORS {
                        Ok((e, false))
                    } else if let Some(r) = self.reduce_recursor(e, cheap_rec, cheap_proj)? {
                        if let Some(u) = self.unfolds.as_mut()
                            && let ExprView::Const(n, _) = self.st.expr(f0).view()
                        {
                            *u.entry(n).or_insert(0) += 1;
                        }
                        Ok((self.whnf_core(r, cheap_rec, cheap_proj)?, false))
                    } else {
                        Ok((e, false))
                    }
                } else {
                    let r = self.st.mk_apps(f, &args);
                    Ok((self.whnf_core(r, cheap_rec, cheap_proj)?, true))
                }
            }
            ExprView::Let(_, _, v, b, _) => {
                let r = instantiate1(&mut self.st, b, v);
                Ok((self.whnf_core(r, cheap_rec, cheap_proj)?, true))
            }
            _ => unreachable!("handled by whnf_core"),
        }
    }

    /// Weak head normal form (`whnf`).
    pub fn whnf(&mut self, e: ExprId) -> R<ExprId> {
        match self.view(e) {
            ExprView::BVar(_)
            | ExprView::Sort(_)
            | ExprView::Pi(..)
            | ExprView::NatSmall(_)
            | ExprView::NatBig(_)
            | ExprView::Str(_) => return Ok(e),
            ExprView::MVar(_) => {
                if C::MVARS
                    && let Some(v) = self.ctx.mvar_value(&mut self.st, e)
                {
                    return self.whnf(v);
                }
                return Ok(e);
            }
            ExprView::MData(_, x) => return self.whnf(x),
            ExprView::FVar(fv) => {
                if !self.is_let_fvar(e) || !self.ctx.zeta_delta_fvar(fv) {
                    return Ok(e);
                }
            }
            _ => {}
        }
        let cacheable = self.cacheable(e);
        if cacheable && let Some(&r) = self.whnf_cache.get(&e.raw()) {
            return Ok(r);
        }
        self.enter()?;
        let r = self.whnf_loop(e);
        self.depth -= 1;
        let r = r?;
        if cacheable && self.ctx.caches_reliable() {
            self.whnf_cache.insert(e.raw(), r);
        }
        Ok(r)
    }

    fn whnf_loop(&mut self, e: ExprId) -> R<ExprId> {
        let mut t = e;
        let mut steps = 0u32;
        loop {
            let t1 = self.whnf_core(t, false, false)?;
            let nat = match C::reduce_nat(self, t1)? {
                Some(r) => r,
                None => self.reduce_nat(t1)?,
            };
            if let Some(v) = nat {
                return Ok(v);
            }
            match C::delta(self, t1)? {
                crate::ctx::Delta::Kernel => {
                    if let Some(next) = self.unfold_definition(t1) {
                        steps += 1;
                        C::whnf_step(self, steps)?;
                        t = next;
                    } else {
                        return Ok(t1);
                    }
                }
                crate::ctx::Delta::To(next) => {
                    steps += 1;
                    C::whnf_step(self, steps)?;
                    t = next;
                }
                crate::ctx::Delta::Stop => return Ok(t1),
            }
        }
    }

    fn reduce_recursor(
        &mut self,
        e: ExprId,
        cheap_rec: bool,
        cheap_proj: bool,
    ) -> R<Option<ExprId>> {
        // The quotient package's rule, for its eliminators: its constants loaded before they are
        // looked up (a lookup no load answered makes a rejection no verdict, [`Checker::loaded_verdict`]).
        if let ExprView::Const(c, _) = self.view(self.st.app_head(e))
            && (c == self.names.quot_lift || c == self.names.quot_ind)
        {
            self.ensure(self.names.quot)?;
            self.ensure(c)?;
            if self.quot_initialized()
                && let Some(r) = self.quot_reduce_rec(e)?
            {
                return Ok(Some(r));
            }
        }
        self.inductive_reduce_rec(e, cheap_rec, cheap_proj)
    }

    /// The reduction used for major premises: `whnf_core` when cheap, else `whnf`.
    fn whnf_major(&mut self, e: ExprId, cheap_rec: bool, cheap_proj: bool) -> R<ExprId> {
        if cheap_rec {
            self.whnf_core(e, cheap_rec, cheap_proj)
        } else {
            self.whnf(e)
        }
    }

    fn quot_reduce_rec(&mut self, e: ExprId) -> R<Option<ExprId>> {
        let (f, args) = self.spine(e);
        let ExprView::Const(c, _) = self.view(f) else {
            return Ok(None);
        };
        let (mk_pos, arg_pos) = if c == self.names.quot_lift {
            (5, 3)
        } else if c == self.names.quot_ind {
            (4, 3)
        } else {
            return Ok(None);
        };
        // The rule is the quotient package's: the eliminator and the constructor must be its
        // constants, not others of their names (spec 014 FR20).
        if !self.is_quot_const(
            c,
            if c == self.names.quot_lift {
                QuotKind::Lift
            } else {
                QuotKind::Ind
            },
        ) {
            return Ok(None);
        }
        if args.len() <= mk_pos {
            return Ok(None);
        }
        let mk = self.whnf(args[mk_pos])?;
        let (mk_fn, mk_args) = self.spine(mk);
        if !self.is_const_named(mk_fn, self.names.quot_mk)
            || mk_args.len() != 3
            || !self.is_quot_const(self.names.quot_mk, QuotKind::Ctor)
        {
            return Ok(None);
        }
        let mut r = self.st.mk_app(args[arg_pos], mk_args[2]);
        let elim_arity = mk_pos + 1;
        if args.len() > elim_arity {
            r = self.st.mk_apps(r, &args[elim_arity..]);
        }
        Ok(Some(r))
    }

    /// The inductive type of a recursor's major premise, read from its type.
    fn major_induct(&self, r: &RecursorVal) -> Option<NameId> {
        let n = r.num_params + r.num_motives + r.num_minors + r.num_indices;
        let mut t = r.cval.ty;
        for _ in 0..n {
            match self.view(t) {
                ExprView::Pi(_, _, b, _) => t = b,
                _ => return None,
            }
        }
        let ExprView::Pi(_, d, _, _) = self.view(t) else {
            return None;
        };
        match self.view(self.st.app_head(d)) {
            ExprView::Const(c, _) => Some(c),
            _ => None,
        }
    }

    /// `mk_nullary_cnstr`
    fn mk_nullary_cnstr(&mut self, ty: ExprId, num_params: usize) -> Option<ExprId> {
        let (d, mut args) = self.spine(ty);
        let ExprView::Const(d_name, ls) = self.view(d) else {
            return None;
        };
        self.ensure(d_name).ok()?;
        let ctor = match self.find_const(d_name).as_deref() {
            Some(ConstantInfo::Induct(v)) => *v.ctors.first()?,
            _ => return None,
        };
        args.truncate(num_params);
        let c = self.st.mk_const(ctor, ls);
        Some(self.st.mk_apps(c, &args))
    }

    fn to_cnstr_when_k(
        &mut self,
        r: &RecursorVal,
        e: ExprId,
        cheap_rec: bool,
        cheap_proj: bool,
    ) -> R<ExprId> {
        let t = self.infer(e)?;
        let app_type = self.whnf_major(t, cheap_rec, cheap_proj)?;
        let i = self.st.app_head(app_type);
        match (self.view(i), self.major_induct(r)) {
            (ExprView::Const(c, _), Some(m)) if c == m => {}
            _ => return Ok(e),
        }
        let Some(new_cnstr_app) = self.mk_nullary_cnstr(app_type, r.num_params as usize) else {
            return Ok(e);
        };
        let new_type = self.infer(new_cnstr_app)?;
        if !self.is_def_eq(app_type, new_type)? {
            return Ok(e);
        }
        Ok(new_cnstr_app)
    }

    /// `expand_eta_struct`
    fn expand_eta_struct(&mut self, e_type: ExprId, e: ExprId) -> ExprId {
        let (i, mut args) = self.spine(e_type);
        let ExprView::Const(i_name, ls) = self.view(i) else {
            return e;
        };
        if self.ensure(i_name).is_err() {
            return e;
        }
        let ctor = match self.find_const(i_name).as_deref() {
            Some(ConstantInfo::Induct(v)) => match v.ctors.first() {
                Some(&c) => c,
                None => return e,
            },
            _ => return e,
        };
        let (np, nf) = match self.find_const(ctor).as_deref() {
            Some(ConstantInfo::Ctor(c)) => (c.num_params as usize, c.num_fields),
            _ => return e,
        };
        args.truncate(np);
        let c = self.st.mk_const(ctor, ls);
        let mut result = self.st.mk_apps(c, &args);
        for k in 0..nf {
            let p = self.st.mk_proj(i_name, k, e);
            result = self.st.mk_app(result, p);
        }
        result
    }

    /// A proposition is expanded too when the recursor eliminates into every universe (its
    /// fields are then proofs; spec 014 DEC-13): the proof need not have a weak head normal
    /// form, and by proof irrelevance it is its expansion.
    fn to_cnstr_when_structure(
        &mut self,
        rec_val: &RecursorVal,
        induct: NameId,
        e: ExprId,
        cheap_rec: bool,
        cheap_proj: bool,
    ) -> R<ExprId> {
        self.ensure(induct)?;
        if !self.is_non_rec_structure(induct) {
            return Ok(e);
        }
        let large = match self.find_const(induct).as_deref() {
            Some(ConstantInfo::Induct(v)) => {
                rec_val.cval.level_params.len() > v.cval.level_params.len()
            }
            _ => false,
        };
        self.ensure_head(e)?;
        let h = self.st.app_head(e);
        if let ExprView::Const(c, _) = self.view(h)
            && self.is_constructor(c)
        {
            return Ok(e);
        }
        let t = self.infer(e)?;
        let e_type = self.whnf_major(t, cheap_rec, cheap_proj)?;
        if !self.is_const_named(self.st.app_head(e_type), induct) {
            return Ok(e);
        }
        if self.v4_37 {
            // Lean v4.37: eta only for a recursor that eliminates into all universes, one with more
            // universe parameters than the first type of its block (the major's own type may be a
            // nested auxiliary one).
            let first = rec_val.all.first().copied().unwrap_or(induct);
            self.ensure(first)?;
            let first_lps = self.find_const(first).map(|c| c.cval().level_params.len());
            if first_lps == Some(rec_val.cval.level_params.len()) {
                return Ok(e);
            }
        } else if !large && self.is_prop(e_type)? {
            return Ok(e);
        }
        Ok(self.expand_eta_struct(e_type, e))
    }

    /// Lean 4.38's `to_cnstr_when_structure` (src/kernel/inductive.h, spec 014 FR27): `e`, of a
    /// type declaring eta and no constructor application, as its constructor applied to its
    /// projections, proofs included.
    fn to_cnstr_when_eta(
        &mut self,
        induct: NameId,
        e: ExprId,
        cheap_rec: bool,
        cheap_proj: bool,
    ) -> R<ExprId> {
        self.ensure_head(e)?;
        let h = self.st.app_head(e);
        if let ExprView::Const(c, _) = self.view(h)
            && self.is_constructor(c)
        {
            return Ok(e);
        }
        let t = self.infer(e)?;
        let e_type = self.whnf_major(t, cheap_rec, cheap_proj)?;
        if !self.is_const_named(self.st.app_head(e_type), induct) {
            return Ok(e);
        }
        Ok(self.expand_eta_struct(e_type, e))
    }

    /// `nat_lit_to_constructor`
    pub fn nat_lit_to_constructor(&mut self, e: ExprId) -> ExprId {
        let v = self.nat_value(e).expect("a natural number literal");
        if v.is_zero() {
            return self.e.nat_zero;
        }
        let p = self.st.mk_nat_lit(&(v - 1u32));
        self.st.mk_app(self.e.nat_succ, p)
    }

    /// `string_lit_to_constructor`
    pub fn string_lit_to_constructor(&mut self, e: ExprId) -> ExprId {
        let ExprView::Str(s) = self.view(e) else {
            unreachable!("a string literal")
        };
        let chars: Vec<u32> = self.st.str(s).chars().map(|c| c as u32).collect();
        let mut r = self.e.list_nil_char;
        for &c in chars.iter().rev() {
            let lit = self.st.mk_nat_small(u64::from(c));
            let ch = self.st.mk_app(self.e.char_of_nat, lit);
            let cons = self.st.mk_app(self.e.list_cons_char, ch);
            r = self.st.mk_app(cons, r);
        }
        self.st.mk_app(self.e.string_of_list, r)
    }

    fn inductive_reduce_rec(
        &mut self,
        e: ExprId,
        cheap_rec: bool,
        cheap_proj: bool,
    ) -> R<Option<ExprId>> {
        let (rec_fn, rec_args) = self.spine(e);
        let ExprView::Const(rec_name, rec_ls) = self.view(rec_fn) else {
            return Ok(None);
        };
        self.ensure(rec_name)?;
        let Some(info) = self.find_const(rec_name) else {
            return Ok(None);
        };
        let ConstantInfo::Rec(rec_val) = &*info else {
            return Ok(None);
        };
        let major_idx =
            (rec_val.num_params + rec_val.num_motives + rec_val.num_minors + rec_val.num_indices)
                as usize;
        if major_idx >= rec_args.len() {
            return Ok(None);
        }
        let mut major = rec_args[major_idx];
        let renovated = if self.env.renovated() {
            self.major_induct(rec_val)
                .and_then(|i| self.flags_of(i).map(|f| (i, f)))
        } else {
            None
        };
        if let Some((induct, f)) = renovated {
            // Lean 4.38 (`inductive_reduce_rec`, src/kernel/inductive.h, spec 014 FR27): a type
            // without large elimination has no rules; a proof is not reduced; eta for a type
            // declaring it, proofs included.
            if rec_val.rules.is_empty() || !f.has_large_elim {
                return Ok(None);
            }
            if rec_val.k {
                major = self.to_cnstr_when_k(rec_val, major, cheap_rec, cheap_proj)?;
            }
            let mt = self.infer(major)?;
            if !self.is_prop(mt)? {
                major = self.whnf_major(major, cheap_rec, cheap_proj)?;
            }
            if !matches!(self.kind(major), ExprKind::NatLit | ExprKind::StrLit) && f.has_eta {
                major = self.to_cnstr_when_eta(induct, major, cheap_rec, cheap_proj)?;
            }
        } else if self.v4_37 {
            // Lean v4.37.0 (`inductive_reduce_rec`, src/kernel/inductive.h): v4.36's order, a proof
            // major premise left as it is, then structure eta (v4.37's, [`Self::to_cnstr_when_structure`]).
            if rec_val.k {
                major = self.to_cnstr_when_k(rec_val, major, cheap_rec, cheap_proj)?;
            }
            let mt = self.infer(major)?;
            if !self.is_prop(mt)? {
                major = self.whnf_major(major, cheap_rec, cheap_proj)?;
            }
            if !matches!(self.kind(major), ExprKind::NatLit | ExprKind::StrLit)
                && let Some(induct) = self.major_induct(rec_val)
            {
                major =
                    self.to_cnstr_when_structure(rec_val, induct, major, cheap_rec, cheap_proj)?;
            }
        } else if self.v4_36_rec_order {
            // Lean v4.36.0 (`inductive_reduce_rec`, src/kernel/inductive.h): the major premise reduced
            // first, then structure eta for one that is not a constructor application or a literal.
            if rec_val.k {
                major = self.to_cnstr_when_k(rec_val, major, cheap_rec, cheap_proj)?;
            }
            major = self.whnf_major(major, cheap_rec, cheap_proj)?;
            if !matches!(self.kind(major), ExprKind::NatLit | ExprKind::StrLit)
                && let Some(induct) = self.major_induct(rec_val)
            {
                major =
                    self.to_cnstr_when_structure(rec_val, induct, major, cheap_rec, cheap_proj)?;
            }
        } else {
            if rec_val.k {
                major = self.to_cnstr_when_k(rec_val, major, cheap_rec, cheap_proj)?;
            }
            // Structure eta comes before reducing the major premise, as in Lean's master
            // (lean4 PR #15351, after v4.36.0): the recursor then fires on a major with no
            // weak head normal form (arena corner-cases/eta-struct-major-*); v4.36.0 tries
            // the reduction first and does not terminate there. The result is the same.
            if self.kind(major) != ExprKind::StrLit
                && let Some(induct) = self.major_induct(rec_val)
            {
                major =
                    self.to_cnstr_when_structure(rec_val, induct, major, cheap_rec, cheap_proj)?;
            }
            major = self.whnf_major(major, cheap_rec, cheap_proj)?;
        }
        match self.kind(major) {
            // A literal stands for a constructor application only of the built-ins (spec 014
            // FR20).
            ExprKind::NatLit => {
                if !self.builtins().nat {
                    return Ok(None);
                }
                major = self.nat_lit_to_constructor(major)
            }
            ExprKind::StrLit => {
                if !self.builtins().string_expand {
                    return decline(STRING_EXPANSION);
                }
                let c = self.string_lit_to_constructor(major);
                major = self.whnf_major(c, cheap_rec, cheap_proj)?;
            }
            _ => {}
        }
        let (major_fn, major_args) = self.spine(major);
        let ExprView::Const(ctor, _) = self.view(major_fn) else {
            return Ok(None);
        };
        let Some(rule) = rec_val.rules.iter().find(|r| r.ctor == ctor) else {
            return Ok(None);
        };
        let nfields = rule.nfields as usize;
        if nfields > major_args.len() {
            return Ok(None);
        }
        let ls: Vec<LevelId> = self.st.levels(rec_ls).to_vec();
        if ls.len() != rec_val.cval.level_params.len() {
            return Ok(None);
        }
        let ps = rec_val.cval.level_params.clone();
        let mut rhs = instantiate_lparams(&mut self.st, rule.rhs, &ps, &ls, C::META_LEVELS);
        let nprefix = (rec_val.num_params + rec_val.num_motives + rec_val.num_minors) as usize;
        rhs = self.st.mk_apps(rhs, &rec_args[..nprefix]);
        let nparams = major_args.len() - nfields;
        rhs = self.st.mk_apps(rhs, &major_args[nparams..]);
        if rec_args.len() > major_idx + 1 {
            rhs = self.st.mk_apps(rhs, &rec_args[major_idx + 1..]);
        }
        Ok(Some(rhs))
    }

    fn reduce_proj(&mut self, e: ExprId, cheap_rec: bool, cheap_proj: bool) -> R<Option<ExprId>> {
        let ExprView::Proj(sname, idx, x) = self.view(e) else {
            unreachable!()
        };
        let c = if cheap_proj {
            self.whnf_core(x, cheap_rec, cheap_proj)?
        } else if let Some(c) = C::proj_struct(self, x)? {
            c
        } else {
            self.whnf(x)?
        };
        self.reduce_proj_core(c, sname, idx)
    }

    fn reduce_proj_core(&mut self, mut c: ExprId, sname: NameId, idx: u32) -> R<Option<ExprId>> {
        if self.kind(c) == ExprKind::StrLit {
            if !self.builtins().string_expand {
                return decline(STRING_EXPANSION);
            }
            let k = self.string_lit_to_constructor(c);
            c = self.whnf(k)?;
        }
        let (mk, args) = self.spine(c);
        let ExprView::Const(mk_name, _) = self.view(mk) else {
            return Ok(None);
        };
        self.ensure(mk_name)?;
        let Some(info) = self.find_const(mk_name) else {
            return Ok(None);
        };
        let ConstantInfo::Ctor(mk_val) = &*info else {
            return Ok(None);
        };
        if mk_val.induct != sname {
            return Ok(None);
        }
        let i = mk_val.num_params as usize + idx as usize;
        Ok(args.get(i).copied())
    }

    /// The result of a check, with a rejection reached after a theorem's value could not be
    /// loaded (and so was not unfolded) made a decline: Lean's kernel may have unfolded it, and
    /// leaving a constant folded can only lose definitional equalities (spec 014 FR15).
    pub(crate) fn settle<T>(&mut self, r: R<T>) -> R<T> {
        let missing = std::mem::take(&mut self.value_missing);
        let r = self.loaded_verdict(r);
        match r {
            Err(e) if missing && e.failure == Failure::Reject => {
                decline("the value of a theorem is not available")
            }
            r => r,
        }
    }

    /// `is_delta`: the definition or theorem at the head of `e`, if it can be unfolded.
    fn is_delta(&self, e: ExprId) -> Option<CRef<'a>> {
        let f = self.st.app_head(e);
        let ExprView::Const(c, ls) = self.view(f) else {
            return None;
        };
        let info = self.find_const(c)?;
        match &*info {
            ConstantInfo::Defn(_) | ConstantInfo::Thm(_)
                if self.st.levels(ls).len() == info.cval().level_params.len()
                    && self.ctx.unfold_ok(&self.st, &info) =>
            {
                Some(info)
            }
            _ => None,
        }
    }

    fn unfold_definition_core(&mut self, e: ExprId) -> Option<ExprId> {
        let ExprView::Const(_, us) = self.view(e) else {
            return None;
        };
        self.ensure_head(e).ok()?;
        let d = self.is_delta(e)?;
        if let Some(u) = self.unfolds.as_mut() {
            *u.entry(d.name()).or_insert(0) += 1;
        }
        // A body the context unfolds the constant to instead (spec 014 FR18).
        if let Some(b) = C::unfold(self, e) {
            return Some(b);
        }
        let value = match &*d {
            // A theorem value left out of the store that cannot be loaded is not unfolded, and a
            // rejection that follows is no verdict ([`Checker::settle`]).
            ConstantInfo::Thm(t) => match self.theorem_value(t.cval.name, t.value) {
                Ok(v) => v,
                Err(_) => {
                    self.value_missing = true;
                    return None;
                }
            },
            // So is a value its loader left out that cannot be loaded.
            _ => match self.def_value(d.name(), d.value().expect("delta constants have values")) {
                Ok(v) => v,
                Err(_) => {
                    self.value_missing = true;
                    return None;
                }
            },
        };
        let ls: Vec<LevelId> = self.st.levels(us).to_vec();
        if ls.is_empty() {
            return Some(value);
        }
        if let Some(&r) = self.unfold_cache.get(&e.raw()) {
            return Some(r);
        }
        let ps = d.cval().level_params.clone();
        let r = instantiate_lparams(&mut self.st, value, &ps, &ls, C::META_LEVELS);
        self.unfold_cache.insert(e.raw(), r);
        Some(r)
    }

    /// Unfolds the definition at the head of `e` whatever [`ReduceCtx::unfold_ok`] answers: its
    /// value at the head's universe levels, applied to `e`'s arguments (not beta-reduced).
    /// Meta's `deltaBetaDefinition` of auxiliary recursors and matchers, which unfold at every
    /// transparency (spec 014 FR18). `None`: no definition with a value at the head.
    pub fn unfold_head_definition(&mut self, e: ExprId) -> Option<ExprId> {
        let mut args = Vec::new();
        let f0 = self.st.app_spine(e, &mut args);
        let ExprView::Const(c, us) = self.view(f0) else {
            return None;
        };
        self.ensure_head(f0).ok()?;
        let d = self.find_const(c)?;
        if !matches!(&*d, ConstantInfo::Defn(_)) {
            return None;
        }
        let ls: Vec<LevelId> = self.st.levels(us).to_vec();
        if ls.len() != d.cval().level_params.len() {
            return None;
        }
        let value = self.def_value(d.name(), d.value()?).ok()?;
        let f = if ls.is_empty() {
            value
        } else if let Some(&r) = self.unfold_cache.get(&f0.raw()) {
            r
        } else {
            let ps = d.cval().level_params.clone();
            let r = instantiate_lparams(&mut self.st, value, &ps, &ls, C::META_LEVELS);
            self.unfold_cache.insert(f0.raw(), r);
            r
        };
        Some(self.st.mk_apps(f, &args))
    }

    /// The constant `n`, loaded when the environment has it and the checker has not decoded it
    /// yet.
    pub fn find_or_load_const(&mut self, n: NameId) -> Option<CRef<'a>> {
        self.ensure(n).ok()?;
        self.find_const(n)
    }

    /// `e` with the universe parameters `ps` replaced by the levels `ls` (as Meta's
    /// `instantiateLevelParams` in a context with [`ReduceCtx::META_LEVELS`]).
    pub fn instantiate_level_params(&mut self, e: ExprId, ps: &[NameId], ls: &[LevelId]) -> ExprId {
        if ps.is_empty() {
            return e;
        }
        instantiate_lparams(&mut self.st, e, ps, ls, C::META_LEVELS)
    }

    /// `body` (a binder's body) with its loose bound variable 0 replaced by `x`.
    pub fn instantiate_body(&mut self, body: ExprId, x: ExprId) -> ExprId {
        instantiate1(&mut self.st, body, x)
    }

    /// Unfolds the constant at the head of `e`.
    fn unfold_definition(&mut self, e: ExprId) -> Option<ExprId> {
        if self.kind(e) == ExprKind::App {
            let (f0, args) = self.spine(e);
            let f = self.unfold_definition_core(f0)?;
            Some(self.st.mk_apps(f, &args))
        } else {
            self.unfold_definition_core(e)
        }
    }

    // -----------------------------------------------------------------------------
    // Natural number literals
    // -----------------------------------------------------------------------------

    /// The value of a natural number literal.
    pub fn nat_value(&self, e: ExprId) -> Option<BigUint> {
        match self.view(e) {
            ExprView::NatSmall(v) => Some(BigUint::from(v)),
            ExprView::NatBig(n) => Some(self.st.nat(n).clone()),
            _ => None,
        }
    }

    fn is_nat_lit_ext(&self, e: ExprId) -> bool {
        self.is_const0(e, self.names.nat_zero) || self.kind(e) == ExprKind::NatLit
    }

    fn nat_lit_ext_value(&self, e: ExprId) -> BigUint {
        if self.is_const0(e, self.names.nat_zero) {
            BigUint::zero()
        } else {
            self.nat_value(e).expect("literal")
        }
    }

    fn mk_nat(&mut self, v: &BigUint) -> ExprId {
        self.st.mk_nat_lit(v)
    }

    fn check_nat_size(&self, bytes: usize) -> R<()> {
        if bytes > nat_max_size() {
            return reject_other(NAT_TOO_BIG);
        }
        Ok(())
    }

    fn count_arg(&self, v: &BigUint, op: &str) -> R<u32> {
        match v.to_u32() {
            Some(k) => Ok(k),
            None => reject_other(format!(
                "the kernel refused to evaluate `{op}` because its second argument does not fit in a 32-bit unsigned integer"
            )),
        }
    }

    /// `reduce_nat`
    fn reduce_nat(&mut self, e: ExprId) -> R<Option<ExprId>> {
        let ExprView::App(f, arg) = self.view(e) else {
            return Ok(None);
        };
        if self.is_const0(f, self.names.nat_succ) {
            // Only the built-in `Nat.succ` (spec 014 FR20).
            if !self.builtins().nat {
                return Ok(None);
            }
            let a = self.whnf(arg)?;
            if !self.is_nat_lit_ext(a) {
                return Ok(None);
            }
            let v = self.nat_lit_ext_value(a) + 1u32;
            self.check_nat_size(nat_bytes(&v))?;
            return Ok(Some(self.mk_nat(&v)));
        }
        let ExprView::App(op, arg1) = self.view(f) else {
            return Ok(None);
        };
        if self.kind(op) != ExprKind::Const {
            return Ok(None);
        }
        // By name and levels: a bulk-loaded store can hold one term under several ids.
        let ExprView::Const(op_c, op_ls) = self.view(op) else {
            return Ok(None);
        };
        if !self.st.levels(op_ls).is_empty() {
            return Ok(None);
        }
        let Some(which) = crate::builtins::nat_ops(&self.names)
            .iter()
            .position(|&x| x == op_c)
        else {
            return Ok(None);
        };
        // Only the built-in operation (spec 014 FR20).
        if !self.builtin_nat_op(op_c) {
            return Ok(None);
        }
        let a1 = self.whnf(arg1)?;
        if !self.is_nat_lit_ext(a1) {
            return Ok(None);
        }
        let a2 = self.whnf(arg)?;
        if !self.is_nat_lit_ext(a2) {
            return Ok(None);
        }
        let v1 = self.nat_lit_ext_value(a1);
        let v2 = self.nat_lit_ext_value(a2);
        let r = match which {
            0 => {
                let r = v1 + v2;
                self.check_nat_size(nat_bytes(&r))?;
                r
            }
            1 => {
                let r = if v1 >= v2 { v1 - v2 } else { BigUint::zero() };
                self.check_nat_size(nat_bytes(&r))?;
                r
            }
            2 => {
                let r = v1 * v2;
                self.check_nat_size(nat_bytes(&r))?;
                r
            }
            3 => {
                let k = self.count_arg(&v2, "Nat.pow")?;
                if v1 > BigUint::one() && k != 0 && nat_bytes(&v1) > nat_max_size() / k as usize {
                    return reject_other(POW_TOO_BIG);
                }
                v1.pow(k)
            }
            4 => num_integer::Integer::gcd(&v1, &v2),
            5 => {
                if v2.is_zero() {
                    v1
                } else {
                    v1 % v2
                }
            }
            6 => {
                if v2.is_zero() {
                    BigUint::zero()
                } else {
                    v1 / v2
                }
            }
            7 => {
                return Ok(Some(if v1 == v2 {
                    self.e.bool_true
                } else {
                    self.e.bool_false
                }));
            }
            8 => {
                return Ok(Some(if v1 <= v2 {
                    self.e.bool_true
                } else {
                    self.e.bool_false
                }));
            }
            9 => v1 & v2,
            10 => v1 | v2,
            11 => v1 ^ v2,
            12 => {
                if !v1.is_zero() {
                    let k = self.count_arg(&v2, "Nat.shiftLeft")?;
                    self.check_nat_size(nat_bytes(&v1) + k as usize / 8 + 1)?;
                    v1 << k as usize
                } else {
                    BigUint::zero()
                }
            }
            13 => match v2.to_u64() {
                Some(k) if k < v1.bits() => v1 >> k as usize,
                _ => BigUint::zero(),
            },
            _ => unreachable!(),
        };
        Ok(Some(self.mk_nat(&r)))
    }

    // -----------------------------------------------------------------------------
    // Definitional equality
    // -----------------------------------------------------------------------------

    /// Lean's `==` on expressions: structural equality up to binder names and binder
    /// infos. Ids differ for alpha-equivalent terms whose binder names differ; their
    /// hashes do not, so unequal terms are told apart in O(1).
    fn alpha_eqv(&self, t: ExprId, s: ExprId) -> bool {
        let (nt, ns) = (self.st.expr(t), self.st.expr(s));
        nt.hash() == ns.hash() && nt.kind() == ns.kind() && expr_eqv(&self.st, t, s)
    }

    fn levels_def_eq(&mut self, a: LevelsId, b: LevelsId) -> bool {
        if a == b {
            return true;
        }
        let la: Vec<LevelId> = self.st.levels(a).to_vec();
        let lb: Vec<LevelId> = self.st.levels(b).to_vec();
        la.len() == lb.len() && la.iter().zip(&lb).all(|(&x, &y)| self.st.level_equiv(x, y))
    }

    /// Whether a universe metavariable occurs in `a` (never without [`ReduceCtx::MVARS`]).
    #[inline(always)]
    fn levels_have_mvar(&self, a: LevelsId) -> bool {
        C::MVARS
            && self
                .st
                .levels(a)
                .iter()
                .any(|&l| self.st.level(l).has_mvar())
    }

    /// Whether the head of `e` is an expression metavariable (never without
    /// [`ReduceCtx::MVARS`]); after `whnf_core`, an unassigned one.
    #[inline(always)]
    fn mvar_head(&self, e: ExprId) -> bool {
        C::MVARS && self.kind(self.st.app_head(e)) == ExprKind::MVar
    }

    /// The answer to a definitional-equality question that turned on an unassigned
    /// metavariable: the context's to give (spec 014 FR18).
    #[cold]
    fn mvar_decides<T>() -> R<T> {
        decline("an unassigned metavariable decides this definitional equality")
    }

    fn quick_is_def_eq(&mut self, t: ExprId, s: ExprId) -> R<Option<bool>> {
        if t == s || self.success.contains(&pair_key(t, s)) || self.alpha_eqv(t, s) {
            return Ok(Some(true));
        }
        let (kt, ks) = (self.kind(t), self.kind(s));
        let lit = |k| matches!(k, ExprKind::NatLit | ExprKind::StrLit);
        if lit(kt) && lit(ks) {
            return Ok(Some(false));
        }
        if kt == ks {
            match kt {
                ExprKind::Lam | ExprKind::Pi => return Ok(Some(self.is_def_eq_binding(t, s)?)),
                ExprKind::Sort => {
                    let (ExprView::Sort(a), ExprView::Sort(b)) = (self.view(t), self.view(s))
                    else {
                        unreachable!()
                    };
                    let eq = self.st.level_equiv(a, b);
                    if C::MVARS
                        && !eq
                        && (self.st.level(a).has_mvar() || self.st.level(b).has_mvar())
                    {
                        return Self::mvar_decides();
                    }
                    return Ok(Some(eq));
                }
                ExprKind::MData => {
                    let (ExprView::MData(_, a), ExprView::MData(_, b)) =
                        (self.view(t), self.view(s))
                    else {
                        unreachable!()
                    };
                    return Ok(Some(self.is_def_eq(a, b)?));
                }
                _ => {}
            }
        }
        Ok(None)
    }

    fn is_def_eq_binding(&mut self, t: ExprId, s: ExprId) -> R<bool> {
        let mut subst: Vec<ExprId> = Vec::new();
        let r = self.is_def_eq_binding_in(t, s, &mut subst);
        self.close_fvars(&subst);
        r
    }

    fn is_def_eq_binding_in(
        &mut self,
        mut t: ExprId,
        mut s: ExprId,
        subst: &mut Vec<ExprId>,
    ) -> R<bool> {
        let k = self.kind(t);
        loop {
            let (nt, ns) = (*self.st.expr(t), *self.st.expr(s));
            let (dt, ds) = (nt.binder_type(), ns.binder_type());
            let (bt, bs) = (nt.binder_body(), ns.binder_body());
            let mut var_s_type = None;
            if dt != ds && !self.alpha_eqv(dt, ds) {
                let vs = instantiate_rev(&mut self.st, ds, subst);
                let vt = instantiate_rev(&mut self.st, dt, subst);
                if !self.is_def_eq(vt, vs)? {
                    return Ok(false);
                }
                var_s_type = Some(vs);
            }
            if self.st.expr(bt).loose_bvar_range() > 0 || self.st.expr(bs).loose_bvar_range() > 0 {
                let vs = match var_s_type {
                    Some(v) => v,
                    None => instantiate_rev(&mut self.st, ds, subst),
                };
                let fv = self.open_binder(s, ns.binder_name(), vs, ns.binder_info(), None);
                subst.push(fv);
            } else {
                subst.push(self.e.dont_care);
            }
            t = bt;
            s = bs;
            if !(self.kind(t) == k && self.kind(s) == k) {
                break;
            }
        }
        let t2 = instantiate_rev(&mut self.st, t, subst);
        let s2 = instantiate_rev(&mut self.st, s, subst);
        self.is_def_eq(t2, s2)
    }

    fn is_def_eq_args(&mut self, mut t: ExprId, mut s: ExprId) -> R<bool> {
        loop {
            match (self.view(t), self.view(s)) {
                (ExprView::App(ft, at), ExprView::App(fs, as_)) => {
                    if !self.is_def_eq(at, as_)? {
                        return Ok(false);
                    }
                    t = ft;
                    s = fs;
                }
                (ExprView::App(..), _) | (_, ExprView::App(..)) => return Ok(false),
                _ => return Ok(true),
            }
        }
    }

    fn try_eta_expansion_core(&mut self, t: ExprId, s: ExprId) -> R<bool> {
        if self.kind(t) == ExprKind::Lam && self.kind(s) != ExprKind::Lam {
            let st = self.infer(s)?;
            let s_type = self.whnf(st)?;
            let ExprView::Pi(n, d, _, bi) = self.view(s_type) else {
                return Ok(false);
            };
            let v0 = self.st.mk_bvar(0);
            let app = self.st.mk_app(s, v0);
            let new_s = self.st.mk_lam(n, d, app, bi);
            return self.is_def_eq(t, new_s);
        }
        Ok(false)
    }

    fn try_eta_struct_core(&mut self, t: ExprId, s: ExprId) -> R<bool> {
        let (f, s_args) = self.spine(s);
        let ExprView::Const(c, _) = self.view(f) else {
            return Ok(false);
        };
        self.ensure(c)?;
        let Some(info) = self.find_const(c) else {
            return Ok(false);
        };
        let ConstantInfo::Ctor(fv) = &*info else {
            return Ok(false);
        };
        if let Some(f) = self.flags_of(fv.induct) {
            let fv = fv.clone();
            return self.try_eta_struct_renovated(t, s, &fv, f);
        }
        if self.v4_37 {
            let fv = fv.clone();
            return self.try_eta_struct_v4_37(t, s, &fv);
        }
        if s_args.len() != (fv.num_params + fv.num_fields) as usize {
            return Ok(false);
        }
        if !self.is_non_rec_structure(fv.induct) {
            return Ok(false);
        }
        let tt = self.infer(t)?;
        let ts = self.infer(s)?;
        if !self.is_def_eq(tt, ts)? {
            return Ok(false);
        }
        let np = fv.num_params as usize;
        let induct = fv.induct;
        for (i, &arg) in s_args.iter().enumerate().skip(np) {
            let proj = self.st.mk_proj(induct, (i - np) as u32, t);
            if !self.is_def_eq(proj, arg)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Lean v4.37's `try_eta_struct_core` (src/kernel/type_checker.cpp, v4.37.0): for a
    /// non-recursive structure, also against its constructor applied to fewer than all its
    /// parameters and fields, both sides then applied to fresh free variables for the missing
    /// arguments (the binders of the constructor's type, `As -> fields -> I As`, so no `whnf`).
    fn try_eta_struct_v4_37(&mut self, t: ExprId, s: ExprId, fv: &ConstructorVal) -> R<bool> {
        if !self.is_non_rec_structure(fv.induct) {
            return Ok(false);
        }
        let t_type = self.infer(t)?;
        let mut s_type = self.infer(s)?;
        if !self.is_def_eq(t_type, s_type)? {
            return Ok(false);
        }
        let num_ctor_args = (fv.num_params + fv.num_fields) as usize;
        let (mut t, mut s) = (t, s);
        if self.spine(s).1.len() < num_ctor_args {
            let mut fvars = Vec::new();
            while let ExprView::Pi(x, d, b, bi) = self.view(s_type) {
                let v = self.mk_local_decl(x, d, bi);
                fvars.push(v);
                s_type = instantiate1(&mut self.st, b, v);
            }
            t = self.st.mk_apps(t, &fvars);
            s = self.st.mk_apps(s, &fvars);
        }
        let (_, s_args) = self.spine(s);
        let np = fv.num_params as usize;
        for (i, &arg) in s_args.iter().enumerate().skip(np) {
            let proj = self.st.mk_proj(fv.induct, (i - np) as u32, t);
            if !self.is_def_eq(proj, arg)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Lean 4.38's `try_eta_struct_core` (src/kernel/type_checker.cpp, Lean 4.38.0), for a
    /// structure declaring its flags (spec 014 FR27): eta holds for a type declaring it, also
    /// against its constructor applied to fewer than all its parameters and fields (both sides
    /// then take the missing arguments as fresh free variables).
    fn try_eta_struct_renovated(
        &mut self,
        t: ExprId,
        s: ExprId,
        fv: &ConstructorVal,
        f: IndFlags,
    ) -> R<bool> {
        if !f.has_eta {
            return Ok(false);
        }
        let t_type = self.infer(t)?;
        let mut s_type = self.infer(s)?;
        if !self.is_def_eq(t_type, s_type)? {
            return Ok(false);
        }
        let num_ctor_args = (fv.num_params + fv.num_fields) as usize;
        let (mut t, mut s) = (t, s);
        let n = self.spine(s).1.len();
        if n > num_ctor_args {
            return Ok(false);
        }
        if n < num_ctor_args {
            // `s` is a constructor application: its type is `As -> fields -> I As` syntactically.
            let mut fvars = Vec::new();
            while let ExprView::Pi(x, d, b, bi) = self.view(s_type) {
                let v = self.mk_local_decl(x, d, bi);
                fvars.push(v);
                s_type = instantiate1(&mut self.st, b, v);
            }
            t = self.st.mk_apps(t, &fvars);
            s = self.st.mk_apps(s, &fvars);
        }
        let (_, s_args) = self.spine(s);
        if s_args.len() != num_ctor_args {
            return Ok(false);
        }
        let np = fv.num_params as usize;
        for (i, &arg) in s_args.iter().enumerate().skip(np) {
            let proj = self.st.mk_proj(fv.induct, (i - np) as u32, t);
            if !self.is_def_eq(proj, arg)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn is_def_eq_app(&mut self, t: ExprId, s: ExprId) -> R<bool> {
        if self.kind(t) != ExprKind::App || self.kind(s) != ExprKind::App {
            return Ok(false);
        }
        let (tf, ta) = self.spine(t);
        let (sf, sa) = self.spine(s);
        if self.is_def_eq(tf, sf)? && ta.len() == sa.len() {
            for (&x, &y) in ta.iter().zip(&sa) {
                if !self.is_def_eq(x, y)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        Ok(false)
    }

    fn is_def_eq_proof_irrel(&mut self, t: ExprId, s: ExprId) -> R<Option<bool>> {
        let t_type = self.infer(t)?;
        if !self.is_prop(t_type)? {
            return Ok(None);
        }
        let s_type = self.infer(s)?;
        Ok(Some(self.is_def_eq(t_type, s_type)?))
    }

    fn try_unfold_proj_app(&mut self, e: ExprId) -> R<Option<ExprId>> {
        let f = self.st.app_head(e);
        if self.kind(f) == ExprKind::Proj {
            let n = self.whnf_core(e, false, false)?;
            return Ok(if n != e { Some(n) } else { None });
        }
        Ok(None)
    }

    fn lazy_delta_reduction_step(&mut self, t_n: &mut ExprId, s_n: &mut ExprId) -> R<Status> {
        if crate::trace_delta() {
            let h = |c: &Self, e: ExprId| match c.view(c.st.app_head(e)) {
                ExprView::Const(n, _) => c.st.name_to_string(n),
                v => format!("{:?}", std::mem::discriminant(&v)),
            };
            let hint = |c: &Self, e: ExprId| c.is_delta(e).map(|d| format!("{:?}", hints_of(&d)));
            eprintln!(
                "delta {} {} =?= {} {} [{:?} {:?}]",
                h(self, *t_n),
                self.st.app_num_args(*t_n),
                h(self, *s_n),
                self.st.app_num_args(*s_n),
                hint(self, *t_n),
                hint(self, *s_n)
            );
        }
        self.ensure_head(*t_n)?;
        self.ensure_head(*s_n)?;
        let d_t = self.is_delta(*t_n);
        let d_s = self.is_delta(*s_n);
        match (d_t, d_s) {
            (None, None) => return Ok(Status::Unknown),
            (Some(_), None) => {
                if let Some(s2) = self.try_unfold_proj_app(*s_n)? {
                    *s_n = s2;
                } else {
                    let u = self.unfold_definition(*t_n).expect("delta");
                    *t_n = self.whnf_core(u, false, true)?;
                }
            }
            (None, Some(_)) => {
                if let Some(t2) = self.try_unfold_proj_app(*t_n)? {
                    *t_n = t2;
                } else {
                    let u = self.unfold_definition(*s_n).expect("delta");
                    *s_n = self.whnf_core(u, false, true)?;
                }
            }
            (Some(dt), Some(ds)) => {
                let c = compare_hints(hints_of(&dt), hints_of(&ds));
                if c < 0 {
                    let u = self.unfold_definition(*t_n).expect("delta");
                    *t_n = self.whnf_core(u, false, true)?;
                } else if c > 0 {
                    let u = self.unfold_definition(*s_n).expect("delta");
                    *s_n = self.whnf_core(u, false, true)?;
                } else {
                    if self.kind(*t_n) == ExprKind::App
                        && self.kind(*s_n) == ExprKind::App
                        && dt.name() == ds.name()
                        && matches!(hints_of(&dt), ReducibilityHints::Regular(_))
                        && !self.failure.contains(&pair_key(*t_n, *s_n))
                    {
                        let ft = self.st.app_head(*t_n);
                        let fs = self.st.app_head(*s_n);
                        let (ExprView::Const(_, lt), ExprView::Const(_, ls)) =
                            (self.view(ft), self.view(fs))
                        else {
                            unreachable!()
                        };
                        if self.levels_def_eq(lt, ls) && self.is_def_eq_args(*t_n, *s_n)? {
                            return Ok(Status::Equal);
                        }
                        if self.cacheable_pair(*t_n, *s_n) && self.ctx.caches_reliable() {
                            self.failure.insert(pair_key(*t_n, *s_n));
                        }
                    }
                    let ut = self.unfold_definition(*t_n).expect("delta");
                    *t_n = self.whnf_core(ut, false, true)?;
                    let us = self.unfold_definition(*s_n).expect("delta");
                    *s_n = self.whnf_core(us, false, true)?;
                }
            }
        }
        Ok(match self.quick_is_def_eq(*t_n, *s_n)? {
            Some(true) => Status::Equal,
            Some(false) => Status::Diff,
            None => Status::Continue,
        })
    }

    fn is_nat_zero(&self, t: ExprId) -> bool {
        self.is_const0(t, self.names.nat_zero) || matches!(self.view(t), ExprView::NatSmall(0))
    }

    fn is_nat_succ(&mut self, t: ExprId) -> Option<ExprId> {
        match self.view(t) {
            ExprView::NatSmall(v) if v > 0 => return Some(self.st.mk_nat_small(v - 1)),
            ExprView::NatBig(n) => {
                let v = self.st.nat(n).clone() - 1u32;
                return Some(self.st.mk_nat_lit(&v));
            }
            ExprView::App(f, a) if self.is_const0(f, self.names.nat_succ) => return Some(a),
            _ => {}
        }
        None
    }

    fn is_def_eq_offset(&mut self, t: ExprId, s: ExprId) -> R<Option<bool>> {
        // `Nat.zero` and `Nat.succ` are literals' constructors only for the built-in `Nat` (spec
        // 014 FR20).
        if self.is_nat_zero(t) && self.is_nat_zero(s) {
            return Ok(self.builtins().nat.then_some(true));
        }
        let pt = self.is_nat_succ(t);
        let ps = self.is_nat_succ(s);
        if let (Some(a), Some(b)) = (pt, ps)
            && self.builtins().nat
        {
            return Ok(Some(self.is_def_eq_core(a, b)?));
        }
        Ok(None)
    }

    fn lazy_delta_reduction(&mut self, t_n: &mut ExprId, s_n: &mut ExprId) -> R<Option<bool>> {
        loop {
            if let Some(r) = self.is_def_eq_offset(*t_n, *s_n)? {
                return Ok(Some(r));
            }
            if (!self.st.expr(*t_n).has_fvar() && !self.st.expr(*s_n).has_fvar())
                || self.eager_reduce
            {
                if let Some(tv) = self.reduce_nat(*t_n)? {
                    return Ok(Some(self.is_def_eq_core(tv, *s_n)?));
                } else if let Some(sv) = self.reduce_nat(*s_n)? {
                    return Ok(Some(self.is_def_eq_core(*t_n, sv)?));
                }
            }
            match self.lazy_delta_reduction_step(t_n, s_n)? {
                Status::Continue => {}
                Status::Unknown => return Ok(None),
                Status::Equal => return Ok(Some(true)),
                Status::Diff => return Ok(Some(false)),
            }
        }
    }

    fn lazy_delta_proj_reduction(
        &mut self,
        mut t_n: ExprId,
        mut s_n: ExprId,
        sname: NameId,
        idx: u32,
    ) -> R<bool> {
        loop {
            match self.lazy_delta_reduction_step(&mut t_n, &mut s_n)? {
                Status::Continue => {}
                Status::Equal => return Ok(true),
                Status::Unknown | Status::Diff => {
                    if let Some(t) = self.reduce_proj_core(t_n, sname, idx)?
                        && let Some(s) = self.reduce_proj_core(s_n, sname, idx)?
                    {
                        return self.is_def_eq_core(t, s);
                    }
                    return self.is_def_eq_core(t_n, s_n);
                }
            }
        }
    }

    fn try_string_lit_expansion_core(&mut self, t: ExprId, s: ExprId) -> R<Option<bool>> {
        if self.kind(t) == ExprKind::StrLit
            && let ExprView::App(f, _) = self.view(s)
            && self.is_const0(f, self.names.string_of_list)
            && self.builtins().string_expand
        {
            let c = self.string_lit_to_constructor(t);
            let w = self.whnf(c)?;
            return Ok(Some(self.is_def_eq_core(w, s)?));
        }
        Ok(None)
    }

    /// Lean's `is_unit_like` (src/kernel/type_checker.cpp, Lean's master after 4.38's inductive
    /// flags, spec 014 FR27): `t`, after any arrows, is a structure declaring eta each of whose
    /// fields is a proposition or unit-like.
    fn is_unit_like(&mut self, t: ExprId) -> R<bool> {
        if let Some(&r) = self.unit_like.get(&t) {
            return Ok(r);
        }
        let r = self.is_unit_like_core(t)?;
        self.unit_like.insert(t, r);
        Ok(r)
    }

    fn is_unit_like_core(&mut self, t: ExprId) -> R<bool> {
        let mut i = self.whnf(t)?;
        while let ExprView::Pi(n, d, b, bi) = self.view(i) {
            let x = self.mk_local_decl(n, d, bi);
            let bx = instantiate1(&mut self.st, b, x);
            i = self.whnf(bx)?;
        }
        let (head, args) = self.spine(i);
        let ExprView::Const(i_name, ls) = self.view(head) else {
            return Ok(false);
        };
        self.ensure(i_name)?;
        if !self.flags_of(i_name).is_some_and(|f| f.has_eta) {
            return Ok(false);
        }
        let ctor = match self.find_const(i_name).as_deref() {
            Some(ConstantInfo::Induct(v)) => v.ctors[0],
            _ => return Ok(false),
        };
        let c_info = self.get_const(ctor)?;
        let (cty, cps) = (c_info.cval().ty, c_info.cval().level_params.clone());
        let lvls: Vec<LevelId> = self.st.levels(ls).to_vec();
        let mut ct = instantiate_lparams(&mut self.st, cty, &cps, &lvls, C::META_LEVELS);
        // A structure has no indices, and `I As` is a type: `args` are its parameters.
        for _ in 0..args.len() {
            let ExprView::Pi(_, _, b, _) = self.view(ct) else {
                return Ok(false);
            };
            ct = b;
        }
        ct = instantiate_rev(&mut self.st, ct, &args);
        while let ExprView::Pi(n, d, b, bi) = self.view(ct) {
            if !self.is_prop(d)? && !self.is_unit_like(d)? {
                return Ok(false);
            }
            let x = self.mk_local_decl(n, d, bi);
            let bx = instantiate1(&mut self.st, b, x);
            ct = self.whnf(bx)?;
        }
        Ok(true)
    }

    fn is_def_eq_unit_like(&mut self, t: ExprId, s: ExprId) -> R<bool> {
        if self.env.renovated() {
            // Lean's `is_def_eq_unit_like` after 4.38's flags (spec 014 FR27): of a unit-like type.
            let tt = self.infer(t)?;
            let t_type = self.whnf(tt)?;
            if !self.is_unit_like(t_type)? {
                return Ok(false);
            }
            let ts = self.infer(s)?;
            return self.is_def_eq_core(t_type, ts);
        }
        let tt = self.infer(t)?;
        let t_type = self.whnf(tt)?;
        let i = self.st.app_head(t_type);
        let ExprView::Const(i_name, _) = self.view(i) else {
            return Ok(false);
        };
        self.ensure(i_name)?;
        // Lean 4.38 (spec 014 FR27): a type declaring eta; Lean v4.36: a structure.
        let eta = match self.flags_of(i_name) {
            Some(f) => f.has_eta,
            None => self.is_non_rec_structure(i_name),
        };
        if !eta {
            return Ok(false);
        }
        let ctor = match self.find_const(i_name).as_deref() {
            Some(ConstantInfo::Induct(v)) => v.ctors[0],
            _ => return Ok(false),
        };
        let nfields = match self.get_const(ctor)?.deref() {
            ConstantInfo::Ctor(c) => c.num_fields,
            _ => return reject("constructor expected"),
        };
        if nfields != 0 {
            return Ok(false);
        }
        let ts = self.infer(s)?;
        self.is_def_eq_core(t_type, ts)
    }

    /// Definitional equality (`is_def_eq`).
    pub fn is_def_eq(&mut self, t: ExprId, s: ExprId) -> R<bool> {
        self.enter()?;
        let r = self.is_def_eq_core(t, s);
        self.depth -= 1;
        let r = r?;
        if r && self.cacheable_pair(t, s) && self.ctx.caches_reliable() {
            self.success.insert(pair_key(t, s));
        }
        Ok(r)
    }

    fn is_def_eq_core(&mut self, t: ExprId, s: ExprId) -> R<bool> {
        self.lean_enter()?;
        let r = self.is_def_eq_core_entered(t, s);
        self.lean_depth -= 1;
        r
    }

    fn is_def_eq_core_entered(&mut self, t: ExprId, s: ExprId) -> R<bool> {
        if let Some(r) = self.quick_is_def_eq(t, s)? {
            return Ok(r);
        }
        // `Bool.true` without universe levels: a constant of that name with levels is another
        // term (spec 014 FR20).
        if (!self.st.expr(t).has_fvar() || self.eager_reduce)
            && self.is_const0(s, self.names.bool_true)
        {
            let w = self.whnf(t)?;
            if self.is_const0(w, self.names.bool_true) {
                return Ok(true);
            }
        }
        // Lean v4.37: proof irrelevance on the terms themselves, before `whnf_core`.
        if self.v4_37
            && let Some(r) = self.is_def_eq_proof_irrel(t, s)?
        {
            return Ok(r);
        }
        let mut t_n = self.whnf_core(t, false, true)?;
        let mut s_n = self.whnf_core(s, false, true)?;
        if (t_n != t || s_n != s)
            && let Some(r) = self.quick_is_def_eq(t_n, s_n)?
        {
            return Ok(r);
        }
        // An unassigned metavariable at a head: Meta may assign it (spec 014 FR18).
        if self.mvar_head(t_n) || self.mvar_head(s_n) {
            return Self::mvar_decides();
        }
        if !self.v4_37
            && let Some(r) = self.is_def_eq_proof_irrel(t_n, s_n)?
        {
            return Ok(r);
        }
        if let Some(r) = self.lazy_delta_reduction(&mut t_n, &mut s_n)? {
            return Ok(r);
        }
        if let (ExprView::Const(c1, l1), ExprView::Const(c2, l2)) = (self.view(t_n), self.view(s_n))
            && c1 == c2
        {
            if self.levels_def_eq(l1, l2) {
                return Ok(true);
            }
            if self.levels_have_mvar(l1) || self.levels_have_mvar(l2) {
                return Self::mvar_decides();
            }
        }
        if let (ExprView::FVar(a), ExprView::FVar(b)) = (self.view(t_n), self.view(s_n))
            && a == b
        {
            return Ok(true);
        }
        if let (ExprView::Proj(s1, i1, x1), ExprView::Proj(s2, i2, x2)) =
            (self.view(t_n), self.view(s_n))
            && s1 == s2
            && i1 == i2
            && self.lazy_delta_proj_reduction(x1, x2, s1, i1)?
        {
            return Ok(true);
        }
        let t_nn = self.whnf_core(t_n, false, false)?;
        let s_nn = self.whnf_core(s_n, false, false)?;
        if t_nn != t_n || s_nn != s_n {
            return self.is_def_eq_core(t_nn, s_nn);
        }
        if self.is_def_eq_app(t_n, s_n)? {
            return Ok(true);
        }
        if self.try_eta_expansion_core(t_n, s_n)? || self.try_eta_expansion_core(s_n, t_n)? {
            return Ok(true);
        }
        if self.try_eta_struct_core(t_n, s_n)? || self.try_eta_struct_core(s_n, t_n)? {
            return Ok(true);
        }
        if let Some(r) = self.try_string_lit_expansion_core(t_n, s_n)? {
            return Ok(r);
        }
        if let Some(r) = self.try_string_lit_expansion_core(s_n, t_n)? {
            return Ok(r);
        }
        if self.is_def_eq_unit_like(t_n, s_n)? {
            return Ok(true);
        }
        Ok(false)
    }
}

#[cfg(test)]
mod nat_size_tests {
    use super::nat_bytes;
    use num_bigint::BigUint;

    /// spec 014 FR15: numerals are measured as Lean measures them (`lean_nat_size_in_bytes`: eight
    /// bytes per 64-bit limb, eight for a small one), so `LEAN_NAT_MAX_SIZE` refuses the numerals
    /// Lean's kernel refuses (lean4 tests/elab/nat_size_limit.lean: 2^64 is within 16 bytes, 2^128
    /// is not).
    #[test]
    fn numerals_are_measured_as_lean_measures_them() {
        assert_eq!(nat_bytes(&BigUint::from(0u32)), 8);
        assert_eq!(nat_bytes(&BigUint::from(u64::MAX)), 8);
        assert_eq!(nat_bytes(&(BigUint::from(1u32) << 64)), 16);
        assert_eq!(nat_bytes(&((BigUint::from(1u32) << 128) - 1u32)), 16);
        assert_eq!(nat_bytes(&(BigUint::from(1u32) << 128)), 24);
    }
}

/// Cuts `s` to at most `max` bytes, at a character boundary, marking the cut with an ellipsis.
fn shorten(s: &mut String, max: usize) {
    if s.len() > max {
        let mut cut = max;
        while !s.is_char_boundary(cut) {
            cut -= 1;
        }
        s.truncate(cut);
        s.push('…');
    }
}

#[cfg(test)]
mod shorten_tests {
    use super::shorten;

    /// spec 014 FR15: a long rendering in an error message is cut at a character, not inside one
    /// (lean4 tests/elab/iterators.lean: a term with multi-byte names made `Checker::pp` panic,
    /// so slean-kernel on `addDecl` declined where it rejects).
    #[test]
    fn long_renderings_are_cut_at_a_character() {
        let mut s = "α".repeat(1500);
        shorten(&mut s, 2000);
        assert!(s.ends_with('…'));
        assert!(s.len() <= 2000 + '…'.len_utf8());
        assert!(s.trim_end_matches('…').chars().all(|c| c == 'α'));
        let mut short = "ok".to_string();
        shorten(&mut short, 2000);
        assert_eq!(short, "ok");
    }
}
