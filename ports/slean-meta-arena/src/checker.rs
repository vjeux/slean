//! The engine's `Checker`: Meta's native `whnfCore` and `whnf` over a term store's overlay, their
//! caches, and what every question needs beside them (constants loaded when they're met, free
//! variables, the recursion's depth, what `diagnostics` counts). It asks a context for what Meta
//! knows (spec 027 FR22, [`crate::ctx`]). `isDefEq`, `inferType` and the rest are functions over it
//! ([`crate::defeq`], [`crate::infer`]). What the kernel accepts is [`slean_kernel::nbe`]'s to say.
//!
//! Terms are hash-consed: caches are keyed by 32-bit ids and structural equality is id equality.

use std::ops::Deref;
use std::rc::Rc;

use slean_base::hash::table::FxHashMap;
use slean_base::number::Natural;
use slean_term::decl::*;
use slean_term::*;

use crate::ctx::{FOREIGN_FVAR, ReduceCtx, UnkeyedReads};
use crate::decline;
use crate::error::R;
use slean_kernel::env::Env;
use slean_kernel::error::LocalDecl;
use slean_kernel::expr::*;
use slean_kernel::level::LevelOps;
use slean_kernel::names::Names;

/// What `diagnostics` counts by constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Counted {
    /// The unfoldings, as Lean's kernel counts them (`record_unfold`: a definition unfolded, a recursor or
    /// the quotient package reduced).
    Unfold,
    /// `f a =?= f b` tried by the arguments (`recordDefEqHeuristic`).
    DefEqHeuristic,
}

/// What `diagnostics` counted.
pub type Counts = FxHashMap<(Counted, NameId), u64>;

/// What a checker's session loaded that a later session on the same overlay and environment may
/// keep ([`Checker::take_session`], [`Checker::put_session`]): the constants and values its
/// loader decoded into the overlay, and the constants' values at universe levels (closed terms,
/// whatever the rules). Its caches of reduction facts are not kept: a fact about a term with a
/// free variable may have read a metavariable's value through a `let` variable's.
#[derive(Default)]
pub struct Session {
    loaded: FxHashMap<NameId, ExprId>,
    loaded_consts: FxHashMap<NameId, Option<Rc<ConstantInfo>>>,
    ensured: crate::IdBits,
    unfold: FxHashMap<u32, ExprId>,
}

/// A set of the checker's caches of reduction facts ([`Checker::swap_caches`]).
#[derive(Default)]
pub struct Caches {
    /// `whnfCore` and `whnf`: each result with the names its computation took, what it read that is
    /// not in a key in the two highest bits ([`UnkeyedReads::since`]: with an option read it holds
    /// for this question), and its heartbeats and frames.
    whnf_core: FxHashMap<InContext, (ExprId, u32, Cost)>,
    whnf: FxHashMap<InContext, (ExprId, u32, Cost)>,
    /// spec 027 FR32: `whnf` of terms with metavariables, each result with the state it holds
    /// for ([`ReduceCtx::reduction_generation`]), the names, heartbeats and frames its
    /// computation took.
    whnf_mvars: FxHashMap<InContext, KeptWhnf>,
    /// Meta's `inferType` ([`crate::infer`]) of terms without metavariables, none in the type
    /// either (`Meta.Cache.inferType`), and what working it out read that is not in a key
    /// ([`UnkeyedReads::since`]): with a read it holds for this question, Meta's cache giving it
    /// to the next.
    meta_infer: FxHashMap<u32, (ExprId, u32)>,
    /// `getFunInfoNArgs` ([`crate::funinfo`]) by function and number of arguments
    /// (`Meta.Cache.funInfo`).
    fun_info: FxHashMap<(u32, u32), Rc<crate::funinfo::FunInfo>>,
    /// Bitmask of maps above that currently contain at least one open (`has_fvar || has_mvar`)
    /// entry, or one that holds for its question: bit 0=`whnf_core`, 1=`whnf`, 2=`meta_infer`,
    /// 3=`fun_info`.
    /// Lets `retain_closed` skip every untouched or closed-only map in O(1).
    dirty_open_mask: u8,
}

/// A term and the local context it was reduced in ([`Checker::context`]): what a `let` variable is
/// worth is its context's to say. A term without free variables has one reduction in all of them,
/// in the question's own.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct InContext(u64);

impl InContext {
    fn term(self) -> u32 {
        self.0 as u32
    }
}

/// A `whnf` result kept for one state of the metavariables ([`Caches::whnf_mvars`]).
#[derive(Clone, Copy)]
struct KeptWhnf {
    result: ExprId,
    generation: [u64; 3],
    names: u32,
    cost: Cost,
}

/// What a kept reduction took: its heartbeats, and the frames of Meta's recursion inside it
/// ([`Checker::count_frames`]; the most there is room for stands for any more).
#[derive(Clone, Copy)]
struct Cost(u64);

impl Cost {
    fn new(heartbeats: u64, frames: u32) -> Cost {
        Cost(heartbeats << 16 | u64::from(frames.min(0xffff)))
    }

    #[inline(always)]
    fn heartbeats(self) -> u64 {
        self.0 >> 16
    }

    #[inline(always)]
    fn frames(self) -> u32 {
        match self.0 as u16 {
            u16::MAX => u32::MAX,
            frames => frames.into(),
        }
    }
}

/// The most results [`Caches::whnf_mvars`] keeps before it starts again.
const WHNF_MVARS_ROOM: usize = 1 << 16;

impl Caches {
    /// Empties them, their room kept (a set reused by the next session instead of grown again).
    pub fn clear(&mut self) {
        self.whnf_core.clear();
        self.whnf.clear();
        self.whnf_mvars.clear();
        self.meta_infer.clear();
        self.fun_info.clear();
        self.dirty_open_mask = 0;
    }

    /// Keeps only the facts about closed terms (no free variable, no metavariable of either
    /// kind) that Meta's caches need not give ([`UnkeyedReads`]): what a later session on the same
    /// overlay, environment and settings may still read (free variables are numbered per session,
    /// metavariables get assigned).
    pub fn retain_closed(&mut self, st: &impl slean_term::Terms) {
        self.whnf_mvars.clear();
        let mask = self.dirty_open_mask;
        if mask == 0 {
            return;
        }
        self.dirty_open_mask = 0;
        let closed = |raw: u32| {
            let n = st.expr(ExprId(raw));
            !n.has_fvar() && !n.has_mvar()
        };
        if mask & (1 << 0) != 0 {
            self.whnf_core
                .retain(|&k, v| closed(k.term()) && v.1 & UnkeyedReads::OPTION == 0);
        }
        if mask & (1 << 1) != 0 {
            self.whnf
                .retain(|&k, v| closed(k.term()) && v.1 & UnkeyedReads::OPTION == 0);
        }
        if mask & (1 << 2) != 0 {
            self.meta_infer.retain(|&k, v| closed(k) && v.1 == 0);
        }
        if mask & (1 << 3) != 0 {
            self.fun_info.retain(|&(f, _), i| closed(f) && i.reads == 0);
        }
    }

    /// [`Caches::retain_closed`] for the caches Meta has too (`whnf`, `inferType`, `funInfo`):
    /// under `set_option diagnostics true`, what the others hold counts again.
    pub fn retain_closed_whnf(&mut self, st: &impl slean_term::Terms) {
        self.retain_closed(st);
        self.whnf_core.clear();
    }

    /// Whether they hold nothing.
    fn is_empty(&self) -> bool {
        self.whnf_core.is_empty()
            && self.whnf.is_empty()
            && self.whnf_mvars.is_empty()
            && self.meta_infer.is_empty()
            && self.fun_info.is_empty()
    }

    /// The most entries one of them has room for.
    pub fn room(&self) -> usize {
        [
            self.whnf_core.capacity(),
            self.whnf.capacity(),
            self.whnf_mvars.capacity(),
            self.meta_infer.capacity(),
            self.fun_info.capacity(),
        ]
        .into_iter()
        .max()
        .unwrap_or(0)
    }
}

/// Room a checker assumes it has on a thread it did not set up (see `set_stack_room`).
const DEFAULT_STACK_ROOM: usize = 4 << 20;

/// The stack a native question may recurse into, below where it starts (spec 027 FR20): the room
/// the host says its thread has left ([`ReduceCtx::stack_room`]) but 32 MiB, kept for what runs
/// above and after it (half the room when that is under 64 MiB), else [`DEFAULT_STACK_ROOM`].
/// Lean's threads have stacks of 1 GiB (`LEAN_DEFAULT_THREAD_STACK_SIZE`), where Lean recurses
/// as deep as `maxRecDepth` lets it: 4 MiB below a question stopped a `set_option maxRecDepth
/// 100000` comparison of a long string literal with `String.ofList` of its characters with a
/// false `maxRecDepth` error.
pub fn stack_budget<C: ReduceCtx>() -> usize {
    match C::stack_room() {
        Some(room) if room > 64 << 20 => room - (32 << 20),
        Some(room) => room / 2,
        None => DEFAULT_STACK_ROOM,
    }
}

/// `Meta.State.zetaDeltaFVarIds`: the `let` variables that reduced to their values, in the order
/// they first did, for a step that fails to take its own back (`SavedState.restore`).
#[derive(Default)]
pub struct ZetaDeltaFVars {
    set: slean_base::hash::table::FxHashSet<u32>,
    order: Vec<u32>,
}

impl ZetaDeltaFVars {
    /// `addZetaDeltaFVarId x`
    pub fn insert(&mut self, x: FVarId) {
        if self.set.insert(x.0) {
            self.order.push(x.0);
        }
    }

    /// Whether `x` reduced to its value.
    pub fn contains(&self, x: FVarId) -> bool {
        self.set.contains(&x.0)
    }

    /// The variables, in order.
    pub fn as_slice(&self) -> &[u32] {
        &self.order
    }

    /// Takes back all but the first `n`.
    pub(crate) fn truncate(&mut self, n: usize) {
        for x in self.order.drain(n..) {
            self.set.remove(&x);
        }
    }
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

/// What a checker asks for the constants its environment does not hold ([`Checker::set_loader`]):
/// slean-kernel's [`slean_kernel::EnvLoader`], whatever its type.
pub trait Loads {
    /// [`slean_kernel::EnvLoader::load`].
    fn load_info(
        &self,
        name: NameId,
        local: &mut Local<'_>,
    ) -> Result<Option<ConstantInfo>, String>;
    /// [`slean_kernel::EnvLoader::value`].
    fn load_value(&self, name: NameId, local: &mut Local<'_>) -> Result<ExprId, String>;
}

impl<L: slean_kernel::EnvLoader> Loads for L {
    fn load_info(
        &self,
        name: NameId,
        local: &mut Local<'_>,
    ) -> Result<Option<ConstantInfo>, String> {
        self.load(name, local)
    }

    fn load_value(&self, name: NameId, local: &mut Local<'_>) -> Result<ExprId, String> {
        self.value(name, local)
    }
}

/// The engine at work on a question: a term store overlay, caches and a local context. Its reductions
/// ask their context `C` (spec 027 FR22, [`crate::ctx`]).
pub struct Checker<'a, C> {
    /// The context of the reductions, by a pointer: Meta's holds kilobytes, and a checker is made and
    /// handed over for each question.
    pub ctx: Box<C>,
    /// The term store.
    pub st: Local<'a>,
    /// The shared environment.
    pub env: &'a Env<'a>,
    /// Well-known names.
    pub names: Names,
    /// Free variables, indexed by their id.
    pub lctx: Vec<LocalDecl>,
    /// The number the context gave the local context whose declarations the foreign variables have
    /// now (0: the question's own): [`InContext`].
    pub context: u32,
    /// What is counted, under `diagnostics`.
    pub counts: Option<Counts>,
    /// Whether the kept `whnf` results of closed terms answer while unfoldings are counted: those
    /// of the run a question repeats under `diagnostics`, which Meta's cache would hold (spec 027
    /// FR43).
    pub repeats_run: bool,
    /// `zetaDeltaFVarIds`, while Meta tracks them (`trackZetaDelta`).
    pub zeta_track: Option<ZetaDeltaFVars>,
    /// Moves whenever a computation reads a metavariable other than its term's own expression
    /// metavariables: one in a variable's type or value, or in a universe level it compares. What
    /// a computation it moved in found holds for the assignments of the moment, and is not kept by
    /// its term alone (spec 027 FR22), but for `whnf` of a term without free variables, which Meta
    /// keeps too (`useWHNFCache`).
    pub(crate) mvar_reads: u64,
    /// The reduction facts of the context's current rule set: inferred types, `whnf_core` and
    /// `whnf` results (each with the names its computation took, [`ReduceCtx::name_counter`]),
    /// and the definitional equalities found and refuted. Behind one pointer, so a context that
    /// switches rule sets exchanges them in constant time ([`Checker::swap_caches`]).
    caches: Box<Caches>,
    unfold_cache: FxHashMap<u32, ExprId>,
    /// The values left out of the store that were loaded into `st` this session.
    loaded: FxHashMap<NameId, ExprId>,
    /// Where the constants `env` does not hold come from ([`Checker::set_loader`]), and what
    /// this session loaded (`None`: no such constant).
    pub(crate) loader: Option<&'a dyn Loads>,
    loaded_consts: FxHashMap<NameId, Option<Rc<ConstantInfo>>>,
    /// The names [`Checker::ensure`] is done with this session: the constants held (by `env` or
    /// the block) whose related constants it made sure of, and those the loader was asked for
    /// (`loaded_consts`'s names): one bit each, its fast path a load.
    ensured: crate::IdBits,
    /// Meta's recursion depth (`currRecDepth`), from the one the question is asked at, and the most
    /// it may reach ([`ReduceCtx::rec_depth`]): [`Checker::with_inc_rec_depth`]'s.
    pub rec_depth: u32,
    max_rec_depth: u32,
    /// The deepest `rec_depth` was in the kept computation under way
    /// ([`Checker::count_frames`]).
    deepest: u32,
    /// The heartbeats the `whnf` computations of terms Meta caches (`useWHNFCache`: no free
    /// variable, no expression metavariable) took, each counted once (an enclosing one's count
    /// stands for those inside it): what a recomputation of a term Meta does not cache finds in
    /// Meta's cache instead of spending again ([`Checker::whnf`], spec 001 FR5).
    cached_beats: u64,
    stack_base: usize,
    stack_limit: usize,
    e: WellKnown,
}

/// The ids a checker interns in its overlay for itself (its names, its well-known terms): valid
/// as long as the overlay is ([`Checker::into_local`], [`Checker::with_ctx_on`]). And its tables of
/// reduction facts, where it left them empty, so that the next checker allocates none.
pub struct CheckerSeed {
    names: Names,
    e: WellKnown,
    caches: Option<Box<Caches>>,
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
        }
    }
}

impl<'a, C: ReduceCtx> Checker<'a, C> {
    /// A checker over `base` and `env` whose reductions ask `ctx` (spec 027 FR22).
    pub fn with_ctx(base: &'a Frozen, env: &'a Env, ctx: C) -> Checker<'a, C> {
        Self::with_ctx_on(base.local(), env, Box::new(ctx), None)
    }

    /// The checker's overlay, with the ids it interned there for itself, for a later session
    /// ([`Checker::with_ctx_on`]).
    pub fn into_local(self) -> (slean_term::Local<'a>, CheckerSeed) {
        let seed = CheckerSeed {
            names: self.names,
            e: self.e,
            caches: Some(self.caches).filter(|c| c.is_empty()),
        };
        (self.st, seed)
    }

    /// [`Checker::with_ctx`] on the overlay `st` kept from an earlier session on the same store,
    /// with the ids that session's checker interned there (`seed`: interned again when `None`).
    pub fn with_ctx_on(
        st: slean_term::Local<'a>,
        env: &'a Env,
        ctx: Box<C>,
        seed: Option<CheckerSeed>,
    ) -> Checker<'a, C> {
        let mut st = st;
        let (names, e, caches) = match seed {
            Some(s) => (s.names, s.e, s.caches),
            None => {
                let names = Names::new(&mut st);
                let e = WellKnown::new(&mut st, &names);
                (names, e, None)
            }
        };
        let zeta_track = ctx.tracks_zeta_delta().then(ZetaDeltaFVars::default);
        let (rec_depth, max_rec_depth) = ctx.rec_depth();
        let mut c = Checker {
            ctx,
            st,
            env,
            names,
            lctx: Vec::new(),
            context: 0,
            counts: None,
            repeats_run: false,
            zeta_track,
            mvar_reads: 0,
            caches: caches.unwrap_or_default(),
            unfold_cache: FxHashMap::default(),
            loaded: FxHashMap::default(),
            loader: None,
            loaded_consts: FxHashMap::default(),
            ensured: crate::IdBits::default(),
            rec_depth,
            max_rec_depth,
            deepest: rec_depth,
            cached_beats: 0,
            stack_base: 0,
            stack_limit: 0,
            e,
        };
        c.set_stack_room(stack_budget::<C>());
        c
    }

    /// The value `v` of the definition, theorem or opaque constant `name`, or, when its loader
    /// left it out (`ExprId::NONE`, [`slean_kernel::EnvLoader::value`]), its value loaded into the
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
            return decline(slean_kernel::TOO_DEEP);
        }
        self.loaded.insert(name, e);
        Ok(e)
    }

    /// What the session loaded, for a later session ([`Checker::put_session`]).
    pub fn take_session(&mut self) -> Session {
        Session {
            loaded: std::mem::take(&mut self.loaded),
            loaded_consts: std::mem::take(&mut self.loaded_consts),
            ensured: std::mem::take(&mut self.ensured),
            unfold: std::mem::take(&mut self.unfold_cache),
        }
    }

    /// Continues with what `s` loaded ([`Checker::take_session`]).
    pub fn put_session(&mut self, s: Session) {
        self.loaded = s.loaded;
        self.loaded_consts = s.loaded_consts;
        self.ensured = s.ensured;
        self.unfold_cache = s.unfold;
    }

    /// Forgets the names it found no constant for: another environment may declare them.
    pub fn forget_missing(&mut self) {
        let ensured = &mut self.ensured;
        self.loaded_consts.retain(|&n, c| {
            if c.is_none() {
                ensured.remove(n);
            }
            c.is_some()
        });
    }

    /// Forgets the constants `gone`, with their values: another environment has others of these
    /// names, or none.
    pub fn forget_consts(&mut self, gone: &crate::FxHashSet<NameId>) {
        for &n in gone {
            self.loaded.remove(&n);
            self.loaded_consts.remove(&n);
            self.ensured.remove(n);
        }
        // One that names a constant that is gone is asked for again, and that one with it ([`Checker::ensure`]).
        for (&n, c) in &self.loaded_consts {
            if (c.as_deref()).is_some_and(|c| c.related().any(|m| gone.contains(m))) {
                self.ensured.remove(n);
            }
        }
        let st = &self.st;
        self.unfold_cache
            .retain(|&f, _| match st.expr_view(ExprId(f)) {
                ExprView::Const(n, _) => !gone.contains(&n),
                _ => true,
            });
    }

    /// Meta's `inferType e` kept for the configuration.
    #[inline]
    pub(crate) fn kept_meta_infer(&self, e: ExprId) -> Option<ExprId> {
        let &(ty, reads) = self.caches.meta_infer.get(&e.raw())?;
        self.ctx.note_unkeyed(reads);
        Some(ty)
    }

    /// Keeps `ty` as Meta's `inferType e`, with what working it out read
    /// ([`UnkeyedReads::since`]).
    pub(crate) fn keep_meta_infer(&mut self, e: ExprId, ty: ExprId, reads: u32) {
        self.caches.dirty_open_mask |= ((reads != 0 || self.st.expr(e).has_fvar()) as u8) << 2;
        self.caches.meta_infer.insert(e.raw(), (ty, reads));
    }

    /// `getFunInfoNArgs f n` kept for the configuration.
    #[inline]
    pub(crate) fn kept_fun_info(&self, f: ExprId, n: usize) -> Option<Rc<crate::funinfo::FunInfo>> {
        let info = self.caches.fun_info.get(&(f.raw(), n as u32)).cloned()?;
        self.ctx.note_unkeyed(info.reads);
        Some(info)
    }

    /// Keeps `info` as `getFunInfoNArgs f n`.
    pub(crate) fn keep_fun_info(&mut self, f: ExprId, n: usize, info: Rc<crate::funinfo::FunInfo>) {
        let node = self.st.expr(f);
        self.caches.dirty_open_mask |=
            ((info.reads != 0 || node.has_fvar() || node.has_mvar()) as u8) << 3;
        self.caches.fun_info.insert((f.raw(), n as u32), info);
    }

    /// Exchanges the checker's caches of reduction facts with `c`'s: a context whose rules
    /// change (Meta's transparency, its configuration) keeps a set per rule set instead of
    /// clearing them. The constants' values at universe levels do not depend on the rules: they
    /// stay.
    pub fn swap_caches(&mut self, c: &mut Box<Caches>) {
        std::mem::swap(&mut self.caches, c);
    }

    /// Clears the caches (but keeps local terms).
    pub fn clear_caches(&mut self) {
        self.caches.clear();
        self.unfold_cache.clear();
    }

    // -----------------------------------------------------------------------------
    // Environment access
    // -----------------------------------------------------------------------------

    /// The constant named `n`, if visible, as the context's environment shows it
    /// ([`ReduceCtx::const_in_view`]).
    #[inline]
    pub fn find_const(&self, n: NameId) -> Option<CRef<'a>> {
        C::const_in_view(self, n, self.held_const(n)?)
    }

    /// The constant named `n` as the kernel's environment holds it, or the loader brought it.
    #[inline]
    fn held_const(&self, n: NameId) -> Option<CRef<'a>> {
        let env: &'a Env<'a> = self.env;
        match env.get(n) {
            Some(e) => Some(CRef::Env(&e.info)),
            None => self.loaded_consts.get(&n)?.clone().map(CRef::Over),
        }
    }

    /// Loads the constants this checker's environment does not hold from `loader` (spec 014
    /// FR15): each the first time a question needs it in a session, its terms in `st`.
    pub fn set_loader(&mut self, loader: &'a dyn Loads) {
        self.loader = Some(loader);
    }

    /// Loads constant `n` unless the environment or this session has it already
    /// (nothing without a loader), with the constants its record names (an inductive's
    /// constructors and block, a constructor's inductive, a recursor's block and its rules'
    /// constructors).
    #[inline]
    pub fn ensure(&mut self, n: NameId) -> R<()> {
        if self.loader.is_none() || self.ensured.contains(n) {
            return Ok(());
        }
        let env: &'a Env<'a> = self.env;
        match env.get(n) {
            // Held, but perhaps without what its record names.
            Some(e) => {
                self.ensured.insert(n);
                for &m in e.info.related() {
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
        self.ensured.insert(n);
        let Some(c) = c else {
            return Ok(());
        };
        for e in c.exprs() {
            if e != ExprId::NONE && self.st.expr(e).loose_bvar_range() == u32::MAX {
                return decline(slean_kernel::TOO_DEEP);
            }
        }
        for &m in c.related() {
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

    /// Lean's `is_non_rec_structure`.
    pub fn is_non_rec_structure(&self, n: NameId) -> bool {
        match self.find_const(n).as_deref() {
            Some(ConstantInfo::Induct(v)) => v.ctors.len() == 1 && v.num_indices == 0 && !v.is_rec,
            _ => false,
        }
    }

    /// A literal's type (`Literal.type`), `Nat` or `String`.
    pub(crate) fn lit_type(&self, nat: bool) -> ExprId {
        if nat { self.e.nat } else { self.e.string }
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
            ExprView::Nat(slean_term::NatValue::Small(v)) => {
                let _ = write!(out, "{v}");
            }
            ExprView::Nat(slean_term::NatValue::Big(n)) => {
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

    /// `e.getAppFn` and `e.getAppArgs`.
    #[inline]
    pub(crate) fn spine(&self, e: ExprId) -> (ExprId, crate::SpineArgs) {
        crate::app_spine_small(&self.st, e)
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
        self.st.mk_fvar(FVarId(id))
    }

    /// The variable of a `let` (`nondep = false`) or a `have` (`nondep = true`) binder. A
    /// `have`'s is no `let` variable to Meta (`whnfEasyCases` unfolds only a declaration with
    /// `nondep := false`, and `LocalDecl.value?` hides a `have`'s value): a local without value.
    pub fn mk_let_or_have_decl(
        &mut self,
        name: NameId,
        ty: ExprId,
        value: ExprId,
        nondep: bool,
    ) -> ExprId {
        if nondep {
            self.mk_local_decl(name, ty, BinderInfo::Default)
        } else {
            self.mk_let_decl(name, ty, value)
        }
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
        self.st.mk_fvar(FVarId(id))
    }

    /// `e` with the free variables `fvars` replaced by loose bound variables, the last one
    /// `#0` (a context building `fun fvars => e`, Meta's `mkLambdaFVars`).
    pub fn abstract_fvars(&mut self, e: ExprId, fvars: &[ExprId]) -> ExprId {
        abstract_fvars(&mut self.st, e, fvars)
    }

    /// Counts `c`, under `diagnostics`.
    #[inline]
    pub fn count(&mut self, what: Counted, c: NameId) {
        if let Some(counts) = &mut self.counts {
            *counts.entry((what, c)).or_insert(0) += 1;
        }
    }

    /// `ConstantInfo.value?` of the constant `c`: a definition's value (loaded when the store deferred
    /// it). An `opaque` constant's is not to be looked into, and a theorem's proof is no value (spec 027
    /// FR65).
    pub fn constant_value(&mut self, c: NameId) -> Option<ExprId> {
        let d = self.find_or_load_const(c)?;
        let ConstantInfo::Defn(v) = &*d else {
            return None;
        };
        self.def_value(d.name(), v.value).ok()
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

    /// `e.consumeTypeAnnotations`
    pub fn consume_type_annotations(&self, e: ExprId) -> ExprId {
        slean_kernel::expr::consume_type_annotations(&self.st, &self.names, e)
    }

    /// `e.cleanupAnnotations`: the metadata and type annotations around `e` removed, as often as
    /// they nest.
    pub fn cleanup_annotations(&self, mut e: ExprId) -> ExprId {
        loop {
            let e2 = self.consume_type_annotations(crate::offset::consume_mdata(self, e));
            if e2 == e {
                return e;
            }
            e = e2;
        }
    }

    /// `e.lowerLooseBVars s d`.
    pub fn lower_loose_bvars(&mut self, e: ExprId, s: u32, d: u32) -> ExprId {
        lower_loose_bvars(&mut self.st, e, s, d)
    }

    /// The local declaration of a free variable expression: the checker's own, or with
    /// [`FOREIGN_FVAR`] the context's ([`ReduceCtx::foreign_local_decl`]).
    pub fn local_decl(&mut self, fvar: ExprId) -> Option<LocalDecl> {
        let d = match self.view(fvar) {
            ExprView::FVar(FVarId(i)) if C::FOREIGN_FVARS && i & FOREIGN_FVAR != 0 => {
                self.ctx.foreign_local_decl(&mut self.st, FVarId(i))
            }
            ExprView::FVar(FVarId(i)) => self.lctx.get(i as usize).copied(),
            _ => None,
        }?;
        if C::MVARS {
            let read = |x| self.st.expr(x).has_mvar();
            self.mvar_reads += (read(d.ty) || d.value.is_some_and(read)) as u64;
        }
        Some(d)
    }

    /// Whether `e` is a `let` free variable, using [`ReduceCtx::foreign_is_let`] so plain
    /// `cdecl` variables never force eager type decoding.
    pub fn is_let_fvar(&mut self, e: ExprId) -> bool {
        match self.view(e) {
            ExprView::FVar(FVarId(i)) => {
                if C::FOREIGN_FVARS && i & FOREIGN_FVAR != 0 {
                    return self.ctx.foreign_is_let(&mut self.st, FVarId(i));
                }
                self.lctx.get(i as usize).is_some_and(|d| d.value.is_some())
            }
            _ => false,
        }
    }

    /// Whether the `let` variable `e` (`fv`) reduces to its value here (the context decides:
    /// [`ReduceCtx::zeta_delta_fvar`]); one that does is noted while [`Checker::zeta_track`] is on
    /// (`trackZetaDelta`'s `zetaDeltaFVarIds`, for `letToHave`).
    fn zeta_delta_let(&mut self, e: ExprId, fv: FVarId) -> bool {
        if !self.is_let_fvar(e) || !self.ctx.zeta_delta_fvar(fv) {
            return false;
        }
        if let Some(t) = self.zeta_track.as_mut() {
            t.insert(fv);
        }
        true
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

    /// Whether the thread's stack has room for the recursion to go on ([`Checker::set_stack_room`]).
    pub(crate) fn check_stack(&mut self) -> R<()> {
        let marker = 0u8;
        let sp = std::hint::black_box(&marker) as *const u8 as usize;
        if self.stack_base.saturating_sub(sp) > self.stack_limit {
            return C::throw_max_rec_depth(self);
        }
        Ok(())
    }

    /// `withIncRecDepth k`: a frame of Meta's recursion, taken where Lean's `whnf`, `inferType`,
    /// `isDefEq`, `synthPending` and `simp` take one; at `maxRecDepth`, Lean's error.
    pub fn with_inc_rec_depth<T>(&mut self, k: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.inc_rec_depth()?;
        let r = k(self);
        self.rec_depth -= 1;
        r
    }

    /// [`Checker::with_inc_rec_depth`]'s frame, which the caller gives back.
    #[inline(always)]
    fn inc_rec_depth(&mut self) -> R<()> {
        self.check_rec_depth()?;
        self.rec_depth += 1;
        Ok(())
    }

    #[inline(always)]
    fn check_rec_depth(&mut self) -> R<()> {
        if self.rec_depth >= self.max_rec_depth {
            return C::throw_max_rec_depth(self);
        }
        self.deepest = self.deepest.max(self.rec_depth + 1);
        Ok(())
    }

    /// Runs `k`, whose result is kept: with the frames it took from here.
    fn count_frames<T>(&mut self, k: impl FnOnce(&mut Self) -> T) -> (T, u32) {
        let outer = std::mem::replace(&mut self.deepest, self.rec_depth);
        let r = k(self);
        let frames = self.deepest - self.rec_depth;
        self.deepest = self.deepest.max(outer);
        (r, frames)
    }

    /// Runs `k`, whose result Meta's caches keep. One that took frames rests on `maxRecDepth`, an
    /// option no key holds, and is noted as having read it ([`UnkeyedReads::OPTION`]): Meta's cache
    /// alone gives it to a later question, as to Lean's, which takes its frames again where that
    /// cache was emptied since.
    pub(crate) fn noting_depth<T>(&mut self, k: impl FnOnce(&mut Self) -> T) -> T {
        let (r, frames) = self.count_frames(k);
        if frames != 0 {
            self.ctx.note_unkeyed(UnkeyedReads::OPTION);
        }
        r
    }

    /// Whether a kept reduction that Lean makes again, as it keeps none like it, may answer: not
    /// where its frames pass the limit from here (it is made again then: what Lean keeps inside it
    /// takes none).
    #[inline(always)]
    fn fits(&mut self, frames: u32) -> bool {
        let deepest = self.rec_depth.saturating_add(frames);
        let fits = deepest <= self.max_rec_depth;
        if fits {
            self.deepest = self.deepest.max(deepest);
        }
        fits
    }

    /// Declares that the current thread's stack has `bytes` of room left for this
    /// checker; deeper recursion declines instead of overflowing.
    pub fn set_stack_room(&mut self, bytes: usize) {
        let marker = 0u8;
        self.stack_base = std::hint::black_box(&marker) as *const u8 as usize;
        self.stack_limit = bytes;
    }

    // -----------------------------------------------------------------------------
    // Weak head normal form
    // -----------------------------------------------------------------------------

    /// Weak head normal form without delta reduction (`whnf_core`).
    pub fn whnf_core(&mut self, e: ExprId) -> R<ExprId> {
        match self.view(e) {
            ExprView::BVar(_)
            | ExprView::Sort(_)
            | ExprView::Pi(..)
            | ExprView::Const(..)
            | ExprView::Lam(..)
            | ExprView::Nat(slean_term::NatValue::Small(_))
            | ExprView::Nat(slean_term::NatValue::Big(_))
            | ExprView::Str(_) => return Ok(e),
            ExprView::MVar(_) => {
                if C::MVARS {
                    if let Some(v) = self.ctx.mvar_value(&mut self.st, e) {
                        return self.whnf_core(v);
                    }
                    self.ctx.stuck_mvar(e)?;
                }
                return Ok(e);
            }
            ExprView::MData(_, x) => return self.whnf_core(x),
            ExprView::FVar(fv) => {
                C::declared_fvar(self, e)?;
                if !self.zeta_delta_let(e, fv) {
                    return Ok(e);
                }
            }
            ExprView::Let(_, _, _, b, nondep) => {
                let can_zeta = self.ctx.zeta() && (!nondep || self.ctx.zeta_have());
                let can_unused = self.ctx.zeta_unused() && self.st.expr(b).loose_bvar_range() == 0;
                if !can_zeta && !can_unused {
                    return Ok(e);
                }
            }
            ExprView::Proj(..) if !self.ctx.proj() => return Ok(e),
            ExprView::App(..) | ExprView::Proj(..) => {}
        }
        let cacheable = self.cacheable(e);
        if self.counts.is_none()
            && cacheable
            && let Some(&(r, names, cost)) = self.caches.whnf_core.get(&self.in_context(e))
            && self.fits(cost.frames())
        {
            // Meta never caches `whnfCore`, but `whnf` caches closed terms (`useWHNFCache`):
            // replaying `beats` on closed `whnf_core` hits causes exponential `2^d` heartbeat
            // blowups on DAG `decide` proofs (`PhysProofOS/BootProof.lean`). Only replay
            // heartbeats for open (`has_fvar`) terms, matching `whnf` below (spec 001 FR5).
            let names = self.kept_names(names);
            if names != 0 {
                self.ctx.replay_names(names);
            }
            if self.st.expr(e).has_fvar() && cost.heartbeats() != 0 {
                self.ctx.replay_heartbeats(cost.heartbeats());
                C::check_whnf(self)?;
            }
            return Ok(r);
        }
        let before = self.ctx.name_counter();
        let (mark, reads) = (self.beats_mark(), self.mvar_reads);
        let unkeyed = self.ctx.unkeyed_reads();
        self.check_stack()?;
        let (r, frames) = self.count_frames(|c| c.whnf_core_uncached(e));
        let (r, cache) = r?;
        if cacheable
            && cache
            && self.mvar_reads == reads
            && let Some(names) = self.names_since(before)
        {
            let cost = Cost::new(self.beats_again(mark), frames);
            let names = names | self.ctx.unkeyed_reads().since(unkeyed);
            let n = self.st.expr(e);
            if n.has_fvar() || n.has_mvar() || names & UnkeyedReads::OPTION != 0 {
                self.caches.dirty_open_mask |= 1 << 0;
            }
            let key = self.in_context(e);
            self.caches.whnf_core.insert(key, (r, names, cost));
        }
        Ok(r)
    }

    /// The names a kept result took, its unkeyed reads counted.
    #[inline]
    fn kept_names(&self, names: u32) -> u32 {
        self.ctx.note_unkeyed(names & UnkeyedReads::ANY);
        names & !UnkeyedReads::ANY
    }

    /// The heartbeat counts at the start of a computation: the thread's, and
    /// [`Checker::cached_beats`].
    fn beats_mark(&self) -> (u64, u64) {
        (self.ctx.heartbeats(), self.cached_beats)
    }

    /// The heartbeats counted since `mark` that a recomputation spends again: all but those of
    /// the computations Meta caches since `mark` ([`Checker::cached_beats`]), spec 001 FR5.
    fn beats_again(&self, mark: (u64, u64)) -> u64 {
        let spent = self.ctx.heartbeats().saturating_sub(mark.0);
        spent.saturating_sub(self.cached_beats.saturating_sub(mark.1))
    }

    /// The key of `e`'s reductions: its own where nothing in it is a local context's to say.
    #[inline(always)]
    fn in_context(&self, e: ExprId) -> InContext {
        let open = || {
            let n = self.st.expr(e);
            n.has_fvar() || n.has_expr_mvar()
        };
        let context = match self.context {
            0 => 0,
            c if open() => c,
            _ => 0,
        };
        InContext(u64::from(context) << 32 | u64::from(e.raw()))
    }

    /// Whether a fact about `e` may be cached by `e` alone: always without metavariables;
    /// with them ([`ReduceCtx::MVARS`]), not for a term with an expression metavariable,
    /// which an assignment can change. Nor, while [`Checker::zeta_track`] is on, for a term with a
    /// free variable: Meta reduces it again each time, noting the `let` variables it unfolds.
    #[inline(always)]
    fn cacheable(&self, e: ExprId) -> bool {
        let n = self.st.expr(e);
        (!C::MVARS || !n.has_expr_mvar()) && (self.zeta_track.is_none() || !n.has_fvar())
    }

    /// The names the computation since `before` (its [`ReduceCtx::name_counter`]) took that a
    /// recomputation takes again: all of them but those taken on misses of Meta's caches, whose
    /// results hit there next time. `None` when it took names that do not count (inside such a
    /// miss, or in a computation Meta does not make): its result is not cached.
    fn names_since(&self, before: Option<(u64, u64, bool)>) -> Option<u32> {
        let Some((i0, m0, counting)) = before else {
            return Some(0);
        };
        let (i1, m1, _) = self.ctx.name_counter()?;
        let taken = i1.saturating_sub(i0);
        if taken == 0 {
            return Some(0);
        }
        if !counting {
            return None;
        }
        u32::try_from(taken.saturating_sub(m1.saturating_sub(m0)))
            .ok()
            .filter(|&n| n & UnkeyedReads::ANY == 0)
    }

    /// Returns the result and whether it may be cached.
    fn whnf_core_uncached(&mut self, e: ExprId) -> R<(ExprId, bool)> {
        match self.view(e) {
            ExprView::FVar(_) => {
                let v = self
                    .local_decl(e)
                    .and_then(|d| d.value)
                    .expect("let variable");
                Ok((self.whnf_core(v)?, false))
            }
            ExprView::Proj(..) => {
                let r = if let Some(m) = self.whnf_core_proj(e)? {
                    self.whnf_core(m)?
                } else {
                    e
                };
                Ok((r, true))
            }
            ExprView::App(..) => {
                // The arguments are collected only when the head reduces: the iota and context
                // reductions read them from `e` themselves, and most heads are left as they are.
                let f0 = self.st.app_head(e);
                let f = self.whnf_core(f0)?;
                if self.kind(f) == ExprKind::Lam
                    && (self.ctx.beta() || self.kind(f0) != ExprKind::Lam)
                {
                    let args = self.spine(e).1;
                    let mut m = 1;
                    let mut body = self.st.expr(f).binder_body();
                    while self.kind(body) == ExprKind::Lam && m < args.len() {
                        body = self.st.expr(body).binder_body();
                        m += 1;
                    }
                    let inst = instantiate_rev(&mut self.st, body, &args[..m]);
                    let r = self.st.mk_apps(inst, &args[m..]);
                    Ok((self.whnf_core(r)?, true))
                } else if C::MVARS && self.kind(f) == ExprKind::MVar {
                    if let Some(r) = C::whnf_delayed_assigned(self, f, e)? {
                        Ok((self.whnf_core(r)?, false))
                    } else if f == f0 {
                        Ok((e, false))
                    } else {
                        let args = self.spine(e).1;
                        let r = self.st.mk_apps(f, &args);
                        Ok((r, true))
                    }
                } else if f == f0 {
                    if !self.ctx.iota() {
                        Ok((e, false))
                    } else if let Some(r) = C::reduce_app(self, e, true)? {
                        Ok((self.whnf_core(r)?, false))
                    } else {
                        Ok((e, false))
                    }
                } else {
                    let args = self.spine(e).1;
                    let r = self.st.mk_apps(f, &args);
                    // (Meta doesn't start over with a metavariable at the head. It shows where `f0`'s value gives a
                    // delayed assignment some of its variables: with the others here, it still stays as it is.)
                    if C::MVARS && self.kind(self.st.app_head(f)) == ExprKind::MVar {
                        return Ok((r, true));
                    }
                    Ok((self.whnf_core(r)?, true))
                }
            }
            ExprView::Let(_, _, v, b, nondep) => {
                if self.ctx.zeta() && (!nondep || self.ctx.zeta_have()) {
                    let r = instantiate1(&mut self.st, b, v);
                    Ok((self.whnf_core(r)?, true))
                } else if self.ctx.zeta_unused() && self.st.expr(b).loose_bvar_range() == 0 {
                    Ok((self.whnf_core(b)?, true))
                } else {
                    Ok((e, true))
                }
            }
            _ => unreachable!("handled by whnf_core"),
        }
    }

    /// Weak head normal form (`whnf`): `whnfImp`, a frame of Meta's recursion
    /// ([`Checker::with_inc_rec_depth`]) from here, though its easy cases need none of their own.
    pub fn whnf(&mut self, e: ExprId) -> R<ExprId> {
        self.check_rec_depth()?;
        match self.view(e) {
            ExprView::BVar(_)
            | ExprView::Sort(_)
            | ExprView::Pi(..)
            | ExprView::Nat(slean_term::NatValue::Small(_))
            | ExprView::Nat(slean_term::NatValue::Big(_))
            | ExprView::Str(_) => return Ok(e),
            ExprView::MVar(_) => {
                if C::MVARS {
                    if let Some(v) = self.ctx.mvar_value(&mut self.st, e) {
                        return self.whnf(v);
                    }
                    self.ctx.stuck_mvar(e)?;
                }
                return Ok(e);
            }
            ExprView::MData(_, x) => return self.whnf(x),
            ExprView::FVar(fv) => {
                C::declared_fvar(self, e)?;
                if !self.zeta_delta_let(e, fv) {
                    return Ok(e);
                }
            }
            _ => {}
        }
        let diag = self.counts.is_some();
        let cacheable = self.cacheable(e) && (!diag || !self.st.expr(e).has_fvar());
        if cacheable
            && (!diag || self.repeats_run)
            && let Some(&(r, names, cost)) = self.caches.whnf.get(&self.in_context(e))
            && (!(self.st.expr(e).has_fvar() || self.ctx.custom_can_unfold())
                || self.fits(cost.frames()))
        {
            // Meta caches `whnf` only for terms without free variables: replay names and
            // heartbeats for fvar terms (`useWHNFCache`, spec 001 FR5). A context that does not
            // follow Meta's caches replays the names of every hit, its cache's hits and misses
            // being its own ([`ReduceCtx::replays_every_hit`]).
            let names = self.kept_names(names);
            if names != 0 && (self.st.expr(e).has_fvar() || self.ctx.replays_every_hit()) {
                self.ctx.replay_names(names);
            }
            if self.st.expr(e).has_fvar() {
                if cost.heartbeats() != 0 {
                    self.ctx.replay_heartbeats(cost.heartbeats());
                    C::check_whnf(self)?;
                }
            }
            return Ok(r);
        }
        // spec 027 FR43: Meta's own `whnf` cache answers a closed term it has (`whnfImp`'s `cached?`),
        // whatever was assigned, declared or set since, and gets each that is worked out (`cache`
        // below). It is asked before anything is worked out: on a new overlay, where the engine's
        // caches are gone, the parts of a long evaluation worked out again are as deep as those
        // Meta's cache holds and other objects, each compared with its equal node by node. Under
        // `diagnostics` it alone answers: reduced again a term's unfoldings would count again, and
        // the engine's caches also keep what Meta works out in caches apart (`realizeValue`'s) or
        // has dropped since.
        let closed = cacheable && !self.st.expr(e).has_fvar();
        if closed && let Some(r) = C::lean_whnf_cached(self, e) {
            self.ctx.note_unkeyed(UnkeyedReads::OPTION);
            return Ok(r);
        }
        // spec 027 FR32: a term with metavariables, its own or its variables', which Meta reduces
        // again each time, reduces the same while the metavariables read the same: its result is
        // kept for that state, a hit taking again the names, steps and heartbeats it took
        // (`getStuckMVar?`'s and the projections' `whnf` of the same instance terms, pass after
        // pass of `isDefEqArgs`, were a fifth of FLT's `NumberField.AdeleRing`).
        let generation = if closed || diag || self.zeta_track.is_some() {
            None
        } else {
            self.ctx.reduction_generation()
        };
        if let Some(g) = generation
            && let Some(&k) = self.caches.whnf_mvars.get(&self.in_context(e))
            && k.generation == g
            && self.fits(k.cost.frames())
        {
            self.mvar_reads += 1;
            let names = self.kept_names(k.names);
            if names != 0 {
                self.ctx.replay_names(names);
            }
            if k.cost.heartbeats() != 0 {
                self.ctx.replay_heartbeats(k.cost.heartbeats());
            }
            return Ok(k.result);
        }
        let before = self.ctx.name_counter();
        let (mark, reads) = (self.beats_mark(), self.mvar_reads);
        let unkeyed = self.ctx.unkeyed_reads();
        self.check_stack()?;
        let (r, frames) = self.count_frames(|c| {
            let depth = c.rec_depth;
            c.rec_depth += 1;
            let r = C::check_whnf(c).and_then(|()| c.whnf_loop(e));
            c.rec_depth = depth;
            r
        });
        if closed && frames != 0 {
            // As in [`Self::noting_depth`].
            self.ctx.note_unkeyed(UnkeyedReads::OPTION);
        }
        let unkeyed = self.ctx.unkeyed_reads().since(unkeyed);
        let read_option = unkeyed & UnkeyedReads::OPTION != 0;
        let r = r?;
        if closed {
            // `cache useCache e r`.
            C::lean_whnf_insert(self, e, r);
        }
        let names = self.names_since(before);
        // What a recomputation spends again (a term Meta does not cache: its hits replay it):
        // all but the computations inside it whose results Meta's cache keeps. Recording those
        // too, each replay counted them again, doubling the count at each level of a recursion
        // through `reduceMatcher?` (whose alternatives are free variables): a `decide` Lean
        // checks in 0.2 s ran out of 200000 heartbeats. The hits inside it of terms Meta does not
        // cache count, as Lean computes them again: a search Lean stops at its limit stops here
        // too (tests/elab/isDefEqProjIssue.lean).
        let again = self.beats_again(mark);
        if cacheable && !self.st.expr(e).has_fvar() {
            // A term Meta caches: a computation around it finds its result there.
            self.cached_beats = mark.1 + self.ctx.heartbeats().saturating_sub(mark.0);
        }
        let by_term = closed || cacheable && self.mvar_reads == reads;
        if by_term && let Some(names) = names {
            let cost = Cost::new(again, frames);
            let n = self.st.expr(e);
            if n.has_fvar() || n.has_mvar() || read_option {
                self.caches.dirty_open_mask |= 1 << 1;
            }
            let key = self.in_context(e);
            self.caches.whnf.insert(key, (r, names | unkeyed, cost));
        }
        if let Some(g) = generation
            && !by_term
            && let Some(names) = names
            && self.ctx.reduction_generation() == Some(g)
        {
            if self.caches.whnf_mvars.len() >= WHNF_MVARS_ROOM {
                self.caches.whnf_mvars.clear();
            }
            let key = self.in_context(e);
            self.caches.whnf_mvars.insert(
                key,
                KeptWhnf {
                    result: r,
                    generation: g,
                    names: names | unkeyed,
                    cost: Cost::new(again, frames),
                },
            );
        }
        // Meta keeps this result in its own cache (a term without free variables or expression
        // metavariables, `useWHNFCache`): a computation around it that Meta makes again finds it
        // there, taking none of its names.
        if cacheable
            && !self.st.expr(e).has_fvar()
            && let Some(names) = names
            && names != 0
        {
            self.ctx.lean_cached_names(names);
        }
        Ok(r)
    }

    fn whnf_loop(&mut self, e: ExprId) -> R<ExprId> {
        let mut t = e;
        loop {
            let t1 = self.whnf_core(t)?;
            if let Some(v) = C::reduce_nat(self, t1)? {
                return Ok(v);
            }
            match C::delta(self, t1)? {
                crate::ctx::Delta::To(next) => {
                    if self.asks_cache_again(next) {
                        return self.whnf(next);
                    }
                    self.whnf_again()?;
                    t = next;
                }
                crate::ctx::Delta::Stop => return Ok(t1),
            }
        }
    }

    /// Whether `whnfImp`, which calls itself on the unfolding `next`, looks for it in its cache there
    /// and keeps its result (`useWHNFCache`: a term without variables, no predicate of the caller's
    /// for what unfolds), so that a reduction that meets a term reduced before goes no deeper:
    /// [`Checker::whnf`] does both. It also counts the unfoldings `diagnostics` shows.
    fn asks_cache_again(&self, next: ExprId) -> bool {
        self.counts.is_some()
            || !self.st.expr(next).has_fvar()
                && self.cacheable(next)
                && !self.ctx.custom_can_unfold()
    }

    /// `whnfImp`'s call of itself on a definition's unfolding, which [`Checker::whnf_loop`] goes on
    /// with: its frame ([`Checker::with_inc_rec_depth`], [`Checker::whnf`] gives it back) and check.
    fn whnf_again(&mut self) -> R<()> {
        self.inc_rec_depth()?;
        C::check_whnf(self)
    }

    /// `nat_lit_to_constructor`
    pub fn nat_lit_to_constructor(&mut self, e: ExprId) -> ExprId {
        let v = self.nat_value(e).expect("a natural number literal");
        if v.is_zero() {
            return self.e.nat_zero;
        }
        let p = self.st.mk_nat_lit(&(v - Natural::ONE));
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

    /// `whnfCore`'s step at a projection, whose structure the context reduces ([`ReduceCtx::proj_struct`]).
    fn whnf_core_proj(&mut self, e: ExprId) -> R<Option<ExprId>> {
        let ExprView::Proj(_, idx, x) = self.view(e) else {
            unreachable!()
        };
        let c = match C::proj_struct(self, x)? {
            Some(c) => c,
            None => self.whnf(x)?,
        };
        self.project_core(c, idx)
    }

    /// `reduceProj? e` (Lean/Meta/WHNF.lean): the field of what the projection's structure is by `whnf`.
    pub fn reduce_proj(&mut self, e: ExprId) -> R<Option<ExprId>> {
        let ExprView::Proj(_, idx, x) = self.view(e) else {
            return Ok(None);
        };
        let c = self.whnf(x)?;
        self.project_core(c, idx)
    }

    /// `projectCore? c idx` (Lean/Meta/WHNF.lean): the field of `c`, an application of a constructor or a literal,
    /// of whatever structure it is: only the kernel asks for the one that the projection names.
    pub fn project_core(&mut self, c: ExprId, idx: u32) -> R<Option<ExprId>> {
        let c = self.to_ctor_if_lit(c)?;
        let (mk, args) = self.spine(c);
        let ExprView::Const(mk_name, _) = self.view(mk) else {
            return Ok(None);
        };
        self.ensure(mk_name)?;
        Ok(match self.find_const(mk_name).as_deref() {
            Some(ConstantInfo::Ctor(k)) => args.get(k.num_params as usize + idx as usize).copied(),
            _ => None,
        })
    }

    /// `e.toCtorIfLit` (Lean/Meta/WHNF.lean).
    fn to_ctor_if_lit(&mut self, e: ExprId) -> R<ExprId> {
        match self.view(e) {
            ExprView::Nat(_) => Ok(self.nat_lit_to_constructor(e)),
            ExprView::Str(_) => {
                let l = self.string_lit_to_constructor(e);
                self.whnf(l)
            }
            _ => Ok(e),
        }
    }

    /// Unfolds the definition at the head of `e` whatever [`ReduceCtx::unfold_ok`] answers: its
    /// value at the head's universe levels, `e`'s arguments in `args`: the parts of Meta's
    /// `deltaBetaDefinition`, which counts no unfolding either (`recordUnfold` is its callers').
    /// `None`: no definition with a value at the head.
    pub fn unfold_head_value(&mut self, e: ExprId, args: &mut Vec<ExprId>) -> R<Option<ExprId>> {
        let f0 = self.st.app_spine(e, args);
        let ExprView::Const(c, us) = self.view(f0) else {
            return Ok(None);
        };
        self.ensure_head(f0)?;
        let Some(d) = self.find_const(c) else {
            return Ok(None);
        };
        let ConstantInfo::Defn(v) = &*d else {
            return Ok(None);
        };
        let ls: Vec<LevelId> = self.st.levels(us).to_vec();
        if ls.len() != d.cval().level_params.len() {
            return Ok(None);
        }
        let value = self.def_value(d.name(), v.value)?;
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
        Ok(Some(f))
    }

    /// The constant `n`, loaded when the environment has it and the checker has not decoded it
    /// yet.
    pub fn find_or_load_const(&mut self, n: NameId) -> Option<CRef<'a>> {
        self.ensure(n).ok()?;
        self.find_const(n)
    }

    /// `e.instantiateLevelParams ps ls`: the universe parameters `ps` replaced by the levels `ls`
    /// (with Meta's simplifications in a context with [`ReduceCtx::META_LEVELS`]).
    pub fn instantiate_level_params(&mut self, e: ExprId, ps: &[NameId], ls: &[LevelId]) -> ExprId {
        if ps.is_empty() || ls.is_empty() {
            return e;
        }
        instantiate_lparams(&mut self.st, e, ps, ls, C::META_LEVELS)
    }

    /// `body` (a binder's body) with its loose bound variable 0 replaced by `x`.
    pub fn instantiate_body(&mut self, body: ExprId, x: ExprId) -> ExprId {
        instantiate1(&mut self.st, body, x)
    }

    // -----------------------------------------------------------------------------
    // Natural number literals
    // -----------------------------------------------------------------------------

    /// The value of a natural number literal.
    pub fn nat_value(&self, e: ExprId) -> Option<Natural> {
        match self.view(e) {
            ExprView::Nat(slean_term::NatValue::Small(v)) => Some(Natural::from(v)),
            ExprView::Nat(slean_term::NatValue::Big(n)) => Some(self.st.nat(n).clone()),
            _ => None,
        }
    }

    // -----------------------------------------------------------------------------
    // Definitional equality
    // -----------------------------------------------------------------------------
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_ctx::with_test_checker;
    use slean_term::decl::{ConstantVal, ConstructorVal, InductiveVal};

    /// `inductive New : Type | mk`
    struct NewType;

    impl Loads for NewType {
        fn load_info(
            &self,
            name: NameId,
            st: &mut Local<'_>,
        ) -> Result<Option<ConstantInfo>, String> {
            let new = st.mk_name_from_dotted("New");
            let mk = st.mk_name_from_dotted("New.mk");
            let cval = |ty| ConstantVal {
                name,
                level_params: Vec::new(),
                ty,
            };
            Ok(if name == new {
                let one = st.mk_succ(LevelId::ZERO);
                Some(ConstantInfo::Induct(InductiveVal {
                    cval: cval(st.mk_sort(one)),
                    num_params: 0,
                    num_indices: 0,
                    all: vec![new],
                    ctors: vec![mk],
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                }))
            } else if name == mk {
                Some(ConstantInfo::Ctor(ConstructorVal {
                    cval: cval(st.mk_const(new, LevelsId::EMPTY)),
                    induct: new,
                    cidx: 0,
                    num_params: 0,
                    num_fields: 0,
                    is_unsafe: false,
                }))
            } else {
                None
            })
        }

        fn load_value(&self, _name: NameId, _st: &mut Local<'_>) -> Result<ExprId, String> {
            Err("no value".to_owned())
        }
    }

    /// spec 027 FR39: a session that goes on in another environment forgets the constants that changed. One that names
    /// such a constant is asked for again, and that one with it: a constructor is never there without its type.
    #[test]
    fn a_constant_whose_type_was_forgotten_is_asked_for_again() {
        with_test_checker(|chk| {
            chk.set_loader(&NewType);
            let new = chk.st.mk_name_from_dotted("New");
            let mk = chk.st.mk_name_from_dotted("New.mk");
            chk.ensure(mk).unwrap();
            assert!(chk.find_const(new).is_some());
            chk.forget_consts(&std::iter::once(new).collect());
            assert!(chk.find_const(new).is_none() && chk.find_const(mk).is_some());
            chk.ensure(mk).unwrap();
            assert!(chk.find_const(new).is_some());
        });
    }
}
