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

use crate::Vars;
use crate::ctx::{Effects, FOREIGN_FVAR, ReduceCtx, Spent, UnkeyedReads};
use crate::decline;
use crate::error::R;
use crate::facts::{Answer, Asked, FactKey, Facts, Unkeyed};
use crate::form::{Easy, easy_cases};
use crate::unmade::{self, Reached};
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

/// What `diagnostics` counted, in the order in which each was counted first: Lean's own counters, where these go, list two names that
/// fall on one place in the order in which they came (spec 010 FR81).
#[derive(Default)]
pub struct Counts {
    places: FxHashMap<(Counted, NameId), usize>,
    counted: Vec<((Counted, NameId), u64)>,
}

impl Counts {
    fn count(&mut self, what: Counted, c: NameId) {
        let next = self.counted.len();
        let place = *self.places.entry((what, c)).or_insert(next);
        if place == next {
            self.counted.push(((what, c), 0));
        }
        self.counted[place].1 += 1;
    }

    /// Whether nothing was counted.
    pub fn is_empty(&self) -> bool {
        self.counted.is_empty()
    }

    /// All of them, with how often.
    pub fn in_order(self) -> impl Iterator<Item = ((Counted, NameId), u64)> {
        self.counted.into_iter()
    }
}

/// What a checker's session loaded that a later session on the same overlay may keep, in the same
/// environment or in another ([`Checker::take_session`], [`Checker::put_session`],
/// [`Checker::enter`]): the constants and values its loader decoded into the overlay, and the
/// constants' values at universe levels (closed terms, whatever the rules). What it knows of
/// reductions is apart ([`Facts`]).
pub struct Session<O> {
    consts: Consts<O>,
    unfold: FxHashMap<AtLevels, ExprId>,
}

/// By what a constant's value at universe levels is kept: the constant at these levels, and which one of
/// that name it is ([`OwnConst::number`]), 0 for an import's. (What's kept of one that's gone stays as
/// long as its terms do, till the overlay is emptied.)
pub(crate) type AtLevels = (u32, u64);

/// What a session has of the constants that the checker's environment does not hold, and which names
/// it's done with ([`Checker::ensure`]). `O` is what the loader decodes one from.
struct Consts<O> {
    /// Those of an import that the loader brought: each environment of the file has them.
    imported: FxHashMap<NameId, Rc<ConstantInfo>>,
    /// The values left out of an import's constants, those that were asked for.
    values: FxHashMap<NameId, ExprId>,
    /// The file's own that it brought. Where the question is in now, another one can have the name,
    /// or none, unless it's `ensured`.
    own: FxHashMap<NameId, OwnConst<O>>,
    /// The names [`Checker::ensure`] is done with: those of constants whose related constants it made
    /// sure of, and those that nothing has. One bit each, its fast path a load.
    ensured: crate::IdBits,
    /// Those of them that say so of the environment only that the question is in: the file's own
    /// constants', and those that nothing has there.
    here: Vec<NameId>,
    /// How many of the file's own it has brought.
    brought: u64,
    /// How many of them were left when it last looked which there are still.
    looked: usize,
}

/// One of the file's own constants.
struct OwnConst<O> {
    info: Rc<ConstantInfo>,
    /// What it was decoded from, by which the loader knows it again ([`Loads::has`]).
    from: O,
    /// Its value, if it was asked for.
    value: Option<ExprId>,
    /// Another one for each that the session brings, also for one that has the name of one before.
    number: u64,
}

impl<O> Default for Consts<O> {
    fn default() -> Self {
        Consts {
            imported: Default::default(),
            values: Default::default(),
            own: Default::default(),
            ensured: Default::default(),
            here: Vec::new(),
            brought: 0,
            looked: 0,
        }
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

/// What a checker asks for the constants its environment does not hold ([`Checker::set_loader`]), each
/// time of the environment that the question is in then. `O` is what it decodes one from.
pub trait Loads<O> {
    /// [`slean_kernel::EnvLoader::load`], and for one of the file's own constants what it was decoded
    /// from.
    fn load_info(
        &self,
        name: NameId,
        local: &mut Local<'_>,
    ) -> Result<Option<(ConstantInfo, Option<O>)>, String>;
    /// [`slean_kernel::EnvLoader::value`].
    fn load_value(&self, name: NameId, local: &mut Local<'_>) -> Result<ExprId, String>;
    /// Whether the environment has the constant that was decoded from `from`, as far as that can be
    /// told at once.
    fn has(&self, from: &O) -> bool;
}

/// The engine at work on a question: a term store overlay, caches and a local context. Its reductions
/// ask their context `C` (spec 027 FR22, [`crate::ctx`]).
pub struct Checker<'a, C: ReduceCtx> {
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
    /// now (0: the question's own): a [`FactKey`]'s.
    pub context: u32,
    /// What is counted, under `diagnostics`.
    pub counts: Option<Counts>,
    /// `zetaDeltaFVarIds`, while Meta tracks them (`trackZetaDelta`).
    pub zeta_track: Option<ZetaDeltaFVars>,
    /// Moves whenever a computation reads a metavariable other than its term's own expression
    /// metavariables: one in a variable's type or value, or in a universe level it compares. What
    /// a computation it moved in found holds for the assignments of the moment, and is not kept by
    /// its term alone (spec 027 FR22), but for `whnf` of a term without free variables, which Meta
    /// keeps too (`useWHNFCache`).
    pub(crate) mvar_reads: u64,
    /// How often a computation went by what Meta's `inferType` cache has of a type that takes names to work out
    /// ([`Checker::names_hold`]).
    pub(crate) types_asked: u64,
    /// Moves whenever `whnf` is asked for more than `whnfEasyCases` answers.
    pub(crate) reductions: u64,
    /// What is known of reductions, types and functions' arguments.
    pub(crate) facts: Box<Facts>,
    /// The constants' values at universe levels ([`Checker::value_at_levels`]).
    pub(crate) unfold_cache: FxHashMap<AtLevels, ExprId>,
    /// Where the constants `env` does not hold come from ([`Checker::set_loader`]), and what this
    /// session has of them.
    pub(crate) loader: Option<&'a dyn Loads<C::Object>>,
    consts: Consts<C::Object>,
    /// Meta's recursion depth (`currRecDepth`), from the one the question is asked at, and the most
    /// it may reach ([`ReduceCtx::rec_depth`]): [`Checker::with_inc_rec_depth`]'s.
    pub rec_depth: u32,
    pub(crate) max_rec_depth: u32,
    /// The deepest `rec_depth` was in the kept computation under way
    /// ([`Checker::count_frames`]).
    pub(crate) deepest: u32,
    /// The heartbeats the `whnf` computations of terms Meta caches (`useWHNFCache`: no free
    /// variable, no expression metavariable) took, each counted once (an enclosing one's count
    /// stands for those inside it): what a recomputation of a term Meta does not cache finds in
    /// Meta's cache instead of spending again ([`Checker::whnf`], spec 001 FR5).
    pub(crate) cached_beats: u64,
    stack_base: usize,
    stack_limit: usize,
    e: WellKnown,
}

/// The overlay that a checker works on, kept from one session to the next on the same store
/// ([`Checker::on_overlay`]).
#[derive(Default)]
pub struct Overlay {
    parts: LocalParts,
    /// The ids the last checker interned there for itself.
    own: Option<Own>,
    /// Its table of facts, where it left it empty, so that the next checker allocates none.
    facts: Option<Box<Facts>>,
}

/// What a checker names itself: its names, its well-known terms.
#[derive(Clone)]
pub struct Own(Names, WellKnown);

impl Own {
    /// Puts them into `st`: into a store before it's frozen, say, on which each checker has them then ([`Checker::beside`]).
    pub fn new(st: &mut impl TermsMut) -> Own {
        let names = Names::new(st);
        let known = WellKnown::new(st, &names);
        Own(names, known)
    }
}

impl Overlay {
    /// Empties it, for a session on another store, `base`, where its ids mean nothing. Its room is kept, up to
    /// `keep` ([`Local::clear_and_shrink`]).
    pub fn clear(&mut self, base: &Frozen, keep: usize) {
        let mut st = Local::from_parts(base, &mut self.parts);
        st.clear_and_shrink(keep);
        st.leave(&mut self.parts);
        self.own = None;
        // (empty, but under `SLEAN_DEBUG=recheck` they name the terms that were asked about before)
        self.facts = None;
    }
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
    fn new<T: TermsMut>(st: &mut T, n: &Names) -> WellKnown {
        let c = |st: &mut T, name: NameId| st.mk_const(name, LevelsId::EMPTY);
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
        Self::take_up(base, &mut Overlay::default(), env, Box::new(ctx))
    }

    /// [`Checker::with_ctx`] over a store that has `own` itself: nothing is put into the checker's overlay before the first question.
    pub fn beside(own: &Own, base: &'a Frozen, env: &'a Env, ctx: Box<C>) -> Checker<'a, C> {
        let mut overlay = Overlay {
            own: Some(own.clone()),
            ..Overlay::default()
        };
        Self::take_up(base, &mut overlay, env, ctx)
    }

    /// `f` of a [`Checker::with_ctx`] on `overlay`, which an earlier session on the same store left, or an empty one.
    ///
    /// Every question of Meta's makes a checker, and most are short: a table of the overlay goes into the checker and
    /// back, from place to place, once each. (Handed on by value, from one function to the next, the kilobyte was copied
    /// a dozen times.)
    #[inline]
    pub fn on_overlay<R>(
        base: &'a Frozen,
        overlay: &mut Overlay,
        env: &'a Env,
        ctx: Box<C>,
        f: impl FnOnce(&mut Checker<'a, C>) -> R,
    ) -> R {
        let mut c = Self::take_up(base, overlay, env, ctx);
        let r = f(&mut c);
        c.st.leave(&mut overlay.parts);
        if c.facts.is_empty() {
            overlay.facts = Some(c.facts);
        }
        r
    }

    /// A checker on `overlay`, whose tables it takes.
    #[inline(always)]
    fn take_up(
        base: &'a Frozen,
        overlay: &mut Overlay,
        env: &'a Env,
        ctx: Box<C>,
    ) -> Checker<'a, C> {
        let mut st = Local::from_parts(base, &mut overlay.parts);
        let Own(names, e) = overlay.own.get_or_insert_with(|| Own::new(&mut st)).clone();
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
            zeta_track,
            mvar_reads: 0,
            types_asked: 0,
            reductions: 0,
            facts: overlay.facts.take().unwrap_or_default(),
            unfold_cache: FxHashMap::default(),
            loader: None,
            consts: Consts::default(),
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
        let known = match self.consts.own.get(&name) {
            Some(own) => own.value,
            None => self.consts.values.get(&name).copied(),
        };
        known.map_or_else(|| self.load_value(name), Ok)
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
        match self.consts.own.get_mut(&name) {
            Some(own) => own.value = Some(e),
            None => _ = self.consts.values.insert(name, e),
        }
        Ok(e)
    }

    /// What the session loaded, for a later session ([`Checker::put_session`]).
    pub fn take_session(&mut self) -> Session<C::Object> {
        Session {
            consts: std::mem::take(&mut self.consts),
            unfold: std::mem::take(&mut self.unfold_cache),
        }
    }

    /// Continues with what `s` loaded ([`Checker::take_session`]).
    pub fn put_session(&mut self, s: Session<C::Object>) {
        self.consts = s.consts;
        self.unfold_cache = s.unfold;
    }

    /// The session goes on in another environment. Which of the file's own constants are the same there is asked of each when a
    /// question next needs it ([`Checker::ensure`]): one that was declared again is another, and what nothing had may be there now.
    /// With `by_itself` it has none of them any more: whoever asks from here on is to have asked for each himself.
    ///
    /// (Until Dec 30, 2026 it asked of all of them here, in each environment that a session went on in: 4,000 types with an instance
    /// each took 25 s, stock Lean 10.)
    pub fn enter(&mut self, by_itself: bool) {
        let consts = &mut self.consts;
        for n in consts.here.drain(..) {
            consts.ensured.remove(n);
        }
        if by_itself {
            consts.own.clear();
            consts.looked = 0;
        }
        // (Those that aren't there any more go once there are more than twice as many as were left the last time: so each that was
        // brought is asked about twice at most.)
        if consts.own.len() > 2 * consts.looked
            && let Some(loader) = self.loader
        {
            consts.own.retain(|_, own| loader.has(&own.from));
            consts.looked = consts.own.len();
        }
    }

    /// Exchanges what the checker knows with `facts`: another environment's, whose facts are kept apart.
    pub fn swap_facts(&mut self, facts: &mut Box<Facts>) {
        std::mem::swap(&mut self.facts, facts);
    }

    /// Code of Lean's has left other caches of Meta's: which answers they have is asked again.
    pub fn metas_changed(&mut self) {
        self.facts.metas_changed();
    }

    /// Meta's `inferType` cache has lost an entry: what was reduced by what it had may take other names now.
    pub fn type_lost(&mut self) {
        self.facts.type_lost();
    }

    /// Forgets what it knows of reductions (but keeps local terms).
    pub fn clear_facts(&mut self) {
        self.facts.clear();
        self.unfold_cache.clear();
    }

    // -----------------------------------------------------------------------------
    // Environment access
    // -----------------------------------------------------------------------------

    /// The constant named `n`, if there's one, loaded where the checker hasn't it yet, as the context's
    /// environment shows it ([`ReduceCtx::const_in_view`]).
    #[inline]
    pub fn constant(&mut self, n: NameId) -> R<Option<CRef<'a>>> {
        self.ensure(n)?;
        let held = self.held_const(n);
        Ok(held.and_then(|c| C::const_in_view(self, n, c)))
    }

    /// The constant named `n`, which [`Checker::ensure`] is done with, as the kernel's environment holds
    /// it, or the loader brought it.
    #[inline]
    fn held_const(&self, n: NameId) -> Option<CRef<'a>> {
        let env: &'a Env<'a> = self.env;
        match env.get(n) {
            Some(e) => Some(CRef::Env(&e.info)),
            None => {
                let own = self.consts.own.get(&n).map(|own| &own.info);
                let info = own.or_else(|| self.consts.imported.get(&n));
                info.cloned().map(CRef::Over)
            }
        }
    }

    /// Loads the constants this checker's environment does not hold from `loader` (spec 014
    /// FR15): each the first time a question needs it in a session, its terms in `st`.
    pub fn set_loader(&mut self, loader: &'a dyn Loads<C::Object>) {
        self.loader = Some(loader);
    }

    /// Loads constant `n` unless the environment or this session has it already
    /// (nothing without a loader), with the constants its record names (an inductive's
    /// constructors and block, a constructor's inductive, a recursor's block and its rules'
    /// constructors).
    #[inline]
    fn ensure(&mut self, n: NameId) -> R<()> {
        if self.loader.is_none() || self.consts.ensured.contains(n) {
            return Ok(());
        }
        let env: &'a Env<'a> = self.env;
        match env.get(n) {
            // Held, but perhaps without what its record names.
            Some(e) => {
                self.consts.ensured.insert(n);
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
        // One of the file's own that it had where it was before ([`Checker::enter`]), if it's still the same.
        let had = self.consts.own.get(&n);
        let had = had.filter(|own| loader.has(&own.from));
        let c = match had.map(|own| own.info.clone()) {
            Some(c) => Some(c),
            None => {
                self.consts.own.remove(&n);
                self.bring(loader, n)?
            }
        };
        if !self.consts.imported.contains_key(&n) {
            self.consts.here.push(n);
        }
        self.consts.ensured.insert(n);
        let Some(c) = c else {
            return Ok(());
        };
        for &m in c.related() {
            self.ensure(m)?;
        }
        Ok(())
    }

    /// The constant `n`, brought by the loader, if there's one.
    fn bring(&mut self, loader: &dyn Loads<C::Object>, n: NameId) -> R<Option<Rc<ConstantInfo>>> {
        let (info, from) = match loader.load_info(n, &mut self.st) {
            Ok(Some((info, from))) => (Rc::new(info), from),
            Ok(None) => return Ok(None),
            Err(m) => {
                return decline(format!(
                    "constant '{}' could not be loaded: {m}",
                    self.st.name_to_string(n)
                ));
            }
        };
        match from {
            Some(from) => {
                self.consts.brought += 1;
                let own = OwnConst {
                    info: info.clone(),
                    from,
                    value: None,
                    number: self.consts.brought,
                };
                self.consts.own.insert(n, own);
            }
            None => _ = self.consts.imported.insert(n, info.clone()),
        }
        Ok(Some(info))
    }

    /// Lean's `is_non_rec_structure`.
    pub fn is_non_rec_structure(&mut self, n: NameId) -> bool {
        match self.find_or_load_const(n).as_deref() {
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
        let x = Vars::Own.nth(self.lctx.len());
        self.lctx.push(LocalDecl {
            name,
            ty,
            value: None,
            bi,
        });
        self.st.mk_fvar(x)
    }

    /// A fresh `let` variable.
    pub fn mk_let_decl(&mut self, name: NameId, ty: ExprId, value: ExprId) -> ExprId {
        let x = Vars::Own.nth(self.lctx.len());
        self.lctx.push(LocalDecl {
            name,
            ty,
            value: Some(value),
            bi: BinderInfo::Default,
        });
        self.st.mk_fvar(x)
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
            counts.count(what, c);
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

    /// What `betaRev` gives: `body`, which stands under `n` `fun`s, with the first `n` of `args` for their variables, applied to the
    /// rest. Lean makes these terms one by one, and each is a heartbeat ([`instantiate_rev_counted`]).
    pub fn beta_body(&mut self, body: ExprId, args: &[ExprId], n: usize) -> ExprId {
        let (body, made) = instantiate_rev_counted(&mut self.st, body, &args[..n]);
        self.ctx.made(u64::from(made) + (args.len() - n) as u64);
        self.st.mk_apps(body, &args[n..])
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
        if self.stack_base.saturating_sub(slean_base::stack::here()) > self.stack_limit {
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

    /// Runs `k` at a depth of its own, from 0 to at most `limit`, as Lean runs an action in a new `Core.Context`.
    pub fn with_own_depth<T>(&mut self, limit: u32, k: impl FnOnce(&mut Self) -> T) -> T {
        let here = (self.rec_depth, self.max_rec_depth, self.deepest);
        (self.rec_depth, self.max_rec_depth, self.deepest) = (0, limit, 0);
        let r = k(self);
        (self.rec_depth, self.max_rec_depth, self.deepest) = here;
        r
    }

    /// Runs `k`, whose result is kept: with the frames it took from here.
    pub(crate) fn count_frames<T>(&mut self, k: impl FnOnce(&mut Self) -> T) -> (T, u32) {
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
    pub(crate) fn fits(&mut self, frames: u32) -> bool {
        let deepest = self.rec_depth.saturating_add(frames);
        let fits = deepest <= self.max_rec_depth;
        if fits {
            self.deepest = self.deepest.max(deepest);
        }
        fits
    }

    /// The frames of a walk of Lean's that isn't made here, one in the other, are taken and given back: at `maxRecDepth`, Lean's error.
    pub(crate) fn has_frames(&mut self, frames: u32) -> R<()> {
        match self.fits(frames) {
            true => Ok(()),
            false => C::throw_max_rec_depth(self),
        }
    }

    /// Declares that the current thread's stack has `bytes` of room left for this
    /// checker; deeper recursion declines instead of overflowing.
    pub fn set_stack_room(&mut self, bytes: usize) {
        self.stack_base = slean_base::stack::here();
        self.stack_limit = bytes;
    }

    // -----------------------------------------------------------------------------
    // Weak head normal form
    // -----------------------------------------------------------------------------

    /// Weak head normal form without delta reduction (`whnf_core`).
    pub fn whnf_core(&mut self, e: ExprId) -> R<ExprId> {
        self.ctx.called(crate::beats::WHNF_CORE);
        let e = match easy_cases(self, e)? {
            Easy::Done(e) => return Ok(e),
            Easy::Hard(e) => e,
        };
        match self.view(e) {
            ExprView::Const(..) => return Ok(e),
            ExprView::Let(_, _, _, b, nondep) => {
                let can_zeta = self.ctx.zeta() && (!nondep || self.ctx.zeta_have());
                let can_unused = self.ctx.zeta_unused() && self.st.expr(b).loose_bvar_range() == 0;
                if !can_zeta && !can_unused {
                    return Ok(e);
                }
            }
            ExprView::Proj(..) if !self.ctx.proj() => return Ok(e),
            _ => {}
        }
        let key = self.keyed(e);
        if !self.shows_steps()
            && let Some(key) = key
            && let Some(k) = self.facts.find(Asked::WhnfCore, key)
            && self.has_its_names(&k)
            && self.fits(k.took.frames())
        {
            // Meta never caches `whnfCore`, but `whnf` caches closed terms (`useWHNFCache`): giving back the
            // heartbeats of closed terms too blows up as `2^d` on the DAG proofs of `decide`
            // (`PhysProofOS/BootProof.lean`). Only for terms with free variables, as `whnf` below (spec 001 FR5).
            let open = self.st.expr(e).has_fvar();
            self.take_again(k.took, true, open)?;
            self.recheck(Asked::WhnfCore, key, |c| c.whnf_core(e));
            return Ok(k.value);
        }
        let m = self.meter();
        self.check_stack()?;
        let (r, frames) = self.count_frames(|c| c.whnf_core_uncached(e));
        let (r, keeps) = r?;
        if let Some(key) = key
            && keeps
            && self.mvar_reads == m.mvar_reads
            && self.takes_the_same_again(&m)
            && !self.asked_for_instances(&m)
        {
            let again = self.effects_since(&m).1;
            let answer = self.answer(&m, r, again, frames, Unkeyed::Options);
            let names = self.names_hold(&m);
            self.facts.keep_in(Asked::WhnfCore, key, answer, names);
        }
        Ok(r)
    }

    /// Whether what a reduction does can be seen: `diagnostics` counts it, or a trace has the `isDefEq`s and the type class
    /// searches inside it. Then what Lean works out again is worked out here again, too.
    #[inline(always)]
    pub(crate) fn shows_steps(&self) -> bool {
        self.counts.is_some() || self.ctx.traces_anything()
    }

    /// Whether an answer about `e` may be kept by `e` alone: always without metavariables;
    /// with them ([`ReduceCtx::MVARS`]), not for a term with an expression metavariable,
    /// which an assignment can change. Nor, while [`Checker::zeta_track`] is on, for a term with a
    /// free variable: Meta reduces it again each time, noting the `let` variables it unfolds.
    #[inline(always)]
    fn keeps(&self, e: ExprId) -> bool {
        let n = self.st.expr(e);
        (!C::MVARS || !n.has_expr_mvar()) && (self.zeta_track.is_none() || !n.has_fvar())
    }

    /// The key of `e`'s reductions, if an answer may be kept by it ([`Checker::keeps`]).
    #[inline(always)]
    fn keyed(&self, e: ExprId) -> Option<FactKey> {
        self.keeps(e).then(|| FactKey::reduction(self, e))
    }

    /// Returns the result and whether it may be cached.
    fn whnf_core_uncached(&mut self, e: ExprId) -> R<(ExprId, bool)> {
        match self.view(e) {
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
                let (f0, n) = self.st.app_head_and_num_args(e);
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
                    if unmade::is_wide(self, body, n - m)
                        && let Some(r) = self.wide_steps(f, Default::default(), &args)?
                    {
                        return Ok((r, true));
                    }
                    let r = self.beta_body(body, &args, m);
                    Ok((self.whnf_core(r)?, true))
                } else if C::MVARS && self.kind(f) == ExprKind::MVar {
                    self.ctx.called(crate::beats::DELAYED_ASSIGNED);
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
                    self.ctx
                        .called(crate::beats::DELAYED_ASSIGNED + crate::beats::REDUCE_MATCHER);
                    if !self.ctx.iota() {
                        Ok((e, false))
                    } else if n >= unmade::WIDE
                        && unmade::is_wide(self, f, n)
                        && let args = self.spine(e).1
                        && let Some(r) = self.wide_steps(f, Default::default(), &args)?
                    {
                        Ok((r, false))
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
                    let (r, made) = instantiate1_counted(&mut self.st, b, v);
                    self.ctx.made(made.into());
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

    /// [`Checker::whnf_core`] of `f`, a `fun` or a constant, at `levels`, applied to `args`, by [`unmade`]'s steps, where that's a wide
    /// application, or becomes one ([`unmade::is_wide`], [`unmade::Below::is_wide`]). `None`: they aren't for this.
    fn wide_steps(
        &mut self,
        f: ExprId,
        levels: (Vec<NameId>, Vec<LevelId>),
        args: &[ExprId],
    ) -> R<Option<ExprId>> {
        if !unmade::no_loose(self, f, args) {
            return Ok(None);
        }
        Ok(match unmade::reduce(self, f, levels, args)? {
            Some(Reached::Whnf(e)) => Some(e),
            Some(Reached::Term(e)) => Some(self.whnf_core(e)?),
            None => None,
        })
    }

    /// [`Checker::whnf`] of `f` at `levels` applied to `args`, which becomes a wide application ([`unmade::Below::is_wide`]): it isn't
    /// made. It has a metavariable, so hardly anybody asks for it again, and a free variable, so `Meta`'s cache has no place for it.
    pub(crate) fn whnf_applied(
        &mut self,
        f: ExprId,
        levels: (Vec<NameId>, Vec<LevelId>),
        args: &[ExprId],
    ) -> R<ExprId> {
        let depth = self.rec_depth;
        self.inc_rec_depth()?;
        self.ctx
            .called(crate::beats::WHNF + crate::beats::WHNF_ON + crate::beats::WHNF_CORE_APP);
        let r = (self.check_stack())
            .and_then(|()| C::check_whnf(self, Spent::Step))
            .and_then(|()| self.whnf_core_applied(f, levels, args))
            .and_then(|r| self.whnf_loop(r));
        self.rec_depth = depth;
        r
    }

    /// [`Checker::whnf_core`] of `f` at `levels` applied to `args`, not made where [`Checker::wide_steps`] has an answer.
    fn whnf_core_applied(
        &mut self,
        f: ExprId,
        levels: (Vec<NameId>, Vec<LevelId>),
        args: &[ExprId],
    ) -> R<ExprId> {
        if let Some(r) = self.wide_steps(f, levels.clone(), args)? {
            return Ok(r);
        }
        let f = self.instantiate_level_params(f, &levels.0, &levels.1);
        let e = self.st.mk_apps(f, args);
        self.whnf_core(e)
    }

    /// Weak head normal form (`whnf`): `whnfImp`, a frame of Meta's recursion
    /// ([`Checker::with_inc_rec_depth`]) from here, though its easy cases need none of their own.
    pub fn whnf(&mut self, e: ExprId) -> R<ExprId> {
        self.check_rec_depth()?;
        self.ctx.called(crate::beats::WHNF);
        let e = match easy_cases(self, e)? {
            Easy::Done(e) => return Ok(e),
            Easy::Hard(e) => e,
        };
        self.reductions += 1;
        let diag = self.shows_steps();
        let closed = self.metas_cache_takes(e);
        let key = match self.keyed(e) {
            // Meta keeps it by its own key.
            Some(key) if closed => Some(key.of_metas()),
            key => key.filter(|_| !diag),
        };
        // (Under `diagnostics` Meta's cache alone answers: see below.)
        let known = key.and_then(|key| match diag {
            false => self.facts.find(Asked::Whnf, key),
            true => self.facts.find_metas(Asked::Whnf, key),
        });
        if let Some(k) = known
            && (closed || self.has_its_names(&k) && self.fits(k.took.frames()))
        {
            // Meta takes the names and heartbeats of the others again (`useWHNFCache`, spec 001 FR5).
            self.take_again(k.took, !closed, !closed)?;
            if let Some(key) = key {
                self.recheck(Asked::Whnf, key, |c| c.whnf(e));
            }
            return Ok(k.value);
        }
        // spec 027 FR43: Meta's own `whnf` cache answers a closed term it has (`whnfImp`'s `cached?`),
        // whatever was assigned, declared or set since, and gets each that is worked out (`cache`
        // below). It is asked before anything is worked out: on a new overlay, where the engine's
        // caches are gone, the parts of a long evaluation worked out again are as deep as those
        // Meta's cache holds and other objects, each compared with its equal node by node. Under
        // `diagnostics` it alone answers: reduced again a term's unfoldings would count again, and
        // the engine also knows what Meta works out in caches apart (`realizeValue`'s) or
        // has dropped since.
        if closed
            && let Some(key) = key
            && let Some(r) = C::lean_whnf_cached(self, e)
        {
            self.ctx.note_unkeyed(UnkeyedReads::OPTION);
            let answer = Answer::of_metas_cache(r);
            self.facts.keep(Asked::Whnf, key, answer, true);
            return Ok(r);
        }
        // spec 027 FR32: a term with metavariables, its own or its variables', which Meta reduces
        // again each time, reduces the same while the metavariables read the same: its result is
        // kept for that state, a hit taking again the names, steps and heartbeats it took
        // (`getStuckMVar?`'s and the projections' `whnf` of the same instance terms, pass after
        // pass of `isDefEqArgs`, were a fifth of FLT's `NumberField.AdeleRing`).
        let state = if closed || diag || self.zeta_track.is_some() {
            None
        } else {
            let state = self.ctx.reduction_generation();
            state.map(|s| (FactKey::reduction(self, e), s))
        };
        if let Some((key, state)) = state
            && let Some(k) = self.facts.find_at(key, state)
            && self.has_its_names(&k)
            && self.fits(k.took.frames())
        {
            self.mvar_reads += 1;
            self.take_again(k.took, true, true)?;
            return Ok(k.value);
        }
        let m = self.meter();
        self.check_stack()?;
        let (r, frames) = self.count_frames(|c| {
            let depth = c.rec_depth;
            c.rec_depth += 1;
            c.ctx.called(crate::beats::WHNF_ON);
            let r = C::check_whnf(c, Spent::Step)
                .and_then(|()| c.whnf_core(e))
                .and_then(|r| c.whnf_loop(r));
            c.rec_depth = depth;
            r
        });
        if closed && frames != 0 {
            // As in [`Self::noting_depth`].
            self.ctx.note_unkeyed(UnkeyedReads::OPTION);
        }
        let r = r?;
        // `cache useCache e r`.
        let metas = closed && C::lean_whnf_insert(self, e, r);
        // What a recomputation takes again (a term Meta does not cache: its hits give it back) is all but the
        // computations inside it whose results Meta's cache keeps. Counting those too, each hit counted them
        // again, doubling at each level of a recursion through `reduceMatcher?` (whose alternatives are free
        // variables): a `decide` Lean checks in 0.2 s ran out of 200000 heartbeats. The hits inside it of terms
        // Meta does not cache count, as Lean computes them again: a search Lean stops at its limit stops here
        // too (tests/elab/isDefEqProjIssue.lean).
        let again = self.effects_since(&m).1;
        // (A hit of one that Meta keeps has none.)
        let of_a_hit = if closed { Effects::default() } else { again };
        let answer = self.answer(&m, r, of_a_hit, frames, Unkeyed::Options);
        if closed {
            // A term Meta caches: a computation around it finds its result there.
            self.kept_by_meta(&m);
        }
        let names = self.names_hold(&m);
        match (key, state) {
            _ if !closed && (!self.takes_the_same_again(&m) || self.asked_for_instances(&m)) => {}
            (Some(key), _) if closed => self.facts.keep(Asked::Whnf, key, answer, metas),
            (Some(key), _) if self.mvar_reads == m.mvar_reads => {
                self.facts.keep_in(Asked::Whnf, key, answer, names);
            }
            (_, Some((key, state))) if self.ctx.reduction_generation() == Some(state) => {
                self.facts.keep_at(key, state, answer, names);
            }
            _ => {}
        }
        // Meta keeps this result in its own cache (a term without free variables or expression
        // metavariables, `useWHNFCache`): a computation around it that Meta makes again finds it
        // there, taking none of its names.
        if closed {
            self.ctx.meta_keeps(again);
        }
        Ok(r)
    }

    /// The rest of `whnfImp`, from what `whnfCore` gives on.
    fn whnf_loop(&mut self, mut t1: ExprId) -> R<ExprId> {
        loop {
            if let Some(v) = C::reduce_nat(self, t1)? {
                return Ok(v);
            }
            t1 = match C::delta(self, t1, true)? {
                // (It's a constant's application, so none of the easy cases. A term that `Meta`'s cache has a place for is made,
                // to be looked for there.)
                crate::ctx::Delta::Applied(f, levels, args) => {
                    self.ctx.called(crate::beats::UNFOLD);
                    self.check_rec_depth()?;
                    if self.counts.is_some()
                        || self.ctx.meta_keeps_whnf() && unmade::closed(self, f, &args)
                    {
                        let f = self.instantiate_level_params(f, &levels.0, &levels.1);
                        let next = crate::beta_rev(self, f, &args, false);
                        return self.whnf(next);
                    }
                    self.whnf_again()?;
                    self.check_stack()?;
                    self.whnf_core_applied(f, levels, &args)?
                }
                crate::ctx::Delta::To(next) => {
                    self.ctx.called(crate::beats::UNFOLD);
                    // `whnfImp` of it, which begins with the easy cases: what a metavariable, a `let`'s variable or
                    // metadata stands for is what it looks for in its cache.
                    self.check_rec_depth()?;
                    let next = match easy_cases(self, next)? {
                        Easy::Done(e) => return Ok(e),
                        Easy::Hard(e) => e,
                    };
                    if self.asks_cache_again(next) {
                        return self.whnf(next);
                    }
                    self.whnf_again()?;
                    self.whnf_core(next)?
                }
                crate::ctx::Delta::Stop => return Ok(t1),
            }
        }
    }

    /// `useWHNFCache e`: whether Meta's cache has a place for what `e` reduces to.
    fn metas_cache_takes(&self, e: ExprId) -> bool {
        !self.st.expr(e).has_fvar() && self.keeps(e) && self.ctx.meta_keeps_whnf()
    }

    /// Whether `whnfImp`, which calls itself on the unfolding `next`, looks for it in its cache there
    /// and keeps its result, so that a reduction that meets a term reduced before goes no deeper:
    /// [`Checker::whnf`] does both. It also counts the unfoldings `diagnostics` shows.
    fn asks_cache_again(&self, next: ExprId) -> bool {
        self.counts.is_some() || self.metas_cache_takes(next)
    }

    /// `whnfImp`'s call of itself on a definition's unfolding, which [`Checker::whnf_loop`] goes on
    /// with: its frame ([`Checker::with_inc_rec_depth`], [`Checker::whnf`] gives it back) and check.
    fn whnf_again(&mut self) -> R<()> {
        self.inc_rec_depth()?;
        self.ctx.called(crate::beats::WHNF + crate::beats::WHNF_ON);
        C::check_whnf(self, Spent::Step)
    }

    /// The inductive type of a recursor's major premise, read from its type.
    pub(crate) fn major_induct(&self, r: &RecursorVal) -> Option<NameId> {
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
        self.ctx.called(crate::beats::PROJECT);
        let c = self.to_ctor_if_lit(c)?;
        let (mk, args) = self.spine(c);
        let ExprView::Const(mk_name, _) = self.view(mk) else {
            return Ok(None);
        };
        Ok(match self.constant(mk_name)?.as_deref() {
            Some(ConstantInfo::Ctor(k)) => args.get(k.num_params as usize + idx as usize).copied(),
            _ => None,
        })
    }

    /// `e.toCtorIfLit` (Lean/Meta/WHNF.lean).
    fn to_ctor_if_lit(&mut self, e: ExprId) -> R<ExprId> {
        match self.view(e) {
            ExprView::Nat(_) => Ok(self.nat_lit_to_constructor(e)),
            ExprView::Str(_) => {
                let l = crate::rules::string_lit_ctor(self, e)?;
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
        let value = self.head_value(c, us)?;
        Ok(value.map(|(value, d)| self.value_at_levels(f0, value, &d.cval().level_params)))
    }

    /// `value`, the value of the constant that `f` is, at `f`'s levels, `ps` its universe parameters.
    pub fn value_at_levels(&mut self, f: ExprId, value: ExprId, ps: &[NameId]) -> ExprId {
        let ExprView::Const(c, us) = self.view(f) else {
            return value;
        };
        if ps.is_empty() {
            return value;
        }
        let which = self.consts.own.get(&c).map_or(0, |own| own.number);
        let at = self.unfold_cache.entry((f.raw(), which));
        *at.or_insert_with(|| {
            let ls: Vec<LevelId> = self.st.levels(us).to_vec();
            instantiate_lparams(&mut self.st, value, ps, &ls, C::META_LEVELS)
        })
    }

    /// The value of the definition `c`, and the definition, where there's one with as many universe parameters as `us` are.
    pub fn head_value(&mut self, c: NameId, us: LevelsId) -> R<Option<(ExprId, CRef<'a>)>> {
        let Some(d) = self.constant(c)? else {
            return Ok(None);
        };
        let ConstantInfo::Defn(v) = &*d else {
            return Ok(None);
        };
        if self.st.levels(us).len() != d.cval().level_params.len() {
            return Ok(None);
        }
        let value = self.def_value(d.name(), v.value)?;
        Ok(Some((value, d)))
    }

    /// The constant `n`, loaded when the environment has it and the checker has not decoded it
    /// yet.
    pub fn find_or_load_const(&mut self, n: NameId) -> Option<CRef<'a>> {
        self.constant(n).ok()?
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
    use slean_term::decl::{
        ConstantVal, ConstructorVal, DefinitionSafety, DefinitionVal, InductiveVal,
        ReducibilityHints,
    };
    use std::cell::{Cell, RefCell};

    /// spec 027 FR39: a checker on a store that has what a checker names itself has nothing of its own as it begins, and the same names and terms as one that puts them in.
    #[test]
    fn a_checker_beside_its_names_begins_empty() {
        let ctx = || crate::level::LevelOnlyCtx::new(false, false);
        let (store, env) = (Store::new(), Env::new());
        let own = Own::new(&mut store.builder());
        let (with, without) = (store.freeze(), Store::new().freeze());
        let beside = Checker::beside(&own, &with, &env, Box::new(ctx()));
        let by_itself = Checker::with_ctx(&without, &env, ctx());
        assert!(beside.st.is_empty() && !by_itself.st.is_empty());
        let names = |c: &Checker<'_, _>| -> Vec<String> {
            let all = c.names.all();
            all.into_iter().map(|n| c.st.name_to_string(n)).collect()
        };
        assert_eq!(names(&beside), names(&by_itself));
        fn says(st: &Local<'_>, e: ExprId) -> String {
            match st.expr_view(e) {
                ExprView::Const(n, us) => format!("{}.{:?}", st.name_to_string(n), st.levels(us)),
                ExprView::App(f, a) => format!("({} {})", says(st, f), says(st, a)),
                other => panic!("no other is well known: {other:?}"),
            }
        }
        let terms = |c: &Checker<'_, _>| {
            let e = &c.e;
            let (numbers, strings) = (
                [e.nat, e.nat_zero, e.nat_succ],
                [e.string, e.string_of_list, e.char_of_nat],
            );
            let all = [&numbers[..], &strings, &[e.list_nil_char, e.list_cons_char]].concat();
            all.into_iter().map(|e| says(&c.st, e)).collect::<Vec<_>>()
        };
        assert_eq!(terms(&beside), terms(&by_itself));
    }

    /// The file's constants, as an environment has them: `New : Type` with its constructor `New.mk`, in as many versions as it's declared
    /// again, and definitions `d` with a universe parameter, each the value `Sort (u + n)`. What a loader brings of each is counted.
    #[derive(Default)]
    struct TheFiles {
        /// The version of each that's there now, by its name.
        there: RefCell<Vec<(&'static str, u32)>>,
        /// Which were brought, and which values.
        brought: RefCell<Vec<String>>,
        /// How often it was asked whether one is still there.
        asked: Cell<u32>,
    }

    impl TheFiles {
        fn declares(&self, name: &'static str, version: u32) {
            self.is_without(name);
            self.there.borrow_mut().push((name, version));
        }

        fn is_without(&self, name: &str) {
            self.there.borrow_mut().retain(|(n, _)| *n != name);
        }

        fn version(&self, name: &str) -> Option<(&'static str, u32)> {
            let there = self.there.borrow();
            there.iter().find(|(n, _)| *n == name).copied()
        }

        /// What was brought since the last time.
        fn has_brought(&self) -> Vec<String> {
            self.brought.take()
        }
    }

    impl Loads<(&'static str, u32)> for TheFiles {
        fn load_info(
            &self,
            name: NameId,
            st: &mut Local<'_>,
        ) -> Result<Option<(ConstantInfo, Option<(&'static str, u32)>)>, String> {
            let dotted = st.name_to_string(name);
            let Some(which) = self.version(&dotted) else {
                self.brought.borrow_mut().push(format!("no {dotted}"));
                return Ok(None);
            };
            self.brought.borrow_mut().push(dotted.clone());
            let new = st.mk_name_from_dotted("New");
            let mk = st.mk_name_from_dotted("New.mk");
            let one = st.mk_succ(LevelId::ZERO);
            let u = st.mk_name_from_dotted("u");
            let cval = |ty, level_params: &[NameId]| ConstantVal {
                name,
                level_params: level_params.to_vec(),
                ty,
            };
            let info = match dotted.as_str() {
                "New" => ConstantInfo::Induct(InductiveVal {
                    cval: cval(st.mk_sort(one), &[]),
                    num_params: 0,
                    num_indices: 0,
                    all: vec![new],
                    ctors: vec![mk],
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                }),
                "New.mk" => ConstantInfo::Ctor(ConstructorVal {
                    cval: cval(st.mk_const(new, LevelsId::EMPTY), &[]),
                    induct: new,
                    cidx: 0,
                    num_params: 0,
                    num_fields: 0,
                    is_unsafe: false,
                }),
                _ => ConstantInfo::Defn(DefinitionVal {
                    cval: cval(st.mk_sort(one), &[u]),
                    value: ExprId::NONE,
                    hints: ReducibilityHints::Abbrev,
                    safety: DefinitionSafety::Safe,
                    all: vec![name],
                }),
            };
            Ok(Some((info, Some(which))))
        }

        fn load_value(&self, name: NameId, st: &mut Local<'_>) -> Result<ExprId, String> {
            let dotted = st.name_to_string(name);
            let (_, version) = self.version(&dotted).ok_or("no constant")?;
            self.brought.borrow_mut().push(format!("{dotted}'s value"));
            let u = st.mk_name_from_dotted("u");
            let u = st.mk_param(u);
            let level = (0..version).fold(u, |l, _| st.mk_succ(l));
            Ok(st.mk_sort(level))
        }

        fn has(&self, from: &(&'static str, u32)) -> bool {
            self.asked.set(self.asked.get() + 1);
            self.version(from.0) == Some(*from)
        }
    }

    /// spec 027 FR39: a session that goes on in another environment asks about one of the file's constants when a question next needs it, and only about that one.
    /// It's the same where the environment has the same, and what was brought of it stays. One that was declared again is another, with other values at
    /// universe levels, too; what was missing may be there now; and a constructor is never there without its type.
    #[test]
    fn a_session_elsewhere_asks_about_a_constant_when_it_needs_it() {
        with_test_checker(|chk| {
            let file = TheFiles::default();
            // (as long as the checker: both go with the test)
            let file: &TheFiles = Box::leak(Box::new(file));
            chk.set_loader(file);
            let [new, mk, d, e] =
                ["New", "New.mk", "d", "e"].map(|n| chk.st.mk_name_from_dotted(n));
            file.declares("New", 1);
            file.declares("New.mk", 1);
            file.declares("d", 1);
            // What `d` is at level 0: `Sort n`, by the version that's there.
            let value = |chk: &mut Checker<'_, _>| {
                let zero = chk.st.intern_levels(&[LevelId::ZERO]);
                let at = chk.st.mk_const(d, zero);
                let value = chk.unfold_head_value(at, &mut Vec::new()).unwrap();
                value.map(|v| chk.pp(v))
            };
            assert!(chk.find_or_load_const(mk).is_some() && chk.find_or_load_const(e).is_none());
            assert_eq!(value(chk).as_deref(), Some("Sort(1)"));
            assert_eq!(
                file.has_brought(),
                ["New.mk", "New", "no e", "d", "d's value"]
            );

            // Elsewhere, where all of them are the same: each is asked about once it's needed, and nothing is brought. (The first time it's also
            // looked which of them are still there.)
            chk.enter(false);
            file.asked.take();
            chk.enter(false);
            assert_eq!(file.asked.get(), 0);
            assert_eq!(value(chk).as_deref(), Some("Sort(1)"));
            assert_eq!(value(chk).as_deref(), Some("Sort(1)"));
            assert_eq!((file.asked.take(), file.has_brought().len()), (1, 0));
            assert!(chk.is_non_rec_structure(new) && chk.find_or_load_const(mk).is_some());
            assert_eq!((file.asked.take(), file.has_brought().len()), (2, 0));

            // Where `d` was declared again, `e` is there, and the type of `New.mk` isn't.
            chk.enter(false);
            file.declares("d", 2);
            file.declares("e", 1);
            assert_eq!(value(chk).as_deref(), Some("Sort(2)"));
            assert!(chk.find_or_load_const(e).is_some());
            file.is_without("New");
            file.is_without("New.mk");
            assert!(chk.find_or_load_const(mk).is_none() && !chk.is_non_rec_structure(new));
            assert_eq!(
                file.has_brought(),
                ["d", "d's value", "e", "no New.mk", "no New"]
            );

            // Back where the first `d` was: that one again, not the one between.
            chk.enter(false);
            file.declares("d", 1);
            file.declares("New", 3);
            file.declares("New.mk", 3);
            assert_eq!(value(chk).as_deref(), Some("Sort(1)"));
            assert!(chk.find_or_load_const(mk).is_some() && chk.held_const(new).is_some());
            assert_eq!(file.has_brought(), ["d", "d's value", "New.mk", "New"]);

            // Whoever is to have asked for each himself finds none of them, though all are the same.
            chk.enter(true);
            assert_eq!(value(chk).as_deref(), Some("Sort(1)"));
            assert_eq!(file.has_brought(), ["d", "d's value"]);
        });
    }

    /// spec 027 FR43: whoever works something out again from nothing (`SLEAN_DEBUG=recheck`) doesn't get what's kept of a constant at universe levels,
    /// one of the file's own neither; and what was kept is there again behind it.
    #[test]
    fn what_is_worked_out_from_nothing_goes_by_no_kept_value() {
        with_test_checker(|chk| {
            let file: &TheFiles = Box::leak(Box::default());
            chk.set_loader(file);
            file.declares("d", 1);
            let d = chk.st.mk_name_from_dotted("d");
            let zero = chk.st.intern_levels(&[LevelId::ZERO]);
            let at = chk.st.mk_const(d, zero);
            let value = |chk: &mut Checker<'_, _>| {
                let value = chk.unfold_head_value(at, &mut Vec::new()).unwrap();
                chk.pp(value.expect("a definition"))
            };
            assert_eq!(value(chk), "Sort(1)");
            // (as if it had been kept wrongly)
            let wrong = chk.st.mk_sort(LevelId::ZERO);
            for v in chk.unfold_cache.values_mut() {
                *v = wrong;
            }
            let kept = value(chk);
            let again = chk.knowing_nothing(|chk| Ok(value(chk))).unwrap();
            assert_eq!((kept, again), (chk.pp(wrong), "Sort(1)".into()));
            assert_eq!(value(chk), chk.pp(wrong));
        });
    }

    /// The same: a session holds what no environment has any more only until it has as many again. And each constant is asked about twice at most for that,
    /// however many environments there are.
    #[test]
    fn a_session_lets_go_of_what_is_no_longer_there() {
        with_test_checker(|chk| {
            let file: &TheFiles = Box::leak(Box::default());
            chk.set_loader(file);
            let names: Vec<&'static str> = (0..2000).map(|i| &*format!("d{i}").leak()).collect();
            for (i, name) in names.iter().enumerate() {
                file.declares(name, 1);
                let n = chk.st.mk_name_from_dotted(name);
                assert!(chk.find_or_load_const(n).is_some());
                chk.enter(false);
                // (one in ten stays)
                if i % 10 != 0 {
                    file.is_without(name);
                }
                assert!(
                    chk.consts.own.len() <= 2 * (i / 10 + 1) + 2,
                    "{i}: {}",
                    chk.consts.own.len()
                );
            }
            assert!(file.asked.get() <= 2 * 2000, "{}", file.asked.get());
        });
    }
}
