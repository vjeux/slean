//! Lean closures the native `simp` engine hands terms to (spec 027 FR27; Stage 5's thin Obj
//! edge): a simproc the engine does not implement runs as Lean's, in the `SimpM` the native call
//! answers for, its effects landing in Lean's state.

use super::*;
use lean_obj::monad::{Io, Layer, LeanRef, MonadHandle as _, ReaderLayer};
use lean_types::lean::core_m::State as CoreState;
use lean_types::lean::exception::Exception;
use lean_types::lean::level::LevelMVarIdApi;
use lean_types::lean::meta::basic::State as MetaState;
use lean_types::lean::meta::tactic::simp::simp_theorems::{OriginApi, SimpTheoremApi};
use lean_types::lean::meta::tactic::simp::types::State as SimpState;
use slean_base::regions::Kept;

thread_local! {
    /// How many closures the engine is running: their resolutions are Lean's ([`realize_here`]).
    static IN_CLOSURE: Cell<u32> = const { Cell::new(0) };
    /// The equation theorems of what was realized for the call ([`Realize::Eqns`],
    /// [`Realize::MatchEqns`]), forgotten when the next top-level call starts ([`forget_eqns`]).
    static EQNS: std::cell::RefCell<Vec<Kept<(Realize, Option<Eqns>)>>> =
        const { std::cell::RefCell::new(Vec::new()) };
    /// The exception a closure the run called threw, which unwinds the engine
    /// (`slean_meta_arena::lean_exception`) to the run's caller, who throws it ([`take_thrown`]),
    /// unless a `try … catch` of Lean's simp catches it ([`forget_thrown`]).
    static THROWN: std::cell::RefCell<Option<Kept<Exception>>> =
        const { std::cell::RefCell::new(None) };
}

/// Equation theorems, each with `isRflTheorem` and `isBackwardRflTheorem`.
pub(super) type Eqns = Vec<(Name, bool, bool)>;

/// The equation theorems realizing `r` found ([`EQNS`]): `None` where it has not been yet for this
/// call.
pub(super) fn eqns_of(r: &Realize) -> Option<Option<Eqns>> {
    EQNS.with(|k| {
        let k = k.borrow();
        let of = k.iter().filter_map(Kept::held).find(|(of, _)| of == r);
        of.map(|(_, eqns)| eqns.clone())
    })
}

fn keep_eqns(r: &Realize, eqns: Option<Eqns>) {
    EQNS.with(|k| {
        let mut k = k.borrow_mut();
        let kept = Kept::new((r.clone(), eqns));
        match k
            .iter_mut()
            .find(|k| k.held().is_some_and(|(of, _)| of == r))
        {
            Some(before) => *before = kept,
            None => k.push(kept),
        }
    });
}

/// Forgets [`EQNS`]: a top-level call starts (the environment may have moved on).
pub(super) fn forget_eqns() {
    EQNS.with(|k| k.borrow_mut().clear());
}

/// `eqns` with `isRflTheorem` and `isBackwardRflTheorem` of each.
fn with_rfl(
    m: &mut lean_types::monad::MetaM<'_>,
    eqns: impl IntoIterator<Item = Name>,
) -> crate::meta::imports::MetaResult<Eqns> {
    use crate::simp::simp_theorems::{is_backward_rfl_theorem, is_rfl_theorem};
    let eqns = eqns.into_iter().map(|eqn| {
        let rfl = is_rfl_theorem(m.inner_mut(), &eqn)?;
        let backward = is_backward_rfl_theorem(m.inner_mut(), &eqn)?;
        Ok((eqn, rfl, backward))
    });
    eqns.collect()
}

/// The exception a closure the run called threw ([`THROWN`]), taken: the run's caller throws it.
pub(super) fn take_thrown() -> Option<Exception> {
    THROWN.with(|t| t.borrow_mut().take())?.into_held()
}

/// The same, left there: what a node of the trace says of it.
pub(super) fn thrown() -> Option<Exception> {
    THROWN.with(|t| t.borrow().as_ref()?.held().cloned())
}

/// Forgets the exception a closure threw: a `try … catch` of Lean's simp caught it, or (spec 044 FR3)
/// a top-level call starts, where an earlier one's caller did not take it: a call that unwound
/// between the two (a panic, in an unwinding build), whose exception this thread's next call,
/// another session's included, would have thrown as its own.
pub(super) fn forget_thrown() {
    THROWN.with(|t| *t.borrow_mut() = None);
}

/// `k`, after which the exception a closure threw ([`THROWN`]) is the one from before it.
pub(super) fn keeping_thrown<T>(k: impl FnOnce() -> T) -> T {
    let thrown = thrown();
    let r = k();
    THROWN.with(|t| *t.borrow_mut() = thrown.map(Kept::new));
    r
}

/// The Lean exception `what` Lean's simp throws where the engine is, at the call's syntax
/// (`getRef`), kept as a closure's is ([`THROWN`]): `slean_meta_arena::lean_exception`'s error.
pub(super) fn throw(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    what: slean_meta_arena::simp::SimpThrow,
) -> Box<slean_meta_arena::Stop> {
    use lean_types::lean::core_m::ContextApi as _;
    use slean_meta_arena::simp::SimpThrow as T;
    let r = match &seed(chk).reentry {
        Some(re) => re.core_ctx.r#ref().clone(),
        None => lean_types::init::prelude::Syntax::missing(),
    };
    let (ex, runtime) = match what {
        T::MaxRecDepth => (crate::core::rt::core_m::max_rec_depth_error(r), true),
        T::MaxHeartbeats(place) => {
            let Some(re) = seed(chk).reentry.clone() else {
                return match slean_meta_arena::decline::<()>("simp: maxHeartbeats") {
                    Err(e) => e,
                    Ok(()) => unreachable!("a decline"),
                };
            };
            (re.max_heartbeat_error(place), true)
        }
        T::MaxSteps => (
            Exception::error(
                r,
                crate::core::rt::message::of_text(
                    "`simp` failed: maximum number of steps exceeded",
                ),
            ),
            false,
        ),
    };
    keep_thrown(ex);
    slean_meta_arena::lean_exception(runtime)
}

/// Keeps `ex`, an exception of Lean's code the engine ran (a custom `canUnfold` predicate's), for
/// the run's caller to throw ([`take_thrown`]).
pub(super) fn keep_thrown(ex: Exception) {
    THROWN.with(|t| *t.borrow_mut() = Some(Kept::new(ex)));
}

/// A constant the engine needs where Meta's call realizes it (`realizeConst`), which the
/// environment does not have yet.
#[derive(Clone, PartialEq)]
pub(crate) enum Realize {
    /// `mkCongrSimpForConst?`'s theorem (`f.congr_simp`), by its reserved name's action.
    CongrSimp(Name),
    /// `Match.getEquationsFor`'s equation theorems and splitter of the matcher, the theorems kept
    /// for the run ([`eqns_of`]).
    MatchEqns(Name),
    /// `withDefault <| getEqnsFor? n`'s equation theorems (`sevalGround`), handed on by [`eqns_of`].
    Eqns(Name),
}

/// Realizes `r` in `sm`, as Lean's call does at the point where the engine met it: an exception
/// passes on, but `mkCongrSimpForConst?`'s (caught and traced: the theorem is then `none`).
pub(super) fn realize(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    r: &Realize,
) -> crate::meta::imports::MetaResult<()> {
    use crate::simp::runtime::SimpOps as _;
    let m = sm.meta_m();
    match r {
        Realize::CongrSimp(thm) => {
            lean_obj::except::try_catch(
                m,
                |m| {
                    crate::meta::reserved_name_action::execute_reserved_name_action(
                        m.inner_mut(),
                        thm.clone(),
                    )?;
                    if crate::env::environment::contains_on_branch(&m.env(), thm) {
                        return Ok(());
                    }
                    // `inferType proof`, which throws.
                    let proof = Expr::r#const(thm.clone(), lean_types::List::nil());
                    m.infer_type(proof).map(drop)
                },
                |m, ex| crate::meta::congr_theorems::not_generated(m, thm, ex),
            )?;
        }
        Realize::MatchEqns(matcher) => {
            use lean_types::lean::meta::r#match::match_eqs_ext::MatchEqnsApi as _;
            let found = crate::meta_match::match_::match_eqs::get_equations_for_impl(m, matcher)?;
            let eqns = with_rfl(m, found.eqn_names().iter().cloned())?;
            keep_eqns(r, Some(eqns));
        }
        Realize::Eqns(n) => {
            let eqns = m.with_transparency(crate::meta::basic::TransparencyMode::Default, |m| {
                crate::meta::eqns::get_eqns_for_q(m, n)
            })?;
            let eqns = eqns.map(|eqns| with_rfl(m, eqns)).transpose()?;
            keep_eqns(r, eqns);
        }
    }
    Ok(())
}

/// What unwinds the engine for `ex`, which code of Lean's threw: it is kept for the run's caller to throw
/// ([`THROWN`]). A runtime exception (`maxRecDepth`, `maxHeartbeats`) and an interrupt pass the
/// engine's own `catch` points, as they pass Lean's.
fn unwinds(ex: Exception) -> Box<slean_meta_arena::Stop> {
    use lean_obj::except::LeanException as _;
    let passes = ex.is_runtime() || crate::env::exception::is_interrupt(&ex);
    keep_thrown(ex);
    slean_meta_arena::lean_exception(passes)
}

/// `f`, code of Lean's, run where the engine is, in `re`'s `SimpM` at the contexts `meta_ctx` and
/// `simp_ctx`, its names after the engine's: its answer or its exception. What it wrote stays, as in
/// Lean, where an exception puts nothing back.
fn in_lean<T>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    re: &Reentry,
    meta_ctx: &lean_types::lean::meta::basic::Context,
    simp_ctx: &SimpContext,
    f: impl FnOnce(
        &mut crate::simp::runtime::SimpM<'_>,
    ) -> Result<T, lean_types::lean::exception::Exception>,
) -> Result<T, lean_types::lean::exception::Exception> {
    MCtxScope::note(chk, re);
    let depth = &chk.ctx.rec_depth.for_lean(chk.rec_depth);
    // It finds in Meta's caches what Lean's run would have filed there by now, and the names that the engine took gone.
    let numbers = super::Numbers::of(&chk.ctx.arena);
    let mut tiers = chk.ctx.meta_tiers.as_mut();
    let mut lean = chk.ctx.synth_seed.as_mut().and_then(|s| s.lean.as_mut());
    let exponents = std::mem::take(&mut chk.ctx.exponents);
    let filed = re.run(&re.meta_ctx, &re.simp_ctx, depth, |sm| {
        use crate::simp::runtime::SimpOps as _;
        let m = sm.meta_m();
        super::advance(m, numbers);
        exponents.tell(m)?;
        if let Some(t) = &mut tiers {
            t.file(m);
        }
        lean.as_mut().map_or(Ok(()), |l| l.file(m))
    });
    // Its Meta questions start sessions of their own, `Meta.check` and the elaborator the ported
    // code (`DEPTH`). spec 044 FR3: both counts are lowered when it returns or unwinds; left raised,
    // they made every later call on the thread, another session's included, take that path.
    let _running = (
        slean_base::scoped::raise(&IN_CLOSURE),
        slean_base::scoped::raise(&DEPTH),
    );
    filed?;
    flush_trace(chk)?;
    re.run(meta_ctx, simp_ctx, depth, f)
}

/// What the engine traced goes into Lean's trace, before what Lean's code traces next (spec 023 FR79).
pub(super) fn flush_trace(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
) -> Result<(), lean_types::lean::exception::Exception> {
    let events = std::mem::take(&mut chk.ctx.trace);
    if events.is_empty() {
        return Ok(());
    }
    let re = seed(chk).reentry.clone().expect("a run's `SimpM`");
    let traced = super::super::traced::Traced::of(chk, events);
    let mut replay = std::mem::take(&mut seed(chk).replay);
    let shown = re.run(
        &re.meta_ctx,
        &re.simp_ctx,
        &chk.ctx.rec_depth.for_lean(chk.rec_depth),
        |sm| {
            use crate::simp::runtime::SimpOps as _;
            replay.run(sm.meta_m(), traced)
        },
    );
    seed(chk).replay = replay;
    shown
}

/// Lean's side of a `withNewMCtxDepth` the engine is under (`slean_meta_arena`'s
/// `with_new_mctx_depth`), once code of Lean's ran in it: the metavariable context and postponed
/// constraints that code found, which the scope's end puts back in Lean's state, as `finally` does.
pub(super) struct MCtxScope {
    mctx: lean_types::lean::metavar_context::MetavarContext,
    postponed: lean_types::lean::data::persistent_array::PersistentArray<
        lean_types::lean::meta::basic::PostponedEntry,
    >,
    /// How many of [`MetaCtx::mvar_ids`] Lean had then, and how many universe metavariables the engine knew.
    known: (usize, usize),
}

impl MCtxScope {
    /// Before code of Lean's runs: Lean's state noted for the scopes the engine is under that ran
    /// none yet, and the postponed constraints emptied, as `withNewMCtxDepth` does where it starts.
    fn note(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, re: &Reentry) {
        use lean_types::lean::meta::basic::StateApi as _;
        let known = (chk.ctx.mvar_ids.len(), chk.ctx.arena.all_lmvars().len());
        let scopes = &mut seed(chk).mctx_scopes;
        // (The scopes around one that ran some ran it too.)
        if !matches!(scopes.last(), Some(None)) {
            return;
        }
        let (mctx, postponed) = {
            let st = re.meta_st.get();
            (st.mctx().clone(), st.postponed().clone())
        };
        for scope in scopes.iter_mut().rev().take_while(|s| s.is_none()) {
            *scope = Some(MCtxScope {
                mctx: mctx.clone(),
                postponed: postponed.clone(),
                known,
            });
        }
        re.meta_st
            .modify(|st| st.with_postponed(crate::core::rt::imports::persistent_array_empty()));
    }

    /// The innermost scope ends: Lean's state is put back where code of Lean's ran in it. The
    /// engine's metavariables declared to Lean since then are declared again where code of Lean's
    /// is next handed one. Those that code of Lean's made in the scope are nobody's from now on, to the engine as to Lean: a
    /// term that `simp` remembers can name one.
    pub(super) fn leave(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) {
        use lean_types::lean::meta::basic::StateApi as _;
        use lean_types::lean::metavar_context::MetavarContextApi as _;
        let ctx = &mut chk.ctx;
        let Some(s) = ctx.simp.as_mut() else { return };
        let Some(scope) = s.mctx_scopes.pop().flatten() else {
            return;
        };
        let Some(re) = s.reentry.clone() else { return };
        s.asked.lacking.clone_from(&s.asked.named);
        let mut gone = Vec::new();
        let mut since = ctx.mvar_ids.split_off(scope.known.0);
        since.retain(|(m, id)| {
            let is_lean_s = crate::meta::meta_basic::mctx_find_decl(&scope.mctx, id).is_some();
            let is_made = ctx.arena.made(*m).is_some();
            if !is_lean_s && !is_made {
                gone.push(*m);
            }
            is_lean_s && !is_made
        });
        ctx.mvar_ids.append(&mut since);
        let levels = ctx.arena.all_lmvars()[scope.known.1..]
            .iter()
            .map(|d| d.level);
        let of_lean_s_code = |l: &LevelId| match chk.st.level_view(*l) {
            TLevelView::MVar(n) => {
                let id = lean_types::lean::level::LevelMVarId::mk(ctx.name_obj(&chk.st, n));
                !ctx.arena.is_level_made(*l) && scope.mctx.l_decls().find(&id).is_none()
            }
            _ => false,
        };
        let gone_levels: Vec<LevelId> = levels.filter(of_lean_s_code).collect();
        ctx.arena.forget_declared(&gone, &gone_levels);
        re.meta_st
            .modify(|st| st.with_mctx(scope.mctx).with_postponed(scope.postponed));
    }
}

/// The engine after code of Lean's whose writes stay: its names, its environment and Meta's caches
/// those Lean's code left (`setEnv` in `MetaM` empties the caches).
fn after_lean(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, re: &Reentry) {
    let idx = re.ngen();
    if idx > chk.ctx.arena.ngen.idx {
        chk.ctx.arena.ngen.idx = idx;
    }
    take_env(chk, re);
    let st = re.meta_st.get();
    let now = super::counters(st.mctx());
    let own = &mut chk.ctx.arena.counters;
    if now.mvars > own.mvars {
        own.mvars = now.mvars;
    }
    if now.levels > own.levels {
        own.levels = now.levels;
    }
    meta_tiers::MetaTiers::take_up(chk, &st);
    if let Some(l) = chk.ctx.synth_seed.as_mut().and_then(|s| s.lean.as_mut()) {
        l.take_up(&st);
    }
}

/// `r` realized by Lean where the engine met it, as Lean's call does: what the run made before it
/// stays, so constants are made in Lean's order.
pub(super) fn realize_here(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    r: &Realize,
) -> slean_meta_arena::R<()> {
    let Some(re) = seed(chk).reentry.clone() else {
        return slean_meta_arena::decline("simp: a constant to realize outside a call");
    };
    let out = in_lean(chk, &re, &re.meta_ctx, &re.simp_ctx, |sm| realize(sm, r));
    after_lean(chk, &re);
    out.map_err(unwinds)
}

/// `withoutExporting f` where the engine is: Lean's environment is switched, for the code of Lean's that `f` calls, and
/// the engine goes on in it.
pub(super) fn without_exporting<'m, T>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'m>>,
    f: impl FnOnce(&mut slean_meta_arena::Checker<'_, MetaCtx<'m>>) -> slean_meta_arena::R<T>,
) -> slean_meta_arena::R<T> {
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    let re = seed(chk).reentry.clone();
    let Some(re) = re.filter(|_| chk.ctx.env.is_exporting()) else {
        return f(chk);
    };
    let switch = |chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'m>>, exporting| {
        let out = in_lean(chk, &re, &re.meta_ctx, &re.simp_ctx, |sm| {
            use crate::simp::runtime::SimpOps as _;
            crate::meta::imports::meta_modify_env(sm.meta_m(), |env| {
                crate::env::environment::set_exporting(env, exporting)
            });
            Ok(())
        });
        after_lean(chk, &re);
        out.map_err(unwinds)
    };
    switch(chk, false)?;
    let r = f(chk);
    switch(chk, true)?;
    r
}

/// The environment Lean's code the run called left: the engine's from here on, where its loader finds
/// the constants that code added (a theorem it realized, an auxiliary definition a simproc made),
/// and what the engine found in the one before is found again where it may differ ([`enter_env`]).
fn take_env(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, re: &Reentry) {
    let env = {
        use lean_types::lean::core_m::StateApi as _;
        re.core_st.get().env().clone()
    };
    if !env.as_obj().ptr_eq(chk.ctx.env.as_obj()) {
        let quiet = crate::env::environment::set_recording_deps(env.clone(), false);
        chk.ctx.lookup.replace(Some(quiet));
        super::super::enter_env(chk, env.clone());
        if let Some(s) = chk.ctx.synth_seed.as_mut() {
            s.set_env(env);
        }
    }
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`).
    pub(crate) fn note { in_closure: cell(IN_CLOSURE), eqns: stack(EQNS), thrown: none(THROWN) }
}

/// Whether a closure the engine handed a term to is running.
pub(crate) fn in_closure() -> bool {
    IN_CLOSURE.with(|c| c.get() > 0)
}

/// The `SimpM` a native call answers for, to re-enter: its contexts, and new references to its
/// state cells (`Layer::state_ref`), so that a closure's effects land where Meta's own would.
pub(crate) struct Reentry {
    methods: Methods,
    simp_ctx: SimpContext,
    simp_st: LeanRef<SimpState>,
    meta_ctx: lean_types::lean::meta::basic::Context,
    meta_st: LeanRef<MetaState>,
    core_ctx: lean_types::lean::core_m::Context,
    core_st: LeanRef<CoreState>,
}

impl Reentry {
    /// `throwMaxHeartbeat (.mkSimple place) `maxHeartbeats max` in the run's context: the
    /// elaboration's limit reached at `place` (`checkSystem place`).
    fn max_heartbeat_error(&self, place: &str) -> lean_types::lean::exception::Exception {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        let max = self.core_ctx.to_cold().max_heartbeats().clone();
        let option = lean_types::init::prelude::Name::str(
            lean_types::init::prelude::Name::anonymous(),
            lean_obj::LString::new("maxHeartbeats"),
        );
        let module = lean_types::init::prelude::Name::str(
            lean_types::init::prelude::Name::anonymous(),
            lean_obj::LString::new(place),
        );
        lean_obj::monad::Layer::with_state_ref(
            &self.core_ctx,
            &self.core_st,
            lean_obj::monad::Io::new(),
            |core| crate::env::core_m_ops::throw_max_heartbeat(core, module, option, &max),
        )
        .expect_err("an exception")
    }

    /// `sm`'s contexts and state references.
    pub(crate) fn of(sm: &crate::simp::runtime::SimpM<'_>) -> Reentry {
        let simp = sm.inner();
        let meta = simp.inner();
        let core = meta.inner();
        Reentry {
            methods: sm.ctx().clone(),
            simp_ctx: simp.ctx().clone(),
            simp_st: simp.state_ref(),
            meta_ctx: meta.ctx().clone(),
            meta_st: meta.state_ref(),
            core_ctx: core.ctx().clone(),
            core_st: core.state_ref(),
        }
    }

    /// `f` in that `SimpM`, at the Meta context `meta_ctx`, the `Simp.Context` `simp_ctx` and the
    /// recursion depth `depth` the engine is at (`currRecDepth`).
    fn run<R>(
        &self,
        meta_ctx: &lean_types::lean::meta::basic::Context,
        simp_ctx: &SimpContext,
        depth: &lean_obj::Nat,
        f: impl FnOnce(&mut crate::simp::runtime::SimpM<'_>) -> R,
    ) -> R {
        let core_ctx = crate::core::rt::core_m::at_depth(&self.core_ctx, depth.clone());
        Layer::with_state_ref(&core_ctx, &self.core_st, Io::new(), |core| {
            Layer::with_state_ref(meta_ctx, &self.meta_st, core.reborrow(), |meta| {
                Layer::with_state_ref(simp_ctx, &self.simp_st, meta.reborrow(), |simp| {
                    let mut sm = ReaderLayer::new(&self.methods, simp.reborrow());
                    f(&mut sm)
                })
            })
        })
    }

    /// The name generator's index.
    fn ngen(&self) -> slean_term::Natural {
        use lean_types::init::meta_types::NameGeneratorApi as _;
        use lean_types::lean::core_m::StateApi as _;
        self.core_st.get().ngen().idx().into()
    }

    /// Core's next macro scope, taken (`withFreshMacroScope`).
    fn take_macro_scope(&self) {
        use lean_types::lean::core_m::StateApi as _;
        self.core_st.modify(|s| {
            let n = s.next_macro_scope().add(&lean_obj::Nat::small(1));
            s.with_next_macro_scope(n)
        });
    }
}

/// Core's next macro scope, taken in the run's context ([`Reentry::take_macro_scope`]).
pub(super) fn take_macro_scope(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) {
    if let Some(re) = seed(chk).reentry.clone() {
        re.take_macro_scope();
    }
}

/// The simproc `proc` run by Lean on `e` (`SimprocEntry.try` without extra arguments: a
/// `DSimproc`'s step as a `Step`, `DStep.toStep`), by [`call`] in the context `ctx`.
pub(super) fn simproc(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    proc: slean_meta_arena::simp::simproc::ProcRef,
    e: ExprId,
    ctx: slean_meta_arena::simp::CallCtx,
) -> slean_meta_arena::R<Option<slean_meta_arena::simp::Step>> {
    let proc = seed(chk).procs.get(proc);
    // `proc : Simproc ⊕ DSimproc`: `.inr` (tag 1) is a `DSimproc`.
    let dsimproc = proc.tag() == Some(1);
    let Some(f) = proc.ctor().map(|c| c.field(0).clone()) else {
        return Ok(None);
    };
    call(chk, &f, e, Some(ctx), |chk, mctx, names, o| {
        if dsimproc {
            decode_dstep(chk, mctx, names, o).map(dstep_to_step)
        } else {
            decode_step(chk, mctx, names, o)
        }
    })
}

/// `withSimpMetaConfig <| reduceMatcher? e` run by Lean, by [`call_with`] in the call's own
/// context: `Some(e')` where it reduces, `None` otherwise.
pub(super) fn reduce_matcher(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> slean_meta_arena::R<Option<Option<ExprId>>> {
    let run = |sm: &mut crate::simp::runtime::SimpM<'_>, eo: Expr| {
        use crate::simp::runtime::SimpOps as _;
        let r = crate::simp::main::with_simp_meta_config(sm, |sm| {
            crate::meta::whnf::reduce_matcher_q(sm.meta_m(), &eo)
        })?;
        let r = match r.view() {
            lean_types::lean::meta::whnf::ReduceMatcherResultView::Reduced { val } => {
                Some(val.clone())
            }
            _ => None,
        };
        Ok(lean_types::Option::from_option(r).into_obj())
    };
    call_with(chk, e, None, run, |chk, mctx, names, o| {
        match <lean_types::Option<Expr> as Value>::cast_ref(o).get() {
            None => Some(None),
            Some(x) => decode_term(chk, mctx, names, x).map(Some),
        }
    })
}

/// `Expr.resolveBinderNameHint e` run by Lean (its fresh user names are Lean's macro scopes), by
/// [`call_with`] in the call's own context.
pub(super) fn resolve_binder_name_hint(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> slean_meta_arena::R<Option<ExprId>> {
    let run = |sm: &mut crate::simp::runtime::SimpM<'_>, eo: Expr| {
        use crate::simp::runtime::SimpOps as _;
        crate::meta::binder_name_hint::resolve_binder_name_hint(sm.meta_m().inner_mut(), &eo)
            .map(|x| x.into_obj())
    };
    call_with(chk, e, None, run, |chk, mctx, names, o| {
        decode_term(chk, mctx, names, <Expr as Value>::cast_ref(o))
    })
}

/// `check e`, by [`call_with`], with the messages of `trace.Meta.check`.
pub(super) fn check(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> slean_meta_arena::R<()> {
    let run = |sm: &mut crate::simp::runtime::SimpM<'_>, e: Expr| {
        use crate::simp::runtime::SimpOps as _;
        let all = lean_types::init::meta_types::TransparencyMode::All;
        crate::meta::check::check(sm.meta_m(), &e, all).map(|()| Obj::boxed(0))
    };
    call_with(chk, e, None, run, |_, _, _, _| Some(())).map(|_| ())
}

/// `logWarning m!"theorem {proof} is no longer rfl"` where `isRflProof proof` holds as it did before the `[defeq]`
/// attributes (`backward.dsimp.useDefEqAttr` off), by [`call_with`].
pub(super) fn warn_if_rfl(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    proof: ExprId,
) -> slean_meta_arena::R<()> {
    let run = |sm: &mut crate::simp::runtime::SimpM<'_>, proof: Expr| {
        use crate::simp::runtime::SimpOps as _;
        use lean_types::lean::data::options::OptionApi as _;
        let m = sm.meta_m();
        let attr =
            crate::lean_globals::lean::meta::tactic::simp::simp_theorems::USE_DEF_EQ_ATTR.get();
        let off = |o| crate::data::data::options::set_bool(o, attr.name().clone(), false);
        let by_rfl = crate::tactic::elab::tactic::basic::with_options_meta(m, off, |m| {
            crate::simp::simp_theorems::is_rfl_proof(m, &proof)
        })?;
        if by_rfl {
            crate::core::rt::log::log_warning(
                m,
                crate::m!("theorem ", proof, " is no longer rfl"),
            )?;
        }
        Ok(Obj::boxed(0))
    };
    call_with(chk, proof, None, run, |_, _, _, _| Some(())).map(|_| ())
}

/// `dischargeUsingAssumption? e`, then `dischargeEqnThmHypothesis? e`, run by Lean on an equation
/// theorem's hypothesis `e` in the context `ctx`, by [`call_with`]: `Some(proof)`, or `None` where
/// neither discharges it.
pub(super) fn discharge_eqn_thm_hypothesis(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    ctx: slean_meta_arena::simp::CallCtx,
) -> slean_meta_arena::R<Option<Option<ExprId>>> {
    let run = |sm: &mut crate::simp::runtime::SimpM<'_>, eo: Expr| {
        let p = match crate::simp::rewrite::discharge_using_assumption_q(sm, &eo)? {
            Some(p) => Some(p),
            None => {
                use crate::simp::runtime::SimpOps as _;
                crate::simp::rewrite::discharge_eqn_thm_hypothesis_q(sm.meta_m(), eo)?
            }
        };
        Ok(lean_types::Option::from_option(p).into_obj())
    };
    call_with(chk, e, Some(ctx), run, |chk, mctx, names, o| {
        match <lean_types::Option<Expr> as Value>::cast_ref(o).get() {
            None => Some(None),
            Some(p) => decode_term(chk, mctx, names, p).map(Some),
        }
    })
}

/// `what` on `e`, by [`call_with`] in the call's own context.
pub(super) fn ported(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    what: slean_meta_arena::simp::simproc::Ported,
    e: ExprId,
) -> slean_meta_arena::R<Option<Option<(ExprId, ExprId)>>> {
    use lean_types::Prod;
    use slean_meta_arena::simp::simproc::Ported;
    let run = |sm: &mut crate::simp::runtime::SimpM<'_>, eo: Expr| {
        use crate::simp::runtime::SimpOps as _;
        let m = sm.meta_m();
        let r: Option<Prod<Expr, Expr>> = match what {
            Ported::NormFieldExpr => {
                // `@Inv.inv α _ a`
                let f = crate::meta::expr_match::safe::spine(&eo).1;
                let r =
                    crate::grind::arith::field_norm_num::norm_field_expr_q(m, eo, f[0].clone())?;
                if let Some(p) = r.get() {
                    crate::meta::check::check_with_kernel(m, p.snd().clone())?;
                }
                r.get().cloned()
            }
            Ported::ForallImpAnd => {
                let r = crate::grind::forall_and::forall_imp_and_q(m, eo)?;
                // `(lhs, rhs, h)`, for `h : e = (lhs ∧ rhs)`
                r.get().map(|r| {
                    let e =
                        crate::data::vocab::expr3::mk_and(r.fst().clone(), r.snd().fst().clone());
                    Prod::new(e, r.snd().snd().clone())
                })
            }
        };
        Ok(lean_types::Option::from_option(r).into_obj())
    };
    call_with(chk, e, None, run, |chk, mctx, names, o| {
        match <lean_types::Option<Prod<Expr, Expr>> as Value>::cast_ref(o).get() {
            None => Some(None),
            Some(p) => {
                let e = decode_term(chk, mctx, names, p.fst())?;
                Some(Some((e, decode_term(chk, mctx, names, p.snd())?)))
            }
        }
    })
}

/// `trySynthInstance ty` run by Lean on `ty`, by [`call_with`]: `Some(val)` for `.some val`, `None`
/// for `.none` and `.undef` (simp's `synthesizeInstance` fails on both). Meta's search answers
/// where the native one declines (a trace option, a `synthInstance.maxHeartbeats` of its own).
pub(super) fn synth_instance(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    ty: ExprId,
) -> slean_meta_arena::R<Option<Option<ExprId>>> {
    let run = |sm: &mut crate::simp::runtime::SimpM<'_>, eo: Expr| {
        use crate::simp::runtime::SimpOps as _;
        let v = match crate::meta::synth_instance::try_synth_instance(sm.meta_m(), eo, None)? {
            crate::meta::basic::LOption::Some(v) => Some(v),
            _ => None,
        };
        Ok(lean_types::Option::from_option(v).into_obj())
    };
    call_with(chk, ty, None, run, |chk, mctx, names, o| {
        match <lean_types::Option<Expr> as Value>::cast_ref(o).get() {
            None => Some(None),
            Some(v) => decode_term(chk, mctx, names, v).map(Some),
        }
    })
}

/// The methods' `pre` (`post`) run by Lean on `e` in the context `ctx`, by [`call`].
pub(super) fn methods_step(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    post: bool,
    e: ExprId,
    ctx: slean_meta_arena::simp::CallCtx,
) -> slean_meta_arena::R<Option<slean_meta_arena::simp::Step>> {
    use lean_types::lean::meta::tactic::simp::types::MethodsApi as _;
    let Some(re) = seed(chk).reentry.clone() else {
        return Ok(None);
    };
    let f = if post {
        re.methods.post().clone()
    } else {
        re.methods.pre().clone()
    };
    call(chk, &f, e, Some(ctx), decode_step)
}

/// The methods' `dpre` (`dpost`) run by Lean on `e` in the context `ctx`, by [`call`].
pub(super) fn methods_dstep(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    post: bool,
    e: ExprId,
    ctx: slean_meta_arena::simp::CallCtx,
) -> slean_meta_arena::R<Option<slean_meta_arena::simp::DStep>> {
    use lean_types::lean::meta::tactic::simp::types::MethodsApi as _;
    let Some(re) = seed(chk).reentry.clone() else {
        return Ok(None);
    };
    let f = if post {
        re.methods.dpost().clone()
    } else {
        re.methods.dpre().clone()
    };
    call(chk, &f, e, Some(ctx), decode_dstep)
}

/// The `usedTheorems` of the state Lean's code the run calls records in (closures, nested calls),
/// where the run has one.
pub(super) fn lean_used(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
) -> Option<lean_types::lean::meta::tactic::simp::types::UsedSimps> {
    use lean_types::lean::meta::tactic::simp::types::StateApi as _;
    let re = seed(chk).reentry.as_ref()?;
    Some(re.simp_st.get().used_theorems().clone())
}

/// That state's `numSteps`.
pub(super) fn lean_steps(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> Option<Natural> {
    use lean_types::lean::meta::tactic::simp::types::StateApi as _;
    let re = seed(chk).reentry.as_ref()?;
    Some(re.simp_st.get().num_steps().into())
}

/// `f` on the cache of the `Simp.State` that Lean's code runs in, taken out of it.
pub(super) fn change_lean_cache<T>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    f: impl FnOnce(LeanCache) -> (LeanCache, T),
) -> Option<T> {
    use lean_types::lean::meta::tactic::simp::types::StateApi as _;
    let re = seed(chk).reentry.as_ref()?;
    let mut r = None;
    re.simp_st.modify(|s| {
        let cache = LeanCache::cast_ref(s.cache()).clone();
        let s = s.with_cache(crate::simp::main::empty_cache());
        let (cache, x) = f(cache);
        r = Some(x);
        s.with_cache(cache.into_obj())
    });
    r
}

/// `withPreservedCache`'s begin on that cache: what's added goes to `map₂`, and `map₁` is nobody else's.
fn preserve(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) {
    use lean_types::lean::data::s_map::SMapApi as _;
    use slean_rt::containers::smap::SMapExt;
    let saved = change_lean_cache(chk, |c| {
        let saved = (c.map2().clone(), SMapExt::stage1(&c));
        (c.switch(), saved)
    });
    seed(chk).preserved.extend(saved);
}

/// The end of the last one: `map₂` and `stage₁` are put back, and `map₁` stays as code of Lean's has left it. Where that's a cache
/// which such code has put there, a new one's first stage, what the run has `added` since is in `map₁`, too.
pub(super) fn restore_preserved(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    added: &slean_meta_arena::simp::Found,
) {
    use lean_types::lean::data::s_map::SMapApi as _;
    use lean_types::lean::meta::tactic::simp::types::StateApi as _;
    use slean_rt::containers::smap::SMapExt;
    let (Some((map2, stage1)), Some(re)) = (seed(chk).preserved.pop(), seed(chk).reentry.clone())
    else {
        return;
    };
    let _off = super::super::OffTheCount::from_here();
    let another = SMapExt::stage1(LeanCache::cast_ref(re.simp_st.get().cache()));
    if another {
        file(chk, &re, added);
    }
    change_lean_cache(chk, |c| (c.with_map2(map2).with_stage1(stage1), ()));
}

/// What the engine keeps of its questions to the caches of Lean's `Simp.State`, which are asked for one term at a time:
/// `grind` hands one state from call to call, with what thousands of them found.
#[derive(Default)]
pub(super) struct Asked {
    /// The parts of the results found to have the question's variables only.
    within: slean_base::hash::table::FxHashSet<ExprId>,
    /// The terms in Lean's `Simp.State` that were gone through for the metavariables that they name.
    told: slean_base::hash::table::FxHashSet<ExprId>,
    /// Those of the engine's among these, a universe one as its sort.
    pub(super) named: Vec<ExprId>,
    /// Those that Lean hasn't, as far as known: they're declared to it with the next term that's handed over.
    lacking: Vec<ExprId>,
}

impl Asked {
    /// Notes the metavariables of the engine's that `e` names, a term that goes to Lean's `Simp.State`.
    fn name(&mut self, chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, e: ExprId) {
        let (mut new, mut levels) = (Vec::new(), Vec::new());
        mvars_all_but(
            chk,
            e,
            &self.told,
            |_, m| {
                new.push(m);
                true
            },
            |_, n| {
                levels.push(n);
                true
            },
        );
        for n in levels {
            let l = chk.st.mk_level_mvar(n);
            new.push(chk.st.mk_sort(l));
        }
        for m in new {
            if self.told.insert(m) && is_made(chk, m) {
                self.named.push(m);
                self.lacking.push(m);
            }
        }
        self.told.insert(e);
    }

    /// The result `x` of an entry as it stands, with the metavariables it names as Lean has them now.
    fn result(
        &mut self,
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        re: &Reentry,
        x: &Expr,
    ) -> ExprId {
        let mut id = chk.ctx.dec.expr(&mut chk.st, x.as_obj());
        if !chk.ctx.arena.open_locals().is_empty() && !within_question(chk, id, &mut self.within) {
            id = under_binders(chk, x);
        }
        if chk.st.expr(id).has_mvar() {
            let mctx = re.meta_st.get().mctx().clone();
            chk.ctx.declare_as_in(&mut chk.st, mctx, id);
        }
        id
    }
}

/// Whether each free variable of `e`, a term of Lean's, is one of the question's local context. `within` holds the parts
/// for which it's so.
fn within_question(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    within: &mut slean_base::hash::table::FxHashSet<ExprId>,
) -> bool {
    let base = chk.base_lctx();
    let mut added = Vec::new();
    let mut walk: Walk = Walk::new(e);
    while let Some(x) = walk.next(&chk.st, |x, n| n.has_fvar() && !within.contains(&x)) {
        if matches!(chk.st.expr_view(x), TExprView::FVar(FVarId(i)) if !base.contains(&(i & !FOREIGN_FVAR)))
        {
            return false;
        }
        added.push(x);
    }
    within.extend(added);
    true
}

/// `Simp.Cache`
pub(super) type LeanCache = lean_types::lean::data::s_map::SMap<Expr, SimpResult>;

/// Lean's `cache.find? e` on the cache of the state that Lean's code runs in.
pub(super) fn lean_cached(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> Option<slean_meta_arena::simp::Res> {
    use lean_types::lean::meta::tactic::simp::types::{ResultApi as _, StateApi as _};
    use slean_rt::containers::smap::SMapExt as _;
    let re = seed(chk).reentry.clone()?;
    // (Lean has the terms that are made for the look-up.)
    let _off = super::super::OffTheCount::from_here();
    let st = re.simp_st.get();
    let cache = LeanCache::cast_ref(st.cache());
    if cache.is_empty() {
        return None;
    }
    let mut asked = std::mem::take(&mut seed(chk).asked);
    let r = encode(chk, e).and_then(|x| cache.find(&x));
    let r = r.map(|r| slean_meta_arena::simp::Res {
        expr: asked.result(chk, &re, r.expr()),
        proof: r.proof_q().get().map(|p| asked.result(chk, &re, p)),
        cache: r.cache(),
    });
    seed(chk).asked = asked;
    r
}

/// `Simp.CongrCache`
pub(super) type CongrCache = lean_types::lean_std::data::hash_map::basic::HashMap<
    Expr,
    lean_types::Option<LeanCongrTheorem>,
>;

/// Lean's `congrCache[f]?` on the state that Lean's code runs in.
pub(super) fn lean_congr_cached(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    f: ExprId,
) -> Option<Option<CongrTheorem>> {
    use lean_types::lean::meta::congr_theorems::CongrTheoremApi as _;
    use lean_types::lean::meta::tactic::simp::types::StateApi as _;
    use slean_rt::containers::hash_map::HashMapExt as _;
    let re = seed(chk).reentry.clone()?;
    let _off = super::super::OffTheCount::from_here();
    let st = re.simp_st.get();
    let cache = CongrCache::cast_ref(st.congr_cache());
    if cache.is_empty() {
        return None;
    }
    let mut asked = std::mem::take(&mut seed(chk).asked);
    let t = encode(chk, f).and_then(|f| cache.get(&f));
    let t = t.map(|t| {
        t.get().map(|t| CongrTheorem {
            ty: asked.result(chk, &re, t.r#type()),
            proof: asked.result(chk, &re, t.proof()),
            kinds: engine_congr_kinds(t.arg_kinds()),
        })
    });
    seed(chk).asked = asked;
    t
}

/// Lean's `cache[e]?` on the `dsimpCache` that the running `dsimp` has taken ([`with_lean_dsimp_cache`]).
pub(super) fn lean_dsimp_cached(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> Option<ExprId> {
    let cache = seed(chk).dsimp_caches.last()?;
    if slean_rt::containers::hash_map::raw::size(cache) == 0 {
        return None;
    }
    let (cache, re) = (cache.clone(), seed(chk).reentry.clone()?);
    let _off = super::super::OffTheCount::from_here();
    let mut asked = std::mem::take(&mut seed(chk).asked);
    let r = encode(chk, e);
    let r = r.and_then(|x| crate::simp::dsimp::dsimp_cache_find(&cache, &x));
    let r = r.map(|r| asked.result(chk, &re, r));
    seed(chk).asked = asked;
    r
}

/// `withInDSimpWithCache f`: the state's `dsimpCache` is `f`'s to ask, and the code of Lean's that `f` runs finds an empty
/// one. It's put back after `f`, without what that code added, but not past an exception, as in Lean.
pub(super) fn with_lean_dsimp_cache<'m, T>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'m>>,
    f: impl FnOnce(&mut slean_meta_arena::Checker<'_, MetaCtx<'m>>) -> slean_meta_arena::R<T>,
) -> slean_meta_arena::R<T> {
    use lean_types::lean::meta::tactic::simp::types::StateApi as _;
    let Some(re) = seed(chk).reentry.clone() else {
        return f(chk);
    };
    use slean_rt::containers::hash_map::raw;
    let cache = re.simp_st.get().dsimp_cache().clone();
    let put = |cache| re.simp_st.modify(|s| s.with_dsimp_cache(cache));
    if raw::size(&cache) != 0 {
        put(raw::empty(8));
    }
    seed(chk).dsimp_caches.push(cache);
    let r = f(chk);
    let cache = seed(chk).dsimp_caches.pop().expect("pushed above");
    if r.is_ok() {
        put(cache);
    }
    r
}

/// Files `found` and what the run has recorded since the last time in the state that Lean's code runs in
/// ([`SimpHost::simp_tell`]).
pub(super) fn tell(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    s: &slean_meta_arena::simp::Simp,
    mut found: slean_meta_arena::simp::Found,
) -> slean_meta_arena::R<()> {
    let Some(re) = seed(chk).reentry.clone() else {
        return Ok(());
    };
    // (The engine has charged for what it found.)
    let _off = super::super::OffTheCount::from_here();
    let (used, diag) = match super::records(chk, s) {
        Ok(records) => records,
        Err(why) => return slean_meta_arena::decline(why),
    };
    let r = re.run(
        &re.meta_ctx,
        &re.simp_ctx,
        &chk.ctx.rec_depth.for_lean(chk.rec_depth),
        |sm| super::apply_records(sm, used, diag, s.num_steps.clone()),
    );
    r.map_err(unwinds)?;
    // What was found before a discharger is Lean's for good, and what it has found since goes with it.
    let mut filed = 0;
    for before in std::mem::take(&mut found.before) {
        let later = found.cache.split_off(before - filed);
        filed = before;
        file(chk, &re, &found);
        found = slean_meta_arena::simp::Found {
            cache: later,
            ..Default::default()
        };
        preserve(chk);
    }
    file(chk, &re, &found);
    Ok(())
}

fn file(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    re: &Reentry,
    found: &slean_meta_arena::simp::Found,
) {
    let mut asked = std::mem::take(&mut seed(chk).asked);
    let terms = found.terms().filter(|&e| chk.st.expr(e).has_mvar());
    for e in terms.collect::<Vec<_>>() {
        asked.name(chk, e);
    }
    let found = super::Found::of(chk, found);
    seed(chk).asked = asked;
    if !found.is_empty() {
        re.simp_st.modify(|st| found.file(st));
    }
}

/// Puts back `used` ([`lean_used`]).
pub(super) fn set_lean_used(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    used: lean_types::lean::meta::tactic::simp::types::UsedSimps,
) {
    use lean_types::lean::meta::tactic::simp::types::StateApi as _;
    if let Some(re) = seed(chk).reentry.as_ref() {
        re.simp_st.modify(|s| s.with_used_theorems(used));
    }
}

/// The methods' `discharge?` run by Lean on `e` in the context `ctx`, by [`call`]: the proof, if
/// any (without one, the engine puts back the theorems it recorded as used: `discharge?'`).
pub(super) fn methods_discharge(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    ctx: slean_meta_arena::simp::CallCtx,
) -> slean_meta_arena::R<Option<Option<ExprId>>> {
    use lean_types::lean::meta::tactic::simp::types::MethodsApi as _;
    let Some(re) = seed(chk).reentry.clone() else {
        return Ok(None);
    };
    let f = re.methods.discharge_q().clone();
    call(chk, &f, e, Some(ctx), |chk, mctx, names, o| {
        match <lean_types::Option<Expr> as Value>::cast_ref(o).get() {
            None => Some(None),
            Some(p) => decode_term(chk, mctx, names, p).map(Some),
        }
    })
}

/// `simpGround e` run by Lean on `e` in the context `ctx`, by [`call_with`]: its step (`seval`
/// runs `simp` with the `seval` methods and theorems, the engine's again).
pub(super) fn simp_ground(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    ctx: slean_meta_arena::simp::CallCtx,
) -> slean_meta_arena::R<Option<slean_meta_arena::simp::Step>> {
    let run = |sm: &mut crate::simp::runtime::SimpM<'_>, eo: Expr| {
        crate::simp::rewrite::simp_ground(sm, &eo).map(|s| s.into_obj())
    };
    call_with(chk, e, Some(ctx), run, decode_step)
}

/// The closure `f` run by Lean on `e`, in the `SimpM` the native call answers for (at the
/// `Simp.Context` `ctx` where the engine has moved it): its answer, read by `read` in Lean's
/// metavariable context after it with the engine's variables by their names. The metavariables
/// and universe metavariables the engine made that the term names go over declared to Lean
/// ([`exports_of`], [`level_exports_of`]), in the local context of the binders the engine is
/// under ([`Locals`]); the names are shared both ways (each side's generator moved past the
/// other's); the answer comes back instantiated, without metavariables the engine does not know,
/// and the values the closure gave the metavariables the engine knows are the engine's too
/// ([`known_assignments`]: Meta keeps them). Where the closure throws, what it wrote stays too, and
/// its exception unwinds the engine ([`unwinds`]) to the run's caller, unless a `try … catch`
/// of Lean's simp catches it. `None`: an answer the engine cannot take, on which the run declines.
fn call<T>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    f: &Obj,
    e: ExprId,
    ctx: Option<slean_meta_arena::simp::CallCtx>,
    read: impl FnOnce(
        &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        &lean_types::lean::metavar_context::MetavarContext,
        &FxHashMap<NameId, ExprId>,
        &Obj,
    ) -> Option<T>,
) -> slean_meta_arena::R<Option<T>> {
    seed(chk).state_is_seen = true;
    let run = |sm: &mut crate::simp::runtime::SimpM<'_>, eo: Expr| {
        lean_obj::closure::Closure::cast_ref(f)
            .clone()
            .call(sm, vec![eo.into_obj()])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    };
    call_with(chk, e, ctx, run, read)
}

/// [`call`] with `run` in place of a Lean closure: Rust code of Lean's (a port), given the term.
fn call_with<T>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    ctx: Option<slean_meta_arena::simp::CallCtx>,
    run: impl FnOnce(
        &mut crate::simp::runtime::SimpM<'_>,
        Expr,
    ) -> Result<Obj, lean_types::lean::exception::Exception>,
    read: impl FnOnce(
        &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        &lean_types::lean::metavar_context::MetavarContext,
        &FxHashMap<NameId, ExprId>,
        &Obj,
    ) -> Option<T>,
) -> slean_meta_arena::R<Option<T>> {
    use lean_types::lean::meta::basic::StateApi as _;
    use lean_types::lean::meta::tactic::simp::types::ContextApi as _;
    let Some(re) = seed(chk).reentry.clone() else {
        return Ok(None);
    };
    // Only that code counts: Lean has the terms and the contexts that are made for it here.
    let off = super::super::OffTheCount::from_here();
    let lean_mctx = re.meta_st.get().mctx().clone();
    // The term, `Simp.Context.parent?` and the binders' types go over as they stand, as in Lean's own run: that code can ask
    // whether there's a metavariable in one. Or with the values filled in, where such a metavariable or its value can't be
    // said there.
    let parent = ctx.as_ref().and_then(|c| c.parent);
    // (Without a context of its own, the code runs in the call's.)
    let hyps = ctx.is_some();
    // With it go the metavariables that the entries of its `Simp.State` name, but for those of a `withNewMCtxDepth` that has ended:
    // Lean's state has no such one any more, either.
    let mut asked = std::mem::take(&mut seed(chk).asked);
    if hyps && !asked.lacking.is_empty() {
        asked.named.retain(|&m| is_made(chk, m));
        asked.lacking.retain(|&m| is_made(chk, m));
    }
    seed(chk).asked = asked;
    let over = HandedOver::of(chk, &re, &lean_mctx, e, parent, hyps, false);
    let over = over.or_else(|| {
        let e = slean_meta_arena::inst_shown(chk, e);
        let parent = parent.map(|p| slean_meta_arena::inst_shown(chk, p));
        HandedOver::of(chk, &re, &lean_mctx, e, parent, hyps, true)
    });
    let Some(over) = over else {
        return Ok(None);
    };
    if hyps {
        seed(chk).asked.lacking.clear();
    }
    let locals = over.locals;
    let simp_ctx = match ctx {
        None => re.simp_ctx.clone(),
        Some(c) => {
            let ctx = crate::core::rt::core_m::copy_of(&re.simp_ctx)
                .with_parent_q(lean_types::Option::from_option(over.parent))
                .with_discharge_depth(c.discharge_depth)
                .with_in_d_simp(c.in_dsimp);
            match over.sets {
                None => ctx,
                Some(sets) => ctx.with_simp_theorems(sets),
            }
        }
    };
    // The engine's metavariable depths, which the closure runs at too: called from inside the
    // engine's `withNewMCtxDepth` (`tryTheorem`'s, a congruence theorem's), it finds the outer
    // metavariables read-only, as Meta's call does. Meta's depths are put back after.
    let depths = {
        use slean_meta_arena::ArenaCtx as _;
        let m = chk.ctx.mctx();
        ((&m.depth).into(), (&m.level_assign_depth).into())
    };
    let out = in_lean(chk, &re, &locals.meta_ctx, &simp_ctx, |sm| {
        let lean_depths = set_mctx_depths(sm, depths);
        declare(sm, &over.level_exports, &over.exports);
        over.told.tell(sm);
        let r = off.but_for(|| run(sm, over.e));
        set_mctx_depths(sm, lean_depths);
        r
    });
    // The constraints that waited are Lean's from here on, and that code may have solved them.
    chk.ctx.arena.take_postponed();
    let mctx = re.meta_st.get().mctx().clone();
    let out = match out {
        Ok(o) => {
            // What the closure wrote stays where the engine takes its answer, its assignments the
            // engine's too.
            let taken = read(chk, &mctx, &locals.names, &o).and_then(|answer| {
                let known = known_assignments(chk, &lean_mctx, &mctx, &locals.names)?;
                take_exports(chk, &mctx, &over.exports).then_some((answer, known))
            });
            let Some((answer, known)) = taken else {
                return Ok(None);
            };
            assign_known(chk, known);
            Ok(answer)
        }
        // What the closure wrote before it threw stays, as in Lean: an exception puts nothing back
        // but the metavariable context of each `withNewMCtxDepth` it leaves ([`MCtxScope`]). The
        // engine needs none of the closure's assignments: the exception ends the run, or a
        // `try … catch` of Lean's simp catches it (`trySimpCongrTheorem?`'s, inside one that ends
        // there).
        Err(ex) => Err(ex),
    };
    after_lean(chk, &re);
    out.map(Some).map_err(unwinds)
}

/// The binders the engine is under, handed over with a term: the Meta context with their
/// declarations and instances added ([`super::super::own_fvar_id`]), and the variables by those names.
struct Locals {
    meta_ctx: lean_types::lean::meta::basic::Context,
    names: FxHashMap<NameId, ExprId>,
    /// Their types and values, as the context has them.
    handed: Vec<ExprId>,
}

impl Locals {
    /// The engine's open binders' variables, in order, over `re`'s context; `None` where one's
    /// declaration cannot be encoded.
    fn of(
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        re: &Reentry,
        filled: bool,
    ) -> Option<Locals> {
        use lean_types::lean::expr::FVarIdApi as _;
        let at = chk.current_lctx();
        let super::super::LeanContext {
            lctx,
            insts,
            vars,
            handed,
        } = super::super::lean_context(chk, &at, filled)?;
        let names = vars
            .iter()
            .map(|(x, id)| (chk.ctx.name_id(&mut chk.st, id.name()), *x));
        let names = names.collect();
        let meta_ctx = crate::core::rt::core_m::copy_of(&re.meta_ctx)
            .with_lctx(lctx)
            .with_local_instances(insts);
        Some(Locals {
            meta_ctx,
            names,
            handed,
        })
    }
}

/// The values that the closure gave, between `before` and `mctx`, to metavariables that are open to the engine, decoded: Meta
/// keeps a discharger's or a type class search's assignments, and so does the engine ([`assign_known`]). One of the
/// question's that the engine hasn't met yet, in a hypothesis that nothing asked for, is declared to it now, open as the
/// question began with it. `None` where a value does not decode, and the answer is refused.
fn known_assignments(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    before: &lean_types::lean::metavar_context::MetavarContext,
    mctx: &lean_types::lean::metavar_context::MetavarContext,
    names: &FxHashMap<NameId, ExprId>,
) -> Option<slean_meta_arena::error::Known> {
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    let (mut exprs, mut levels) = (Vec::new(), Vec::new());
    let (was, is) = (before.e_assignment(), mctx.e_assignment());
    // order: each gets its own value, whichever comes first (and so below)
    is.added_since_in_any_order(was, |m, v| {
        // (Not a value that `instantiateMVars` wrote again with what's in it.)
        if !was.contains(m) {
            exprs.push((Expr::mvar(m.clone()), v.clone()));
        }
    });
    let (was, is) = (before.l_assignment(), mctx.l_assignment());
    // order: as above
    is.added_since_in_any_order(was, |m, v| {
        if !was.contains(m) {
            levels.push((m.clone(), v.clone()));
        }
    });
    let mut known = slean_meta_arena::error::Known::default();
    for (m, v) in exprs {
        let m = chk.ctx.dec.expr(&mut chk.st, m.as_obj());
        if chk.ctx.decode_mvar_self(&mut chk.st, m) && chk.ctx.arena.value(m).is_none() {
            known.exprs.push((m, decode_term(chk, mctx, names, &v)?));
        }
    }
    // (The decoder reads levels in terms.)
    let level =
        |chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>, sort| match chk.st.expr_view(sort) {
            TExprView::Sort(l) => Some(l),
            _ => None,
        };
    for (m, v) in levels {
        let sort = Expr::sort(lean_types::lean::level::Level::mvar(m.clone()));
        let sort = chk.ctx.dec.expr(&mut chk.st, sort.as_obj());
        let l = level(chk, sort)?;
        let begun = chk.ctx.dec.mctx.as_ref();
        if chk.ctx.arena.has_level_decl(l) || begun.is_some_and(|c| c.l_decls().contains(&m)) {
            chk.ctx.decode_level_mvar_self(&mut chk.st, l);
            if chk.ctx.arena.level_value(l).is_none() {
                let v = decode_term(chk, mctx, names, &Expr::sort(v))?;
                known.levels.push((l, level(chk, v)?));
            }
        }
    }
    Some(known)
}

/// The theorem sets of `ctx`, the engine's call's, with the hypotheses' theorems that the engine added (`withSimpTheorems`): what
/// `withNewLemmas` has made of a hypothesis is there for the whole time under it. `Some(None)` with none, `None` where a proof
/// can't be said to Lean.
fn sets_with_hyps(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    ctx: &lean_types::lean::meta::tactic::simp::types::Context,
    filled: bool,
) -> Option<Option<LArray<SimpTheorems>>> {
    use lean_types::lean::meta::tactic::simp::types::ContextApi as _;
    let hyps = &seed(chk).hyps;
    let have = hyps.iter().rposition(|h| h.sets.is_some());
    let new: Vec<(ExprId, ExprId, bool, LArray<Key>)> = hyps[have.map_or(0, |i| i + 1)..]
        .iter()
        .map(|h| (h.x, h.proof, h.perm, h.keys.clone()))
        .collect();
    let mut sets = match have {
        Some(i) => hyps[i].sets.clone().expect("just found"),
        None if new.is_empty() => return Some(None),
        None => ctx.simp_theorems().clone(),
    };
    for (x, proof, perm, keys) in new {
        let proof = match filled {
            true => slean_meta_arena::inst_shown(chk, proof),
            false => proof,
        };
        let x = encode(chk, x)?;
        let thm = SimpTheorem::mk(
            keys,
            LArray::new(),
            encode(chk, proof)?,
            lean_obj::Nat::small(1000),
            true,
            perm,
            Origin::fvar(x.fvar_id().clone()),
            false,
            false,
        );
        let first = match sets.get(0) {
            Some(first) => first.clone(),
            None => crate::simp::simp_theorems::empty_simp_theorems(),
        };
        let first = crate::simp::simp_theorems::add_simp_theorem(first, &thm);
        sets = match sets.is_empty() {
            true => sets.push(first),
            false => sets.set(0, first),
        };
    }
    seed(chk).hyps.last_mut()?.sets = Some(sets.clone());
    Some(Some(sets))
}

/// What a call hands over ([`call_with`]).
struct HandedOver {
    locals: Locals,
    e: Expr,
    parent: Option<Expr>,
    /// `Simp.Context.simpTheorems`, where the engine added hypotheses' ([`sets_with_hyps`]).
    sets: Option<LArray<SimpTheorems>>,
    /// The metavariables the engine made that the call names, declared to Lean with it: those of the
    /// term, and those of the binders' types and values and of `parent?`, as Lean's code looks at its
    /// whole context (a `subst` carries along what depends on the variable, which an unknown
    /// metavariable would not).
    exports: Vec<Export>,
    /// The universe metavariables the engine made that all this and their types name.
    level_exports: Vec<LevelExport>,
    told: Told,
}

impl HandedOver {
    /// The binders' declarations and the metavariables' are taken as they stand or `filled`
    /// ([`super::super::lean_context`]). `None` where `e`, `parent` or one of those can't go over like that.
    fn of(
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        re: &Reentry,
        mctx: &lean_types::lean::metavar_context::MetavarContext,
        e: ExprId,
        parent: Option<ExprId>,
        hyps: bool,
        filled: bool,
    ) -> Option<HandedOver> {
        let mut locals = Locals::of(chk, re, filled)?;
        let mut context = std::mem::take(&mut locals.handed);
        context.extend(parent);
        if hyps {
            context.extend(&seed(chk).asked.lacking);
        }
        let news = News::of(chk, mctx, e, &context, filled);
        if hyps {
            context.extend(seed(chk).hyps.iter().map(|h| h.proof));
        }
        context.extend(news.terms(chk));
        let exports = exports_of(chk, &mut locals, e, &context, filled)?;
        let level_exports = level_exports_of(chk, mctx, e, &context, &exports, filled);
        let told = news.told(chk, &mut locals, mctx, &exports, &level_exports)?;
        let sets = match hyps {
            false => None,
            true => sets_with_hyps(chk, &re.simp_ctx, filled)?,
        };
        Some(HandedOver {
            sets,
            e: encode(chk, e)?,
            parent: match parent {
                None => None,
                Some(p) => Some(encode(chk, p)?),
            },
            locals,
            exports,
            level_exports,
            told,
        })
    }
}

/// What the engine knows and Lean's state doesn't, beside the terms that a call hands over: code of Lean's finds it there in
/// Lean's own run.
struct News {
    /// The values of metavariables, and whether the call's terms lead to it, by a type or a value. The others are Lean's own,
    /// the question's and those handed over in an earlier call, and what their values lead to: that code meets them by way
    /// of a type it keeps, of another metavariable's or a hypothesis's.
    exprs: Vec<(lean_types::lean::expr::MVarId, ExprId, bool)>,
    levels: Vec<(lean_types::lean::level::LevelMVarId, LevelId, bool)>,
    /// The universe constraints that wait at this depth. The end of a tactic, a discharger's for one, solves what waits, or
    /// fails.
    waiting: Vec<(LevelId, LevelId, Option<(ExprId, ExprId)>)>,
}

impl News {
    fn of(
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        mctx: &lean_types::lean::metavar_context::MetavarContext,
        e: ExprId,
        context: &[ExprId],
        filled: bool,
    ) -> News {
        use lean_types::lean::metavar_context::MetavarContextApi as _;
        use slean_meta_arena::{ArenaCtx as _, inst_shown};
        let assigned = chk.ctx.arena.engine_assigned().to_vec();
        let assigned_levels = chk.ctx.arena.engine_assigned_levels().to_vec();
        let waiting = chk.ctx.arena.engine_postponed().to_vec().into_iter();
        let waiting: Vec<_> = waiting
            .map(|p| {
                let sides = p.ctx.map(|(l, r)| (inst_shown(chk, l), inst_shown(chk, r)));
                (p.lhs, p.rhs, sides)
            })
            .collect();
        let lean_has = |chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>, m: ExprId| {
            let TExprView::MVar(n) = chk.st.expr_view(m) else {
                return false;
            };
            let id = lean_types::lean::expr::MVarId::mk(chk.ctx.name_obj(&chk.st, n));
            crate::meta::meta_basic::mctx_find_decl(mctx, &id).is_some()
        };
        // All that goes over, and whether the call's terms (`e` and `context`) lead there: they, what waits, the values told,
        // and the types of the metavariables that all this names ([`type_told`]).
        let mut todo: Vec<(ExprId, bool)> = Vec::new();
        if !(assigned.is_empty() && assigned_levels.is_empty()) {
            let mine = assigned.iter().filter(|&&m| lean_has(chk, m));
            todo.extend(mine.map(|&m| (m, false)));
            for &(l, r, sides) in &waiting {
                todo.extend([l, r].map(|l| (chk.st.mk_sort(l), false)));
                todo.extend(sides.iter().flat_map(|&(l, r)| [(l, false), (r, false)]));
            }
            todo.extend([e].iter().chain(context).map(|&x| (x, true)));
        }
        let mut named: FxHashMap<ExprId, bool> = FxHashMap::default();
        let mut named_levels: FxHashMap<NameId, bool> = FxHashMap::default();
        while let Some((x, of_call)) = todo.pop() {
            let mut new = Vec::new();
            mvars_all(
                chk,
                x,
                |_, m| {
                    if named.get(&m).is_none_or(|&was| of_call && !was) {
                        named.insert(m, of_call);
                        new.push(m);
                    }
                    true
                },
                |_, n| {
                    *named_levels.entry(n).or_default() |= of_call;
                    true
                },
            );
            for m in new {
                if assigned.contains(&m)
                    && let Some(v) = chk.ctx.arena.value(m)
                {
                    todo.push((inst_shown(chk, v), of_call));
                }
                if !chk.ctx.mvar_ids.iter().any(|(t, _)| *t == m)
                    && let Some(ty) = chk.ctx.mctx().decl(m).map(|d| d.ty)
                {
                    todo.push((type_told(chk, ty, filled), of_call));
                }
            }
        }
        let (mut exprs, mut levels) = (Vec::new(), Vec::new());
        for m in assigned {
            let (TExprView::MVar(n), Some(v)) = (chk.st.expr_view(m), chk.ctx.arena.value(m))
            else {
                continue;
            };
            let id = lean_types::lean::expr::MVarId::mk(chk.ctx.name_obj(&chk.st, n));
            let Some(&of_call) = named.get(&m) else {
                continue;
            };
            let lacks = crate::meta::imports::metavar_context_get_expr_assignment_core_q(mctx, &id)
                .get()
                .is_none();
            if lacks && !exprs.iter().any(|x: &(_, _, bool)| x.0 == id) {
                exprs.push((id, inst_shown(chk, v), of_call));
            }
        }
        for l in assigned_levels {
            let (TLevelView::MVar(n), Some(v)) =
                (chk.st.level_view(l), chk.ctx.arena.level_value(l))
            else {
                continue;
            };
            let id = lean_types::lean::level::LevelMVarId::mk(chk.ctx.name_obj(&chk.st, n));
            let of_call = named_levels.get(&n).copied();
            if (of_call.is_some() || mctx.l_decls().find(&id).is_some())
                && mctx.l_assignment().find(&id).is_none()
            {
                let v = slean_meta_arena::inst_level(chk, v);
                levels.push((id, v, of_call.unwrap_or(false)));
            }
        }
        News {
            waiting,
            exprs,
            levels,
        }
    }

    /// The terms in it, a universe as its sort: what they name has to be declared to Lean with the call.
    fn terms(&self, chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> Vec<ExprId> {
        let mut terms: Vec<ExprId> = self.exprs.iter().map(|&(_, v, _)| v).collect();
        let levels = self.levels.iter().map(|&(_, v, _)| v);
        for l in levels.chain(self.waiting.iter().flat_map(|&(l, r, _)| [l, r])) {
            terms.push(chk.st.mk_sort(l));
        }
        let sides = self.waiting.iter().filter_map(|&(_, _, sides)| sides);
        terms.extend(sides.flat_map(|(l, r)| [l, r]));
        terms
    }

    /// It on Lean's terms, less what names a metavariable that can't be declared, or a variable of a binder that the engine
    /// has left. `None` where that's the value of a metavariable that the call's terms name.
    fn told(
        self,
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        locals: &mut Locals,
        mctx: &lean_types::lean::metavar_context::MetavarContext,
        exports: &[Export],
        level_exports: &[LevelExport],
    ) -> Option<Told> {
        use lean_types::lean::meta::basic::{ContextApi as _, DefEqContext, DefEqContextApi as _};
        use lean_types::lean::metavar_context::MetavarContextApi as _;
        let known = |chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>, e: ExprId| {
            mvars_all(
                chk,
                e,
                |chk, m| {
                    exports.iter().any(|x| x.term == m)
                        || chk.ctx.mvar_ids.iter().any(|(t, _)| *t == m)
                },
                |chk, n| {
                    let id = lean_types::lean::level::LevelMVarId::mk(chk.ctx.name_obj(&chk.st, n));
                    mctx.l_decls().find(&id).is_some()
                        || level_exports.iter().any(|(x, ..)| *x == id)
                },
            )
        };
        let term = |chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, e| {
            known(chk, e).then(|| encode(chk, e))?
        };
        let mut told = Told::default();
        for (id, v, is_named) in self.exprs {
            match term(chk, v) {
                Some(v) => told.exprs.push((id, v)),
                None if is_named => return None,
                None => {}
            }
        }
        for (id, v, is_named) in self.levels {
            let sort = chk.st.mk_sort(v);
            if known(chk, sort) {
                told.levels.push((id, encode_level(chk, v)));
            } else if is_named {
                return None;
            }
        }
        let ctx = &locals.meta_ctx;
        for (l, r, sides) in self.waiting {
            let sides = sides.and_then(|(l, r)| Some((term(chk, l)?, term(chk, r)?)));
            let sides = sides.map(|(l, r)| {
                DefEqContext::mk(l, r, ctx.lctx().clone(), ctx.local_instances().clone())
            });
            let sides = lean_types::Option::from_option(sides);
            told.waiting
                .push((encode_level(chk, l), encode_level(chk, r), sides));
        }
        Some(told)
    }
}

/// [`News`] on Lean's terms.
#[derive(Default)]
struct Told {
    exprs: Vec<(lean_types::lean::expr::MVarId, Expr)>,
    levels: Vec<(
        lean_types::lean::level::LevelMVarId,
        lean_types::lean::level::Level,
    )>,
    waiting: Vec<(
        lean_types::lean::level::Level,
        lean_types::lean::level::Level,
        lean_types::Option<lean_types::lean::meta::basic::DefEqContext>,
    )>,
}

impl Told {
    fn tell(self, sm: &mut crate::simp::runtime::SimpM<'_>) {
        use crate::core::rt::core_m::CoreOps as _;
        use crate::meta::basic::MetaOps as _;
        use crate::simp::runtime::SimpOps as _;
        use lean_types::lean::meta::basic::{
            PostponedEntry, PostponedEntryApi as _, StateApi as _,
        };
        use slean_rt::containers::PersistentArrayExt as _;
        let m = sm.meta_m();
        for (id, v) in self.exprs {
            m.modify_mctx(|mctx| crate::meta::imports::metavar_context_assign(mctx, id, v));
        }
        for (id, v) in self.levels {
            crate::meta::imports::assign_level_mvar(m, id, v);
        }
        if self.waiting.is_empty() {
            return;
        }
        let at = m.inner().ref_();
        m.state().update(|s| {
            let waiting = self.waiting.into_iter();
            let all = waiting.fold(s.postponed().clone(), |all, (l, r, sides)| {
                all.push(PostponedEntry::mk(at.clone(), l, r, sides))
            });
            s.with_postponed(all)
        });
    }
}

/// Each value that [`known_assignments`] decoded, given its metavariable in the engine (undone with the engine's own
/// assignments when the run backtracks).
fn assign_known(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    known: slean_meta_arena::error::Known,
) {
    use slean_meta_arena::ArenaCtx as _;
    let mctx = chk.ctx.mctx_mut();
    for (m, v) in known.exprs {
        mctx.assign_from_lean(m, v);
    }
    for (l, v) in known.levels {
        mctx.assign_level_from_lean(l, v);
    }
}

/// A closure's `Step`, its terms read in `mctx` with the engine's variables by their names.
fn decode_step(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    mctx: &lean_types::lean::metavar_context::MetavarContext,
    names: &FxHashMap<NameId, ExprId>,
    o: &Obj,
) -> Option<slean_meta_arena::simp::Step> {
    use lean_types::lean::meta::tactic::simp::types::{ResultApi as _, Step, StepView};
    use slean_meta_arena::simp::{Res, Step as NStep};
    let res =
        |chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, r: &SimpResult| -> Option<Res> {
            let expr = decode_term(chk, mctx, names, r.expr())?;
            let proof = match r.proof_q().get() {
                Some(p) => Some(decode_term(chk, mctx, names, p)?),
                None => None,
            };
            Some(Res {
                expr,
                proof,
                cache: r.cache(),
            })
        };
    Some(match <Step as Value>::cast_ref(o).view() {
        StepView::Visit { e: r } => NStep::Visit(res(chk, r)?),
        StepView::Done { r } => NStep::Done(res(chk, r)?),
        StepView::Continue { e_q } => match e_q.get() {
            None => NStep::Continue(None),
            Some(r) => NStep::Continue(Some(res(chk, r)?)),
        },
    })
}

/// A closure's `DStep` (`TransformStep`), likewise.
fn decode_dstep(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    mctx: &lean_types::lean::metavar_context::MetavarContext,
    names: &FxHashMap<NameId, ExprId>,
    o: &Obj,
) -> Option<slean_meta_arena::simp::DStep> {
    use lean_types::lean::meta::transform::{TransformStep, TransformStepView};
    use slean_meta_arena::simp::DStep;
    Some(match <TransformStep as Value>::cast_ref(o).view() {
        TransformStepView::Visit { e } => DStep::Visit(decode_term(chk, mctx, names, e)?),
        TransformStepView::Done { e } => DStep::Done(decode_term(chk, mctx, names, e)?),
        TransformStepView::Continue { e_q } => match e_q.get() {
            None => DStep::Continue(None),
            Some(e) => DStep::Continue(Some(decode_term(chk, mctx, names, e)?)),
        },
    })
}

/// `DStep.toStep`: the term without a proof.
fn dstep_to_step(s: slean_meta_arena::simp::DStep) -> slean_meta_arena::simp::Step {
    use slean_meta_arena::simp::{DStep, Res, Step};
    let of = |expr| Res {
        expr,
        proof: None,
        cache: true,
    };
    match s {
        DStep::Visit(e) => Step::Visit(of(e)),
        DStep::Done(e) => Step::Done(of(e)),
        DStep::Continue(e) => Step::Continue(e.map(of)),
    }
}

/// `x` instantiated in `mctx`, decoded by the lent decoder, the engine's variables (by their
/// names, `names`) given back, and the metavariables the closure made that it names declared to
/// the engine ([`import_mvars`]): `None` where it cannot be.
fn decode_term(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    mctx: &lean_types::lean::metavar_context::MetavarContext,
    names: &FxHashMap<NameId, ExprId>,
    x: &Expr,
) -> Option<ExprId> {
    let p = crate::meta::imports::instantiate_mvars_core(mctx.clone(), x.clone());
    let x = p.fst().clone();
    let id = with_locals(chk, names, &x);
    import_mvars(chk, mctx, names, id).then_some(id)
}

/// `x` decoded, a term of one of Lean's caches: it has the variables of the binders that the engine is under by their names.
pub(in crate::meta) fn under_binders(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    x: &Expr,
) -> ExprId {
    use lean_types::expr_data::ExprDataApi as _;
    use slean_meta_arena::simp_arith::ArithHost as _;
    if !x.has_fvar() || chk.ctx.arena.open_locals().is_empty() {
        return chk.ctx.dec.expr(&mut chk.st, x.as_obj());
    }
    let open = chk.ctx.arena.open_locals().to_vec();
    let open = open.into_iter().filter_map(|k| {
        let i = FVarId(k & !slean_meta_arena::LOCAL_FVAR);
        Some((MetaCtx::fvar_name(chk, i)?, chk.st.mk_fvar(i)))
    });
    let names = open.collect();
    with_locals(chk, &names, x)
}

/// `x` decoded, a free variable named in `names` decoded as that engine variable, and so one of a
/// binder the engine has left ([`left_binders`]).
fn with_locals(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    names: &FxHashMap<NameId, ExprId>,
    x: &Expr,
) -> ExprId {
    let left = left_binders(chk);
    if names.is_empty() && left.is_empty() {
        return chk.ctx.dec.expr(&mut chk.st, x.as_obj());
    }
    decode_with(chk, &|n| names.get(&n).or_else(|| left.get(&n)).copied(), x)
}

/// The variables of binders the engine has left, by name, where a goal that code of Lean's made under one waits for its
/// value (a delayed assignment names them): that code may give the goal one at a later term. A variable without a name
/// yet never was Lean's. (Two variables of one name would be one of Meta's: the later one is taken, not the one that a
/// table's order gives, spec 010 FR81.)
fn left_binders(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> FxHashMap<NameId, ExprId> {
    use slean_meta_arena::simp_arith::ArithHost as _;
    let assigns = chk.ctx.arena.delayed_assigns();
    let vars = assigns.flat_map(|da| da.fvars.iter().copied());
    // (a variable's number counts them)
    let numbered = |x| match chk.st.expr_view(x) {
        TExprView::FVar(i) => Some((i, x)),
        _ => None,
    };
    let mut vars: Vec<(FVarId, ExprId)> = vars.filter_map(numbered).collect();
    // order: a variable's number is its own
    vars.sort_unstable_by_key(|&(i, _)| i);
    vars.dedup();
    let mut left = FxHashMap::default();
    for (i, x) in vars {
        if i.0 & FOREIGN_FVAR == 0
            && let Some(n) = MetaCtx::fvar_name(chk, i)
        {
            left.insert(n, x);
        }
    }
    left
}

/// A universe metavariable of the engine's that is declared to Lean: with its depth and its number (`LevelMetavarDecl`).
type LevelExport = (lean_types::lean::level::LevelMVarId, Natural, Natural);

/// A metavariable the engine made, declared to Lean before a call hands it a term naming it
/// ([`exports_of`]).
struct Export {
    term: ExprId,
    /// Its number (`MetavarDecl.index`).
    index: Natural,
    id: lean_types::lean::expr::MVarId,
    user_name: Name,
    ty: Expr,
    depth: Natural,
    kind: lean_types::lean::metavar_context::MetavarKind,
    num_scope_args: Natural,
    lctx: lean_types::lean::local_context::LocalContext,
    insts: lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>,
    instance_typed: bool,
    /// The delayed assignment that `mkLambdaFVars` gave it where it stands for a goal that code of Lean's made under a
    /// binder ([`encode_delayed`]).
    delayed: Option<(Vec<Expr>, lean_types::lean::expr::MVarId)>,
}

/// The type `ty` of a metavariable that is declared to Lean with a call: as it stands, as in Lean's own run, where
/// `inferType ?a` is the `?α` it was made with, whatever that is by now. (`norm_num` writes a number otherwise there than
/// at the type `Nat`.) Or `filled` in, as the call's terms are.
fn type_told(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    ty: ExprId,
    filled: bool,
) -> ExprId {
    if filled {
        return slean_meta_arena::inst_shown(chk, ty);
    }
    ty
}

/// The metavariables of `e` and of `context` (what else the call hands over: the binders' types and values, `parent?`)
/// that the engine made, and those their types name, in the order the engine made them (each type names only earlier
/// ones), as Lean would have them had Meta's run made them ([`export`]). `None` where one that `e` names cannot be. One
/// that only `context` names and that cannot be is left out: the term is Lean's to work on all the same. (The universe
/// metavariables they name that Lean lacks are [`level_exports_of`].) One that nobody declared goes over as it stands, and
/// Lean's code meets it so in Lean's run, too: a tactic made it in a context that it threw away, or it's in the value of a
/// constant, as of a definition that has an error.
fn exports_of(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    locals: &mut Locals,
    e: ExprId,
    context: &[ExprId],
    filled: bool,
) -> Option<Vec<Export>> {
    use lean_types::lean::expr::ExprView as V;
    use slean_meta_arena::ArenaCtx as _;
    let mut found: Vec<(ExprId, slean_meta_arena::MVarDecl, ExprId, bool)> = Vec::new();
    for (handed, of_term) in [(&[e][..], true), (context, false)] {
        let mut todo = handed.to_vec();
        while let Some(x) = todo.pop() {
            let mut new = Vec::new();
            mvars_all(
                chk,
                x,
                |chk, m| {
                    if !chk.ctx.mvar_ids.iter().any(|(t, _)| *t == m) && !new.contains(&m) {
                        new.push(m);
                    }
                    true
                },
                |_, _| true,
            );
            for m in new {
                if found.iter().any(|(t, ..)| *t == m) {
                    continue;
                }
                // (The engine has the declaration of each that it ever made. Who has none is Lean's, or nobody's.)
                let Some(d) = chk.ctx.mctx().decl(m).cloned() else {
                    continue;
                };
                let ty = type_told(chk, d.ty, filled);
                todo.push(ty);
                found.push((m, d, ty, of_term));
            }
        }
    }
    if found.is_empty() {
        return Some(Vec::new());
    }
    // (Not by going through all: the engine makes some for each lemma that it tries, and calls for each condition of one.)
    let index = |m| chk.ctx.arena.made(m).map(|x| x.index.clone());
    let is_lost = |&(m, _, _, of_term): &(ExprId, _, _, bool)| of_term && index(m).is_none();
    if found.iter().any(is_lost) {
        return None;
    }
    found.retain(|&(m, ..)| index(m).is_some());
    // order: those of one number (a scope that ended put the count back) stay as the call's terms name them
    found.sort_by_key(|&(m, ..)| index(m));
    // The call's local context, by code: the question's, then the binders the engine is under.
    let base = chk.base_lctx();
    let open: Vec<u32> = chk
        .ctx
        .mctx()
        .open_locals()
        .iter()
        .copied()
        .filter(|c| c & slean_meta_arena::LOCAL_FVAR != 0)
        .collect();
    let mut fvars = Vec::with_capacity(base.len() + open.len());
    for &k in base.iter().chain(open.iter()) {
        let id = if k & slean_meta_arena::LOCAL_FVAR != 0 {
            let x = chk.st.mk_fvar(FVarId(k & !slean_meta_arena::LOCAL_FVAR));
            match encode(chk, x)?.view() {
                V::Fvar { fvar_id } => fvar_id.clone(),
                _ => return None,
            }
        } else {
            <lean_types::lean::expr::FVarId as Value>::cast_ref(
                chk.ctx.dec.fvar_objs.get(k as usize)?,
            )
            .clone()
        };
        fvars.push((k, id));
    }
    let mut out = Vec::with_capacity(found.len());
    for (m, d, ty, of_term) in found {
        match export(chk, locals, &fvars, m, d, ty) {
            Some(x) => out.push(x),
            None if of_term => return None,
            None => {}
        }
    }
    Some(out)
}

/// The metavariable `m`, declared `d`, its type `ty` ([`type_told`]): at its local context (the call's, `fvars`, less the
/// variables it lacks) and its depth (an outer theorem's is read-only to the call), its type encoded, its name the
/// engine's (Meta's generator's), and with its delayed assignment. `None` where it was made under a binder the call is no
/// longer under, or waits for a goal that Lean does not have.
fn export(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    locals: &mut Locals,
    fvars: &[(u32, lean_types::lean::expr::FVarId)],
    m: ExprId,
    d: slean_meta_arena::MVarDecl,
    ty: ExprId,
) -> Option<Export> {
    use lean_types::lean::expr::ExprView as V;
    use lean_types::lean::meta::basic::ContextApi as _;
    use lean_types::lean::metavar_context::{LocalInstanceApi as _, MetavarKind as K};
    use slean_meta_arena::ArenaCtx as _;
    if !d.lctx.iter().all(|k| fvars.iter().any(|(c, _)| c == k)) {
        return None;
    }
    let delayed = match chk.ctx.mctx().delayed(m).cloned() {
        None => None,
        Some(da) => {
            let known = chk.ctx.mvar_ids.iter().any(|(t, _)| *t == da.pending);
            let da = known.then(|| encode_delayed(chk, &da, |x| encode(chk, x)));
            Some(da?.ok()?)
        }
    };
    let mut lctx = locals.meta_ctx.lctx().clone();
    for (k, id) in fvars {
        if !d.lctx.contains(k) {
            lctx = crate::data::vocab::local_context::erase(lctx, id);
        }
    }
    let insts = locals
        .meta_ctx
        .local_instances()
        .iter()
        .filter(|li| match li.fvar().view() {
            V::Fvar { fvar_id } => crate::data::vocab::local_context::contains(&lctx, fvar_id),
            _ => true,
        })
        .cloned()
        .collect();
    let ty = encode(chk, ty)?;
    let TExprView::MVar(n) = chk.st.expr_view(m) else {
        return None;
    };
    Some(Export {
        term: m,
        index: chk.ctx.arena.made(m)?.index.clone(),
        id: lean_types::lean::expr::MVarId::mk(chk.ctx.name_obj(&chk.st, n)),
        user_name: chk.ctx.name_obj(&chk.st, d.user_name),
        ty,
        depth: d.depth.clone(),
        kind: match d.kind {
            slean_meta_arena::MVarKind::Natural => K::Natural,
            slean_meta_arena::MVarKind::Synthetic => K::Synthetic,
            slean_meta_arena::MVarKind::SyntheticOpaque => K::SyntheticOpaque,
        },
        num_scope_args: d.num_scope_args.clone(),
        lctx,
        insts,
        instance_typed: d.instance_typed,
        delayed,
    })
}

/// Meta's metavariable context at the depths `depths` (`depth`, `levelAssignDepth`): the depths
/// it was at.
fn set_mctx_depths(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    depths: (lean_obj::Nat, lean_obj::Nat),
) -> (lean_obj::Nat, lean_obj::Nat) {
    use crate::meta::basic::MetaOps as _;
    use crate::simp::runtime::SimpOps as _;
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    let mut was = depths.clone();
    sm.meta_m().modify_mctx(|mctx| {
        was = (mctx.depth().clone(), mctx.level_assign_depth().clone());
        if was == depths {
            return mctx;
        }
        mctx.with_depth(depths.0).with_level_assign_depth(depths.1)
    });
    was
}

/// The universe metavariables the engine made that the term `e`, `context` (what else the call hands over) and the types
/// of `exports` name and Lean lacks, in the order the engine made them, to be declared to Lean with the call
/// (`addLevelMVarDecl`), as Meta's run would have made them in Lean's context, each with its depth;
/// Lean's from then on (a later call finds them declared). Any other goes over as it stands, as in [`exports_of`]: one that
/// nobody declared, one that Lean had and has no more, and one of a `withNewMCtxDepth` of the engine's that is over, whose
/// metavariables Lean's run has forgotten, too.
fn level_exports_of(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    lean: &lean_types::lean::metavar_context::MetavarContext,
    e: ExprId,
    context: &[ExprId],
    exports: &[Export],
    filled: bool,
) -> Vec<LevelExport> {
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    use slean_meta_arena::ArenaCtx as _;
    let mut terms = vec![e];
    terms.extend(context);
    for x in exports {
        let ty = chk.ctx.mctx().decl(x.term).expect("an export's own").ty;
        terms.push(type_told(chk, ty, filled));
    }
    let mut lacking: FxHashSet<NameId> = FxHashSet::default();
    for t in terms {
        mvars_all(
            chk,
            t,
            |_, _| true,
            |chk, n| {
                let id = lean_types::lean::level::LevelMVarId::mk(chk.ctx.name_obj(&chk.st, n));
                if lean.l_decls().find(&id).is_none() {
                    lacking.insert(n);
                }
                true
            },
        );
    }
    if lacking.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(lacking.len());
    for d in chk.ctx.mctx().created_lmvars() {
        let TLevelView::MVar(n) = chk.st.level_view(d.level) else {
            continue;
        };
        if lacking.remove(&n) {
            let id = lean_types::lean::level::LevelMVarId::mk(chk.ctx.name_obj(&chk.st, n));
            let mut made = chk.ctx.arena.created_level_indices().iter().rev();
            let (_, index) = made.find(|(l, _)| *l == d.level).expect("a number");
            let depth = d.depth.clone().expect("a depth of the engine's own");
            out.push((id, depth, index.clone()));
        }
    }
    out
}

/// `levels` and `exports` declared in Meta's metavariable context (`addLevelMVarDecl`, then
/// `addExprMVarDecl`, `assignDelayedMVar` and `markAsInstanceTyped`), each at its depth.
fn declare(sm: &mut crate::simp::runtime::SimpM<'_>, levels: &[LevelExport], exports: &[Export]) {
    use crate::meta::basic::MetaOps as _;
    use crate::simp::runtime::SimpOps as _;
    use lean_types::lean::metavar_context::{MetavarContext, MetavarContextApi as _};
    let at_depth =
        |mctx: MetavarContext, depth: &Natural, add: &dyn Fn(MetavarContext) -> MetavarContext| {
            let here = mctx.depth().clone();
            add(mctx.with_depth(depth.into())).with_depth(here)
        };
    let numbers = super::counters(&sm.meta_m().mctx());
    for (id, depth, index) in levels {
        sm.meta_m().modify_mctx(|mctx| {
            at_depth(mctx, depth, &|mctx| {
                let mctx = mctx.with_lmvar_counter(index.into());
                crate::data::vocab::metavar_context::add_level_mvar_decl(mctx, id.clone())
            })
        });
    }
    for x in exports {
        sm.meta_m().modify_mctx(|mctx| {
            let mctx = at_depth(mctx, &x.depth, &|mctx| {
                crate::data::vocab::metavar_context::add_expr_mvar_decl(
                    mctx.with_mvar_counter((&x.index).into()),
                    x.id.clone(),
                    x.user_name.clone(),
                    x.lctx.clone(),
                    x.insts.clone(),
                    x.ty.clone(),
                    x.kind,
                    (&x.num_scope_args).into(),
                )
            });
            let mctx = match &x.delayed {
                None => mctx,
                Some((fvars, pending)) => {
                    assign_delayed(mctx, x.id.clone(), fvars.clone(), pending.clone())
                }
            };
            if !x.instance_typed {
                return mctx;
            }
            lean_types::lean::metavar_context::MetavarContext::from_obj(
                crate::data::vocab::metavar_context::generic::lambdas::mark_instance_typed_lam_0(
                    Obj::boxed(0),
                    Obj::boxed(0),
                    x.id.clone().into_obj(),
                    mctx.into_obj(),
                ),
            )
        });
    }
    sm.meta_m()
        .modify_mctx(|mctx| super::counted_to(mctx, numbers));
}

/// The metavariables `exports` declared to Lean taken as Lean's from now on (the engine never
/// declares them again); `false` where one cannot be (a delayed assignment the closure made), and the
/// answer is refused.
fn take_exports(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    mctx: &lean_types::lean::metavar_context::MetavarContext,
    exports: &[Export],
) -> bool {
    let delayed = |x: &Export| crate::meta::meta_basic::mctx_delayed_assignment(mctx, &x.id);
    if (exports.iter()).any(|x| x.delayed.is_none() && delayed(x).is_some()) {
        return false;
    }
    let ids = exports.iter().map(|x| (x.term, x.id.clone()));
    chk.ctx.mvar_ids.extend(ids);
    true
}

/// Whether the engine made `m`, a metavariable or the sort of a universe one, and has it still.
pub(super) fn is_made(chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>, m: ExprId) -> bool {
    match chk.st.expr_view(m) {
        TExprView::Sort(l) => chk.ctx.arena.is_level_made(l),
        _ => chk.ctx.arena.is_made(m),
    }
}

/// Whether `e` names a metavariable of the engine's that Lean hasn't.
pub(super) fn names_made(chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>, e: ExprId) -> bool {
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    let re = chk.ctx.simp.as_ref().and_then(|s| s.reentry.as_ref());
    let lean = re.map(|re| re.meta_st.get().mctx().clone());
    let lean_has = |id| {
        lean.as_ref()
            .is_some_and(|m| m.l_decls().find(&id).is_some())
    };
    !mvars_all(
        chk,
        e,
        |chk, m| !is_made(chk, m) || chk.ctx.mvar_ids.iter().any(|(t, _)| *t == m),
        |chk, n| {
            let id = lean_types::lean::level::LevelMVarId::mk(chk.ctx.name_obj(&chk.st, n));
            let is_n = |d: &slean_meta_arena::LMVarDecl| matches!(chk.st.level_view(d.level), TLevelView::MVar(x) if x == n);
            lean_has(id) || !chk.ctx.arena.created_lmvars().any(is_n)
        },
    )
}

/// Whether `ok` holds of each metavariable of `e`, and `ok_level` of each universe metavariable
/// (by name) of its sorts and constants' levels.
fn mvars_all(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    ok: impl FnMut(&slean_meta_arena::Checker<'_, MetaCtx<'_>>, ExprId) -> bool,
    ok_level: impl FnMut(&slean_meta_arena::Checker<'_, MetaCtx<'_>>, NameId) -> bool,
) -> bool {
    mvars_all_but(chk, e, &Default::default(), ok, ok_level)
}

/// The same of what isn't in one of `known`.
fn mvars_all_but(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    known: &slean_base::hash::table::FxHashSet<ExprId>,
    mut ok: impl FnMut(&slean_meta_arena::Checker<'_, MetaCtx<'_>>, ExprId) -> bool,
    mut ok_level: impl FnMut(&slean_meta_arena::Checker<'_, MetaCtx<'_>>, NameId) -> bool,
) -> bool {
    let mut seen = FxHashSet::default();
    let mut walk: Walk = Walk::new(e);
    while let Some(x) = walk.next(&chk.st, |x, n| n.has_mvar() && !known.contains(&x)) {
        match chk.st.expr_view(x) {
            slean_term::ExprView::MVar(_) => {
                if !ok(chk, x) {
                    return false;
                }
            }
            slean_term::ExprView::Sort(l) => {
                if !levels_all(chk, l, &mut seen, &mut ok_level) {
                    return false;
                }
            }
            slean_term::ExprView::Const(_, us) => {
                let us = chk.st.levels(us).to_vec();
                let mut all = |l| levels_all(chk, l, &mut seen, &mut ok_level);
                if !us.into_iter().all(&mut all) {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

/// Whether `ok` holds of each universe metavariable (by name) of `l`. In a part that's in `seen` it held of each: a level can have one several
/// times, and that one another, and so on.
fn levels_all(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    l: slean_term::LevelId,
    seen: &mut FxHashSet<slean_term::LevelId>,
    ok: &mut impl FnMut(&slean_meta_arena::Checker<'_, MetaCtx<'_>>, NameId) -> bool,
) -> bool {
    match chk.st.level_view(l) {
        TLevelView::Zero | TLevelView::Param(_) => true,
        TLevelView::Succ(a) => levels_all(chk, a, seen, ok),
        TLevelView::Max(a, b) | TLevelView::IMax(a, b) => {
            !seen.insert(l) || levels_all(chk, a, seen, ok) && levels_all(chk, b, seen, ok)
        }
        TLevelView::MVar(n) => ok(chk, n),
    }
}

/// Whether each metavariable of `e` (decoded from a closure's answer) is one the engine knows,
/// once those the closure made are declared to it as Lean's: Meta's simp takes the closure's
/// answer whatever metavariables it names (a `conv` pattern's goals), and they are in Lean's
/// context already (the closure made them there), with a delayed assignment the closure made
/// ([`import_mvar`]). Their types are imported likewise. `false` where one cannot be: one (not
/// synthetic opaque) at a local context with a variable the closure opened, or whose declaration
/// does not decode. One that Lean doesn't declare is taken as it stands, as Meta's simp takes it:
/// who asks for its type is told that it's unknown.
fn import_mvars(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    mctx: &lean_types::lean::metavar_context::MetavarContext,
    names: &FxHashMap<NameId, ExprId>,
    e: ExprId,
) -> bool {
    use lean_types::lean::metavar_context::{LevelMetavarDeclApi as _, MetavarContextApi as _};
    use slean_meta_arena::ArenaCtx as _;
    let mut todo = vec![e];
    while let Some(x) = todo.pop() {
        let mut new = Vec::new();
        let mut new_levels = Vec::new();
        let known = mvars_all(
            chk,
            x,
            |chk, m| {
                if chk.ctx.mctx().decl(m).is_none() {
                    new.push(m);
                }
                true
            },
            |_, n| {
                new_levels.push(n);
                true
            },
        );
        if !known {
            return false;
        }
        // A universe metavariable the closure made: declared to the engine as Lean's, at its
        // depth in Lean's context.
        for n in new_levels {
            let level = chk.st.mk_level_mvar(n);
            if chk.ctx.mctx().all_lmvars().iter().any(|d| d.level == level) {
                continue;
            }
            let id = lean_types::lean::level::LevelMVarId::mk(chk.ctx.name_obj(&chk.st, n));
            let Some(depth) = mctx.l_decls().find(&id).map(|d| Natural::from(d.depth())) else {
                continue;
            };
            chk.ctx.arena.add_level_decl(
                slean_meta_arena::LMVarDecl {
                    level,
                    depth: Some(depth),
                },
                None,
            );
        }
        for m in new {
            if chk.ctx.mctx().decl(m).is_some() {
                continue;
            }
            if is_nobodys(chk, mctx, m) {
                continue;
            }
            let Some(ty) = import_mvar(chk, mctx, names, m) else {
                return false;
            };
            todo.push(ty);
        }
    }
    true
}

/// Whether `mctx` doesn't declare the metavariable `m`, which a term of Lean's names.
fn is_nobodys(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    mctx: &lean_types::lean::metavar_context::MetavarContext,
    m: ExprId,
) -> bool {
    let TExprView::MVar(n) = chk.st.expr_view(m) else {
        return false;
    };
    let id = lean_types::lean::expr::MVarId::mk(chk.ctx.name_obj(&chk.st, n));
    crate::meta::meta_basic::mctx_find_decl(mctx, &id).is_none()
}

/// The local context `lctx`, with the local instances `insts`, of a metavariable a closure made
/// under the engine's binders: the question's variables (a prefix of its context) and the binders'
/// (named in `names`, as [`Locals::of`] named them); `None` where it has a variable the closure
/// opened.
fn binder_lctx(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    names: &FxHashMap<NameId, ExprId>,
    lctx: &lean_types::lean::local_context::LocalContext,
    insts: &lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>,
) -> Option<slean_meta_arena::Lctx> {
    use lean_types::lean::expr::FVarIdApi as _;
    use lean_types::lean::metavar_context::LocalInstanceApi as _;
    let question = chk.ctx.own_lctx(&mut chk.st);
    let mut base: FxHashMap<NameId, u32> = FxHashMap::default();
    for &k in question.iter() {
        let o = chk.ctx.dec.fvar_objs.get(k as usize)?.clone();
        let n = <lean_types::lean::expr::FVarId as Value>::cast_ref(&o)
            .name()
            .clone();
        base.insert(chk.ctx.name_id(&mut chk.st, &n), k);
    }
    let mut own = Vec::new();
    for id in crate::data::vocab::local_context::get_fvar_ids(lctx).iter() {
        let n = chk.ctx.name_id(&mut chk.st, id.name());
        match names.get(&n) {
            Some(&x) => {
                let TExprView::FVar(FVarId(i)) = chk.st.expr_view(x) else {
                    return None;
                };
                own.push((n, i | slean_meta_arena::LOCAL_FVAR));
            }
            None => drop(base.remove(&n)?),
        }
    }
    let mut own_insts = Vec::new();
    for li in insts.iter() {
        let lean_types::lean::expr::ExprView::Fvar { fvar_id } = li.fvar().view() else {
            return None;
        };
        let n = chk.ctx.name_id(&mut chk.st, fvar_id.name());
        if let Some(&(_, k)) = own.iter().find(|(o, _)| *o == n) {
            own_insts.push((chk.ctx.name_id(&mut chk.st, li.class_name()), k));
        }
    }
    let erased: Vec<u32> = base.into_values().collect();
    let own: Vec<u32> = own.into_iter().map(|(_, k)| k).collect();
    let question = match erased.is_empty() {
        true => question,
        false => question.without(&erased),
    };
    Some(question.extended(&own, &own_insts))
}

/// The metavariable `m`, made by a closure, declared to the engine from its declaration in
/// `mctx` (a metavariable of Lean's, as the question's are: the engine may assign it, and never
/// declares it again); its type, or `None` where it cannot be (see [`import_mvars`]). Made under
/// the engine's binders (`names`), its local context names their variables: the engine's
/// `mkLambdaFVars` then reverts them as Meta's `elimMVarDeps` would.
fn import_mvar(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    mctx: &lean_types::lean::metavar_context::MetavarContext,
    names: &FxHashMap<NameId, ExprId>,
    m: ExprId,
) -> Option<ExprId> {
    use lean_types::lean::metavar_context::{MetavarContextApi as _, MetavarDeclApi as _};
    let slean_term::ExprView::MVar(n) = chk.st.expr_view(m) else {
        return None;
    };
    let id = chk.ctx.dec.mvar_ids.get(&n)?.clone();
    // A delayed assignment the closure made (`mkLambdaFVars` over a metavariable whose context
    // has the variables, as `abstractMVars` and a telescope leave them): kept as Lean keeps it.
    // Its variables and pending metavariable are decoded as the question's are (a variable the
    // closure opened is a foreign one); the pending metavariable is not declared to the engine,
    // so nothing the engine does assigns it, and `?d args` stays as it is until Lean's code does.
    let delayed = match crate::meta::meta_basic::mctx_delayed_assignment(mctx, &id) {
        None => None,
        Some(da) => {
            use lean_types::lean::metavar_context::DelayedMetavarAssignmentApi as _;
            let mut fvars = Vec::with_capacity(da.fvars().len());
            for fv in da.fvars().iter() {
                fvars.push(with_locals(chk, names, fv));
            }
            let pending = Expr::mvar(da.mvar_id_pending().clone());
            let pending = with_locals(chk, names, &pending);
            Some(slean_meta_arena::DelayedAssign { fvars, pending })
        }
    };
    let d = crate::meta::meta_basic::mctx_find_decl(mctx, &id)?;
    let lctx = if names.is_empty() {
        let lctx = chk.ctx.lctx_of(&mut chk.st, d.lctx(), d.local_instances());
        // Its local context is the question's (or a prefix of it); or, for a synthetic opaque
        // metavariable, which the engine never assigns (a delayed assignment's pending one), one
        // with variables the closure opened.
        let base = chk.base_lctx();
        if d.kind() as u8 != 2 && !lctx.iter().all(|k| base.contains(k)) {
            return None;
        }
        lctx
    } else {
        binder_lctx(chk, names, d.lctx(), d.local_instances())?
    };
    let user_name = chk.ctx.name_id(&mut chk.st, d.user_name());
    let p = crate::meta::imports::instantiate_mvars_core(mctx.clone(), d.r#type().clone());
    let ty = with_locals(chk, names, p.fst());
    chk.ctx.arena.add_decl(
        slean_meta_arena::MVarDecl {
            term: m,
            ty,
            lctx,
            kind: match d.kind() as u8 {
                0 => slean_meta_arena::MVarKind::Natural,
                1 => slean_meta_arena::MVarKind::Synthetic,
                _ => slean_meta_arena::MVarKind::SyntheticOpaque,
            },
            depth: d.depth().into(),
            num_scope_args: d.num_scope_args().into(),
            instance_typed: mctx.instance_typed_m_vars().contains(&id),
            user_name,
        },
        None,
    );
    if let Some(d) = delayed {
        chk.ctx.arena.add_delayed(m, d);
    }
    chk.ctx.mvar_ids.push((m, id));
    Some(ty)
}
