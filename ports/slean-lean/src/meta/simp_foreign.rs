//! Lean closures the native `simp` engine hands terms to (spec 027 FR27; Stage 5's thin Obj
//! edge): a simproc the engine does not implement runs as Lean's, in the `SimpM` the native call
//! answers for, its effects landing in Lean's state.

use super::*;
use lean_obj::monad::{Io, Layer, LeanRef, MonadHandle as _, ReaderLayer};
use lean_types::lean::core_m::State as CoreState;
use lean_types::lean::meta::basic::State as MetaState;
use lean_types::lean::meta::tactic::simp::types::State as SimpState;

thread_local! {
    /// How many closures the engine is running: their resolutions are Lean's ([`realize_here`]).
    static IN_CLOSURE: Cell<u32> = const { Cell::new(0) };
    /// The `congr_simp` theorems whose reserved name action ran for the native simp's top-level
    /// call, made or not (`mkCongrSimpForConst?` is `none` where it threw or made nothing),
    /// forgotten when the next top-level call starts ([`forget_congr_realized`]).
    static CONGR_REALIZED: std::cell::RefCell<Vec<Name>> = const { std::cell::RefCell::new(Vec::new()) };
    /// The equation theorems of what was realized for the call ([`Realize::Eqns`],
    /// [`Realize::MatchEqns`]), forgotten when the next top-level call starts ([`forget_eqns`]).
    static EQNS: std::cell::RefCell<Vec<(Realize, Option<Eqns>)>> =
        const { std::cell::RefCell::new(Vec::new()) };
    /// The exception a closure the run called threw, which unwinds the engine
    /// (`slean_meta_arena::lean_exception`) to the run's caller, who throws it ([`take_thrown`]),
    /// unless a `try … catch` of Lean's simp catches it ([`forget_thrown`]).
    static THROWN: std::cell::RefCell<Option<lean_types::lean::exception::Exception>> =
        const { std::cell::RefCell::new(None) };
}

/// Equation theorems, each with `isRflTheorem` and `isBackwardRflTheorem`.
pub(super) type Eqns = Vec<(Name, bool, bool)>;

/// The equation theorems realizing `r` found ([`EQNS`]): `None` where it has not been yet for this
/// call.
pub(super) fn eqns_of(r: &Realize) -> Option<Option<Eqns>> {
    EQNS.with(|k| {
        let k = k.borrow();
        let of = k.iter().rev().find(|(of, _)| of == r);
        of.map(|(_, eqns)| eqns.clone())
    })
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

/// Whether the reserved name action of `thm` (a `congr_simp` theorem) ran for this top-level
/// call ([`CONGR_REALIZED`]).
pub(super) fn congr_realized(thm: &Name) -> bool {
    CONGR_REALIZED.with(|c| c.borrow().iter().any(|n| n == thm))
}

/// Forgets [`CONGR_REALIZED`]: a top-level call starts.
pub(super) fn forget_congr_realized() {
    CONGR_REALIZED.with(|c| c.borrow_mut().clear());
}

/// The exception a closure the run called threw ([`THROWN`]), taken: the run's caller throws it.
pub(super) fn take_thrown() -> Option<lean_types::lean::exception::Exception> {
    THROWN.with(|t| t.borrow_mut().take())
}

/// Forgets the exception a closure threw: a `try … catch` of Lean's simp caught it, or (spec 044 FR3)
/// a top-level call starts, where an earlier one's caller did not take it: a call that unwound
/// between the two (a panic, in an unwinding build), whose exception this thread's next call,
/// another session's included, would have thrown as its own.
pub(super) fn forget_thrown() {
    THROWN.with(|t| *t.borrow_mut() = None);
}

/// The Lean exception `what` Lean's simp throws where the engine is, at the call's syntax
/// (`getRef`), kept as a closure's is ([`THROWN`]): `slean_meta_arena::lean_exception`'s error.
pub(super) fn throw(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    what: slean_meta_arena::simp::SimpThrow,
) -> Box<slean_kernel::KernelError> {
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
            lean_types::lean::exception::Exception::error(
                r,
                crate::core::rt::message::of_text(
                    "`simp` failed: maximum number of steps exceeded",
                ),
            ),
            false,
        ),
    };
    THROWN.with(|t| *t.borrow_mut() = Some(ex));
    slean_meta_arena::lean_exception(runtime)
}

/// Keeps `ex`, an exception of Lean's code the engine ran (a custom `canUnfold` predicate's), for
/// the run's caller to throw ([`take_thrown`]).
pub(super) fn keep_thrown(ex: lean_types::lean::exception::Exception) {
    THROWN.with(|t| *t.borrow_mut() = Some(ex));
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
    /// `withDefault <| getEqnsFor? n`'s equation theorems (`sevalGround`), kept for the run
    /// ([`eqns_of`]).
    Eqns(Name),
}

/// Realizes `r` in `sm`, as Lean's call does at the point where the engine met it: an exception
/// passes on, but `mkCongrSimpForConst?`'s (caught: the theorem is then `none`).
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
                    )
                    .map(drop)
                },
                |_, _| Ok(()),
            )?;
            CONGR_REALIZED.with(|c| c.borrow_mut().push(thm.clone()));
        }
        Realize::MatchEqns(matcher) => {
            use lean_types::lean::meta::r#match::match_eqs_ext::MatchEqnsApi as _;
            let found = crate::meta_match::match_::match_eqs::get_equations_for_impl(m, matcher)?;
            let eqns = with_rfl(m, found.eqn_names().iter().cloned())?;
            EQNS.with(|k| k.borrow_mut().push((r.clone(), Some(eqns))));
        }
        Realize::Eqns(n) => {
            let eqns = m.with_transparency(crate::meta::basic::TransparencyMode::Default, |m| {
                crate::meta::eqns::get_eqns_for_q(m, n)
            })?;
            let eqns = eqns.map(|eqns| with_rfl(m, eqns)).transpose()?;
            EQNS.with(|k| k.borrow_mut().push((r.clone(), eqns)));
        }
    }
    Ok(())
}

/// Unwinds the engine for `ex`, which code of Lean's threw: it is kept for the run's caller to throw
/// ([`THROWN`]). A runtime exception (`maxRecDepth`, `maxHeartbeats`) and an interrupt pass the
/// engine's own `catch` points, as they pass Lean's.
fn unwind<T>(ex: lean_types::lean::exception::Exception) -> slean_kernel::R<T> {
    use lean_obj::except::LeanException as _;
    let passes = ex.is_runtime() || crate::env::exception::is_interrupt(&ex);
    THROWN.with(|t| *t.borrow_mut() = Some(ex));
    Err(slean_meta_arena::lean_exception(passes))
}

/// `f`, code of Lean's, run where the engine is, in `re`'s `SimpM` at the contexts `meta_ctx` and
/// `simp_ctx`, its names after the engine's: its answer or its exception, and the journal of what it
/// wrote (the tasks it spawned are watched: a task's writes cannot be put back).
fn in_lean<T>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    re: &Reentry,
    meta_ctx: &lean_types::lean::meta::basic::Context,
    simp_ctx: &SimpContext,
    f: impl FnOnce(
        &mut crate::simp::runtime::SimpM<'_>,
    ) -> Result<T, lean_types::lean::exception::Exception>,
) -> (
    slean_rt::refs::Journal,
    Result<T, lean_types::lean::exception::Exception>,
) {
    MCtxScope::note(chk, re);
    let depth = chk.rec_depth;
    // It finds in Meta's caches what Lean's run would have filed there by now.
    let mut tiers = chk.ctx.meta_tiers.as_mut();
    let mut lean = chk.ctx.synth_seed.as_mut().and_then(|s| s.lean.as_mut());
    let filed = re.run(&re.meta_ctx, &re.simp_ctx, depth, |sm| {
        use crate::simp::runtime::SimpOps as _;
        if let Some(t) = &mut tiers {
            t.file(sm.meta_m());
        }
        lean.as_mut().map_or(Ok(()), |l| l.file(sm.meta_m()))
    });
    let journal = slean_rt::refs::journal_begin();
    re.advance_ngen(chk.ctx.arena.ngen.idx);
    // Its Meta questions start sessions of their own, `Meta.check` and the elaborator the ported
    // code (`DEPTH`). spec 044 FR3: both counts are lowered when it returns or unwinds; left raised,
    // they made every later call on the thread, another session's included, take that path.
    let _running = (
        slean_base::scoped::raise(&IN_CLOSURE),
        slean_base::scoped::raise(&DEPTH),
    );
    let out = filed.and_then(|()| re.run(meta_ctx, simp_ctx, depth, f));
    (journal, out)
}

/// Lean's side of a `withNewMCtxDepth` the engine is under (`slean_meta_arena`'s
/// `with_new_mctx_depth`), once code of Lean's ran in it: the metavariable context and postponed
/// constraints that code found, which the scope's end puts back in Lean's state, as `finally` does.
pub(super) struct MCtxScope {
    mctx: lean_types::lean::metavar_context::MetavarContext,
    postponed: lean_types::lean::data::persistent_array::PersistentArray<
        lean_types::lean::meta::basic::PostponedEntry,
    >,
    /// How many of [`MetaCtx::mvar_ids`] Lean had then.
    known: usize,
}

impl MCtxScope {
    /// Before code of Lean's runs: Lean's state noted for the scopes the engine is under that ran
    /// none yet, and the postponed constraints emptied, as `withNewMCtxDepth` does where it starts.
    fn note(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, re: &Reentry) {
        use lean_types::lean::meta::basic::StateApi as _;
        let known = chk.ctx.mvar_ids.len();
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
    /// is next handed one.
    pub(super) fn leave(ctx: &mut MetaCtx<'_>) {
        use lean_types::lean::meta::basic::StateApi as _;
        let Some(s) = ctx.simp.as_mut() else { return };
        let (Some(scope), Some(re)) = (s.mctx_scopes.pop().flatten(), &s.reentry) else {
            return;
        };
        re.meta_st
            .modify(|st| st.with_mctx(scope.mctx).with_postponed(scope.postponed));
        let since = ctx.mvar_ids.split_off(scope.known);
        let made = ctx.arena.created_mvar_indices();
        ctx.mvar_ids.extend(
            since
                .into_iter()
                .filter(|(m, _)| !made.iter().any(|(t, _, _)| t == m)),
        );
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
    if let Some(t) = &mut chk.ctx.meta_tiers {
        t.take_up(&st);
    }
    if let Some(l) = chk.ctx.synth_seed.as_mut().and_then(|s| s.lean.as_mut()) {
        l.take_up(&st);
    }
}

/// `r` realized by Lean where the engine met it, as Lean's call does: what the run made before it
/// stays, so constants are made in Lean's order.
pub(super) fn realize_here(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    r: &Realize,
) -> slean_kernel::R<()> {
    let Some(re) = seed(chk).reentry.clone() else {
        return slean_meta_arena::decline("simp: a constant to realize outside a call");
    };
    let (journal, out) = in_lean(chk, &re, &re.meta_ctx, &re.simp_ctx, |sm| realize(sm, r));
    journal.commit();
    after_lean(chk, &re);
    out.or_else(unwind)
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
        chk.ctx.lookup.replace(quiet);
        let other = super::super::enter_env(chk, env.clone());
        if let Some(s) = chk.ctx.synth_seed.as_mut() {
            s.set_env(env, other);
        }
    }
}

thread_local! {
    /// Per closure call running ([`call_with`], innermost last): the `Simp.State` reference the
    /// closure runs in, and the cache entries the native calls answered in that state added (a
    /// step of the methods, `Simp.simp` from Lean's code): the engine shares that state with the
    /// closure, so it takes them in after it.
    static NESTED_CACHE: std::cell::RefCell<Vec<(usize, Vec<(Expr, SimpResult)>)>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// A native call answered in `sm` added `entries` to its `Simp.State`: kept for the native run
/// whose closure runs in that state ([`NESTED_CACHE`]).
pub(super) fn note_nested_cache(
    sm: &crate::simp::runtime::SimpM<'_>,
    entries: &[(Expr, SimpResult)],
) {
    let st = sm.inner().state_ref().as_obj().addr();
    NESTED_CACHE.with(|n| {
        if let Some((at, kept)) = n.borrow_mut().last_mut()
            && *at == st
        {
            kept.extend_from_slice(entries);
        }
    });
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
        depth: u32,
        f: impl FnOnce(&mut crate::simp::runtime::SimpM<'_>) -> R,
    ) -> R {
        use lean_types::lean::core_m::ContextApi as _;
        let depth = lean_obj::Nat::small(depth as usize);
        let core_ctx = crate::core::rt::core_m::copy_of(&self.core_ctx).with_curr_rec_depth(depth);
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
    fn ngen(&self) -> u64 {
        use lean_types::init::meta_types::NameGeneratorApi as _;
        use lean_types::lean::core_m::StateApi as _;
        self.core_st.get().ngen().idx().to_u64().unwrap_or(u64::MAX)
    }

    /// The name generator past `idx` (the names the engine took).
    /// `mkFreshBinderNameForTactic`'s `mkFreshUserName` (`withFreshMacroScope`) under
    /// `tactic.hygienic` (default `true`): Core's next macro scope taken.
    fn take_macro_scope(&self) {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
        let name = lean_types::init::prelude::Name::str(
            lean_types::init::prelude::Name::str(
                lean_types::init::prelude::Name::anonymous(),
                lean_obj::LString::new("tactic"),
            ),
            lean_obj::LString::new("hygienic"),
        );
        let opts = self.core_ctx.to_cold().options().clone();
        if crate::data::data::options::get_bool(&opts, &name, true) {
            self.core_st.modify(|s| {
                let n = s.next_macro_scope().add(&lean_obj::Nat::small(1));
                s.with_next_macro_scope(n)
            });
        }
    }

    fn advance_ngen(&self, idx: u64) {
        use lean_types::init::meta_types::NameGeneratorApi as _;
        use lean_types::lean::core_m::StateApi as _;
        if idx > self.ngen() {
            self.core_st.modify(|s| {
                let g = s.ngen().clone().with_idx(lean_obj::Nat::from_u64(idx));
                s.with_ngen(g)
            });
        }
    }
}

/// `intro1`'s fresh binder name in the run's context ([`Reentry::take_macro_scope`]).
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
) -> slean_kernel::R<Option<slean_meta_arena::simp::Step>> {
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
) -> slean_kernel::R<Option<Option<ExprId>>> {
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
) -> slean_kernel::R<Option<ExprId>> {
    let run = |sm: &mut crate::simp::runtime::SimpM<'_>, eo: Expr| {
        use crate::simp::runtime::SimpOps as _;
        crate::meta::binder_name_hint::resolve_binder_name_hint(sm.meta_m().inner_mut(), &eo)
            .map(|x| x.into_obj())
    };
    call_with(chk, e, None, run, |chk, mctx, names, o| {
        decode_term(chk, mctx, names, <Expr as Value>::cast_ref(o))
    })
}

/// `dischargeUsingAssumption? e`, then `dischargeEqnThmHypothesis? e`, run by Lean on an equation
/// theorem's hypothesis `e` in the context `ctx`, by [`call_with`]: `Some(proof)`, or `None` where
/// neither discharges it.
pub(super) fn discharge_eqn_thm_hypothesis(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    ctx: slean_meta_arena::simp::CallCtx,
) -> slean_kernel::R<Option<Option<ExprId>>> {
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

/// `trySynthInstance ty` run by Lean on `ty`, by [`call_with`]: `Some(val)` for `.some val`, `None`
/// for `.none` and `.undef` (simp's `synthesizeInstance` fails on both). Meta's search answers
/// where the native one declines (a trace option, a `synthInstance.maxHeartbeats` of its own).
pub(super) fn synth_instance(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    ty: ExprId,
) -> slean_kernel::R<Option<Option<ExprId>>> {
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
) -> slean_kernel::R<Option<slean_meta_arena::simp::Step>> {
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
) -> slean_kernel::R<Option<slean_meta_arena::simp::DStep>> {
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

/// The cache of the `Simp.State` Lean's code the run calls runs in, where the run has one.
pub(super) fn lean_cache(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> Option<Obj> {
    use lean_types::lean::meta::tactic::simp::types::StateApi as _;
    let re = seed(chk).reentry.as_ref()?;
    Some(re.simp_st.get().cache().clone())
}

/// Puts back `cache` ([`lean_cache`]).
pub(super) fn set_lean_cache(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, cache: Obj) {
    use lean_types::lean::meta::tactic::simp::types::StateApi as _;
    if let Some(re) = seed(chk).reentry.as_ref() {
        re.simp_st.modify(|s| s.with_cache(cache));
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
) -> slean_kernel::R<Option<Option<ExprId>>> {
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
) -> slean_kernel::R<Option<slean_meta_arena::simp::Step>> {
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
/// its exception unwinds the engine ([`unwind`]) to the run's caller, unless a `try … catch`
/// of Lean's simp catches it. Otherwise (an answer the engine cannot take) every reference cell the
/// closure wrote is put back (its journal) and the answer is `None`.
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
) -> slean_kernel::R<Option<T>> {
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
) -> slean_kernel::R<Option<T>> {
    use lean_types::lean::meta::basic::StateApi as _;
    use lean_types::lean::meta::tactic::simp::types::ContextApi as _;
    let Some(re) = seed(chk).reentry.clone() else {
        return Ok(None);
    };
    let e = slean_meta_arena::inst(chk, e);
    let lean_mctx = re.meta_st.get().mctx().clone();
    let Some(mut locals) = Locals::of(chk, &re) else {
        return Ok(None);
    };
    // `Simp.Context.parent?`, and the proofs `withNewLemmas` added.
    let parent = ctx.as_ref().and_then(|c| c.parent);
    let parent = parent.map(|p| slean_meta_arena::inst_shown(chk, p));
    let new_lemmas = ctx
        .as_ref()
        .map_or_else(Vec::new, |c| c.new_lemmas.to_vec());
    // The metavariables the engine made that the call names, declared to Lean with it: those of the
    // term, and those of the binders' types and values and of `parent?`, as Lean's code looks at its
    // whole context (a `subst` carries along what depends on the variable, which an unknown
    // metavariable would not). And the universe metavariables the engine made that all this and
    // their types name.
    let mut context = std::mem::take(&mut locals.handed);
    context.extend(parent);
    context.extend(&new_lemmas);
    let Some(exports) = exports_of(chk, &mut locals, e, &context) else {
        return Ok(None);
    };
    let Some(level_exports) = level_exports_of(chk, &lean_mctx, e, &context, &exports) else {
        return Ok(None);
    };
    let Some(eo) = encode(chk, e, &mut locals.memo) else {
        return Ok(None);
    };
    // The proofs `withNewLemmas` added, as the closure's context names them.
    let new_lemmas = new_lemmas.into_iter();
    let new_lemmas = new_lemmas.map(|x| encode(chk, x, &mut locals.memo));
    let Some(new_lemmas) = new_lemmas.collect::<Option<Vec<_>>>() else {
        return Ok(None);
    };
    let num_steps = ctx.as_ref().map(|c| c.num_steps);
    let simp_ctx = match ctx {
        None => re.simp_ctx.clone(),
        Some(c) => {
            let parent = match parent {
                None => None,
                Some(p) => match encode(chk, p, &mut locals.memo) {
                    Some(p) => Some(p),
                    None => return Ok(None),
                },
            };
            crate::core::rt::core_m::copy_of(&re.simp_ctx)
                .with_parent_q(lean_types::Option::from_option(parent))
                .with_discharge_depth(c.discharge_depth)
                .with_in_d_simp(c.in_dsimp)
        }
    };
    // The calls answered in the closure keep their cache entries for the engine
    // ([`NESTED_CACHE`]). spec 044 FR3: the frame is put back when it returns or unwinds.
    let frame = slean_base::scoped::push(&NESTED_CACHE, (re.simp_st.as_obj().addr(), Vec::new()));
    // The engine's metavariable depths, which the closure runs at too: called from inside the
    // engine's `withNewMCtxDepth` (`tryTheorem`'s, a congruence theorem's), it finds the outer
    // metavariables read-only, as Meta's call does. Meta's depths are put back after.
    let depths = {
        use slean_meta_arena::ArenaCtx as _;
        let m = chk.ctx.mctx();
        (m.depth, m.level_assign_depth)
    };
    let (journal, out) = in_lean(chk, &re, &locals.meta_ctx, &simp_ctx, |sm| {
        use crate::simp::runtime::SimpOps as _;
        // `numSteps` counts on from the engine's.
        if let Some(n) = num_steps {
            use lean_types::lean::meta::tactic::simp::types::StateApi as _;
            sm.modify_simp_state(|s| s.with_num_steps(lean_obj::Nat::from_u64(n)));
        }
        let lean_depths = set_mctx_depths(sm, depths);
        declare(sm, &level_exports, &exports);
        let r = with_new_lemmas(sm, &new_lemmas, |sm| run(sm, eo));
        set_mctx_depths(sm, lean_depths);
        r
    });
    let nested = frame.pop().map_or_else(Vec::new, |(_, kept)| kept);
    let mctx = re.meta_st.get().mctx().clone();
    let out = match out {
        Ok(o) => {
            // What the closure wrote stays where the engine takes its answer, its assignments the
            // engine's too.
            let taken = read(chk, &mctx, &locals.names, &o).and_then(|answer| {
                let known = known_assignments(chk, &mctx, &locals.names)?;
                take_exports(chk, &mctx, &locals.names, &exports).then_some((answer, known))
            });
            let Some((answer, known)) = taken else {
                // (What a task the closure spawned wrote stays: nothing can put that back.)
                let _ = journal.rollback();
                return Ok(None);
            };
            known.assign(chk);
            Ok(answer)
        }
        // What the closure wrote before it threw stays, as in Lean: an exception puts nothing back
        // but the metavariable context of each `withNewMCtxDepth` it leaves ([`MCtxScope`]). The
        // engine needs none of the closure's assignments: the exception ends the run, or a
        // `try … catch` of Lean's simp catches it (`trySimpCongrTheorem?`'s, inside one that ends
        // there).
        Err(ex) => Err(ex),
    };
    let imported = import_state(chk, &mctx, &locals.names, &re, nested, num_steps);
    journal.commit();
    if let Some(imp) = imported {
        let s = seed(chk);
        match &mut s.imported {
            None => s.imported = Some(imp),
            Some(acc) => {
                acc.cache.extend(imp.cache);
                if imp.num_steps.is_some() {
                    acc.num_steps = imp.num_steps;
                }
            }
        }
    }
    after_lean(chk, &re);
    out.map(Some).or_else(unwind)
}

/// `withNewLemmas xs f`: each proof of `xs` added to the context's theorems (`addTheorem (.fvar x) x`
/// at its index configuration, `withSimpTheorems`) for `f`.
fn with_new_lemmas<T>(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    xs: &[Expr],
    f: impl FnOnce(
        &mut crate::simp::runtime::SimpM<'_>,
    ) -> Result<T, lean_types::lean::exception::Exception>,
) -> Result<T, lean_types::lean::exception::Exception> {
    use crate::simp::runtime::SimpOps as _;
    use lean_types::lean::meta::tactic::simp::types::ContextApi as _;
    if xs.is_empty() {
        return f(sm);
    }
    let ctx = crate::core::rt::core_m::copy_of(sm.simp_ctx());
    let mut s = ctx.simp_theorems().clone();
    for x in xs {
        let origin =
            lean_types::lean::meta::tactic::simp::simp_theorems::Origin::fvar(x.fvar_id().clone());
        s = crate::simp::simp_theorems::simp_theorems_array_add_theorem(
            sm.meta_m(),
            s,
            origin,
            x.clone(),
            ctx.index_config().clone(),
        )?;
    }
    let ctx = ctx.with_simp_theorems(s);
    sm.with_simp_ctx(&ctx, f)
}

/// What the closure wrote into the `Simp.State` the engine shares with it, as the engine reads
/// it after the closure: the cache entries the calls answered there added (each decoded, those
/// that cannot be left out: a later visit simplifies the term again), and `numSteps` where the
/// engine passed its own.
fn import_state(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    mctx: &lean_types::lean::metavar_context::MetavarContext,
    names: &FxHashMap<NameId, ExprId>,
    re: &Reentry,
    nested: Vec<(Expr, SimpResult)>,
    num_steps: Option<u64>,
) -> Option<slean_meta_arena::simp::Imported> {
    use lean_types::lean::meta::tactic::simp::types::{ResultApi as _, StateApi as _};
    let st = re.simp_st.get();
    let num_steps = num_steps.map(|_| st.num_steps().to_u64().unwrap_or(u64::MAX));
    if nested.is_empty() && num_steps.is_none() {
        return None;
    }
    // Only the entries the state still has: Lean's code may have put its cache back since
    // (`seval`'s fresh cache, `withPreservedCache`).
    let lean_cache = {
        use slean_rt::containers::smap::SMapExt as _;
        let c =
            <lean_types::lean::data::s_map::SMap<Expr, SimpResult> as Value>::cast_ref(st.cache())
                .clone();
        move |k: &Expr| c.contains(k)
    };
    let mut cache = Vec::with_capacity(nested.len());
    for (k, r) in nested {
        if !lean_cache(&k) {
            continue;
        }
        let Some(k) = decode_term(chk, mctx, names, &k) else {
            continue;
        };
        let Some(expr) = decode_term(chk, mctx, names, r.expr()) else {
            continue;
        };
        let proof = match r.proof_q().get() {
            None => None,
            Some(p) => match decode_term(chk, mctx, names, p) {
                Some(p) => Some(p),
                None => continue,
            },
        };
        cache.push((
            k,
            slean_meta_arena::simp::Res {
                expr,
                proof,
                cache: r.cache(),
            },
        ));
    }
    Some(slean_meta_arena::simp::Imported { cache, num_steps })
}

/// The binders the engine is under, handed over with a term: the Meta context with their
/// declarations and instances added ([`super::super::own_fvar_id`]), the encodings of the variables, and
/// the variables by those names.
struct Locals {
    meta_ctx: lean_types::lean::meta::basic::Context,
    memo: FxHashMap<ExprId, Expr>,
    names: FxHashMap<NameId, ExprId>,
    /// Their types and values, as the context has them.
    handed: Vec<ExprId>,
}

impl Locals {
    /// The engine's open binders' variables, in order, over `re`'s context; `None` where one's
    /// declaration cannot be encoded.
    fn of(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, re: &Reentry) -> Option<Locals> {
        use lean_types::lean::expr::{BinderInfo as LBI, FVarIdApi as _};
        use lean_types::lean::meta::basic::ContextApi as _;
        use lean_types::lean::metavar_context::{LocalInstance, LocalInstanceApi as _};
        use slean_meta_arena::ArenaCtx as _;
        let codes = chk.ctx.mctx().open_locals().to_vec();
        let mut vars = Vec::with_capacity(codes.len());
        for c in codes {
            if c & slean_meta_arena::LOCAL_FVAR == 0 {
                continue;
            }
            let i = c & !slean_meta_arena::LOCAL_FVAR;
            let x = chk.st.mk_fvar(FVarId(i));
            let d = chk.local_decl(x)?;
            let id = super::super::own_fvar_id(chk, i);
            vars.push((x, d, id));
        }
        let mut memo = FxHashMap::default();
        let mut names = FxHashMap::default();
        let mut handed = Vec::new();
        let mut lctx = re.meta_ctx.lctx().clone();
        for (x, d, id) in &vars {
            let user = chk.ctx.name_obj(&chk.st, d.name);
            let ty = slean_meta_arena::inst_shown(chk, d.ty);
            handed.push(ty);
            let ty = encode(chk, ty, &mut memo)?;
            let kind = lean_types::lean::local_context::LocalDeclKind::Default;
            lctx = match d.value {
                None => {
                    let bi = match d.bi {
                        TBinderInfo::Default => LBI::Default,
                        TBinderInfo::Implicit => LBI::Implicit,
                        TBinderInfo::StrictImplicit => LBI::StrictImplicit,
                        TBinderInfo::InstImplicit => LBI::InstImplicit,
                    };
                    crate::data::vocab::local_context::mk_local_decl(
                        lctx,
                        id.clone(),
                        user,
                        ty,
                        bi,
                        kind,
                    )
                }
                Some(v) => {
                    let v = slean_meta_arena::inst_shown(chk, v);
                    handed.push(v);
                    let v = encode(chk, v, &mut memo)?;
                    crate::data::vocab::local_context::mk_let_decl(
                        lctx,
                        id.clone(),
                        user,
                        ty,
                        v,
                        false,
                        kind,
                    )
                }
            };
            names.insert(chk.ctx.name_id(&mut chk.st, id.name()), *x);
            memo.insert(*x, Expr::fvar(id.clone()));
        }
        // The binders' instances the engine's telescopes kept aside (`withNewLocalInstances`).
        let mut insts = re.meta_ctx.local_instances().clone();
        for (cls, k) in chk.ctx.mctx().open_insts().to_vec() {
            let x = chk.st.mk_fvar(FVarId(k & !slean_meta_arena::LOCAL_FVAR));
            if let Some(f) = memo.get(&x) {
                insts = insts.push(LocalInstance::mk(chk.ctx.name_obj(&chk.st, cls), f.clone()));
            }
        }
        let meta_ctx = crate::core::rt::core_m::copy_of(&re.meta_ctx)
            .with_lctx(lctx)
            .with_local_instances(insts);
        Some(Locals {
            meta_ctx,
            memo,
            names,
            handed,
        })
    }
}

/// The values the closure gave the metavariables the engine knows and has not assigned (the
/// question's, and those declared to Lean before) and the universe metavariables the engine has
/// not assigned, decoded: Meta keeps a discharger's or a type class search's assignments, and so
/// does the engine ([`Known::assign`]). `None` where a value does not decode, and the answer is
/// refused.
fn known_assignments(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    mctx: &lean_types::lean::metavar_context::MetavarContext,
    names: &FxHashMap<NameId, ExprId>,
) -> Option<Known> {
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    use slean_meta_arena::ArenaCtx as _;
    let mut exprs = Vec::new();
    for (m, id) in chk.ctx.mvar_ids.clone() {
        if chk.ctx.arena.value(m).is_some() {
            continue;
        }
        if let Some(v) =
            crate::meta::imports::metavar_context_get_expr_assignment_core_q(mctx, &id).get()
        {
            exprs.push((m, decode_term(chk, mctx, names, v)?));
        }
    }
    let lmvars: Vec<slean_term::LevelId> = chk
        .ctx
        .mctx()
        .all_lmvars()
        .iter()
        .map(|d| d.level)
        .collect();
    let mut levels = Vec::new();
    for l in lmvars {
        let TLevelView::MVar(n) = chk.st.level_view(l) else {
            continue;
        };
        if chk.ctx.arena.level_value(l).is_some() {
            continue;
        }
        let id = lean_types::lean::level::LevelMVarId::mk(chk.ctx.name_obj(&chk.st, n));
        let Some(v) = mctx.l_assignment().find(&id).cloned() else {
            continue;
        };
        // The value decoded as the universe of a sort: the decoder reads levels in terms.
        let s = decode_term(chk, mctx, names, &Expr::sort(v))?;
        let TExprView::Sort(v) = chk.st.expr_view(s) else {
            return None;
        };
        levels.push((l, v));
    }
    Some(Known { exprs, levels })
}

/// The assignments [`known_assignments`] decoded.
struct Known {
    exprs: Vec<(ExprId, ExprId)>,
    levels: Vec<(slean_term::LevelId, slean_term::LevelId)>,
}

impl Known {
    /// Each value given its metavariable in the engine (undone with the engine's own
    /// assignments when the run backtracks).
    fn assign(self, chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) {
        use slean_meta_arena::ArenaCtx as _;
        for (m, v) in self.exprs {
            chk.ctx.mctx_mut().assign_from_lean(m, v);
        }
        for (l, v) in self.levels {
            chk.ctx.mctx_mut().assign_level_from_lean(l, v);
        }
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
    let named = |n: NameId| names.get(&n).or_else(|| left.get(&n)).copied();
    with_variables(chk, &named, x, &mut FxHashMap::default())
}

/// `x` decoded, a free variable that `named` knows as what it says: the decoder decodes what has no
/// free variable (and the other free variables); the rest is rebuilt here (memoized by object).
fn with_variables(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    named: &dyn Fn(NameId) -> Option<ExprId>,
    x: &Expr,
    memo: &mut FxHashMap<usize, ExprId>,
) -> ExprId {
    use lean_types::expr_data::ExprDataApi as _;
    use lean_types::lean::expr::{BinderInfo as LBI, ExprView as V, FVarIdApi as _};
    let decode = |chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, x: &Expr| -> ExprId {
        chk.ctx.dec.expr(&mut chk.st, x.as_obj())
    };
    if !x.has_fvar() {
        return decode(chk, x);
    }
    if let Some(&id) = memo.get(&x.as_obj().addr()) {
        return id;
    }
    let bi = |b: &LBI| match b {
        LBI::Default => TBinderInfo::Default,
        LBI::Implicit => TBinderInfo::Implicit,
        LBI::StrictImplicit => TBinderInfo::StrictImplicit,
        LBI::InstImplicit => TBinderInfo::InstImplicit,
    };
    let id = match x.view() {
        V::Fvar { fvar_id } => {
            let n = chk.ctx.name_id(&mut chk.st, fvar_id.name());
            match named(n) {
                Some(v) => v,
                None => decode(chk, x),
            }
        }
        V::App { r#fn, arg } => {
            let f = with_variables(chk, named, r#fn, memo);
            let a = with_variables(chk, named, arg, memo);
            chk.st.mk_app(f, a)
        }
        V::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let n = chk.ctx.name_id(&mut chk.st, binder_name);
            let d = with_variables(chk, named, binder_type, memo);
            let b = with_variables(chk, named, body, memo);
            chk.st.mk_lam(n, d, b, bi(&binder_info))
        }
        V::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let n = chk.ctx.name_id(&mut chk.st, binder_name);
            let d = with_variables(chk, named, binder_type, memo);
            let b = with_variables(chk, named, body, memo);
            chk.st.mk_pi(n, d, b, bi(&binder_info))
        }
        V::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => {
            let n = chk.ctx.name_id(&mut chk.st, decl_name);
            let t = with_variables(chk, named, r#type, memo);
            let v = with_variables(chk, named, value, memo);
            let b = with_variables(chk, named, body, memo);
            chk.st.mk_let(n, t, v, b, nondep)
        }
        V::Mdata { data_0, expr } => {
            // The map as the decoder numbers it (by its object), over the term rebuilt here.
            let shell = Expr::mdata(data_0.clone(), Expr::bvar(lean_obj::Nat::small(0)));
            let s = decode(chk, &shell);
            let TExprView::MData(m, _) = chk.st.expr_view(s) else {
                unreachable!("annotated");
            };
            let b = with_variables(chk, named, expr, memo);
            chk.st.mk_mdata(m, b)
        }
        V::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            let n = chk.ctx.name_id(&mut chk.st, type_name);
            let s = with_variables(chk, named, r#struct, memo);
            let i = chk.ctx.dec.proj_idx(idx);
            chk.st.mk_proj(n, i, s)
        }
        _ => decode(chk, x),
    };
    memo.insert(x.as_obj().addr(), id);
    id
}

/// The variables of binders the engine has left, by name, where a goal that code of Lean's made under one waits for its
/// value (a delayed assignment names them): that code may give the goal one at a later term. A variable without a name
/// yet never was Lean's.
fn left_binders(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> FxHashMap<NameId, ExprId> {
    use slean_meta_arena::simp_arith::ArithHost as _;
    let assigns = chk.ctx.arena.delayed_assigns();
    let vars: Vec<ExprId> = assigns.flat_map(|da| da.fvars.iter().copied()).collect();
    let mut left = FxHashMap::default();
    for x in vars {
        if let TExprView::FVar(i) = chk.st.expr_view(x)
            && i.0 & FOREIGN_FVAR == 0
            && let Some(n) = MetaCtx::fvar_name(chk, i)
        {
            left.insert(n, x);
        }
    }
    left
}

/// A metavariable the engine made, declared to Lean before a call hands it a term naming it
/// ([`exports_of`]).
struct Export {
    term: ExprId,
    id: lean_types::lean::expr::MVarId,
    ty: Expr,
    depth: u32,
    kind: lean_types::lean::metavar_context::MetavarKind,
    num_scope_args: u32,
    lctx: lean_types::lean::local_context::LocalContext,
    insts: lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>,
    instance_typed: bool,
    /// The delayed assignment that `mkLambdaFVars` gave it where it stands for a goal that code of Lean's made under a
    /// binder ([`encode_delayed`]).
    delayed: Option<(Vec<Expr>, lean_types::lean::expr::MVarId)>,
    /// Whether the term the call is about names it, or the type of one it names; else only its surroundings do.
    of_term: bool,
}

/// The metavariables of `e` and of `context` (what else the call hands over: the binders' types and values, `parent?`)
/// that the engine made, and those their types name, in the order the engine made them (each type names only earlier
/// ones), as Lean would have them had Meta's run made them ([`export`]). `None` where one that `e` names cannot be. One
/// that only `context` names and that cannot be is left out: the term is Lean's to work on all the same. (The universe
/// metavariables they name that Lean lacks are [`level_exports_of`].)
fn exports_of(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    locals: &mut Locals,
    e: ExprId,
    context: &[ExprId],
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
                let Some(d) = chk.ctx.mctx().decl(m).cloned() else {
                    let named = match chk.st.expr_view(m) {
                        TExprView::MVar(n) => chk.ctx.dec.mvar_ids.contains_key(&n),
                        _ => false,
                    };
                    if of_term && !named {
                        return None;
                    }
                    continue;
                };
                let ty = slean_meta_arena::inst_shown(chk, d.ty);
                todo.push(ty);
                found.push((m, d, ty, of_term));
            }
        }
    }
    if found.is_empty() {
        return Some(Vec::new());
    }
    let order: FxHashMap<ExprId, u64> = chk
        .ctx
        .mctx()
        .created_mvar_indices()
        .iter()
        .map(|&(t, i, _)| (t, i))
        .collect();
    if found
        .iter()
        .any(|(m, _, _, of_term)| *of_term && !order.contains_key(m))
    {
        return None;
    }
    found.retain(|(m, ..)| order.contains_key(m));
    found.sort_by_key(|(m, ..)| order[m]);
    // The call's local context, by code: the question's, then the binders the engine is under.
    let base: Vec<u32> = chk.ctx.arena.base_lctx.to_vec();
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
            match locals.memo.get(&x)?.view() {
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
            Some(x) => out.push(Export { of_term, ..x }),
            None if of_term => return None,
            None => {}
        }
    }
    Some(out)
}

/// The metavariable `m`, declared `d`, its type `ty` instantiated: at its local context (the call's, `fvars`, less the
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
            let da = known.then(|| encode_delayed(chk, &da, &mut locals.memo));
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
    let ty = encode(chk, ty, &mut locals.memo)?;
    let TExprView::MVar(n) = chk.st.expr_view(m) else {
        return None;
    };
    Some(Export {
        term: m,
        id: lean_types::lean::expr::MVarId::mk(chk.ctx.name_obj(&chk.st, n)),
        ty,
        depth: d.depth,
        kind: match d.kind {
            slean_meta_arena::MVarKind::Natural => K::Natural,
            slean_meta_arena::MVarKind::Synthetic => K::Synthetic,
            slean_meta_arena::MVarKind::SyntheticOpaque => K::SyntheticOpaque,
        },
        num_scope_args: d.num_scope_args,
        lctx,
        insts,
        instance_typed: d.instance_typed,
        delayed,
        of_term: true,
    })
}

/// Meta's metavariable context at the depths `depths` (`depth`, `levelAssignDepth`): the depths
/// it was at.
fn set_mctx_depths(sm: &mut crate::simp::runtime::SimpM<'_>, depths: (u32, u32)) -> (u32, u32) {
    use crate::meta::basic::MetaOps as _;
    use crate::simp::runtime::SimpOps as _;
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    let at = |n: &lean_obj::Nat| n.to_u64().map_or(u32::MAX, |d| d as u32);
    let mut was = depths;
    sm.meta_m().modify_mctx(|mctx| {
        was = (at(mctx.depth()), at(mctx.level_assign_depth()));
        if was == depths {
            return mctx;
        }
        mctx.with_depth(lean_obj::Nat::small(depths.0 as usize))
            .with_level_assign_depth(lean_obj::Nat::small(depths.1 as usize))
    });
    was
}

/// The universe metavariables the engine made that the term `e`, `context` (what else the call hands over) and the types
/// of `exports` name and Lean lacks, in the order the engine made them, to be declared to Lean with the call
/// (`addLevelMVarDecl`), as Meta's run would have made them in Lean's context, each with its depth;
/// Lean's from then on (a later call finds them declared). One that nobody declared and that Lean's own terms name (a
/// tactic made it in a context it threw away) is handed over as it stands: Lean's code meets it undeclared in Lean's run
/// too. `None` where `e` names another that is not the engine's, or the type of a metavariable of its does; one that only
/// the rest names is left out, as in [`exports_of`].
fn level_exports_of(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    lean: &lean_types::lean::metavar_context::MetavarContext,
    e: ExprId,
    context: &[ExprId],
    exports: &[Export],
) -> Option<Vec<(lean_types::lean::level::LevelMVarId, u32)>> {
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    use slean_meta_arena::ArenaCtx as _;
    let mut terms = vec![(e, true)];
    terms.extend(context.iter().map(|&x| (x, false)));
    for x in exports {
        let ty = chk.ctx.mctx().decl(x.term)?.ty;
        terms.push((slean_meta_arena::inst_shown(chk, ty), x.of_term));
    }
    let mut lacking: FxHashMap<NameId, bool> = FxHashMap::default();
    for (t, of_term) in terms {
        mvars_all(
            chk,
            t,
            |_, _| true,
            |chk, n| {
                let id = lean_types::lean::level::LevelMVarId::mk(chk.ctx.name_obj(&chk.st, n));
                if lean.l_decls().find(&id).is_none() {
                    *lacking.entry(n).or_default() |= of_term;
                }
                true
            },
        );
    }
    if lacking.is_empty() {
        return Some(Vec::new());
    }
    let mut out = Vec::with_capacity(lacking.len());
    for d in chk.ctx.mctx().created_lmvars() {
        let TLevelView::MVar(n) = chk.st.level_view(d.level) else {
            continue;
        };
        if lacking.remove(&n).is_some() {
            let id = lean_types::lean::level::LevelMVarId::mk(chk.ctx.name_obj(&chk.st, n));
            out.push((id, d.depth));
        }
    }
    let dec = &chk.ctx.dec;
    let refused = |(n, of_term): (&NameId, &bool)| *of_term && !dec.lmvar_ids.contains_key(n);
    (!lacking.iter().any(refused)).then_some(out)
}

/// `levels` and `exports` declared in Meta's metavariable context (`addLevelMVarDecl`, then
/// `addExprMVarDecl`, `assignDelayedMVar` and `markAsInstanceTyped`), each at its depth.
fn declare(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    levels: &[(lean_types::lean::level::LevelMVarId, u32)],
    exports: &[Export],
) {
    use crate::meta::basic::MetaOps as _;
    use crate::simp::runtime::SimpOps as _;
    use lean_types::lean::metavar_context::{MetavarContext, MetavarContextApi as _};
    let at_depth =
        |mctx: MetavarContext, depth: u32, add: &dyn Fn(MetavarContext) -> MetavarContext| {
            let here = mctx.depth().clone();
            add(mctx.with_depth(lean_obj::Nat::small(depth as usize))).with_depth(here)
        };
    for (id, depth) in levels {
        sm.meta_m().modify_mctx(|mctx| {
            at_depth(mctx, *depth, &|mctx| {
                crate::data::vocab::metavar_context::add_level_mvar_decl(mctx, id.clone())
            })
        });
    }
    for x in exports {
        sm.meta_m().modify_mctx(|mctx| {
            let mctx = at_depth(mctx, x.depth, &|mctx| {
                crate::data::vocab::metavar_context::add_expr_mvar_decl(
                    mctx,
                    x.id.clone(),
                    Name::anonymous(),
                    x.lctx.clone(),
                    x.insts.clone(),
                    x.ty.clone(),
                    x.kind,
                    lean_obj::Nat::small(x.num_scope_args as usize),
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
}

/// The metavariables `exports` declared to Lean taken as Lean's from now on (the engine never
/// declares them again), each value the closure gave one decoded and given it too; `false` where
/// one cannot be (a delayed assignment the closure made, a value that does not decode), and the
/// answer is refused.
fn take_exports(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    mctx: &lean_types::lean::metavar_context::MetavarContext,
    names: &FxHashMap<NameId, ExprId>,
    exports: &[Export],
) -> bool {
    use slean_meta_arena::ArenaCtx as _;
    let mut values = Vec::new();
    for x in exports {
        if x.delayed.is_none()
            && crate::meta::meta_basic::mctx_delayed_assignment(mctx, &x.id).is_some()
        {
            return false;
        }
        if let Some(v) =
            crate::meta::imports::metavar_context_get_expr_assignment_core_q(mctx, &x.id).get()
        {
            let Some(v) = decode_term(chk, mctx, names, v) else {
                return false;
            };
            values.push((x.term, v));
        }
    }
    for x in exports {
        chk.ctx.mvar_ids.push((x.term, x.id.clone()));
    }
    for (m, v) in values {
        chk.ctx.mctx_mut().assign_from_lean(m, v);
    }
    true
}

/// Whether `ok` holds of each metavariable of `e`, and `ok_level` of each universe metavariable
/// (by name) of its sorts and constants' levels.
fn mvars_all(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    mut ok: impl FnMut(&slean_meta_arena::Checker<'_, MetaCtx<'_>>, ExprId) -> bool,
    mut ok_level: impl FnMut(&slean_meta_arena::Checker<'_, MetaCtx<'_>>, NameId) -> bool,
) -> bool {
    if !chk.st.expr(e).has_mvar() {
        return true;
    }
    let mut seen: rustc_hash::FxHashSet<ExprId> = rustc_hash::FxHashSet::default();
    let mut todo = vec![e];
    while let Some(x) = todo.pop() {
        if !chk.st.expr(x).has_mvar() || !seen.insert(x) {
            continue;
        }
        match chk.st.expr_view(x) {
            slean_term::ExprView::MVar(_) => {
                if !ok(chk, x) {
                    return false;
                }
            }
            slean_term::ExprView::App(f, a) => todo.extend([f, a]),
            slean_term::ExprView::Lam(_, t, b, _) | slean_term::ExprView::Pi(_, t, b, _) => {
                todo.extend([t, b])
            }
            slean_term::ExprView::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            slean_term::ExprView::MData(_, y) | slean_term::ExprView::Proj(_, _, y) => todo.push(y),
            slean_term::ExprView::Sort(l) => {
                if !levels_all(chk, l, &mut ok_level) {
                    return false;
                }
            }
            slean_term::ExprView::Const(_, us) => {
                let us = chk.st.levels(us).to_vec();
                if !us.into_iter().all(|l| levels_all(chk, l, &mut ok_level)) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

/// Whether `ok` holds of each universe metavariable (by name) of `l`.
fn levels_all(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    l: slean_term::LevelId,
    ok: &mut impl FnMut(&slean_meta_arena::Checker<'_, MetaCtx<'_>>, NameId) -> bool,
) -> bool {
    match chk.st.level_view(l) {
        TLevelView::Zero | TLevelView::Param(_) => true,
        TLevelView::Succ(a) => levels_all(chk, a, ok),
        TLevelView::Max(a, b) | TLevelView::IMax(a, b) => {
            levels_all(chk, a, ok) && levels_all(chk, b, ok)
        }
        TLevelView::MVar(n) => ok(chk, n),
    }
}

/// Whether each metavariable of `e` (decoded from a closure's answer) is one the engine knows,
/// once those the closure made are declared to it as Lean's: Meta's simp takes the closure's
/// answer whatever metavariables it names (a `conv` pattern's goals), and they are in Lean's
/// context already (the closure made them there), with a delayed assignment the closure made
/// ([`import_mvar`]). Their types are imported likewise. `false` where one cannot be: a universe
/// metavariable Lean does not declare, one (not synthetic opaque) at a local context with a
/// variable the closure opened, or whose declaration does not decode.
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
            let Some(depth) = mctx
                .l_decls()
                .find(&id)
                .map(|d| d.depth().to_u64().unwrap_or(0))
            else {
                return false;
            };
            chk.ctx.arena.add_level_decl(
                slean_meta_arena::LMVarDecl {
                    level,
                    depth: depth as u32,
                },
                None,
            );
        }
        for m in new {
            if chk.ctx.mctx().decl(m).is_some() {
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
    let question = chk.ctx.question_lctx(&mut chk.st);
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
        let base = &chk.ctx.arena.base_lctx;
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
            depth: d.depth().to_u64().unwrap_or(0) as u32,
            num_scope_args: d.num_scope_args().to_u64().unwrap_or(0) as u32,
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
