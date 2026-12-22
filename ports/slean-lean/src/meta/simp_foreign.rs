//! Lean closures the native `simp` engine hands terms to (spec 027 FR27; Stage 5's thin Obj
//! edge): a simproc the engine does not implement runs as Lean's, in the `SimpM` the native call
//! answers for, its effects landing in Lean's state.

use super::*;
use lean_obj::monad::{Io, Layer, LeanRef, MonadHandle as _, ReaderLayer};
use lean_types::lean::core_m::State as CoreState;
use lean_types::lean::meta::basic::State as MetaState;
use lean_types::lean::meta::tactic::simp::types::State as SimpState;

slean_base::session_cache! {
    /// Lean's environment once a closure the run called added constants to it (an auxiliary
    /// definition a simproc made): where the engine's loader finds them ([`added`]). spec 003
    /// FR22: the bound session's (a plain thread-local kept a session's environment in an idle
    /// worker until its next run).
    static ADDED: std::cell::RefCell<Option<lean_types::lean::environment::LeanEnvironment>> =
        std::cell::RefCell::new(None);
}

thread_local! {
    /// How many closures the engine is running: their resolutions are Lean's ([`realize_here`]).
    static IN_CLOSURE: Cell<u32> = const { Cell::new(0) };
    /// The constant the run declined for, to realize before running the call again ([`want`]).
    static WANTED: std::cell::RefCell<Option<Realize>> = const { std::cell::RefCell::new(None) };
    /// An interrupt Lean's code met inside the run, which the engine cannot pass on
    /// ([`realize_here`]).
    static INTERRUPT: std::cell::RefCell<Option<lean_types::lean::exception::Exception>> =
        const { std::cell::RefCell::new(None) };
    /// `sevalGround`'s equation theorems (`getEqnsFor?`, each with `isRflTheorem` and
    /// `isBackwardRflTheorem`), by constant, as their realization found them for the call
    /// ([`Realize::Eqns`]), forgotten when the next top-level call starts ([`forget_ground_eqns`]).
    /// The `congr_simp` theorems whose reserved name action ran for the native simp's top-level
    /// call, made or not (`mkCongrSimpForConst?` is `none` where it threw or made nothing),
    /// forgotten when the next top-level call starts ([`forget_congr_realized`]).
    static CONGR_REALIZED: std::cell::RefCell<Vec<Name>> = const { std::cell::RefCell::new(Vec::new()) };
    static GROUND_EQNS: std::cell::RefCell<Vec<(Name, Option<Vec<(Name, bool, bool)>>)>> =
        const { std::cell::RefCell::new(Vec::new()) };
    /// The exception a closure the run called threw, which unwinds the engine
    /// (`slean_meta_arena::throw_lean`) to the run's caller, who throws it ([`take_thrown`]),
    /// unless a `try … catch` of Lean's simp catches it ([`forget_thrown`]).
    static THROWN: std::cell::RefCell<Option<lean_types::lean::exception::Exception>> =
        const { std::cell::RefCell::new(None) };
}

/// `sevalGround`'s equation theorems of `n` ([`GROUND_EQNS`]): `None` where not realized yet.
pub(super) fn ground_eqns(n: &Name) -> Option<Option<Vec<(Name, bool, bool)>>> {
    GROUND_EQNS.with(|g| {
        g.borrow()
            .iter()
            .rev()
            .find(|(m, _)| m == n)
            .map(|(_, k)| k.clone())
    })
}

/// Forgets [`GROUND_EQNS`]: a top-level call starts (the environment may have moved on).
pub(super) fn forget_ground_eqns() {
    GROUND_EQNS.with(|g| g.borrow_mut().clear());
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

/// Forgets the exception a closure threw: a `try … catch` of Lean's simp caught it.
pub(super) fn forget_thrown() {
    THROWN.with(|t| *t.borrow_mut() = None);
}

/// spec 044 FR3: forgets what an earlier call set for its caller to take and the caller did not
/// take ([`THROWN`], [`INTERRUPT`], [`WANTED`]): a call that unwound between the two (a panic, in
/// an unwinding build). The thread's next top-level call, another session's included, would
/// have thrown that exception or realized that constant as its own.
pub(super) fn forget_call_state() {
    THROWN.with(|t| *t.borrow_mut() = None);
    INTERRUPT.with(|i| *i.borrow_mut() = None);
    WANTED.with(|w| *w.borrow_mut() = None);
}

/// The Lean exception `what` Lean's simp throws where the engine is, at the call's syntax
/// (`getRef`), kept as a closure's is ([`THROWN`]): `slean_meta_arena::throw_lean`'s error.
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
    match slean_meta_arena::throw_lean::<()>(runtime) {
        Err(e) => e,
        Ok(()) => unreachable!("an error"),
    }
}

/// Keeps `ex`, an exception of Lean's code the engine ran (a custom `canUnfold` predicate's), for
/// the run's caller to throw ([`take_thrown`]).
pub(super) fn keep_thrown(ex: lean_types::lean::exception::Exception) {
    THROWN.with(|t| *t.borrow_mut() = Some(ex));
}

/// The interrupt Lean's code met inside the run ([`INTERRUPT`]), taken: the caller throws it
/// once the run stops.
pub(super) fn take_interrupt() -> Option<lean_types::lean::exception::Exception> {
    INTERRUPT.with(|i| i.borrow_mut().take())
}

/// The constant `n` of the environment the run's closures left ([`ADDED`]), if any.
pub(super) fn added(n: &Name) -> Option<Obj> {
    ADDED.with(|a| {
        let a = a.fresh().borrow();
        crate::env::environment::find(a.as_ref()?, n, false).map(|c| c.into_obj())
    })
}

/// Forgets the environment an earlier run's closures left (a new run's loader starts from its
/// own).
pub(super) fn forget_added() {
    ADDED.with(|a| *a.fresh().borrow_mut() = None);
}

/// A constant the engine needs where Meta's call realizes it (`realizeConst`), which the
/// environment does not have yet.
pub(crate) enum Realize {
    /// `mkCongrSimpForConst?`'s theorem (`f.congr_simp`), by its reserved name's action.
    CongrSimp(Name),
    /// `Match.getEquationsFor`'s equation theorems and splitter of the matcher.
    MatchEqns(Name),
    /// `withDefault <| getEqnsFor? n`'s equation theorems (`sevalGround`), kept for the run
    /// ([`ground_eqns`]).
    Eqns(Name),
}

/// The run declines for `r`: realized by Lean outside the run, where its Meta questions are the
/// native engines' (inside, the engine's session is in use, so a closure's are Meta's), and the
/// call is run again ([`super::promote`]); Meta's call realizes it at the point where the engine
/// met it.
pub(super) fn want(r: Realize) {
    WANTED.with(|w| *w.borrow_mut() = Some(r));
}

/// What the run declined for ([`want`]), taken.
pub(super) fn take_wanted() -> Option<Realize> {
    WANTED.with(|w| w.borrow_mut().take())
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
            crate::meta_match::match_::match_eqs::get_equations_for_impl(m, matcher)?;
        }
        Realize::Eqns(n) => {
            let eqns = m.with_transparency(crate::meta::basic::TransparencyMode::Default, |m| {
                crate::meta::eqns::get_eqns_for_q(m, n)
            })?;
            let known = match eqns {
                None => None,
                Some(eqns) => {
                    let mut out = Vec::with_capacity(eqns.len());
                    for eqn in eqns {
                        let rfl = crate::simp::simp_theorems::is_rfl_theorem(m.inner_mut(), &eqn)?;
                        let backward = crate::simp::simp_theorems::is_backward_rfl_theorem(
                            m.inner_mut(),
                            &eqn,
                        )?;
                        out.push((eqn, rfl, backward));
                    }
                    Some(out)
                }
            };
            GROUND_EQNS.with(|g| g.borrow_mut().push((n.clone(), known)));
        }
    }
    Ok(())
}

/// `r` realized from inside the run, by Lean, in the run's journal, the engine taking the
/// environment it leaves ([`take_env`]): under `always`, where Lean's call realizes it at each use
/// (a matcher's equations, [`Realize::MatchEqns`]); otherwise where a closure the run called
/// spawned a task, the run's journal is leaky, and declining for `r` ([`want`]) would leave Meta a
/// state it cannot put back. Lean's realization runs as a closure's code does (its Meta questions
/// are Meta's). `false` where the journal is not leaky and not `always` (the run declines for `r`)
/// or the realization threw.
pub(super) fn realize_here(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    r: &Realize,
    always: bool,
) -> bool {
    if !always && !slean_rt::refs::leaky() {
        return false;
    }
    let Some(re) = seed(chk).reentry.clone() else {
        return false;
    };
    let journal = slean_rt::refs::journal_begin();
    re.advance_ngen(chk.ctx.arena.ngen.idx);
    let traces = lean_traces_start(chk, &re);
    // spec 044 FR3: lowered when the realization returns or unwinds
    let running = (
        slean_base::scoped::raise(&IN_CLOSURE),
        slean_base::scoped::raise(&DEPTH),
    );
    // The realization's exception (`try_catch_runtime`: a runtime exception too) is kept
    // ([`THROWN`]) and an interrupt too ([`INTERRUPT`]): thrown once the run stops, where Lean's
    // run would have thrown them.
    let mut threw = None;
    let out = re.run(&re.meta_ctx, &re.simp_ctx, |sm| {
        lean_obj::except::try_catch_runtime(
            sm,
            |sm| realize(sm, r).map(|()| true),
            |_, ex| {
                threw = Some(ex);
                Ok(false)
            },
        )
    });
    drop(running);
    let traced = traces.map(|old| re.swap_traces(old));
    let mut interrupt = None;
    let done = match out {
        Ok(done) => done,
        Err(e) => {
            interrupt = Some(e);
            false
        }
    };
    if let Some(e) = interrupt {
        INTERRUPT.with(|i| *i.borrow_mut() = Some(e));
    }
    if let Some(ex) = threw {
        THROWN.with(|t| *t.borrow_mut() = Some(ex));
    }
    if !done {
        let _ = journal.rollback();
        return false;
    }
    journal.commit();
    push_lean_traces(chk, traced);
    let idx = re.ngen();
    if idx > chk.ctx.arena.ngen.idx {
        chk.ctx.arena.ngen.idx = idx;
    }
    take_env(chk, &re);
    true
}

/// Where the call traces: Lean's traces before the code it runs next, whose own start empty for
/// [`push_lean_traces`] to record in the call's order.
fn lean_traces_start(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    re: &Reentry,
) -> Option<LeanTraces> {
    let on = seed(chk).trace.is_some();
    on.then(|| re.swap_traces(crate::core::rt::imports::persistent_array_empty()))
}

/// Records what the Lean code the call ran traced, where it did.
fn push_lean_traces(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    traced: Option<LeanTraces>,
) {
    use slean_rt::containers::PersistentArrayExt as P;
    if let Some(t) = traced.filter(|t| P::size(t) > 0) {
        push_traced(chk, Traced::Lean(t));
    }
}

/// The environment Lean's code the run called left: the engine's from here on, and where its
/// loader finds the constants that code added ([`ADDED`]); Meta's run sees them from here on too.
fn take_env(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, re: &Reentry) {
    let env = {
        use lean_types::lean::core_m::StateApi as _;
        re.core_st.get().env().clone()
    };
    if !env.as_obj().ptr_eq(chk.ctx.env.as_obj()) {
        ADDED.with(|a| {
            *a.fresh().borrow_mut() = Some(crate::env::environment::set_recording_deps(
                env.clone(),
                false,
            ))
        });
        chk.ctx.env = env;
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

    /// `f` in that `SimpM`, at the Meta context `meta_ctx` and the `Simp.Context` `simp_ctx`.
    fn run<R>(
        &self,
        meta_ctx: &lean_types::lean::meta::basic::Context,
        simp_ctx: &SimpContext,
        f: impl FnOnce(&mut crate::simp::runtime::SimpM<'_>) -> R,
    ) -> R {
        Layer::with_state_ref(&self.core_ctx, &self.core_st, Io::new(), |core| {
            Layer::with_state_ref(meta_ctx, &self.meta_st, core.reborrow(), |meta| {
                Layer::with_state_ref(simp_ctx, &self.simp_st, meta.reborrow(), |simp| {
                    let mut sm = ReaderLayer::new(&self.methods, simp.reborrow());
                    f(&mut sm)
                })
            })
        })
    }

    /// Lean's traces, `t` in their place.
    fn swap_traces(&self, t: LeanTraces) -> LeanTraces {
        use lean_types::lean::{core_m::StateApi as _, util::trace::TraceStateApi as _};
        let old = self.core_st.get().trace_state().traces().clone();
        self.core_st.modify(|s| {
            let ts = s.trace_state().clone().with_traces(t);
            s.with_trace_state(ts)
        });
        old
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

/// The simproc `n`'s `proc` run by Lean on `e` (`SimprocEntry.try` without extra arguments: a
/// `DSimproc`'s step as a `Step`, `DStep.toStep`), by [`call`] in the context `ctx`.
pub(super) fn simproc(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    n: NameId,
    e: ExprId,
    ctx: slean_meta_arena::simp::CallCtx,
) -> slean_kernel::R<Option<slean_meta_arena::simp::Step>> {
    let Some(proc) = seed(chk).procs.get(&n).cloned() else {
        return Ok(None);
    };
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
/// ([`known_assignments`]: Meta keeps them). Otherwise (or when the closure throws) every
/// reference cell the closure wrote is put back (its journal) and the answer is `None`.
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
    // The metavariables the engine made that the term names, declared to Lean with it, and the
    // universe metavariables the engine made that it and their types name.
    let Some(exports) = exports_of(chk, &mut locals, e) else {
        return Ok(None);
    };
    let Some(level_exports) = level_exports_of(chk, &lean_mctx, e, &exports) else {
        return Ok(None);
    };
    let Some(eo) = encode(chk, e, &mut locals.memo) else {
        return Ok(None);
    };
    // The proofs `withNewLemmas` added, as the closure's context names them.
    let mut new_lemmas = Vec::new();
    for &x in ctx.as_ref().map_or(&[][..], |c| &c.new_lemmas[..]) {
        match encode(chk, x, &mut locals.memo) {
            Some(x) => new_lemmas.push(x),
            None => return Ok(None),
        }
    }
    let num_steps = ctx.as_ref().map(|c| c.num_steps);
    let simp_ctx = match ctx {
        None => re.simp_ctx.clone(),
        Some(c) => {
            let parent = match c.parent {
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
    // What the closure writes, put back if its answer is refused; the tasks it spawns are
    // watched (a task's writes cannot be).
    let journal = slean_rt::refs::journal_begin();
    re.advance_ngen(chk.ctx.arena.ngen.idx);
    // The state the engine shares with the closure: `numSteps` counts on from the engine's, and
    // the calls answered there keep their cache entries for the engine ([`NESTED_CACHE`]).
    if let Some(n) = num_steps {
        use lean_types::lean::meta::tactic::simp::types::StateApi as _;
        re.simp_st
            .modify(|s| s.with_num_steps(lean_obj::Nat::from_u64(n)));
    }
    let traces = lean_traces_start(chk, &re);
    let st_addr = re.simp_st.as_obj().addr();
    // spec 044 FR3: the frame, the closure count and the depth are put back when the closure
    // returns or unwinds: left raised, they made every later call on the thread, another
    // session's included, take the closure's path
    let frame = slean_base::scoped::push(&NESTED_CACHE, (st_addr, Vec::new()));
    // Its Meta questions are Meta's (the shadows' nesting depth), and so are its `Simp.main` calls
    // and resolutions ([`in_closure`]).
    let running = (
        slean_base::scoped::raise(&IN_CLOSURE),
        slean_base::scoped::raise(&DEPTH),
    );
    // An exception the closure throws (`try_catch_runtime`: a runtime exception too) is kept
    // ([`THROWN`]): it unwinds the engine to the run's caller, who throws it where Meta's run would
    // have, unless a `try … catch` of Lean's simp catches it. An interrupt, which it passes on, is
    // kept for the code after: the call is Meta's as well, and Meta's run meets it again (the
    // cancellation token stays set).
    let mut threw = None;
    // The engine's metavariable depths, which the closure runs at too: called from inside the
    // engine's `withNewMCtxDepth` (`tryTheorem`'s, a congruence theorem's), it finds the outer
    // metavariables read-only, as Meta's call does. Meta's depths are put back after.
    let depths = {
        use slean_meta_arena::ArenaCtx as _;
        let m = chk.ctx.mctx();
        (m.depth, m.level_assign_depth)
    };
    let out = re.run(&locals.meta_ctx, &simp_ctx, |sm| {
        let lean_depths = set_mctx_depths(sm, depths);
        declare(sm, &level_exports, &exports);
        let r = lean_obj::except::try_catch_runtime(
            sm,
            |sm| {
                if new_lemmas.is_empty() {
                    return run(sm, eo).map(Some);
                }
                // `withNewLemmas xs`: each proof added to the theorems (`addTheorem (.fvar x) x`
                // at the context's index configuration), `withSimpTheorems`.
                use crate::simp::runtime::SimpOps as _;
                let ctx = crate::core::rt::core_m::copy_of(sm.simp_ctx());
                let mut s = ctx.simp_theorems().clone();
                for x in &new_lemmas {
                    let origin = lean_types::lean::meta::tactic::simp::simp_theorems::Origin::fvar(
                        x.fvar_id().clone(),
                    );
                    s = crate::simp::simp_theorems::simp_theorems_array_add_theorem(
                        sm.meta_m(),
                        s,
                        origin,
                        x.clone(),
                        ctx.index_config().clone(),
                    )?;
                }
                let ctx = ctx.with_simp_theorems(s);
                sm.with_simp_ctx(&ctx, |sm| run(sm, eo)).map(Some)
            },
            |_, ex| {
                threw = Some(ex);
                Ok(None)
            },
        );
        set_mctx_depths(sm, lean_depths);
        r
    });
    drop(running);
    let traced = traces.map(|old| re.swap_traces(old));
    let nested = frame.pop().map_or_else(Vec::new, |(_, kept)| kept);
    let (out, interrupt) = match out {
        Ok(o) => (o, None),
        Err(e) => (None, Some(e)),
    };
    let answer = match (interrupt, out) {
        (None, Some(o)) => {
            let mctx = re.meta_st.get().mctx().clone();
            read(chk, &mctx, &locals.names, &o)
                .and_then(|a| {
                    let known = known_assignments(chk, &mctx, &locals.names)?;
                    take_exports(chk, &mctx, &locals.names, &exports).then_some((a, known))
                })
                .map(|(a, known)| {
                    known.assign(chk);
                    let imported = import_state(chk, &mctx, &locals.names, &re, nested, num_steps);
                    (a, imported)
                })
        }
        _ => None,
    };
    match answer {
        Some((a, imported)) => {
            journal.commit();
            push_lean_traces(chk, traced);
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
            let idx = re.ngen();
            if idx > chk.ctx.arena.ngen.idx {
                chk.ctx.arena.ngen.idx = idx;
            }
            take_env(chk, &re);
            Ok(Some(a))
        }
        None => {
            // A leaky rollback makes the run's journal leaky, which the run reports.
            let _ = journal.rollback();
            match threw {
                Some(ex) => {
                    use lean_obj::except::LeanException as _;
                    push_lean_traces(chk, traced);
                    let runtime = ex.is_runtime();
                    THROWN.with(|t| *t.borrow_mut() = Some(ex));
                    slean_meta_arena::throw_lean(runtime)
                }
                None => Ok(None),
            }
        }
    }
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
/// declarations and instances added (each variable named as Meta's `mkFreshFVarId` names it,
/// [`SimpHost::fvar_name`], or `_simp_local.i` where the engine did not follow Meta's names), the
/// encodings of the variables, and the variables by those names.
struct Locals {
    meta_ctx: lean_types::lean::meta::basic::Context,
    memo: FxHashMap<ExprId, Expr>,
    names: FxHashMap<NameId, ExprId>,
}

impl Locals {
    /// The engine's open binders' variables, in order, over `re`'s context; `None` where one's
    /// declaration cannot be encoded.
    fn of(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, re: &Reentry) -> Option<Locals> {
        use lean_types::lean::expr::{BinderInfo as LBI, FVarId as LFVarId, FVarIdApi as _};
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
            // A variable opened where the engine does not follow Meta's names (a `dsimp`'s
            // binder) takes one of its own, which no name Meta makes can be.
            let n = match <MetaCtx as slean_meta_arena::simp_arith::ArithHost>::fvar_name(
                chk,
                FVarId(i),
            ) {
                Some(n) => n,
                None => {
                    let own = Name::num(
                        Name::str(Name::anonymous(), lean_obj::LString::new("_simp_local")),
                        lean_obj::Nat::from_u64(u64::from(i)),
                    );
                    chk.ctx.name_id(&mut chk.st, &own)
                }
            };
            vars.push((x, d, n));
        }
        let mut memo = FxHashMap::default();
        let mut names = FxHashMap::default();
        let mut lctx = re.meta_ctx.lctx().clone();
        for (x, d, n) in &vars {
            let id = LFVarId::mk(chk.ctx.name_obj(&chk.st, *n));
            let user = chk.ctx.name_obj(&chk.st, d.name);
            let ty = encode(chk, d.ty, &mut memo)?;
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
            memo.insert(*x, Expr::fvar(id));
            names.insert(*n, *x);
        }
        // The binders' instances the engine's telescopes kept aside (`withNewLocalInstances`).
        let mut insts = re.meta_ctx.local_instances().clone();
        for (cls, x) in chk.ctx.outside_local_insts.clone() {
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
    let id = with_locals(chk, names, &x, &mut FxHashMap::default())?;
    import_mvars(chk, mctx, names, id).then_some(id)
}

/// `x` decoded, a free variable named in `names` decoded as that engine variable: the decoder
/// decodes what has no free variable (and the other free variables); the rest is rebuilt here
/// (memoized by object).
fn with_locals(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    names: &FxHashMap<NameId, ExprId>,
    x: &Expr,
    memo: &mut FxHashMap<usize, ExprId>,
) -> Option<ExprId> {
    use lean_types::expr_data::ExprDataApi as _;
    use lean_types::lean::expr::{BinderInfo as LBI, ExprView as V, FVarIdApi as _};
    let decode = |chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
                  x: &Expr|
     -> Option<ExprId> { chk.ctx.dec.expr(&mut chk.st, x.as_obj()) };
    if names.is_empty() || !x.has_fvar() {
        return decode(chk, x);
    }
    if let Some(&id) = memo.get(&x.as_obj().addr()) {
        return Some(id);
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
            match names.get(&n) {
                Some(&v) => v,
                None => decode(chk, x)?,
            }
        }
        V::App { r#fn, arg } => {
            let f = with_locals(chk, names, r#fn, memo)?;
            let a = with_locals(chk, names, arg, memo)?;
            chk.st.mk_app(f, a)
        }
        V::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let n = chk.ctx.name_id(&mut chk.st, binder_name);
            let d = with_locals(chk, names, binder_type, memo)?;
            let b = with_locals(chk, names, body, memo)?;
            chk.st.mk_lam(n, d, b, bi(&binder_info))
        }
        V::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let n = chk.ctx.name_id(&mut chk.st, binder_name);
            let d = with_locals(chk, names, binder_type, memo)?;
            let b = with_locals(chk, names, body, memo)?;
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
            let t = with_locals(chk, names, r#type, memo)?;
            let v = with_locals(chk, names, value, memo)?;
            let b = with_locals(chk, names, body, memo)?;
            chk.st.mk_let(n, t, v, b, nondep)
        }
        V::Mdata { data_0, expr } => {
            // The map as the decoder numbers it (by its object), over the term rebuilt here.
            let shell = Expr::mdata(data_0.clone(), Expr::bvar(lean_obj::Nat::small(0)));
            let s = decode(chk, &shell)?;
            let TExprView::MData(m, _) = chk.st.expr_view(s) else {
                return None;
            };
            let b = with_locals(chk, names, expr, memo)?;
            chk.st.mk_mdata(m, b)
        }
        V::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            let n = chk.ctx.name_id(&mut chk.st, type_name);
            let s = with_locals(chk, names, r#struct, memo)?;
            let i = chk.ctx.dec.proj_idx(idx)?;
            chk.st.mk_proj(n, i, s)
        }
        _ => decode(chk, x)?,
    };
    memo.insert(x.as_obj().addr(), id);
    Some(id)
}

/// A metavariable the engine made, declared to Lean before a call hands it a term naming it
/// ([`exports_of`]).
struct Export {
    term: ExprId,
    id: lean_types::lean::expr::MVarId,
    ty: Expr,
    kind: lean_types::lean::metavar_context::MetavarKind,
    num_scope_args: u32,
    lctx: lean_types::lean::local_context::LocalContext,
    insts: lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>,
    instance_typed: bool,
}

/// The metavariables of `e` the engine made, and those their types name, in the order the engine
/// made them (each type names only earlier ones), as Lean would have them had Meta's run made
/// them: at their local context (the call's, less the variables each lacks), their types encoded,
/// their names the engine's (Meta's generator's). `None` where one cannot be: at another depth,
/// delayed-assigned, or under a binder the call is no longer under. (The universe metavariables
/// they name that Lean lacks are [`level_exports_of`].)
fn exports_of(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    locals: &mut Locals,
    e: ExprId,
) -> Option<Vec<Export>> {
    use lean_types::lean::expr::ExprView as V;
    use lean_types::lean::meta::basic::ContextApi as _;
    use lean_types::lean::metavar_context::{LocalInstanceApi as _, MetavarKind as K};
    use slean_meta_arena::ArenaCtx as _;
    let mut found: Vec<(ExprId, slean_meta_arena::MVarDecl, ExprId)> = Vec::new();
    let mut todo = vec![e];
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
            if found.iter().any(|(t, _, _)| *t == m) {
                continue;
            }
            let d = chk.ctx.mctx().decl(m)?.clone();
            let ty = slean_meta_arena::inst(chk, d.ty);
            todo.push(ty);
            found.push((m, d, ty));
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
    if found.iter().any(|(m, _, _)| !order.contains_key(m)) {
        return None;
    }
    found.sort_by_key(|(m, _, _)| order[m]);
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
    for (m, d, ty) in found {
        if chk.ctx.mctx().read_only(&d)
            || chk.ctx.mctx().is_delayed_assigned(m)
            || !d.lctx.iter().all(|k| fvars.iter().any(|(c, _)| c == k))
        {
            return None;
        }
        let mut lctx = locals.meta_ctx.lctx().clone();
        for (k, id) in &fvars {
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
        out.push(Export {
            term: m,
            id: lean_types::lean::expr::MVarId::mk(chk.ctx.name_obj(&chk.st, n)),
            ty,
            kind: match d.kind {
                slean_meta_arena::MVarKind::Natural => K::Natural,
                slean_meta_arena::MVarKind::Synthetic => K::Synthetic,
                slean_meta_arena::MVarKind::SyntheticOpaque => K::SyntheticOpaque,
            },
            num_scope_args: d.num_scope_args,
            lctx,
            insts,
            instance_typed: d.instance_typed,
        });
    }
    Some(out)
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

/// The universe metavariables the engine made that `e` and the types of `exports` name and Lean
/// lacks, in the order the engine made them, to be declared to Lean with the call
/// (`addLevelMVarDecl`), as Meta's run would have made them in Lean's context; Lean's from then
/// on (a later call finds them declared). `None` where one cannot be: not one the engine made, or
/// not assignable at the engine's depth.
fn level_exports_of(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    lean: &lean_types::lean::metavar_context::MetavarContext,
    e: ExprId,
    exports: &[Export],
) -> Option<Vec<lean_types::lean::level::LevelMVarId>> {
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    use slean_meta_arena::ArenaCtx as _;
    let mut terms = vec![e];
    for x in exports {
        let ty = chk.ctx.mctx().decl(x.term)?.ty;
        terms.push(slean_meta_arena::inst(chk, ty));
    }
    let mut lacking: Vec<NameId> = Vec::new();
    for t in terms {
        mvars_all(
            chk,
            t,
            |_, _| true,
            |chk, n| {
                let id = lean_types::lean::level::LevelMVarId::mk(chk.ctx.name_obj(&chk.st, n));
                if lean.l_decls().find(&id).is_none() && !lacking.contains(&n) {
                    lacking.push(n);
                }
                true
            },
        );
    }
    if lacking.is_empty() {
        return Some(Vec::new());
    }
    let created: Vec<slean_term::LevelId> =
        chk.ctx.mctx().created_lmvars().map(|d| d.level).collect();
    let mut out = Vec::with_capacity(lacking.len());
    for l in created {
        let TLevelView::MVar(n) = chk.st.level_view(l) else {
            continue;
        };
        if lacking.contains(&n) {
            if !chk.ctx.mctx().level_assignable(l) {
                return None;
            }
            out.push(lean_types::lean::level::LevelMVarId::mk(
                chk.ctx.name_obj(&chk.st, n),
            ));
        }
    }
    (out.len() == lacking.len()).then_some(out)
}

/// `levels` and `exports` declared in Meta's metavariable context (`addLevelMVarDecl`, then
/// `addExprMVarDecl` and `markAsInstanceTyped`).
fn declare(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    levels: &[lean_types::lean::level::LevelMVarId],
    exports: &[Export],
) {
    use crate::meta::basic::MetaOps as _;
    use crate::simp::runtime::SimpOps as _;
    for id in levels {
        sm.meta_m().modify_mctx(|mctx| {
            crate::data::vocab::metavar_context::add_level_mvar_decl(mctx, id.clone())
        });
    }
    for x in exports {
        sm.meta_m().modify_mctx(|mctx| {
            let mctx = crate::data::vocab::metavar_context::add_expr_mvar_decl(
                mctx,
                x.id.clone(),
                Name::anonymous(),
                x.lctx.clone(),
                x.insts.clone(),
                x.ty.clone(),
                x.kind,
                lean_obj::Nat::small(x.num_scope_args as usize),
            );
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
/// one cannot be (a delayed assignment, a value that does not decode), and the answer is refused.
fn take_exports(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    mctx: &lean_types::lean::metavar_context::MetavarContext,
    names: &FxHashMap<NameId, ExprId>,
    exports: &[Export],
) -> bool {
    use slean_meta_arena::ArenaCtx as _;
    let mut values = Vec::new();
    for x in exports {
        if crate::meta::meta_basic::mctx_delayed_assignment(mctx, &x.id).is_some() {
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

/// The local context `lctx` of a metavariable a closure made under the engine's binders, by
/// code: the question's variables (a prefix of its context) and the binders' (named in `names`,
/// as [`Locals::of`] named them); `None` where it has a variable the closure opened.
fn binder_lctx(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    names: &FxHashMap<NameId, ExprId>,
    lctx: &lean_types::lean::local_context::LocalContext,
) -> Option<std::rc::Rc<[u32]>> {
    use lean_types::lean::expr::FVarIdApi as _;
    let mut base: FxHashMap<NameId, u32> = FxHashMap::default();
    for &k in chk.ctx.arena.base_lctx.clone().iter() {
        let o = chk.ctx.dec.fvar_objs.get(k as usize)?.clone();
        let n = <lean_types::lean::expr::FVarId as Value>::cast_ref(&o)
            .name()
            .clone();
        base.insert(chk.ctx.name_id(&mut chk.st, &n), k);
    }
    let mut codes = Vec::new();
    for id in crate::data::vocab::local_context::get_fvar_ids(lctx).iter() {
        let n = chk.ctx.name_id(&mut chk.st, id.name());
        match names.get(&n) {
            Some(&x) => {
                let TExprView::FVar(FVarId(i)) = chk.st.expr_view(x) else {
                    return None;
                };
                codes.push(i | slean_meta_arena::LOCAL_FVAR);
            }
            None => codes.push(*base.get(&n)?),
        }
    }
    Some(codes.into())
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
                fvars.push(with_locals(chk, names, fv, &mut FxHashMap::default())?);
            }
            let pending = Expr::mvar(da.mvar_id_pending().clone());
            let pending = with_locals(chk, names, &pending, &mut FxHashMap::default())?;
            Some(slean_meta_arena::DelayedAssign { fvars, pending })
        }
    };
    let d = crate::meta::meta_basic::mctx_find_decl(mctx, &id)?;
    let (lctx, scope) = if names.is_empty() {
        let (lctx, scope) = chk.ctx.dec.lctx_scope(&mut chk.st, d.lctx());
        // Its local context is the question's (or a prefix of it); or, for a synthetic opaque
        // metavariable, which the engine never assigns (a delayed assignment's pending one), one
        // with variables the closure opened, kept as Lean has it for the write-back.
        let base = &chk.ctx.arena.base_lctx;
        if !lctx.iter().all(|k| base.contains(k)) {
            if d.kind() as u8 != 2 {
                return None;
            }
            if !chk.ctx.mvar_lctxs.iter().any(|(c, _)| **c == *lctx) {
                chk.ctx.mvar_lctxs.push((lctx.clone(), d.lctx().clone()));
            }
        }
        (lctx, scope)
    } else {
        let lctx = binder_lctx(chk, names, d.lctx())?;
        let scope = slean_meta_arena::ScopeSet::new(lctx.clone());
        (lctx, scope)
    };
    let p = crate::meta::imports::instantiate_mvars_core(mctx.clone(), d.r#type().clone());
    let ty = with_locals(chk, names, p.fst(), &mut FxHashMap::default())?;
    chk.ctx.arena.add_decl(
        slean_meta_arena::MVarDecl {
            term: m,
            ty,
            lctx,
            scope,
            kind: match d.kind() as u8 {
                0 => slean_meta_arena::MVarKind::Natural,
                1 => slean_meta_arena::MVarKind::Synthetic,
                _ => slean_meta_arena::MVarKind::SyntheticOpaque,
            },
            depth: d.depth().to_u64().unwrap_or(0) as u32,
            num_scope_args: d.num_scope_args().to_u64().unwrap_or(0) as u32,
            instance_typed: mctx.instance_typed_m_vars().contains(&id),
        },
        None,
    );
    if let Some(d) = delayed {
        chk.ctx.arena.add_delayed(m, d);
    }
    chk.ctx.mvar_ids.push((m, id));
    Some(ty)
}
