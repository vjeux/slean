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

/// `indentD ex.toMessageData` of the exception the engine unwinds for ([`THROWN`]).
pub(super) fn thrown_message() -> Option<lean_types::lean::message::MessageData> {
    let ex = THROWN.with(|t| t.borrow().clone())?;
    Some(crate::core::rt::message::indent_d(
        crate::core::rt::imports::exception_to_message_data(ex),
    ))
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
/// `simp_ctx`, its names after the engine's: its answer or its exception. What it wrote stays, as in
/// Lean.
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
    re.advance_ngen(chk.ctx.arena.ngen.idx);
    re.modify_mctx(|mctx| {
        use lean_types::lean::metavar_context::MetavarContextApi as _;
        mctx.with_mvar_counter(lean_obj::Nat::from_u64(chk.ctx.arena.mvar_counter))
    });
    // Its Meta questions start sessions of their own, `Meta.check` and the elaborator the ported
    // code (`DEPTH`). spec 044 FR3: both counts are lowered when it returns or unwinds; left raised,
    // they made every later call on the thread, another session's included, take that path.
    let _running = (
        slean_base::scoped::raise(&IN_CLOSURE),
        slean_base::scoped::raise(&DEPTH),
    );
    // What it prints comes where the engine is in what the engine prints.
    let printing = chk.ctx.recorder.is_some();
    let outer =
        printing.then(|| re.swap_traces(crate::core::rt::imports::persistent_array_empty()));
    let r = filed.and_then(|()| re.run(meta_ctx, simp_ctx, depth, f));
    if let Some(outer) = outer {
        let printed = re.swap_traces(outer);
        super::super::arena_trace::lean_printed(chk, printed);
    }
    r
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
    chk.ctx.arena.mvar_counter = {
        use lean_types::lean::meta::basic::StateApi as _;
        use lean_types::lean::metavar_context::MetavarContextApi as _;
        st.mctx().mvar_counter().to_u64().unwrap_or(u64::MAX)
    };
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
    let out = in_lean(chk, &re, &re.meta_ctx, &re.simp_ctx, |sm| realize(sm, r));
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

/// Whether a closure the engine handed a term to is running.
pub(crate) fn in_closure() -> bool {
    IN_CLOSURE.with(|c| c.get() > 0)
}

/// The `SimpM` a native call answers for, to re-enter: its contexts, and new references to its
/// state cells (`Layer::state_ref`), so that a closure's effects land where Meta's own would.
pub(crate) struct Reentry {
    methods: Methods,
    pub(super) simp_ctx: SimpContext,
    pub(super) simp_st: LeanRef<SimpState>,
    pub(super) meta_ctx: lean_types::lean::meta::basic::Context,
    pub(super) meta_st: LeanRef<MetaState>,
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
    pub(super) fn run<R>(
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

    /// `modifyMCtx f`: the metavariable context moved out of the state, so that `f` updates it in
    /// place.
    fn modify_mctx(
        &self,
        f: impl FnOnce(
            lean_types::lean::metavar_context::MetavarContext,
        ) -> lean_types::lean::metavar_context::MetavarContext,
    ) {
        update_field(&self.meta_st, 0, |m| f(Value::from_obj(m)).into_obj());
    }

    /// Core's trace state with `traces` in it: those it had.
    fn swap_traces(
        &self,
        traces: lean_types::lean::data::persistent_array::PersistentArray<
            lean_types::lean::util::trace::TraceElem,
        >,
    ) -> lean_types::lean::data::persistent_array::PersistentArray<
        lean_types::lean::util::trace::TraceElem,
    > {
        use lean_types::lean::core_m::StateApi as _;
        use lean_types::lean::util::trace::TraceStateApi as _;
        let had = self.core_st.get().trace_state().traces().clone();
        self.core_st.modify(|s| {
            let ts = s.trace_state().clone().with_traces(traces);
            s.with_trace_state(ts)
        });
        had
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

/// `modify fun s => { s with f := g s.f }` for the state's `i`th field `f`, moved out of the state, so
/// that `g` updates it in place.
pub(super) fn update_field<S: Value>(st: &LeanRef<S>, i: usize, g: impl FnOnce(Obj) -> Obj) {
    st.modify(|s| {
        let mut o = s.into_obj();
        {
            let mut c = o.make_mut().expect("a state: a constructor");
            let field = c.take(i);
            c.set(i, g(field));
        }
        S::from_obj(o)
    });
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
    call_with(chk, e, None, false, run, |chk, mctx, names, o| {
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
    call_with(chk, e, None, false, run, |chk, mctx, names, o| {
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
    call_with(chk, e, Some(ctx), false, run, |chk, mctx, names, o| {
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
    call_with(chk, ty, None, false, run, |chk, mctx, names, o| {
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
    call_with(chk, e, Some(ctx), true, run, decode_step)
}

/// The closure `f` run by Lean on `e`, in the `SimpM` the native call answers for (at the
/// `Simp.Context` `ctx` where the engine has moved it): its answer, read by `read` in Lean's
/// metavariable context after it with the engine's variables by their names. The metavariables the
/// term names are Lean's too, with the values the engine gave them ([`share_mvars`]), in the local
/// context of the binders the engine is under ([`Locals`]); the names are shared both ways (each
/// side's generator moved past the other's); those the answer names are the engine's too
/// ([`import_mvars`]), and the values the closure gave the metavariables it found
/// ([`assignments_since`]: Meta keeps them). The closure finds the run's `Simp.State`, and what it
/// writes there is the run's from then on ([`state`]). Where the closure throws, what it wrote stays
/// too, and its exception unwinds the engine ([`unwind`]) to the run's caller, unless a `try … catch`
/// of Lean's simp catches it. `None` where the engine cannot take the answer: the run declines.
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
    call_with(chk, e, ctx, true, run, read)
}

/// [`call`] with `run` in place of a Lean closure: Rust code of Lean's (a port), given the term.
/// `stateful`: it reads or writes the `Simp.State`.
fn call_with<T>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    ctx: Option<slean_meta_arena::simp::CallCtx>,
    stateful: bool,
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
    MCtxScope::note(chk, &re);
    let Some(locals) = Locals::of(chk, &re) else {
        return Ok(None);
    };
    let Some(eo) = shared(chk, &re, &locals, e) else {
        return Ok(None);
    };
    // The proofs `withNewLemmas` added, as the closure's context names them.
    let mut new_lemmas = Vec::new();
    for &x in ctx.as_ref().map_or(&[][..], |c| &c.new_lemmas[..]) {
        match shared(chk, &re, &locals, x) {
            Some(x) => new_lemmas.push(x),
            None => return Ok(None),
        }
    }
    let simp_ctx = match ctx {
        None => re.simp_ctx.clone(),
        Some(c) => {
            let parent = match c.parent {
                None => None,
                Some(p) => match shared(chk, &re, &locals, p) {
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
    if stateful && let Err(ex) = state::hand_over(chk, state::For::Call(&locals)) {
        return unwind(ex);
    }
    // The engine's metavariable depths, which the closure runs at too: called from inside the
    // engine's `withNewMCtxDepth` (`tryTheorem`'s, a congruence theorem's), it finds the outer
    // metavariables read-only, as Meta's call does. Meta's depths are put back after.
    let depths = {
        use slean_meta_arena::ArenaCtx as _;
        let m = chk.ctx.mctx();
        (m.depth, m.level_assign_depth)
    };
    let mut found = None;
    let out = in_lean(chk, &re, &locals.meta_ctx, &simp_ctx, |sm| {
        use crate::meta::basic::MetaOps as _;
        use crate::simp::runtime::SimpOps as _;
        let lean_depths = set_mctx_depths(sm, depths);
        found = Some(sm.meta_m().mctx());
        let r = with_new_lemmas(sm, &new_lemmas, |sm| run(sm, eo));
        set_mctx_depths(sm, lean_depths);
        r
    });
    if stateful {
        state::take_back(chk);
    }
    let mctx = re.meta_st.get().mctx().clone();
    let out = match out {
        Ok(o) => {
            let taken = read(chk, &mctx, &locals.names, &o).and_then(|answer| {
                let found = found.as_ref()?;
                assignments_since(chk, found, &mctx, &locals.names).map(|a| (answer, a))
            });
            let Some((answer, assigned)) = taken else {
                return Ok(None);
            };
            assigned.assign(chk);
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

/// The variables of the binders the engine is under, in order, each with its name: the one Meta's
/// `mkFreshFVarId` gives it, or, where the engine doesn't follow Meta's names (a `dsimp`'s binder), one
/// of its own that Meta never makes.
fn open_binders(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> Vec<(ExprId, NameId)> {
    use slean_meta_arena::{ArenaCtx as _, LOCAL_FVAR, simp_arith::ArithHost};
    let codes = chk.ctx.mctx().open_locals().to_vec();
    let codes = codes.into_iter().filter(|c| c & LOCAL_FVAR != 0);
    codes
        .map(|c| {
            let i = c & !LOCAL_FVAR;
            let n = match <MetaCtx as ArithHost>::fvar_name(chk, FVarId(i)) {
                Some(n) => n,
                None => {
                    let own = Name::num(
                        Name::str(Name::anonymous(), lean_obj::LString::new("_simp_local")),
                        lean_obj::Nat::from_u64(u64::from(i)),
                    );
                    chk.ctx.name_id(&mut chk.st, &own)
                }
            };
            (chk.st.mk_fvar(FVarId(i)), n)
        })
        .collect()
}

/// [`open_binders`] by name, for a term of Lean's ([`decode_term`]); [`encoded`] has them too from here
/// on.
pub(super) fn open_names(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
) -> FxHashMap<NameId, ExprId> {
    use lean_types::lean::expr::FVarIdApi as _;
    let open = open_binders(chk);
    for &(x, n) in &open {
        if !seed(chk).encoded.contains_key(&x) {
            let id = lean_types::lean::expr::FVarId::mk(chk.ctx.name_obj(&chk.st, n));
            seed(chk).encoded.insert(x, Expr::fvar(id));
        }
    }
    open.into_iter().map(|(x, n)| (n, x)).collect()
}

/// Lean's term for `e`.
pub(super) fn encoded(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> Option<Expr> {
    let mut memo = std::mem::take(&mut seed(chk).encoded);
    let x = encode(chk, e, &mut memo);
    seed(chk).encoded = memo;
    x
}

/// [`encoded`], its metavariables Lean's ([`share_mvars`]): `e` as it is or, where one of them cannot
/// be Lean's, instantiated.
fn shared(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    re: &Reentry,
    locals: &Locals,
    e: ExprId,
) -> Option<Expr> {
    if share_mvars(chk, re, locals, &[e]) {
        return encoded(chk, e);
    }
    let e = slean_meta_arena::inst(chk, e);
    share_mvars(chk, re, locals, &[e]).then(|| encoded(chk, e))?
}

/// The binders the engine is under, handed over with a term: the Meta context with their
/// declarations and instances added (each variable named as Meta's `mkFreshFVarId` names it,
/// [`SimpHost::fvar_name`], or `_simp_local.i` where the engine did not follow Meta's names), and the
/// variables by those names.
pub(super) struct Locals {
    meta_ctx: lean_types::lean::meta::basic::Context,
    names: FxHashMap<NameId, ExprId>,
}

impl Locals {
    /// The engine's open binders' variables, in order, over `re`'s context; `None` where one's
    /// declaration cannot be encoded.
    pub(super) fn of(
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        re: &Reentry,
    ) -> Option<Locals> {
        use lean_types::lean::expr::{BinderInfo as LBI, FVarId as LFVarId, FVarIdApi as _};
        use lean_types::lean::meta::basic::ContextApi as _;
        use lean_types::lean::metavar_context::{LocalInstance, LocalInstanceApi as _};
        let names = open_names(chk);
        let mut lctx = re.meta_ctx.lctx().clone();
        for (x, n) in &open_binders(chk) {
            let d = chk.local_decl(*x)?;
            let id = LFVarId::mk(chk.ctx.name_obj(&chk.st, *n));
            let user = chk.ctx.name_obj(&chk.st, d.name);
            let ty = encoded(chk, d.ty)?;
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
                    let v = encoded(chk, v)?;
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
        }
        // The binders' instances the engine's telescopes kept aside (`withNewLocalInstances`).
        let mut insts = re.meta_ctx.local_instances().clone();
        for (cls, x) in chk.ctx.outside_local_insts.clone() {
            if let Some(f) = encoded(chk, x) {
                insts = insts.push(LocalInstance::mk(chk.ctx.name_obj(&chk.st, cls), f));
            }
        }
        let meta_ctx = crate::core::rt::core_m::copy_of(&re.meta_ctx)
            .with_lctx(lctx)
            .with_local_instances(insts);
        Some(Locals { meta_ctx, names })
    }
}

/// The values code of Lean's gave the metavariables of `found`, the metavariable context it started
/// from, which became `mctx`, decoded: Meta keeps a discharger's or a type class search's
/// assignments, and so does the engine ([`Assigned::assign`]). `None` where one does not decode, and
/// the answer is refused.
fn assignments_since(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    found: &lean_types::lean::metavar_context::MetavarContext,
    mctx: &lean_types::lean::metavar_context::MetavarContext,
    names: &FxHashMap<NameId, ExprId>,
) -> Option<Assigned> {
    use lean_types::lean::expr::MVarIdApi as _;
    use lean_types::lean::level::LevelMVarIdApi as _;
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    let mut new = Vec::new();
    mctx.e_assignment()
        .changed_since(found.e_assignment(), |id, v| {
            new.push((id.clone(), v.clone()))
        });
    let mut exprs = Vec::new();
    for (id, v) in new {
        // One the code made: the engine asks Lean's context for it where an answer names it.
        if crate::meta::meta_basic::mctx_find_decl(found, &id).is_none() {
            continue;
        }
        let n = chk.ctx.name_id(&mut chk.st, id.name());
        chk.ctx.dec.mvar_ids.entry(n).or_insert(id);
        let m = chk.st.mk_mvar(n);
        if chk.ctx.decode_mvar_self(&mut chk.st, m) && chk.ctx.arena.value(m).is_none() {
            exprs.push((m, decode_term(chk, mctx, names, &v)?));
        }
    }
    let mut new = Vec::new();
    mctx.l_assignment()
        .changed_since(found.l_assignment(), |id, v| {
            new.push((id.clone(), v.clone()))
        });
    let mut levels = Vec::new();
    for (id, v) in new {
        if found.l_decls().find(&id).is_none() {
            continue;
        }
        let n = chk.ctx.name_id(&mut chk.st, id.name());
        chk.ctx.dec.lmvar_ids.entry(n).or_insert(id);
        let l = chk.st.mk_level_mvar(n);
        if !chk.ctx.decode_level_mvar_self(&mut chk.st, l) || chk.ctx.arena.level_value(l).is_some()
        {
            continue;
        }
        // The value decoded as the universe of a sort: the decoder reads levels in terms.
        let s = decode_term(chk, mctx, names, &Expr::sort(v))?;
        let TExprView::Sort(v) = chk.st.expr_view(s) else {
            return None;
        };
        levels.push((l, v));
    }
    Some(Assigned { exprs, levels })
}

/// The assignments [`assignments_since`] decoded.
struct Assigned {
    exprs: Vec<(ExprId, ExprId)>,
    levels: Vec<(slean_term::LevelId, slean_term::LevelId)>,
}

impl Assigned {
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

/// `x` decoded by the lent decoder, the engine's variables (by their names, `names`) given back, and
/// the metavariables the closure made that it names declared to the engine ([`import_mvars`]): `None`
/// where it cannot be.
pub(super) fn decode_term(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    mctx: &lean_types::lean::metavar_context::MetavarContext,
    names: &FxHashMap<NameId, ExprId>,
    x: &Expr,
) -> Option<ExprId> {
    let id = with_locals(chk, names, x, &mut FxHashMap::default())?;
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

/// Gives Lean's metavariable context the metavariables `terms` name, as Meta's run of the call has them
/// where the engine is: those the engine made are declared, in the order it made them, with their
/// names, at their local context (the call's, less the variables each lacks) and their depth (an outer
/// theorem's is read-only to the call), and each has the value the engine gave it; those their types and
/// values name too. `false` where one cannot be, and then nothing changed: under a binder the call is no
/// longer under, or with a delayed assignment. ([`MCtxScope::note`] has run.)
pub(super) fn share_mvars(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    re: &Reentry,
    locals: &Locals,
    terms: &[ExprId],
) -> bool {
    use crate::data::vocab::metavar_context as lean_mctx;
    use lean_types::lean::meta::basic::StateApi as _;
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    use slean_meta_arena::ArenaCtx as _;
    let mut todo = terms.to_vec();
    todo.retain(|&t| chk.st.expr(t).has_mvar());
    if todo.is_empty() {
        return true;
    }
    let lean = re.meta_st.get().mctx().clone();
    let (mut made, mut values) = (Vec::new(), Vec::new());
    let (mut levels, mut level_values) = (Vec::new(), Vec::new());
    let mut seen = rustc_hash::FxHashSet::default();
    let mut seen_levels = rustc_hash::FxHashSet::default();
    while let Some(x) = todo.pop() {
        let (mut ms, mut ls) = (Vec::new(), Vec::new());
        mvars_all(
            chk,
            x,
            |_, m| {
                ms.extend(seen.insert(m).then_some(m));
                true
            },
            |_, n| {
                ls.extend(seen_levels.insert(n).then_some(n));
                true
            },
        );
        for m in ms {
            // (One of the question's may be read here for the first time.)
            if !chk.ctx.decode_mvar_self(&mut chk.st, m) {
                return false;
            }
            let known = chk.ctx.mvar_ids.iter().find(|(t, _)| *t == m);
            let id = match known {
                Some((_, id)) if lean.e_assignment().find(id).is_some() => continue,
                Some((_, id)) => id.clone(),
                None => {
                    let d = chk.ctx.mctx().decl(m).expect("a declaration").clone();
                    let TExprView::MVar(n) = chk.st.expr_view(m) else {
                        return false;
                    };
                    if chk.ctx.mctx().is_delayed_assigned(m) {
                        return false;
                    }
                    let id = lean_types::lean::expr::MVarId::mk(chk.ctx.name_obj(&chk.st, n));
                    todo.push(d.ty);
                    made.push((d, id.clone()));
                    id
                }
            };
            if let Some(v) = chk.ctx.mctx().value(m) {
                todo.push(v);
                values.push((id, v));
            }
        }
        for n in ls {
            let l = chk.st.mk_level_mvar(n);
            let id = lean_types::lean::level::LevelMVarId::mk(chk.ctx.name_obj(&chk.st, n));
            if lean.l_decls().find(&id).is_none() {
                let Some((at, d)) = chk.ctx.mctx().level_decl(l) else {
                    return false;
                };
                levels.push((at, id.clone(), d.depth));
            }
            if lean.l_assignment().find(&id).is_none()
                && let Some(v) = chk.ctx.mctx().level_value(l)
            {
                todo.push(chk.st.mk_sort(v));
                level_values.push((id, encode_level(chk, v)));
            }
        }
    }
    made.sort_by_key(|(d, _)| chk.ctx.mctx().decl_index(d.term));
    levels.sort_by_key(|&(at, ..)| at);
    let mut decls = Vec::with_capacity(made.len());
    for (d, id) in made {
        let Some(decl) = lean_decl(chk, locals, &d) else {
            return false;
        };
        decls.push((id, decl, d.depth, d.instance_typed));
    }
    let mut assigned = Vec::with_capacity(values.len());
    for (id, v) in values {
        let Some(v) = encoded(chk, v) else {
            return false;
        };
        assigned.push((id, v));
    }
    let terms = decls.iter().map(|(id, d, ..)| (d.term, id.clone()));
    chk.ctx.mvar_ids.extend(terms);
    drop(lean);
    re.modify_mctx(|mut mctx| {
        let here = mctx.depth().clone();
        for (_, id, depth) in levels {
            mctx = mctx.with_depth(lean_obj::Nat::small(depth as usize));
            mctx = lean_mctx::add_level_mvar_decl(mctx, id);
        }
        for (id, d, depth, instance_typed) in decls {
            mctx = mctx
                .with_depth(lean_obj::Nat::small(depth as usize))
                .with_mvar_counter(lean_obj::Nat::from_u64(d.index));
            mctx = lean_mctx::add_expr_mvar_decl(
                mctx,
                id.clone(),
                d.user_name,
                d.lctx,
                d.insts,
                d.ty,
                d.kind,
                lean_obj::Nat::small(d.num_scope_args as usize),
            );
            if instance_typed {
                let (b, m) = (Obj::boxed(0), mctx.into_obj());
                mctx = Value::from_obj(lean_mctx::generic::lambdas::mark_instance_typed_lam_0(
                    b.clone(),
                    b,
                    id.into_obj(),
                    m,
                ));
            }
        }
        for (id, v) in level_values {
            mctx = lean_mctx::assign_level_mvar_exp(mctx, id, v);
        }
        for (id, v) in assigned {
            mctx = lean_mctx::assign_exp(mctx, id, v);
        }
        mctx.with_depth(here)
    });
    true
}

/// A metavariable of the engine's as Lean declares it.
struct LeanDecl {
    term: ExprId,
    /// `MetavarDecl.index`
    index: u64,
    user_name: Name,
    ty: Expr,
    kind: lean_types::lean::metavar_context::MetavarKind,
    num_scope_args: u32,
    lctx: lean_types::lean::local_context::LocalContext,
    insts: lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>,
}

/// `d` as Lean declares it where the engine is under the binders of `locals`; `None` where its local
/// context has a variable that isn't there.
fn lean_decl(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    locals: &Locals,
    d: &slean_meta_arena::MVarDecl,
) -> Option<LeanDecl> {
    use lean_types::lean::expr::ExprView as V;
    use lean_types::lean::meta::basic::ContextApi as _;
    use lean_types::lean::metavar_context::{LocalInstanceApi as _, MetavarKind as K};
    use slean_meta_arena::{ArenaCtx as _, LOCAL_FVAR};
    let here = chk.ctx.mctx().current_lctx();
    let mut lctx = locals.meta_ctx.lctx().clone();
    let mut insts = locals.meta_ctx.local_instances().clone();
    if *here != *d.lctx {
        if !d.lctx.iter().all(|k| here.contains(k)) {
            return None;
        }
        for &k in here.iter().filter(|k| !d.lctx.contains(k)) {
            let id = if k & LOCAL_FVAR != 0 {
                let x = chk.st.mk_fvar(FVarId(k & !LOCAL_FVAR));
                match encoded(chk, x)?.view() {
                    V::Fvar { fvar_id } => fvar_id.clone(),
                    _ => return None,
                }
            } else {
                <lean_types::lean::expr::FVarId as Value>::cast_ref(
                    chk.ctx.dec.fvar_objs.get(k as usize)?,
                )
                .clone()
            };
            lctx = crate::data::vocab::local_context::erase(lctx, &id);
        }
        insts = insts
            .iter()
            .filter(|li| match li.fvar().view() {
                V::Fvar { fvar_id } => crate::data::vocab::local_context::contains(&lctx, fvar_id),
                _ => true,
            })
            .cloned()
            .collect();
    }
    let made = chk.ctx.mctx().created_mvar_indices();
    let index = made.iter().rev().find(|(t, ..)| *t == d.term)?.1;
    Some(LeanDecl {
        term: d.term,
        index,
        user_name: chk.ctx.name_obj(&chk.st, d.user_name),
        ty: encoded(chk, d.ty)?,
        kind: match d.kind {
            slean_meta_arena::MVarKind::Natural => K::Natural,
            slean_meta_arena::MVarKind::Synthetic => K::Synthetic,
            slean_meta_arena::MVarKind::SyntheticOpaque => K::SyntheticOpaque,
        },
        num_scope_args: d.num_scope_args,
        lctx,
        insts,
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
            let value = match mctx.l_assignment().find(&id) {
                None => None,
                Some(v) => {
                    let Some(s) = with_locals(
                        chk,
                        names,
                        &Expr::sort(v.clone()),
                        &mut FxHashMap::default(),
                    ) else {
                        return false;
                    };
                    let TExprView::Sort(v) = chk.st.expr_view(s) else {
                        return false;
                    };
                    todo.push(s);
                    Some(v)
                }
            };
            let depth = depth as u32;
            let d = slean_meta_arena::LMVarDecl { level, depth };
            chk.ctx.arena.add_level_decl(d, value);
        }
        for m in new {
            // One of the question's, or one another term named.
            if chk.ctx.decode_mvar_self(&mut chk.st, m) {
                continue;
            }
            let Some((ty, value)) = import_mvar(chk, mctx, names, m) else {
                return false;
            };
            todo.push(ty);
            todo.extend(value);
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
/// declares it again), with the value it has; its type and that value, or `None` where it cannot be
/// (see [`import_mvars`]). Made under
/// the engine's binders (`names`), its local context names their variables: the engine's
/// `mkLambdaFVars` then reverts them as Meta's `elimMVarDeps` would.
fn import_mvar(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    mctx: &lean_types::lean::metavar_context::MetavarContext,
    names: &FxHashMap<NameId, ExprId>,
    m: ExprId,
) -> Option<(ExprId, Option<ExprId>)> {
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
    let ty = with_locals(chk, names, d.r#type(), &mut FxHashMap::default())?;
    let value = match crate::meta::meta_basic::mctx_expr_assignment(mctx, &id) {
        None => None,
        Some(v) => Some(with_locals(chk, names, v, &mut FxHashMap::default())?),
    };
    let user_name = chk.ctx.name_id(&mut chk.st, d.user_name());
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
            user_name,
        },
        value,
    );
    if let Some(d) = delayed {
        chk.ctx.arena.add_delayed(m, d);
    }
    chk.ctx.mvar_ids.push((m, id));
    Some((ty, value))
}
