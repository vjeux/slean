//! Lean closures the native `simp` engine hands terms to (spec 027 FR27; Stage 5's thin Obj
//! edge): a simproc the engine does not implement runs as Lean's, in the `SimpM` the native call
//! answers for, its effects landing in Lean's state.

use super::*;
use lean_obj::monad::{Io, Layer, LeanRef, MonadHandle as _, ReaderLayer};
use lean_types::lean::core_m::State as CoreState;
use lean_types::lean::meta::basic::State as MetaState;
use lean_types::lean::meta::tactic::simp::types::State as SimpState;

thread_local! {
    /// How many closures the engine is running: their own `Simp.main` calls and Meta questions
    /// are Meta's (the engine's session is in use).
    static IN_CLOSURE: Cell<u32> = const { Cell::new(0) };
}

/// Whether a closure the engine handed a term to is running.
pub(crate) fn in_closure() -> bool {
    IN_CLOSURE.with(|c| c.get() > 0)
}

/// The states of a `SimpM` (its `Core.State`, `Meta.State` and `Simp.State`).
pub(crate) type States = (CoreState, MetaState, SimpState);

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

    /// The states as they are.
    pub(crate) fn states(&self) -> States {
        (self.core_st.get(), self.meta_st.get(), self.simp_st.get())
    }

    /// Puts `s` back.
    pub(crate) fn set_states(&self, s: States) {
        let (c, m, p) = s;
        self.core_st.set(c);
        self.meta_st.set(m);
        self.simp_st.set(p);
    }

    /// `f` in that `SimpM`.
    fn run<R>(&self, f: impl FnOnce(&mut crate::simp::runtime::SimpM<'_>) -> R) -> R {
        Layer::with_state_ref(&self.core_ctx, &self.core_st, Io::new(), |core| {
            Layer::with_state_ref(&self.meta_ctx, &self.meta_st, core.reborrow(), |meta| {
                Layer::with_state_ref(&self.simp_ctx, &self.simp_st, meta.reborrow(), |simp| {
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

/// The simproc `n`'s `proc` run by Lean on `e` (`SimprocEntry.try` without extra arguments: a
/// `DSimproc`'s step as a `Step`, `DStep.toStep`). The term goes over without the engine's own
/// variables or metavariables; the names are shared both ways (each side's generator moved past
/// the other's); the step comes back instantiated, without metavariables the engine does not
/// know, and the closure assigned none it knows. Otherwise (or when the closure throws) Lean's
/// state is put back and the answer is `None`.
pub(super) fn simproc(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx>,
    n: NameId,
    e: ExprId,
) -> slean_kernel::R<Option<slean_meta_arena::simp::Step>> {
    let (Some(re), Some(proc)) = (seed(chk).reentry.clone(), seed(chk).procs.get(&n).cloned())
    else {
        return Ok(None);
    };
    let e = slean_meta_arena::inst(chk, e);
    if chk.st.expr(e).has_mvar() || has_local_fvar(chk, e, &mut Default::default()) {
        return Ok(None);
    }
    let Some(eo) =
        lent_dec(chk).and_then(|dec| encode(chk, Some(dec), e, &mut FxHashMap::default()))
    else {
        return Ok(None);
    };
    // `proc : Simproc ⊕ DSimproc`: `.inr` (tag 1) is a `DSimproc`.
    let dsimproc = proc.tag() == Some(1);
    let Some(f) = proc.ctor().map(|c| c.field(0).clone()) else {
        return Ok(None);
    };
    let saved = re.states();
    re.advance_ngen(chk.ctx.arena.ngen.idx);
    // Its Meta questions are Meta's (the shadows' nesting depth), and so are its `Simp.main` calls
    // and resolutions ([`in_closure`]).
    IN_CLOSURE.with(|c| c.set(c.get() + 1));
    DEPTH.with(|d| d.set(d.get() + 1));
    // A simproc that throws (`try_catch_runtime`: a runtime exception too) leaves the call to Meta,
    // whose own run throws it again. An interrupt, which it passes on, is kept for the code after:
    // the call is Meta's as well, and Meta's run meets it again (the cancellation token stays set).
    let out = re.run(|sm| {
        lean_obj::except::try_catch_runtime(
            sm,
            |sm| {
                lean_obj::closure::Closure::cast_ref(&f)
                    .clone()
                    .call(sm, vec![eo.into_obj()])
                    .map(Some)
                    .map_err(lean_types::lean::exception::Exception::from_obj)
            },
            |_, _| Ok(None),
        )
    });
    DEPTH.with(|d| d.set(d.get() - 1));
    IN_CLOSURE.with(|c| c.set(c.get() - 1));
    let (out, interrupt) = match out {
        Ok(o) => (o, None),
        Err(e) => (None, Some(e)),
    };
    let step = match interrupt {
        Some(_) => None,
        None => out.and_then(|o| decode_step(chk, &re, &o, dsimproc)),
    };
    match step {
        Some(step) => {
            let idx = re.ngen();
            if idx > chk.ctx.arena.ngen.idx {
                chk.ctx.arena.ngen.idx = idx;
            }
            Ok(Some(step))
        }
        None => {
            re.set_states(saved);
            Ok(None)
        }
    }
}

/// The question's decoder, lent to the resolutions' tiers while the engine runs.
fn lent_dec<'c>(chk: &'c slean_meta_arena::Checker<'_, MetaCtx>) -> Option<&'c Dec> {
    chk.ctx
        .synth_seed
        .as_ref()
        .and_then(|s| s.lean.as_ref())
        .and_then(|l| l.dec.as_ref())
}

/// A closure's `Step` (a `DSimproc`'s `DStep`) in the engine's terms: each term instantiated in
/// Lean's metavariable context now, then decoded. `None`: a metavariable the engine does not
/// know is left, or the closure assigned one it knows.
fn decode_step(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx>,
    re: &Reentry,
    o: &Obj,
    dsimproc: bool,
) -> Option<slean_meta_arena::simp::Step> {
    use lean_types::lean::meta::basic::StateApi as _;
    use lean_types::lean::meta::tactic::simp::types::{ResultApi as _, Step, StepView};
    use lean_types::lean::meta::transform::{TransformStep, TransformStepView};
    use slean_meta_arena::simp::{Res, Step as NStep};
    let mctx = re.meta_st.get().mctx().clone();
    // A metavariable the engine knows unassigned there is still unassigned.
    for (m, id) in chk.ctx.mvar_ids.clone() {
        if chk.ctx.arena.value(m).is_none()
            && crate::meta::imports::metavar_context_get_expr_assignment_core_q(&mctx, &id)
                .get()
                .is_some()
        {
            return None;
        }
    }
    let res = |chk: &mut slean_meta_arena::Checker<'_, MetaCtx>, r: &SimpResult| -> Option<Res> {
        let expr = decode_term(chk, &mctx, r.expr())?;
        let proof = match r.proof_q().get() {
            Some(p) => Some(decode_term(chk, &mctx, p)?),
            None => None,
        };
        Some(Res {
            expr,
            proof,
            cache: r.cache(),
        })
    };
    // `DStep.toStep`: a term without a proof.
    let of = |chk: &mut slean_meta_arena::Checker<'_, MetaCtx>, x: &Expr| -> Option<Res> {
        Some(Res {
            expr: decode_term(chk, &mctx, x)?,
            proof: None,
            cache: true,
        })
    };
    if dsimproc {
        return Some(match <TransformStep as Value>::cast_ref(o).view() {
            TransformStepView::Visit { e } => NStep::Visit(of(chk, e)?),
            TransformStepView::Done { e } => NStep::Done(of(chk, e)?),
            TransformStepView::Continue { e_q } => match e_q.get() {
                None => NStep::Continue(None),
                Some(e) => NStep::Continue(Some(of(chk, e)?)),
            },
        });
    }
    Some(match <Step as Value>::cast_ref(o).view() {
        StepView::Visit { e: r } => NStep::Visit(res(chk, r)?),
        StepView::Done { r } => NStep::Done(res(chk, r)?),
        StepView::Continue { e_q } => match e_q.get() {
            None => NStep::Continue(None),
            Some(r) => NStep::Continue(Some(res(chk, r)?)),
        },
    })
}

/// `x` instantiated in `mctx`, decoded by the lent decoder: `None` where it cannot be, or where a
/// metavariable the engine does not know is left.
fn decode_term(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx>,
    mctx: &lean_types::lean::metavar_context::MetavarContext,
    x: &Expr,
) -> Option<ExprId> {
    let p = crate::meta::imports::instantiate_mvars_core(mctx.clone(), x.clone());
    let x = p.fst().clone();
    let dec = chk
        .ctx
        .synth_seed
        .as_mut()
        .and_then(|s| s.lean.as_mut())
        .and_then(|l| l.dec.as_mut())?;
    let id = dec.expr(&mut chk.st, x.as_obj())?;
    known_mvars_only(chk, id).then_some(id)
}

/// Whether every metavariable of `e` (universe ones included) is one the engine has a
/// declaration of.
fn known_mvars_only(chk: &slean_meta_arena::Checker<'_, MetaCtx>, e: ExprId) -> bool {
    use slean_meta_arena::ArenaCtx as _;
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
                if chk.ctx.mctx().decl(x).is_none() {
                    return false;
                }
            }
            slean_term::ExprView::App(f, a) => todo.extend([f, a]),
            slean_term::ExprView::Lam(_, t, b, _) | slean_term::ExprView::Pi(_, t, b, _) => {
                todo.extend([t, b])
            }
            slean_term::ExprView::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            slean_term::ExprView::MData(_, y) | slean_term::ExprView::Proj(_, _, y) => todo.push(y),
            // A universe metavariable (in a sort or a constant's levels): not handed back.
            _ => return false,
        }
    }
    true
}
