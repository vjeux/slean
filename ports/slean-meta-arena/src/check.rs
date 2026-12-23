//! `Meta.check` (Lean v4.37.0 `src/Lean/Meta/Check.lean`): whether a term is type correct, an exception where it isn't.
//! One source for both forms of a term ([`crate::form`]). On the engine's terms `rw`'s motive is checked with it, and
//! what `ExprDefEq` assigns (`assign.rs`'s `processConstApprox` and `quasiPatternApprox`); on Lean's objects
//! `Meta.check`, `checkApp` and `checkProj` are, which Lean's code calls by name (slean-lean's `meta/check.rs`).

use crate::error::R;
use crate::form::{Bound, MetaForm, Telescope};
use crate::trace::DefEqTraceEvent;
use crate::{ArenaCtx, Checker, FxHashSet, Throw, Transparency};
use slean_term::ExprId;
use slean_term::form::View;

/// `Meta.check e transparency`: what its `isDefEq`s assign stays, and a type error is `Meta`'s exception ([`Throw`]).
pub fn check<M: MetaForm>(
    m: &mut M,
    e: M::Expr,
    transparency: Transparency,
) -> Result<(), M::Error> {
    m.with_transparency(transparency, |m| {
        let seen = FxHashSet::default();
        Check { m, seen }.visit(e)
    })
}

/// [`check`] on the engine's terms: with `Meta.check`'s trace node (`withTraceNode`), where traces are on. (On Lean's
/// objects its caller makes that.)
pub fn check_traced<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    transparency: Transparency,
) -> R<()> {
    if !C::defeq_tracing(chk) {
        return check(chk, e, transparency);
    }
    C::defeq_trace_push(chk, DefEqTraceEvent::CheckEnter);
    let r = check(chk, e, transparency);
    let e = crate::inst(chk, e);
    let ok = r.is_ok();
    C::defeq_trace_push(chk, DefEqTraceEvent::CheckExit { e, ok });
    r
}

/// `Meta.isTypeCorrect e`: `try check e .all; pure true catch _ => pure false`: what Meta's
/// `check` throws there (a stuck `isDefEq`, an inference failure) is a `false`.
pub(crate) fn is_type_correct<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<bool> {
    match check_traced(chk, e, Transparency::All) {
        Err(err) if crate::caught(chk, &err) => Ok(false),
        r => r.map(|()| true),
    }
}

/// `checkApp f a`, `e` being `f a`.
pub fn check_app<M: MetaForm>(
    m: &mut M,
    e: M::Expr,
    f: M::Expr,
    a: M::Expr,
) -> Result<(), M::Error> {
    let ft = m.infer_type(f)?;
    let ft = m.whnf(ft)?;
    let View::Pi(_, dom, _, _) = m.view(ft) else {
        return Err(m.throw(Throw::FunctionExpected(e)));
    };
    let at = m.infer_type(a)?;
    if m.is_def_eq(dom, at)? {
        Ok(())
    } else {
        Err(m.throw(Throw::AppTypeMismatch(f, a)))
    }
}

/// `checkProj structName idx inner`, `proj` being the projection.
pub fn check_proj<M: MetaForm>(m: &mut M, proj: M::Expr, inner: M::Expr) -> Result<(), M::Error> {
    let st = m.infer_type(inner)?;
    let st = m.whnf(st)?;
    let pt = m.infer_type(proj)?;
    // `if (← isProp structType) && !(← isProp projType)`: do-notation runs both actions
    // before the condition.
    let (sp, pp) = (m.is_prop(st)?, m.is_prop(pt)?);
    if sp && !pp {
        return Err(m.throw(Throw::InvalidProjection(proj, st)));
    }
    Ok(())
}

/// Heartbeats charged per term visited (spec 001 FR5): Lean's `checkCache` allocates for each,
/// this walk doesn't. Lean's check of a tower of `Nat.succ` uses 30 a node, and its search for
/// `Inhabited (Fin (succⁿ ?x))`, which checks its answer, 52: with these 31, without them 15.
const HEARTBEATS_PER_TERM: u64 = 16;

/// Heartbeats charged per binder of a telescope (spec 001 FR5), for which this walk makes no Lean
/// object either: Lean's check uses 23 a nested `fun`, 43 a `let`.
const HEARTBEATS_PER_BINDER: u64 = 10;

/// One call of `check` (`checkAux`).
struct Check<'m, M: MetaForm> {
    m: &'m mut M,
    /// `checkCache`'s terms.
    seen: FxHashSet<M::Structural>,
}

impl<M: MetaForm> Check<'_, M> {
    fn visit(&mut self, e: M::Expr) -> Result<(), M::Error> {
        if !self.seen.insert(self.m.structural(e)) {
            return Ok(());
        }
        self.m.charge(HEARTBEATS_PER_TERM);
        match self.m.view(e) {
            View::Pi(..) => self.under(Telescope::Pi, e),
            View::Lam(..) | View::Let(..) => self.under(Telescope::LambdaLet, e),
            // `checkConstant`
            View::Const(c, ls) => {
                let params = self.m.num_level_params(c)?;
                match self.m.levels(ls).count() == params {
                    true => Ok(()),
                    false => Err(self.m.throw(Throw::IncorrectLevels(e))),
                }
            }
            View::App(f, a) => {
                self.visit(f)?;
                self.visit(a)?;
                check_app(self.m, e, f, a)
            }
            View::MData(_, inner) => self.visit(inner),
            View::Proj(_, _, inner) => {
                self.visit(inner)?;
                check_proj(self.m, e, inner)
            }
            View::BVar(_)
            | View::FVar(_)
            | View::MVar(_)
            | View::Sort(_)
            | View::Nat(_)
            | View::Str(_) => Ok(()),
        }
    }

    /// `checkForall e`, `checkLambdaLet e`: each binder's type, a `let`'s or `have`'s value against it, then the body,
    /// all under all of the binders.
    fn under(&mut self, how: Telescope, e: M::Expr) -> Result<(), M::Error> {
        let seen = &mut self.seen;
        self.m.telescope(how, e, |m, binders, body| {
            let mut check = Check {
                m,
                seen: std::mem::take(seen),
            };
            let r = check.binders(how, binders, body);
            *seen = check.seen;
            r
        })
    }

    fn binders(
        &mut self,
        how: Telescope,
        binders: &[Bound<M::Expr>],
        body: M::Expr,
    ) -> Result<(), M::Error> {
        self.m.charge(HEARTBEATS_PER_BINDER * binders.len() as u64);
        for b in binders {
            // `ensureType`
            self.m.get_level(b.ty)?;
            self.visit(b.ty)?;
            if let Some((v, nondep)) = b.value {
                let vt = self.m.infer_type(v)?;
                if !self.m.is_def_eq(b.ty, vt)? {
                    return Err(self.m.throw(Throw::LetTypeMismatch(v, b.ty, nondep)));
                }
                self.visit(v)?;
            }
        }
        if how == Telescope::Pi {
            self.m.get_level(body)?;
        }
        self.visit(body)
    }
}
