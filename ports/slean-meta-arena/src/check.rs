//! `Meta.check` (Lean v4.36.0 `src/Lean/Meta/Check.lean`): whether a term is type correct, an exception where it isn't.
//! One source for both forms of a term ([`crate::form`]). On the engine's terms `rw`'s motive is checked with it, and
//! what `ExprDefEq` assigns (`assign.rs`'s `processConstApprox` and `quasiPatternApprox`); on Lean's objects
//! `Meta.check`, `checkApp` and `checkProj` are, which Lean's code calls by name (slean-lean's `meta/check.rs`).

use crate::error::R;
use crate::form::{Bound, MetaForm, Telescope};
use crate::trace::{self, Class, Piece};
use crate::typing::is_prop;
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

/// [`check`] on the engine's terms, in `Meta.check`'s trace node with what its exception says, where that's asked for. (On
/// Lean's objects its caller makes that.)
pub fn check_traced<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    transparency: Transparency,
) -> R<()> {
    let says = |_: &mut Checker<'_, C>, _: &R<()>| Ok([Piece::Term(e)]);
    trace::node_after(chk, Class::Check, says, |chk| {
        let r = check(chk, e, transparency);
        // (`try … catch ex => trace[Meta.check] ex.toMessageData; throw ex`)
        if let Err(stop) = &r
            && crate::catches(stop)
            && C::traces(chk, Class::Check)
        {
            let says = trace::thrown(chk, stop);
            trace::line(chk, Class::Check, || [says]);
        }
        r
    })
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
    let (sp, pp) = (is_prop(m, st)?, is_prop(m, pt)?);
    if sp && !pp {
        return Err(m.throw(Throw::InvalidProjection(proj, st)));
    }
    Ok(())
}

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
        self.m.charge(crate::beats::CHECK_TERM);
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
        self.m
            .charge(crate::beats::CHECK_BINDER * binders.len() as u64);
        for b in binders {
            // `ensureType`
            crate::typing::get_level(self.m, b.ty)?;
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
            crate::typing::get_level(self.m, body)?;
        }
        self.visit(body)
    }
}
