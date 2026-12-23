//! `Lean.Meta.check` and `Lean.Meta.isTypeCorrect` (Lean v4.36.0's `src/Lean/Meta/Check.lean`;
//! Copyright (c) 2019 Microsoft Corporation, Apache 2.0) on `slean-term` terms.
//!
//! Used by `SynthInstance.applyAbstractResult?` (`synth.rs`, to trigger universe/expr `isDefEq`
//! side effects implied by an instance with metavariables; slean-lean's top-level resolutions
//! through its native `check` question) and `ExprDefEq` (`assign.rs`'s `processConstApprox` and
//! `quasiPatternApprox`).

use crate::defeq::is_def_eq;
use crate::funinfo::is_prop_type;
use crate::infer::{fail, get_level, infer_type};
use crate::trace::DefEqTraceEvent;
use crate::{ArenaCtx, Checker, FxHashSet, InferFailure, Transparency};
use slean_kernel::R;
use slean_term::{ExprId, ExprView, NatValue, Terms as _};

/// `Meta.check e transparency`: what its `isDefEq`s assign stays, and a type error is Meta's
/// exception ([`InferFailure`]).
pub fn check<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    transparency: Transparency,
) -> R<()> {
    if !C::defeq_tracing(chk) {
        return check_at(chk, e, transparency);
    }
    C::defeq_trace_push(chk, DefEqTraceEvent::CheckEnter);
    let r = check_at(chk, e, transparency);
    let e = crate::inst(chk, e);
    let ok = r.is_ok();
    C::defeq_trace_push(chk, DefEqTraceEvent::CheckExit { e, ok });
    r
}

/// `withTransparency transparency (checkAux e)`
fn check_at<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, transparency: Transparency) -> R<()> {
    let mut cfg = chk.ctx.config();
    cfg.transparency = transparency;
    C::with_config(chk, cfg, |chk| {
        let mut st = CheckState {
            cache: FxHashSet::default(),
        };
        st.visit(chk, e)
    })
}

/// `Meta.isTypeCorrect e`: `try check e .all; pure true catch _ => pure false`: what Meta's
/// `check` throws there (a stuck `isDefEq`, an inference failure) is a `false`.
pub(crate) fn is_type_correct<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<bool> {
    match check(chk, e, Transparency::All) {
        Err(err) if crate::caught(chk, &err) => Ok(false),
        r => r.map(|()| true),
    }
}

struct CheckState {
    cache: FxHashSet<ExprId>,
}

/// Heartbeats charged per term visited (spec 001 FR5): Lean's `checkCache` allocates for each,
/// this walk doesn't. Lean's check of a tower of `Nat.succ` uses 30 a node, and its search for
/// `Inhabited (Fin (succⁿ ?x))`, which checks its answer, 52: with these 31, without them 15.
const HEARTBEATS_PER_TERM: u64 = 16;

/// Heartbeats charged per binder of a telescope (spec 001 FR5), for which this walk makes no Lean
/// object either: Lean's check uses 23 a nested `fun`, 43 a `let`.
const HEARTBEATS_PER_BINDER: u64 = 10;

impl CheckState {
    fn visit<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, e: ExprId) -> R<()> {
        if !self.cache.insert(e) {
            return Ok(());
        }
        chk.ctx.charge_heartbeats(HEARTBEATS_PER_TERM);
        match chk.st.expr_view(e) {
            ExprView::Pi(..) => self.check_forall(chk, e),
            ExprView::Lam(..) | ExprView::Let(..) => self.check_lambda_let(chk, e),
            // `checkConstant`: `getConstVal`'s universe parameters.
            ExprView::Const(c, ls) => {
                let Some(ci) = chk.find_or_load_const(c) else {
                    return fail(
                        chk,
                        InferFailure::UnknownConstant(c),
                        "check: an unknown constant",
                    );
                };
                if chk.st.levels(ls).len() == crate::infer::const_val(chk, c, &ci).0.len() {
                    Ok(())
                } else {
                    let why = "check: the number of a constant's levels";
                    fail(chk, InferFailure::IncorrectLevels(e), why)
                }
            }
            ExprView::App(f, a) => {
                self.visit(chk, f)?;
                self.visit(chk, a)?;
                self.check_app(chk, e, f, a)
            }
            ExprView::MData(_, inner) => self.visit(chk, inner),
            ExprView::Proj(_, _, inner) => {
                self.visit(chk, inner)?;
                check_proj(chk, e, inner)
            }
            ExprView::BVar(_)
            | ExprView::FVar(_)
            | ExprView::MVar(_)
            | ExprView::Sort(_)
            | ExprView::Nat(NatValue::Small(_))
            | ExprView::Nat(NatValue::Big(_))
            | ExprView::Str(_) => Ok(()),
        }
    }

    /// `checkApp f a`, `e` being `f a`.
    fn check_app<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        e: ExprId,
        f: ExprId,
        a: ExprId,
    ) -> R<()> {
        let ft = infer_type(chk, f)?;
        let ft = chk.whnf(ft)?;
        let ExprView::Pi(_, dom, _, _) = chk.st.expr_view(ft) else {
            return fail(
                chk,
                InferFailure::FunctionExpected(e),
                "check: a function expected",
            );
        };
        let at = infer_type(chk, a)?;
        if is_def_eq(chk, dom, at)? {
            Ok(())
        } else {
            crate::infer::app_type_mismatch(chk, f, a, "check: an argument's type")
        }
    }

    fn check_forall<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, e: ExprId) -> R<()> {
        let mut xs = Vec::new();
        let mut t = e;
        while let ExprView::Pi(n, d, b, bi) = chk.st.expr_view(t) {
            if chk.ctx.follows_lean_caches() {
                chk.ctx.mctx_mut().skip_name();
            }
            let x = chk.mk_local_decl(n, d, bi);
            xs.push(x);
            t = chk.instantiate_body(b, x);
        }
        chk.ctx
            .charge_heartbeats(HEARTBEATS_PER_BINDER * xs.len() as u64);
        let open = chk.ctx.mctx().open_locals.len();
        for &x in &xs {
            if let Some(c) = crate::assign::lctx_code(chk, x) {
                chk.ctx.mctx_mut().open_locals.push(c);
            }
        }
        let before_insts = chk.ctx.mctx().open_insts.len();
        let r = (|| {
            crate::synth::with_new_local_instances(chk, &xs)?;
            for &x in &xs {
                let d = chk.local_decl(x).expect("a binder's variable").ty;
                get_level(chk, d)?;
                self.visit(chk, d)?;
            }
            get_level(chk, t)?;
            self.visit(chk, t)
        })();
        chk.ctx.mctx_mut().open_insts.truncate(before_insts);
        chk.ctx.mctx_mut().open_locals.truncate(open);
        r
    }

    fn check_lambda_let<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, e: ExprId) -> R<()> {
        let mut xs = Vec::new();
        // Each binder's value (a `let`'s or a `have`'s), checked against its type.
        let mut vals = Vec::new();
        let mut t = e;
        loop {
            match chk.st.expr_view(t) {
                ExprView::Lam(n, d, b, bi) => {
                    if chk.ctx.follows_lean_caches() {
                        chk.ctx.mctx_mut().skip_name();
                    }
                    let x = chk.mk_local_decl(n, d, bi);
                    xs.push(x);
                    vals.push(None);
                    t = chk.instantiate_body(b, x);
                }
                ExprView::Let(n, ty, v, b, nondep) => {
                    if chk.ctx.follows_lean_caches() {
                        chk.ctx.mctx_mut().skip_name();
                    }
                    let x = chk.mk_let_or_have_decl(n, ty, v, nondep);
                    xs.push(x);
                    vals.push(Some((v, nondep)));
                    t = chk.instantiate_body(b, x);
                }
                _ => break,
            }
        }
        chk.ctx
            .charge_heartbeats(HEARTBEATS_PER_BINDER * xs.len() as u64);
        let open = chk.ctx.mctx().open_locals.len();
        for &x in &xs {
            if let Some(c) = crate::assign::lctx_code(chk, x) {
                chk.ctx.mctx_mut().open_locals.push(c);
            }
        }
        let before_insts = chk.ctx.mctx().open_insts.len();
        let r = (|| {
            crate::synth::with_new_local_instances(chk, &xs)?;
            for (&x, &val) in xs.iter().zip(&vals) {
                let decl = chk.local_decl(x).expect("a binder's variable");
                // `ensureType`
                get_level(chk, decl.ty)?;
                self.visit(chk, decl.ty)?;
                if let Some((v, nondep)) = val {
                    let vt = infer_type(chk, v)?;
                    if !is_def_eq(chk, decl.ty, vt)? {
                        let failure = InferFailure::LetTypeMismatch(v, decl.ty, nondep);
                        return fail(chk, failure, "check: a let value's type");
                    }
                    self.visit(chk, v)?;
                }
            }
            self.visit(chk, t)
        })();
        chk.ctx.mctx_mut().open_insts.truncate(before_insts);
        chk.ctx.mctx_mut().open_locals.truncate(open);
        r
    }
}

/// `checkProj`: the projection `proj` of `inner` takes no data out of a proof.
pub(crate) fn check_proj<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    proj: ExprId,
    inner: ExprId,
) -> R<()> {
    let st = infer_type(chk, inner)?;
    let st = chk.whnf(st)?;
    let pt = infer_type(chk, proj)?;
    // `if (← isProp structType) && !(← isProp projType)`: do-notation runs both actions
    // before the condition.
    let (sp, pp) = (is_prop_type(chk, st)?, is_prop_type(chk, pt)?);
    if sp && !pp {
        let failure = InferFailure::InvalidProjection(proj, st);
        return fail(chk, failure, "check: a projection out of a proposition");
    }
    Ok(())
}
