//! `Lean.Meta.check` and `Lean.Meta.isTypeCorrect` (Lean v4.36.0's `src/Lean/Meta/Check.lean`;
//! Copyright (c) 2019 Microsoft Corporation, Apache 2.0) on `slean-term` terms.
//!
//! Used by `SynthInstance.applyAbstractResult?` (`synth.rs`, to trigger universe/expr `isDefEq`
//! side effects implied by an instance with metavariables; slean-lean's top-level resolutions
//! through its native `check` question) and `ExprDefEq` (`assign.rs`'s `processConstApprox` and
//! `quasiPatternApprox`).

use crate::defeq::is_def_eq;
use crate::funinfo::is_prop_type;
use crate::infer::{get_level, infer_type};
use crate::{ArenaCtx, Checker, FxHashSet, Transparency};
use slean_kernel::R;
use slean_term::{ExprId, ExprView, NameId, Terms as _};

/// Local-instance array accessor when running inside `SynthHost` (so `lambdaLetTelescope` /
/// `forallTelescope` register class-typed binders for nested instance synthesis).
pub type LocalInstsFn<C> = for<'a, 'b> fn(&'a mut Checker<'b, C>) -> &'a mut Vec<(NameId, ExprId)>;

/// `Meta.check e transparency`: returns `Ok(true)` when `e` is type-correct (leaving any
/// `isDefEq`/universe-constraint side effects in `mctx`), `Ok(false)` on a type error (where Meta
/// throws a `Kernel`/`Meta` type-check error), or `Err` on stuck/decline.
pub fn check<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    transparency: Transparency,
    locals: Option<LocalInstsFn<C>>,
) -> R<bool> {
    let mut cfg = chk.ctx.config();
    cfg.transparency = transparency;
    C::with_config(chk, cfg, |chk| {
        let mut st = CheckState {
            cache: FxHashSet::default(),
            locals,
        };
        st.visit(chk, e)
    })
}

/// `Meta.isTypeCorrect e`: `try check e .all; pure true catch _ => pure false`.
pub(crate) fn is_type_correct<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<bool> {
    check(chk, e, Transparency::All, None)
}

struct CheckState<C: ArenaCtx> {
    cache: FxHashSet<ExprId>,
    locals: Option<LocalInstsFn<C>>,
}

impl<C: ArenaCtx> CheckState<C> {
    fn visit(&mut self, chk: &mut Checker<'_, C>, e: ExprId) -> R<bool> {
        if !self.cache.insert(e) {
            return Ok(true);
        }
        match chk.st.expr_view(e) {
            ExprView::Pi(..) => self.check_forall(chk, e),
            ExprView::Lam(..) | ExprView::Let(..) => self.check_lambda_let(chk, e),
            ExprView::Const(c, ls) => {
                let Some(ci) = chk.find_or_load_const(c) else {
                    return Ok(false);
                };
                Ok(chk.st.levels(ls).len() == ci.cval().level_params.len())
            }
            ExprView::App(f, a) => {
                if !self.visit(chk, f)? || !self.visit(chk, a)? {
                    return Ok(false);
                }
                self.check_app(chk, f, a)
            }
            ExprView::MData(_, inner) => self.visit(chk, inner),
            ExprView::Proj(_, _, inner) => {
                if !self.visit(chk, inner)? {
                    return Ok(false);
                }
                self.check_proj(chk, e, inner)
            }
            ExprView::BVar(_)
            | ExprView::FVar(_)
            | ExprView::MVar(_)
            | ExprView::Sort(_)
            | ExprView::NatSmall(_)
            | ExprView::NatBig(_)
            | ExprView::Str(_) => Ok(true),
        }
    }

    fn ensure_type(&mut self, chk: &mut Checker<'_, C>, ty: ExprId) -> R<bool> {
        match get_level(chk, ty) {
            Ok(_) => Ok(true),
            Err(e) if e.msg.ends_with("getLevel: type expected") => Ok(false),
            Err(e) => Err(e),
        }
    }

    fn check_app(&mut self, chk: &mut Checker<'_, C>, f: ExprId, a: ExprId) -> R<bool> {
        let ft = infer_type(chk, f)?;
        let ft = chk.whnf(ft)?;
        let ExprView::Pi(_, dom, _, _) = chk.st.expr_view(ft) else {
            return Ok(false);
        };
        let at = infer_type(chk, a)?;
        is_def_eq(chk, dom, at)
    }

    fn check_proj(&mut self, chk: &mut Checker<'_, C>, proj: ExprId, inner: ExprId) -> R<bool> {
        let st = infer_type(chk, inner)?;
        let st = chk.whnf(st)?;
        let pt = match infer_type(chk, proj) {
            Ok(t) => t,
            Err(e) if e.msg.ends_with("inferType: invalid projection") => return Ok(false),
            Err(e) => return Err(e),
        };
        if is_prop_type(chk, st)? && !is_prop_type(chk, pt)? {
            return Ok(false);
        }
        Ok(true)
    }

    fn check_forall(&mut self, chk: &mut Checker<'_, C>, e: ExprId) -> R<bool> {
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
        let open = chk.ctx.mctx().open_locals.len();
        for &x in &xs {
            if let Some(c) = crate::assign::lctx_code(chk, x) {
                chk.ctx.mctx_mut().open_locals.push(c);
            }
        }
        let mut before_insts = None;
        let r = (|| {
            before_insts = Some(crate::synth::with_new_local_instances(
                chk,
                &xs,
                0,
                self.locals,
            )?);
            for &x in &xs {
                let d = chk.local_decl(x).expect("a binder's variable").ty;
                if !self.ensure_type(chk, d)? || !self.visit(chk, d)? {
                    return Ok(false);
                }
            }
            if !self.ensure_type(chk, t)? {
                return Ok(false);
            }
            self.visit(chk, t)
        })();
        if let (Some(get), Some(b)) = (self.locals, before_insts) {
            get(chk).truncate(b);
        }
        chk.ctx.mctx_mut().open_locals.truncate(open);
        r
    }

    fn check_lambda_let(&mut self, chk: &mut Checker<'_, C>, e: ExprId) -> R<bool> {
        let mut xs = Vec::new();
        let mut t = e;
        loop {
            match chk.st.expr_view(t) {
                ExprView::Lam(n, d, b, bi) => {
                    if chk.ctx.follows_lean_caches() {
                        chk.ctx.mctx_mut().skip_name();
                    }
                    let x = chk.mk_local_decl(n, d, bi);
                    xs.push(x);
                    t = chk.instantiate_body(b, x);
                }
                ExprView::Let(n, ty, v, b, _) => {
                    if chk.ctx.follows_lean_caches() {
                        chk.ctx.mctx_mut().skip_name();
                    }
                    let x = chk.mk_let_decl(n, ty, v);
                    xs.push(x);
                    t = chk.instantiate_body(b, x);
                }
                _ => break,
            }
        }
        let open = chk.ctx.mctx().open_locals.len();
        for &x in &xs {
            if let Some(c) = crate::assign::lctx_code(chk, x) {
                chk.ctx.mctx_mut().open_locals.push(c);
            }
        }
        let mut before_insts = None;
        let r = (|| {
            before_insts = Some(crate::synth::with_new_local_instances(
                chk,
                &xs,
                0,
                self.locals,
            )?);
            for &x in &xs {
                let decl = chk.local_decl(x).expect("a binder's variable");
                if !self.ensure_type(chk, decl.ty)? || !self.visit(chk, decl.ty)? {
                    return Ok(false);
                }
                if let Some(v) = decl.value {
                    let vt = infer_type(chk, v)?;
                    if !is_def_eq(chk, decl.ty, vt)? {
                        return Ok(false);
                    }
                    if !self.visit(chk, v)? {
                        return Ok(false);
                    }
                }
            }
            self.visit(chk, t)
        })();
        if let (Some(get), Some(b)) = (self.locals, before_insts) {
            get(chk).truncate(b);
        }
        chk.ctx.mctx_mut().open_locals.truncate(open);
        r
    }
}
