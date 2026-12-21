//! Port of Lean v4.37.0's `src/Lean/Meta/LetToHave.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `letToHave`, which turns the `let`s of a term whose
//! values the rest of the term never needs to unfold (no zeta-delta step recorded while type
//! checking it) into `have`s. The file's monad `M` is private and never escapes, so its context
//! and state are plain Rust.

#![forbid(unsafe_code)]

use crate::core::rt::message::MessageData;
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use crate::meta::transform::ExprStructEq;
use lean_obj::{LArray, Nat};
use lean_types::init::meta_types::TransparencyMode;
use slean_leanobj::fx::{FxHashMap, FxHashSet};

crate::static_name! {
    C_LET_TO_HAVE = "Meta.letToHave";
    C_LET_TO_HAVE_DEBUG = "Meta.letToHave.debug";
}

/// `Result`: an expression and, once known, its type.
#[derive(Clone)]
struct Res {
    expr: Expr,
    ty: Option<Expr>,
}

fn res(expr: Expr, ty: Option<Expr>) -> Res {
    Res { expr, ty }
}

/// Collects addresses of every subexpression of `e` whose subtree contains a dependent `let`.
fn collect_dep_let_nodes(e: &Expr) -> FxHashSet<usize> {
    fn go(e: &Expr, memo: &mut FxHashMap<usize, bool>, out: &mut FxHashSet<usize>) -> bool {
        let addr = e.as_obj().addr();
        if let Some(&has) = memo.get(&addr) {
            return has;
        }
        let has = match e.view() {
            ExprView::LetE {
                r#type,
                value,
                body,
                nondep,
                ..
            } => {
                let ht = go(r#type, memo, out);
                let hv = go(value, memo, out);
                let hb = go(body, memo, out);
                !nondep || ht || hv || hb
            }
            ExprView::App { r#fn, arg } => {
                let hf = go(r#fn, memo, out);
                let ha = go(arg, memo, out);
                hf || ha
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                let ht = go(binder_type, memo, out);
                let hb = go(body, memo, out);
                ht || hb
            }
            ExprView::Mdata { expr, .. } => go(expr, memo, out),
            ExprView::Proj { r#struct, .. } => go(r#struct, memo, out),
            _ => false,
        };
        memo.insert(addr, has);
        if has {
            out.insert(addr);
        }
        has
    }
    let mut memo = FxHashMap::default();
    let mut out = FxHashSet::default();
    go(e, &mut memo, &mut out);
    out
}

/// `hasDepLet e`: some `let` is dependent.
fn has_dep_let(e: &Expr) -> bool {
    fn go(e: &Expr, seen: &mut FxHashSet<usize>) -> bool {
        if !seen.insert(e.as_obj().addr()) {
            return false;
        }
        match e.view() {
            ExprView::LetE {
                r#type,
                value,
                body,
                nondep,
                ..
            } => !nondep || go(r#type, seen) || go(value, seen) || go(body, seen),
            ExprView::App { r#fn, arg } => go(r#fn, seen) || go(arg, seen),
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => go(binder_type, seen) || go(body, seen),
            ExprView::Mdata { expr, .. } => go(expr, seen),
            ExprView::Proj { r#struct, .. } => go(r#struct, seen),
            _ => false,
        }
    }
    go(e, &mut FxHashSet::default())
}

/// `canSkip e maxDepth`.
fn can_skip(e: &Expr, max_depth: u32) -> bool {
    use lean_types::expr_data::ExprDataApi as _;
    !e.has_fvar() && !e.has_expr_mvar() && (e.approx_depth() as u32 <= max_depth && !has_dep_let(e))
}

struct L {
    count: usize,
    results: FxHashMap<ExprStructEq, Res>,
    dep_let_nodes: FxHashSet<usize>,
    unchecked_cache: FxHashMap<(usize, usize), Expr>,
}

/// The reader: the dependent `let` variables in scope (`letFVars`).
#[derive(Clone, Default)]
struct Ctx {
    let_fvars: Vec<FVarId>,
}

impl Ctx {
    fn check(&self) -> bool {
        !self.let_fvars.is_empty()
    }
}

/// A compiled `throw…` (generic in its result) as a `MetaResult` of any Rust type.
fn thrown<T>(r: MetaResult<lean_obj::Obj>) -> MetaResult<T> {
    match r {
        Err(e) => Err(e),
        Ok(_) => unreachable!("a throw returned"),
    }
}

fn trace_cls(m: &mut MetaM<'_>, cls: &Name, msg: impl FnOnce() -> MessageData) -> MetaResult<()> {
    if crate::core::rt::trace::is_tracing_enabled_for(m.inner(), cls) {
        let msg = msg();
        crate::core::rt::trace::add_trace(m, cls, msg)?;
    }
    Ok(())
}

impl L {
    /// `Result.type r`: inferred (and the improved result cached) when unknown.
    fn r_type(&mut self, m: &mut MetaM<'_>, r: &Res) -> MetaResult<Expr> {
        if let Some(t) = &r.ty {
            return Ok(t.clone());
        }
        let t = m.infer_type(r.expr.clone())?;
        self.results.insert(
            ExprStructEq(r.expr.clone()),
            res(r.expr.clone(), Some(t.clone())),
        );
        Ok(t)
    }

    fn find_cache(&self, e: &Expr) -> Option<Res> {
        self.results.get(&ExprStructEq(e.clone())).cloned()
    }

    fn check_cache(
        &mut self,
        m: &mut MetaM<'_>,
        e: &Expr,
        k: impl FnOnce(&mut Self, &mut MetaM<'_>) -> MetaResult<Res>,
    ) -> MetaResult<Res> {
        if let Some(r) = self.find_cache(e) {
            return Ok(r);
        }
        let r = if can_skip(e, 2) {
            res(e.clone(), None)
        } else {
            k(self, m)?
        };
        self.results.insert(ExprStructEq(e.clone()), r.clone());
        Ok(r)
    }

    fn find_cache_no_bvars(&self, e: &Expr) -> Option<Res> {
        use lean_types::expr_data::ExprDataApi as _;
        if e.loose_bvar_range() > 0 {
            None
        } else {
            self.find_cache(e)
        }
    }

    fn visit_fvar(&mut self, m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Res> {
        use crate::meta::basic::LocalDeclExt as _;
        let id = e.fvar_id().clone();
        match crate::meta::meta_basic::fvar_id_find_decl_q(m, &id) {
            Some(d) => Ok(res(e.clone(), Some(d.type_().clone()))),
            None => thrown(crate::meta::basic_misc::exports::fvar_id_throw_unknown(
                m.inner_mut(),
                id,
            )),
        }
    }

    /// `visitDepExpr e`: every `let` variable `e` depends on (through types too) is recorded as
    /// zeta-delta reduced.
    fn visit_dep_expr(&mut self, m: &mut MetaM<'_>, e: &Expr) -> MetaResult<()> {
        let mut visited: FxHashSet<FVarId> = FxHashSet::default();
        let mut worklist = vec![e.clone()];
        while let Some(w) = worklist.pop() {
            let e = m.instantiate_mvars(w);
            for id in collect_fvar_ids(&e) {
                if visited.insert(id.clone()) {
                    let decl = crate::meta::meta_basic::fvar_id_get_decl(m, &id)?;
                    if crate::data::vocab::local_context::is_let(&decl, false) {
                        crate::meta::basic_misc::exports::add_zeta_delta_fvar_id(m, id.clone())?;
                    }
                    use crate::meta::basic::LocalDeclExt as _;
                    worklist.push(decl.type_().clone());
                }
            }
        }
        Ok(())
    }

    fn check_mvar(
        &mut self,
        m: &mut MetaM<'_>,
        ctx: &Ctx,
        mvar_id: &MVarId,
        args: &[Expr],
    ) -> MetaResult<()> {
        use lean_types::lean::metavar_context::{
            DelayedMetavarAssignmentApi as _, MetavarDeclApi as _,
        };
        let Some(d) = m.with_mctx_ref(|mctx| {
            crate::meta::meta_basic::mctx_delayed_assignment(mctx, mvar_id).cloned()
        }) else {
            return Ok(());
        };
        let fvars: Vec<Expr> = d.fvars().iter().cloned().collect();
        if fvars.len() > args.len() {
            for id in &ctx.let_fvars {
                crate::meta::basic_misc::exports::add_zeta_delta_fvar_id(m, id.clone())?;
            }
            return Ok(());
        }
        let pending = m.get_mvar_decl(d.mvar_id_pending())?;
        let plctx = pending.lctx().clone();
        for (fvar, arg) in fvars.iter().zip(args.iter()) {
            let fdecl = crate::data::vocab::local_context::get_fvar_bang(plctx.clone(), fvar);
            if crate::data::vocab::local_context::is_let(&fdecl, false) {
                self.visit_dep_expr(m, arg)?;
            }
        }
        Ok(())
    }

    fn visit_mvar(&mut self, m: &mut MetaM<'_>, ctx: &Ctx, e: &Expr) -> MetaResult<Res> {
        use lean_types::lean::metavar_context::MetavarDeclApi as _;
        let id = e.mvar_id().clone();
        let Some(decl) =
            m.with_mctx_ref(|mctx| crate::meta::meta_basic::mctx_find_decl(mctx, &id).cloned())
        else {
            return thrown(crate::meta::infer_type::exports::throw_unknown_mvar_obj(
                m, id,
            ));
        };
        if ctx.check() {
            self.check_mvar(m, ctx, &id, &[])?;
        }
        Ok(res(e.clone(), Some(decl.r#type().clone())))
    }

    fn visit_const(&mut self, m: &mut MetaM<'_>, ctx: &Ctx, e: &Expr) -> MetaResult<Res> {
        if !ctx.check() {
            return Ok(res(e.clone(), None));
        }
        let ExprView::Const { decl_name, us } = e.view() else {
            unreachable!("visitConst: a constant")
        };
        let cinfo = crate::meta::imports::get_const_val_ref(m, &decl_name)?;
        use lean_types::lean::declaration::ConstantValApi as _;
        if cinfo.level_params().len() == us.len() {
            let ty = crate::env::core_m_ops::instantiate_type_level_params(
                m.inner_mut(),
                cinfo,
                us.clone(),
            )?;
            Ok(res(e.clone(), Some(ty)))
        } else {
            thrown(
                crate::meta::infer_type::exports::throw_incorrect_number_of_levels_obj(
                    m,
                    decl_name.clone(),
                    us.clone(),
                ),
            )
        }
    }

    fn ensure_type(&mut self, m: &mut MetaM<'_>, ctx: &Ctx, r: Res) -> MetaResult<Res> {
        if !ctx.check() {
            return Ok(r);
        }
        let ty = self.r_type(m, &r)?;
        let r = res(r.expr, Some(ty.clone()));
        if matches!(ty.view(), ExprView::Sort { .. }) {
            return Ok(r);
        }
        let w = m.whnf(ty)?;
        let ExprView::Sort { u } = w.view() else {
            return thrown(crate::meta::infer_type::exports::throw_type_expected_obj(
                m, r.expr,
            ));
        };
        let r = res(r.expr, Some(Expr::sort(u.clone())));
        self.results.insert(ExprStructEq(r.expr.clone()), r.clone());
        Ok(r)
    }

    fn visit_app(
        &mut self,
        m: &mut MetaM<'_>,
        ctx: &Ctx,
        e: &Expr,
        f: Res,
        a: Res,
    ) -> MetaResult<Res> {
        if !ctx.check() {
            return Ok(res(e.update_app(f.expr, a.expr), None));
        }
        let mut f_type = self.r_type(m, &f)?;
        if !f_type.is_forall() {
            f_type = m.whnf(f_type)?;
        }
        match f_type.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let a_ty = self.r_type(m, &a)?;
                if !m.is_def_eq(binder_type.clone(), a_ty)? {
                    return thrown(crate::meta::check::exports::throw_app_type_mismatch(
                        m, f.expr, a.expr,
                    ));
                }
                let ty = slean_leanobj::instantiate::instantiate1(body, &a.expr);
                Ok(res(e.update_app(f.expr, a.expr), Some(ty)))
            }
            _ => thrown(
                crate::meta::infer_type::exports::throw_function_expected_obj(
                    m,
                    Expr::app(f.expr, a.expr),
                ),
            ),
        }
    }

    fn visit_type(&mut self, m: &mut MetaM<'_>, ctx: &Ctx, e: &Expr) -> MetaResult<Res> {
        let r = self.visit(m, ctx, e)?;
        self.ensure_type(m, ctx, r)
    }

    fn visit_app_args(&mut self, m: &mut MetaM<'_>, ctx: &Ctx, e: &Expr) -> MetaResult<Res> {
        if ctx.check() {
            if let ExprView::Mvar { mvar_id } = e.get_app_fn().view() {
                let args = e.get_app_args();
                self.check_mvar(m, ctx, mvar_id, &args)?;
            }
            fn go(l: &mut L, m: &mut MetaM<'_>, ctx: &Ctx, e: &Expr) -> MetaResult<Res> {
                let ExprView::App { r#fn, arg } = e.view() else {
                    return l.visit(m, ctx, e);
                };
                let f0 = r#fn.clone();
                let f = l.check_cache(m, &f0, |l, m| go(l, m, ctx, &f0))?;
                let a = l.visit(m, ctx, arg)?;
                l.visit_app(m, ctx, e, f, a)
            }
            go(self, m, ctx, e)
        } else {
            fn go2(l: &mut L, m: &mut MetaM<'_>, ctx: &Ctx, e: &Expr) -> MetaResult<Expr> {
                let ExprView::App { r#fn, arg } = e.view() else {
                    return Ok(l.visit(m, ctx, e)?.expr);
                };
                let f = go2(l, m, ctx, r#fn)?;
                let a = l.visit(m, ctx, arg)?.expr;
                Ok(e.update_app(f, a))
            }
            Ok(res(go2(self, m, ctx, e)?, None))
        }
    }

    fn visit_forall(&mut self, m: &mut MetaM<'_>, ctx: &Ctx, e: &Expr) -> MetaResult<Res> {
        if can_skip(e, 5) {
            return Ok(res(e.clone(), None));
        }
        let mut lctx = m.lctx().clone();
        let mut fvars: Vec<Expr> = Vec::new();
        let mut doms: Vec<Res> = Vec::new();
        let mut cur = e.clone();
        loop {
            if let Some(e2) = self.find_cache_no_bvars(&cur) {
                return m.with_local_context(lctx, LArray::new(), |m| {
                    self.finalize_forall(m, ctx, &fvars, &doms, e2)
                });
            }
            match cur.view() {
                ExprView::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => {
                    let xs = LArray::from_vec(fvars.clone());
                    let t0 = slean_leanobj::instantiate::instantiate_rev(binder_type, &xs);
                    let t = m.with_local_context(lctx.clone(), LArray::new(), |m| {
                        self.visit_type(m, ctx, &t0)
                    })?;
                    let id = m.mk_fresh_fvar_id();
                    lctx = crate::meta::imports::local_context_mk_local_decl(
                        lctx,
                        id.clone(),
                        binder_name.clone(),
                        t.expr.clone(),
                        binder_info,
                        0,
                    );
                    fvars.push(Expr::fvar(id));
                    doms.push(t);
                    let b = body.clone();
                    cur = b;
                }
                _ => {
                    let xs = LArray::from_vec(fvars.clone());
                    let b0 = slean_leanobj::instantiate::instantiate_rev(&cur, &xs);
                    return m.with_local_context(lctx, LArray::new(), |m| {
                        let e2 = self.visit(m, ctx, &b0)?;
                        self.finalize_forall(m, ctx, &fvars, &doms, e2)
                    });
                }
            }
        }
    }

    fn finalize_forall(
        &mut self,
        m: &mut MetaM<'_>,
        ctx: &Ctx,
        fvars: &[Expr],
        doms: &[Res],
        body: Res,
    ) -> MetaResult<Res> {
        let xs = LArray::from_vec(fvars.to_vec());
        let e2 = crate::data::vocab::local_context::binding_entries::mk_forall(
            m.lctx().clone(),
            &xs,
            &body.expr,
            true,
            false,
        );
        if !ctx.check() {
            return Ok(res(e2, None));
        }
        let b = self.ensure_type(m, ctx, body)?;
        let mut u = sort_level(b.ty.as_ref().expect("ensureType: a type"));
        for dom in doms.iter().rev() {
            let t = self.r_type(m, dom)?;
            u = crate::data::vocab::level::mk_level_imax_prime(sort_level(&t), u);
        }
        Ok(res(e2, Some(Expr::sort(u))))
    }

    fn visit_lambda_let(&mut self, m: &mut MetaM<'_>, ctx: &Ctx, e: &Expr) -> MetaResult<Res> {
        if can_skip(e, 5) {
            return Ok(res(e.clone(), None));
        }
        let mut lctx = m.lctx().clone();
        let mut fvars: Vec<Expr> = Vec::new();
        let mut let_fvars = ctx.let_fvars.clone();
        let mut cur = e.clone();
        loop {
            let xs = LArray::from_vec(fvars.clone());
            let in_ctx_ctx = Ctx {
                let_fvars: let_fvars.clone(),
            };
            match cur.view() {
                ExprView::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => {
                    let t0 = slean_leanobj::instantiate::instantiate_rev(binder_type, &xs);
                    let t = m.with_local_context(lctx.clone(), LArray::new(), |m| {
                        self.visit_type(m, &in_ctx_ctx, &t0)
                    })?;
                    let id = m.mk_fresh_fvar_id();
                    lctx = crate::meta::imports::local_context_mk_local_decl(
                        lctx,
                        id.clone(),
                        binder_name.clone(),
                        t.expr,
                        binder_info,
                        0,
                    );
                    fvars.push(Expr::fvar(id));
                    let b = body.clone();
                    cur = b;
                }
                ExprView::LetE {
                    decl_name,
                    r#type,
                    value,
                    body,
                    nondep,
                } => {
                    let t0 = slean_leanobj::instantiate::instantiate_rev(r#type, &xs);
                    let v0 = slean_leanobj::instantiate::instantiate_rev(value, &xs);
                    let t = m.with_local_context(lctx.clone(), LArray::new(), |m| {
                        self.visit_type(m, &in_ctx_ctx, &t0)
                    })?;
                    let v = m.with_local_context(lctx.clone(), LArray::new(), |m| {
                        self.visit(m, &in_ctx_ctx, &v0)
                    })?;
                    if !let_fvars.is_empty() {
                        let tt = t.expr.clone();
                        let vv = v.clone();
                        m.with_lctx(lctx.clone(), |m| -> MetaResult<()> {
                            let v_type = self.r_type(m, &vv)?;
                            if !m.is_def_eq(tt.clone(), v_type.clone())? {
                                let msg =
                                    crate::meta::check::exports::mk_has_type_but_is_expected_msg(
                                        m,
                                        v_type,
                                        tt.clone(),
                                        lean_types::Option::none(),
                                        &LArray::new(),
                                    )?;
                                return crate::meta::imports::throw_error_meta(
                                    m,
                                    m!(
                                        "invalid let declaration, term",
                                        crate::core::rt::message::indent_expr(&vv.expr),
                                        msg
                                    ),
                                );
                            }
                            Ok(())
                        })?;
                    }
                    let id = m.mk_fresh_fvar_id();
                    lctx = crate::data::vocab::local_context::mk_let_decl(
                        lctx,
                        id.clone(),
                        decl_name.clone(),
                        t.expr,
                        v.expr,
                        nondep,
                        lean_types::lean::local_context::LocalDeclKind::from_repr(0),
                    );
                    if !nondep {
                        let_fvars.push(id.clone());
                    }
                    fvars.push(Expr::fvar(id));
                    let b = body.clone();
                    cur = b;
                }
                _ => {
                    let b0 = slean_leanobj::instantiate::instantiate_rev(&cur, &xs);
                    return m.with_local_context(lctx, LArray::new(), |m| {
                        let body = self.visit(m, &in_ctx_ctx, &b0)?;
                        self.finalize_lambda_let(m, &fvars, body)
                    });
                }
            }
        }
    }

    fn finalize_lambda_let(
        &mut self,
        m: &mut MetaM<'_>,
        fvars: &[Expr],
        body: Res,
    ) -> MetaResult<Res> {
        trace_cls(m, C_LET_TO_HAVE_DEBUG.get(), || {
            let ty = match &body.ty {
                Some(t) => m!(t.clone()),
                None => m!("<not-available>"),
            };
            m!(
                "finalize ",
                crate::core::rt::message::of_list(List::from_vec(
                    fvars.iter().map(|x| m!(x.clone())).collect()
                )),
                ",",
                crate::core::rt::message::indent_d(m!(body.expr.clone(), " : ", ty))
            )
        })?;
        let xs = LArray::from_vec(fvars.to_vec());
        let mut r = res(
            slean_leanobj::abstract_::abstract_(&body.expr, &xs),
            body.ty
                .as_ref()
                .map(|t| slean_leanobj::abstract_::abstract_(t, &xs)),
        );
        for i in (0..fvars.len()).rev() {
            let id = fvars[i].fvar_id().clone();
            let Some(decl) = crate::meta::meta_basic::fvar_id_find_decl_q(m, &id) else {
                return thrown(crate::meta::basic_misc::exports::fvar_id_throw_unknown(
                    m.inner_mut(),
                    id,
                ));
            };
            match decl.view() {
                LocalDeclView::Cdecl {
                    user_name,
                    r#type,
                    bi,
                    ..
                } => {
                    let t = slean_leanobj::abstract_::abstract_range(r#type, &Nat::small(i), &xs);
                    r = res(
                        Expr::lam(user_name.clone(), t.clone(), r.expr, bi),
                        r.ty.map(|ty| Expr::forall_e(user_name.clone(), t, ty, bi)),
                    );
                }
                LocalDeclView::Ldecl {
                    user_name,
                    r#type,
                    value,
                    nondep,
                    ..
                } => {
                    let nondep = if nondep {
                        true
                    } else {
                        let zeta = crate::meta::basic_misc::exports::get_zeta_delta_fvar_ids(m)?;
                        if !crate::meta::imports::fvar_id_set_contains(&zeta, &id) {
                            self.count += 1;
                            true
                        } else {
                            false
                        }
                    };
                    let t = slean_leanobj::abstract_::abstract_range(r#type, &Nat::small(i), &xs);
                    let v = slean_leanobj::abstract_::abstract_range(value, &Nat::small(i), &xs);
                    let (n, t2, v2) = (user_name.clone(), t.clone(), v.clone());
                    r = res(
                        Expr::let_e(user_name.clone(), t, v, r.expr, nondep),
                        r.ty.map(|ty| {
                            if slean_leanobj::loose_bvars::has_loose_bvar_at(&ty, &Nat::small(0)) {
                                Expr::let_e(n, t2, v2, ty, nondep)
                            } else {
                                slean_leanobj::loose_bvars::lower(
                                    &ty,
                                    &Nat::small(1),
                                    &Nat::small(1),
                                )
                            }
                        }),
                    );
                }
                _ => unreachable!("LocalDecl: a constructor"),
            }
        }
        Ok(r)
    }

    fn visit_proj(
        &mut self,
        m: &mut MetaM<'_>,
        ctx: &Ctx,
        e: &Expr,
        struct_name: &Name,
        idx: usize,
        s: Res,
    ) -> MetaResult<Res> {
        if !ctx.check() {
            return Ok(res(e.update_proj(s.expr), None));
        }
        let st = self.r_type(m, &s)?;
        let struct_type = m.whnf(st)?;
        let prop = crate::meta::infer_type::is_prop(m, &struct_type)?;
        let failed = |m: &mut MetaM<'_>| -> MetaResult<Res> {
            let p = Expr::proj(struct_name.clone(), Nat::small(idx), s.expr.clone());
            crate::meta::imports::throw_error_meta(
                m,
                m!(
                    "invalid projection",
                    crate::core::rt::message::indent_expr(&p),
                    "\nfrom type",
                    crate::core::rt::message::indent_expr(&struct_type)
                ),
            )
        };
        // `matchConstStructure structType.getAppFn failed fun structVal structLvls ctorVal => …`.
        let ExprView::Const { decl_name, us } = struct_type.get_app_fn().view() else {
            return failed(m);
        };
        use lean_types::lean::declaration::{
            ConstantInfoView, ConstantValApi as _, ConstructorValApi as _, InductiveValApi as _,
        };
        let Some(ci) = crate::meta::imports::environment_find_q(&m.env(), decl_name) else {
            return failed(m);
        };
        let ConstantInfoView::InductInfo { val: ival } = ci.view() else {
            return failed(m);
        };
        let ival = ival.clone();
        let ctors: Vec<Name> = ival.ctors().iter().cloned().collect();
        if ctors.len() != 1 {
            return failed(m);
        }
        let cci = match crate::meta::imports::environment_find_q(&m.env(), &ctors[0]) {
            Some(c) => c,
            None => {
                return crate::meta::imports::throw_unknown_constant::<lean_obj::Obj>(
                    m,
                    ctors[0].clone(),
                )
                .map(|_| unreachable!("a throw returned"));
            }
        };
        let ConstantInfoView::CtorInfo { val: ctor_val } = cci.view() else {
            return failed(m);
        };
        let ctor_name = ctor_val.to_constant_val().name().clone();
        let struct_lvls = us.clone();
        if ival.to_constant_val().name() != struct_name {
            return failed(m);
        }
        let struct_type_args = struct_type.get_app_args();
        let num_params = nat_usize(ival.num_params());
        let num_indices = nat_usize(ival.num_indices());
        if num_params + num_indices != struct_type_args.len() {
            return failed(m);
        }
        let c = Expr::r#const(ctor_name, struct_lvls);
        let c = struct_type_args[..num_params]
            .iter()
            .fold(c, |f, a| Expr::app(f, a.clone()));
        let mut ctor_type = m.infer_type(c)?;
        let mut args: Vec<Expr> = Vec::new();
        let mut j = 0usize;
        let mut last_field_ty: Option<Expr> = None;
        for i in 0..=idx {
            if !ctor_type.is_forall() {
                ctor_type = m.whnf(slean_leanobj::instantiate::instantiate_rev_range(
                    &ctor_type,
                    &Nat::small(j),
                    &Nat::small(i),
                    &LArray::from_vec(args.clone()),
                ))?;
                j = i;
            }
            let ExprView::ForallE {
                binder_type, body, ..
            } = ctor_type.view()
            else {
                return failed(m);
            };
            let dom = slean_leanobj::instantiate::instantiate_rev_range(
                binder_type,
                &Nat::small(j),
                &Nat::small(i),
                &LArray::from_vec(args.clone()),
            );
            let body = body.clone();
            if prop && !crate::meta::infer_type::is_prop(m, &dom)? {
                return failed(m);
            }
            args.push(Expr::proj(
                struct_name.clone(),
                Nat::small(i),
                s.expr.clone(),
            ));
            ctor_type = body;
            last_field_ty = Some(dom);
        }
        let last_field_ty =
            crate::data::vocab::expr2::cleanup_annotations(last_field_ty.expect("a field"));
        Ok(res(e.update_proj(s.expr), Some(last_field_ty)))
    }

    /// Fast path when no dependent `let` is in scope (`!ctx.check()`) and debug tracing is off:
    /// skips subtrees without dependent `let`s in O(1) via `dep_let_nodes`, and delays
    /// `instantiate_rev`/`abstract_` across outer `Lam`/`ForallE` binders until an actual `LetE`
    /// is reached, avoiding O(N^2) binder opening on deep `bind` chains (e.g. `do` blocks).
    fn visit_unchecked(
        &mut self,
        m: &mut MetaM<'_>,
        e: &Expr,
        pending: &mut Vec<Expr>,
    ) -> MetaResult<Expr> {
        let addr = e.as_obj().addr();
        if !self.dep_let_nodes.contains(&addr) {
            return Ok(e.clone());
        }
        let ctx_tag = pending.last().map_or(0, |x| x.as_obj().addr());
        if let Some(cached) = self.unchecked_cache.get(&(addr, ctx_tag)) {
            return Ok(cached.clone());
        }
        let out = match e.view() {
            ExprView::App { r#fn, arg } => {
                let f = self.visit_unchecked(m, r#fn, pending)?;
                let a = self.visit_unchecked(m, arg, pending)?;
                e.update_app(f, a)
            }
            ExprView::Mdata { expr, .. } => {
                let r = self.visit_unchecked(m, expr, pending)?;
                e.update_mdata(r)
            }
            ExprView::Proj { r#struct, .. } => {
                let s = self.visit_unchecked(m, r#struct, pending)?;
                e.update_proj(s)
            }
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let t_new = self.visit_unchecked(m, binder_type, pending)?;
                let t_lctx =
                    if pending.is_empty() || !crate::data::vocab::expr::has_loose_bvars(&t_new) {
                        t_new.clone()
                    } else {
                        slean_leanobj::instantiate::instantiate_rev(
                            &t_new,
                            &LArray::from_vec(pending.clone()),
                        )
                    };
                let id = m.mk_fresh_fvar_id();
                let lctx = crate::meta::imports::local_context_mk_local_decl(
                    m.lctx().clone(),
                    id.clone(),
                    binder_name.clone(),
                    t_lctx,
                    binder_info,
                    0,
                );
                pending.push(Expr::fvar(id));
                let b_new = m.with_local_context(lctx, LArray::new(), |m| {
                    self.visit_unchecked(m, body, pending)
                });
                pending.pop();
                let b_new = b_new?;
                if t_new.as_obj().addr() == binder_type.as_obj().addr()
                    && b_new.as_obj().addr() == body.as_obj().addr()
                {
                    e.clone()
                } else {
                    Expr::lam(binder_name.clone(), t_new, b_new, binder_info)
                }
            }
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let t_new = self.visit_unchecked(m, binder_type, pending)?;
                let t_lctx =
                    if pending.is_empty() || !crate::data::vocab::expr::has_loose_bvars(&t_new) {
                        t_new.clone()
                    } else {
                        slean_leanobj::instantiate::instantiate_rev(
                            &t_new,
                            &LArray::from_vec(pending.clone()),
                        )
                    };
                let id = m.mk_fresh_fvar_id();
                let lctx = crate::meta::imports::local_context_mk_local_decl(
                    m.lctx().clone(),
                    id.clone(),
                    binder_name.clone(),
                    t_lctx,
                    binder_info,
                    0,
                );
                pending.push(Expr::fvar(id));
                let b_new = m.with_local_context(lctx, LArray::new(), |m| {
                    self.visit_unchecked(m, body, pending)
                });
                pending.pop();
                let b_new = b_new?;
                if t_new.as_obj().addr() == binder_type.as_obj().addr()
                    && b_new.as_obj().addr() == body.as_obj().addr()
                {
                    e.clone()
                } else {
                    Expr::forall_e(binder_name.clone(), t_new, b_new, binder_info)
                }
            }
            ExprView::LetE { .. } => {
                if pending.is_empty() {
                    self.visit(m, &Ctx::default(), e)?.expr
                } else {
                    let xs = LArray::from_vec(pending.clone());
                    let e_mat = slean_leanobj::instantiate::instantiate_rev(e, &xs);
                    let r = self.visit(m, &Ctx::default(), &e_mat)?;
                    slean_leanobj::abstract_::abstract_(&r.expr, &xs)
                }
            }
            _ => e.clone(),
        };
        self.unchecked_cache.insert((addr, ctx_tag), out.clone());
        Ok(out)
    }

    fn visit(&mut self, m: &mut MetaM<'_>, ctx: &Ctx, e: &Expr) -> MetaResult<Res> {
        let check = ctx.check();
        let e2 = e.clone();
        let cls = C_LET_TO_HAVE_DEBUG.get().clone();
        crate::core::rt::trace::with_trace_node(
            m,
            &cls,
            crate::core::rt::trace::default_trace_result,
            move |_, _| {
                Ok(m!(
                    "visit (check := ",
                    if check { "true" } else { "false" },
                    ")",
                    crate::core::rt::message::indent_expr(&e2)
                ))
            },
            |m| self.visit_core(m, ctx, e),
            true,
            "",
        )
    }

    fn visit_core(&mut self, m: &mut MetaM<'_>, ctx: &Ctx, e: &Expr) -> MetaResult<Res> {
        match e.view() {
            ExprView::Bvar { .. } => crate::meta::imports::throw_error_meta(
                m,
                m!("unexpected bound variable ", e.clone()),
            ),
            ExprView::Fvar { .. } => self.visit_fvar(m, e),
            ExprView::Mvar { .. } => self.visit_mvar(m, ctx, e),
            ExprView::Sort { u } => Ok(res(e.clone(), Some(Expr::sort(Level::succ(u.clone()))))),
            ExprView::Const { .. } => self.visit_const(m, ctx, e),
            ExprView::App { .. } => self.check_cache(m, e, |l, m| l.visit_app_args(m, ctx, e)),
            ExprView::ForallE { .. } => self.check_cache(m, e, |l, m| l.visit_forall(m, ctx, e)),
            ExprView::Lam { .. } | ExprView::LetE { .. } => {
                self.check_cache(m, e, |l, m| l.visit_lambda_let(m, ctx, e))
            }
            ExprView::Lit { a0 } => Ok(res(
                e.clone(),
                Some(crate::data::vocab::expr::literal_type(a0)),
            )),
            ExprView::Mdata { expr, .. } => {
                let r = self.visit(m, ctx, expr)?;
                Ok(res(e.update_mdata(r.expr), r.ty))
            }
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            } => {
                let (sn, i, s0) = (type_name.clone(), nat_usize(idx), r#struct.clone());
                self.check_cache(m, e, |l, m| {
                    let s = l.visit(m, ctx, &s0)?;
                    l.visit_proj(m, ctx, e, &sn, i, s)
                })
            }
            _ => unreachable!("Expr: a constructor"),
        }
    }
}

fn nat_usize(n: &Nat) -> usize {
    n.to_u64().unwrap_or(u64::MAX) as usize
}

/// `type.sortLevel!`.
fn sort_level(t: &Expr) -> Level {
    match t.view() {
        ExprView::Sort { u } => u.clone(),
        _ => panic!("sortLevel!: a sort expected"),
    }
}

/// `(collectFVars {} e).fvarIds`.
fn collect_fvar_ids(e: &Expr) -> Vec<FVarId> {
    let mut set = FxHashSet::default();
    crate::meta::have_telescope::collect_fvars(e, &mut set);
    set.into_iter().collect()
}

/// `LetToHave.main e`.
fn main(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
    let cls = C_LET_TO_HAVE.get().clone();
    let r = crate::core::rt::trace::with_trace_node(
        m,
        &cls,
        crate::core::rt::trace::default_trace_result,
        |_, r: &Result<(Expr, MessageData), lean_types::lean::exception::Exception>| match r {
            Ok((_, msg)) => Ok(msg.clone()),
            Err(ex) => Ok(crate::core::rt::imports::exception_to_message_data(
                ex.clone(),
            )),
        },
        |m| {
            let dep_let_nodes = collect_dep_let_nodes(e);
            if dep_let_nodes.is_empty() {
                return Ok((e.clone(), m!("no `let` expressions")));
            }
            crate::meta::closure::with_tracking_zeta_delta(m, |m| {
                m.with_transparency(TransparencyMode::All, |m| {
                    crate::meta::infer_type::with_infer_type_config(m, |m| {
                        let mut l = L {
                            count: 0,
                            results: FxHashMap::default(),
                            dep_let_nodes,
                            unchecked_cache: FxHashMap::default(),
                        };
                        let debug_on = crate::core::rt::trace::is_tracing_enabled_for(
                            m.inner(),
                            C_LET_TO_HAVE_DEBUG.get(),
                        );
                        let res_expr = if !debug_on {
                            let mut pending = Vec::new();
                            l.visit_unchecked(m, e, &mut pending)?
                        } else {
                            l.visit(m, &Ctx::default(), e)?.expr
                        };
                        if l.count == 0 {
                            trace_cls(m, C_LET_TO_HAVE.get(), || m!("result: (no change)"))?;
                        } else {
                            let re = res_expr.clone();
                            trace_cls(m, C_LET_TO_HAVE.get(), || {
                                m!("result:", crate::core::rt::message::indent_expr(&re))
                            })?;
                        }
                        let n = l.count;
                        Ok((
                            res_expr,
                            m!(
                                "transformed ",
                                n.to_string(),
                                " `let` expressions into `have` expressions"
                            ),
                        ))
                    })
                })
            })
        },
        true,
        "",
    )?;
    Ok(r.0)
}

/// `letToHave e`.
pub fn let_to_have(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
    use crate::core::rt::core_m::CoreOps as _;
    let opts = m.inner().options().clone();
    let run = |m: &mut MetaM<'_>, e: &Expr| -> MetaResult<Expr> {
        let e = m.instantiate_mvars(e.clone());
        crate::meta::abstract_nested_proofs::without_exporting(m, |m| main(m, &e))
    };
    if !crate::meta::imports::get_profiler(&opts) {
        return run(m, e);
    }
    let e2 = e.clone();
    let r = crate::meta::imports::profileit_meta(
        m,
        "let-to-have transformation",
        &opts,
        Name::anonymous(),
        move |m| {
            let e = m.instantiate_mvars(e2.clone());
            crate::meta::abstract_nested_proofs::without_exporting(m, |m| main(m, &e)).map(Some)
        },
    )?;
    Ok(r.expect("profileitM: the action's result"))
}

/// The compiled entries.
pub mod exports {
    /// `Context.check ctx` (private, LetToHave.lean:111): `!ctx.letFVars.isEmpty`. `Context` is a
    /// one-field structure, so the context is its list.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.LetToHave.0.Lean.Meta.LetToHave.Context.check",
        boxed
    )]
    pub fn context_check(ctx: &lean_types::lean::meta::let_to_have::Context) -> bool {
        use lean_obj::Value as _;
        // `[]` is the scalar `List.nil`; a `cons` is a constructor object.
        ctx.as_obj().ctor().is_some()
    }
    /// `whenCheck e m` (private, LetToHave.lean:114): the Lean action `m` when full checking is
    /// needed (`Context.check`), else `{ expr := e, type? := none }`. Inlined user code (and
    /// `visit`'s compiled callers) call it by name.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Meta.LetToHave.0.Lean.Meta.LetToHave.whenCheck",
        io,
        boxed
    )]
    pub fn when_check(
        e: Expr,
        m: lean_obj::Obj,
        ctx: &lean_types::lean::meta::let_to_have::Context,
        st: &lean_types::init::system::st::Ref<
            lean_obj::Obj,
            lean_types::lean::meta::let_to_have::State,
        >,
        meta_ctx: &lean_types::lean::meta::basic::Context,
        meta_st: &lean_types::init::system::st::Ref<
            lean_obj::Obj,
            lean_types::lean::meta::basic::State,
        >,
        core_ctx: &lean_types::lean::core_m::Context,
        core_st: &lean_types::init::system::st::Ref<lean_obj::Obj, lean_types::lean::core_m::State>,
    ) -> Result<lean_types::lean::meta::let_to_have::Result, lean_types::lean::exception::Exception>
    {
        use lean_obj::Value as _;
        use lean_types::lean::meta::let_to_have::{Result as LResult, ResultApi};
        if !context_check(ctx) {
            return Ok(LResult::mk(e, lean_types::Option::none()));
        }
        let out = lean_obj::closure::Closure::from_obj(m).apply(vec![
            ctx.clone().into_obj(),
            st.clone().into_obj(),
            meta_ctx.clone().into_obj(),
            meta_st.clone().into_obj(),
            core_ctx.clone().into_obj(),
            core_st.clone().into_obj(),
            lean_obj::Obj::boxed(0),
        ]);
        lean_obj::closure::decode_est_out(out)
            .map(LResult::from_obj)
            .map_err(lean_types::lean::exception::Exception::from_obj)
    }
    use super::*;

    /// `Lean.Meta.letToHave`.
    #[lean_obj::lean_export("Lean.Meta.letToHave", boxed)]
    pub fn let_to_have(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        super::let_to_have(m, &e)
    }
}
