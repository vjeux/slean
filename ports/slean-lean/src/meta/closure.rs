//! Port of Lean v4.37.0's `src/Lean/Meta/Closure.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `Closure.mkValueTypeClosure` (the `ClosureM` collection
//! of universe parameters, metavariables and free variables, `process`, `sortDecls`,
//! `mkBinding`) and `mkAuxTheorem`. `mkAuxDefinition` stays compiled (it calls the exported
//! `mkValueTypeClosure`).

#![forbid(unsafe_code)]

use crate::core::rt::message::MessageData;
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use crate::meta::transform::ExprStructEq;
use lean_obj::{LArray, Nat};
use lean_types::lean::expr::BinderInfo;
use lean_types::lean::local_context::LocalDeclKind;
use slean_base::hash::table::{FxHashMap, FxHashSet};

names! {
    N_U = "u";
    N_X = "_x";
    C_CLOSURE = "Meta.Closure";
}

struct Ctx {
    zeta_delta: bool,
    has_let_decls: bool,
}

#[derive(Default)]
struct St {
    visited_level: FxHashMap<Level, Level>,
    visited_expr: FxHashMap<ExprStructEq, Expr>,
    level_params: Vec<Name>,
    next_level_idx: usize,
    level_args: Vec<Level>,
    new_local_decls: Vec<LocalDecl>,
    new_local_decls_for_mvars: Vec<LocalDecl>,
    new_let_decls: Vec<LocalDecl>,
    next_expr_idx: usize,
    expr_mvar_args: Vec<Expr>,
    expr_fvar_args: Vec<Expr>,
    to_process: Vec<(FVarId, FVarId)>,
}

struct Cl {
    ctx: Ctx,
    s: St,
}

fn cdecl(fvar_id: FVarId, user_name: Name, ty: Expr, bi: BinderInfo) -> LocalDecl {
    LocalDecl::cdecl(
        Nat::small(0),
        fvar_id,
        user_name,
        ty,
        bi,
        LocalDeclKind::Default,
    )
}

impl Cl {
    fn visit_level(&mut self, u: &Level) -> Level {
        if !u.has_mvar() && !u.has_param() {
            return u.clone();
        }
        if let Some(v) = self.s.visited_level.get(u) {
            return v.clone();
        }
        let v = self.collect_level_aux(u);
        self.s.visited_level.insert(u.clone(), v.clone());
        v
    }

    fn mk_new_level_param(&mut self, u: &Level) -> Level {
        let p = slean_init::core_data::init::meta::defs::name_append_index_after(
            N_U.get().clone(),
            Nat::small(self.s.next_level_idx),
        );
        self.s.level_params.push(p.clone());
        self.s.next_level_idx += 1;
        self.s.level_args.push(u.clone());
        Level::param(p)
    }

    fn collect_level_aux(&mut self, u: &Level) -> Level {
        match u.view() {
            LevelView::Succ { a0 } => {
                let v = self.visit_level(a0);
                crate::data::vocab::level::update_succ_bang_impl(u, v)
            }
            LevelView::Max { a0, a1 } => {
                let v = self.visit_level(a0);
                let w = self.visit_level(a1);
                crate::data::vocab::level::update_max_bang_impl(u, v, w)
            }
            LevelView::Imax { a0, a1 } => {
                let v = self.visit_level(a0);
                let w = self.visit_level(a1);
                crate::data::vocab::level::update_imax_bang_impl(u, v, w)
            }
            LevelView::Mvar { .. } | LevelView::Param { .. } => self.mk_new_level_param(u),
            _ => u.clone(),
        }
    }

    fn collect_level(&mut self, u: &Level) -> Level {
        self.visit_level(u)
    }

    fn preprocess(&mut self, m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
        let e = m.instantiate_mvars(e.clone());
        // v4.36 skips the `check` when the local context has no let-declarations (`hasLetDecls`);
        // v4.35 (Meta/Closure.lean:173) checks whenever it does not zeta-delta expand, and that
        // check's `f a =?= f b` heuristics show in `diagnostics` (tests/elab/ack.lean; spec 036 FR4).
        let has_let_decls = self.ctx.has_let_decls;
        if !self.ctx.zeta_delta && has_let_decls {
            crate::meta::check::check(m, &e, lean_types::init::meta_types::TransparencyMode::All)?;
        }
        Ok(e)
    }

    fn mk_next_user_name(&mut self) -> Name {
        let n = slean_init::core_data::init::meta::defs::name_append_index_after(
            N_X.get().clone(),
            Nat::small(self.s.next_expr_idx),
        );
        self.s.next_expr_idx += 1;
        n
    }

    fn visit_expr(&mut self, m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
        use lean_types::expr_data::ExprDataApi as _;
        if !e.has_level_param() && !e.has_fvar() && !e.has_mvar() {
            return Ok(e.clone());
        }
        let key = ExprStructEq(e.clone());
        if let Some(r) = self.s.visited_expr.get(&key) {
            return Ok(r.clone());
        }
        let r = self.collect_expr_aux(m, e)?;
        self.s.visited_expr.insert(key, r.clone());
        Ok(r)
    }

    fn collect_expr_aux(&mut self, m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
        Ok(match e.view() {
            ExprView::Proj { r#struct, .. } => {
                let s = self.visit_expr(m, r#struct)?;
                e.update_proj(s)
            }
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let d = self.visit_expr(m, binder_type)?;
                let b = self.visit_expr(m, body)?;
                e.update_forall(d, b)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let d = self.visit_expr(m, binder_type)?;
                let b = self.visit_expr(m, body)?;
                e.update_lambda(d, b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let t = self.visit_expr(m, r#type)?;
                let v = self.visit_expr(m, value)?;
                let b = self.visit_expr(m, body)?;
                e.update_let(t, v, b)
            }
            ExprView::App { r#fn, arg } => {
                let f = self.visit_expr(m, r#fn)?;
                let a = self.visit_expr(m, arg)?;
                e.update_app(f, a)
            }
            ExprView::Mdata { expr, .. } => {
                let b = self.visit_expr(m, expr)?;
                e.update_mdata(b)
            }
            ExprView::Sort { u } => {
                let u = self.collect_level(u);
                e.update_sort(u)
            }
            ExprView::Const { us, .. } => {
                let us: Vec<Level> = us.iter().cloned().collect();
                let mut out = Vec::with_capacity(us.len());
                for u in &us {
                    out.push(self.collect_level(u));
                }
                e.update_const(List::from_vec(out))
            }
            ExprView::Mvar { mvar_id } => {
                let decl = m.get_mvar_decl(mvar_id)?;
                use lean_types::lean::metavar_context::MetavarDeclApi as _;
                let ty0 = decl.r#type().clone();
                let ty = self.preprocess(m, &ty0)?;
                let ty = self.visit_expr(m, &ty)?;
                let new_fvar_id = m.mk_fresh_fvar_id();
                let user_name = self.mk_next_user_name();
                let delayed = m.with_mctx_ref(|mctx| {
                    crate::meta::meta_basic::mctx_delayed_assignment(mctx, mvar_id).cloned()
                });
                let e2 = match delayed {
                    Some(d) => {
                        use lean_types::lean::metavar_context::DelayedMetavarAssignmentApi as _;
                        let n = d.fvars().len();
                        let e0 = e.clone();
                        m.forall_telescope_reducing_aux(
                            ty0.clone(),
                            Some(n),
                            false,
                            false,
                            |m, args, _| {
                                let body =
                                    args.iter().fold(e0.clone(), |f, a| Expr::app(f, a.clone()));
                                crate::meta::imports::mk_lambda_fvars(
                                    m,
                                    &LArray::from_vec(args.to_vec()),
                                    body,
                                    false,
                                    true,
                                    false,
                                    true,
                                    BinderInfo::Implicit,
                                )
                            },
                        )?
                    }
                    None => e.clone(),
                };
                self.s.new_local_decls_for_mvars.push(cdecl(
                    new_fvar_id.clone(),
                    user_name,
                    ty,
                    BinderInfo::Default,
                ));
                self.s.expr_mvar_args.push(e2);
                Expr::fvar(new_fvar_id)
            }
            ExprView::Fvar { fvar_id } => {
                let value = crate::meta::meta_basic::exports::fvar_id_get_value_q(
                    m,
                    fvar_id.clone(),
                    false,
                )?;
                match (self.ctx.zeta_delta, lean_types::OptionApi::get(&value)) {
                    (true, Some(v)) => {
                        let v = self.preprocess(m, v)?;
                        self.visit_expr(m, &v)?
                    }
                    _ => {
                        let new_fvar_id = m.mk_fresh_fvar_id();
                        self.s
                            .to_process
                            .push((fvar_id.clone(), new_fvar_id.clone()));
                        Expr::fvar(new_fvar_id)
                    }
                }
            }
            _ => e.clone(),
        })
    }

    fn collect_expr(&mut self, m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
        let e = self.preprocess(m, e)?;
        self.visit_expr(m, &e)
    }

    /// `pickNextToProcess?`: the element whose declaration comes last in the local context.
    fn pick_next_to_process(&mut self, m: &mut MetaM<'_>) -> Option<(FVarId, FVarId)> {
        if self.s.to_process.is_empty() {
            return None;
        }
        let lctx = m.lctx().clone();
        let index = |id: &FVarId| -> Nat {
            crate::data::vocab::local_context::index(&crate::data::vocab::local_context::get_bang(
                lctx.clone(),
                id.clone(),
            ))
        };
        let mut elem = self.s.to_process.pop().expect("nonempty");
        for i in 0..self.s.to_process.len() {
            let elem2 = self.s.to_process[i].clone();
            if index(&elem.0) < index(&elem2.0) {
                self.s.to_process[i] = elem;
                elem = elem2;
            }
        }
        Some(elem)
    }

    fn push_local_decl(
        &mut self,
        m: &mut MetaM<'_>,
        new_fvar_id: FVarId,
        user_name: Name,
        ty: &Expr,
        bi: BinderInfo,
    ) -> MetaResult<()> {
        let ty = self.collect_expr(m, ty)?;
        self.s
            .new_local_decls
            .push(cdecl(new_fvar_id, user_name, ty, bi));
        Ok(())
    }

    fn process(&mut self, m: &mut MetaM<'_>) -> MetaResult<()> {
        while let Some((fvar_id, new_fvar_id)) = self.pick_next_to_process(m) {
            let decl = crate::meta::meta_basic::fvar_id_get_decl(m, &fvar_id)?;
            match decl.view() {
                LocalDeclView::Cdecl {
                    user_name,
                    r#type,
                    bi,
                    ..
                } => {
                    let (user_name, ty) = (user_name.clone(), r#type.clone());
                    self.push_local_decl(m, new_fvar_id, user_name, &ty, bi)?;
                    self.s.expr_fvar_args.push(Expr::fvar(fvar_id));
                }
                LocalDeclView::Ldecl {
                    user_name,
                    r#type,
                    value,
                    nondep,
                    ..
                } => {
                    let (user_name, ty, val) = (user_name.clone(), r#type.clone(), value.clone());
                    let zeta = crate::meta::basic_misc::exports::get_zeta_delta_fvar_ids(m)?;
                    if nondep || !crate::meta::imports::fvar_id_set_contains(&zeta, &fvar_id) {
                        self.push_local_decl(m, new_fvar_id, user_name, &ty, BinderInfo::Default)?;
                        self.s.expr_fvar_args.push(Expr::fvar(fvar_id));
                    } else {
                        let ty = self.collect_expr(m, &ty)?;
                        let val = self.collect_expr(m, &val)?;
                        self.s.new_let_decls.push(LocalDecl::ldecl(
                            Nat::small(0),
                            new_fvar_id.clone(),
                            user_name,
                            ty,
                            val.clone(),
                            false,
                            LocalDeclKind::Default,
                        ));
                        for d in self.s.new_local_decls.iter_mut() {
                            *d = local_decl_replace_fvar_id(d, &new_fvar_id, &val);
                        }
                    }
                }
                _ => unreachable!("LocalDecl: a constructor"),
            }
        }
        Ok(())
    }
}

/// `LocalDecl.replaceFVarId fvarId e`.
fn local_decl_replace_fvar_id(d: &LocalDecl, fvar_id: &FVarId, e: &Expr) -> LocalDecl {
    match d.view() {
        LocalDeclView::Cdecl {
            index,
            fvar_id: id,
            user_name,
            r#type,
            bi,
            kind,
        } => LocalDecl::cdecl(
            index.clone(),
            id.clone(),
            user_name.clone(),
            crate::data::vocab::expr2::replace_fvar_id(r#type, fvar_id.clone(), e),
            bi,
            kind,
        ),
        LocalDeclView::Ldecl {
            index,
            fvar_id: id,
            user_name,
            r#type,
            value,
            nondep,
            kind,
        } => LocalDecl::ldecl(
            index.clone(),
            id.clone(),
            user_name.clone(),
            crate::data::vocab::expr2::replace_fvar_id(r#type, fvar_id.clone(), e),
            crate::data::vocab::expr2::replace_fvar_id(value, fvar_id.clone(), e),
            nondep,
            kind,
        ),
        _ => unreachable!("LocalDecl: a constructor"),
    }
}

/// `Closure.mkBinding isLambda decls b`.
pub fn mk_binding(is_lambda: bool, decls: &[LocalDecl], b: &Expr) -> Expr {
    let xs = LArray::from_vec(
        decls
            .iter()
            .map(|d| crate::data::vocab::local_context::to_expr(d.clone()))
            .collect(),
    );
    let mut b = slean_leanobj::abstract_::abstract_(b, &xs);
    for i in (0..decls.len()).rev() {
        match decls[i].view() {
            LocalDeclView::Cdecl {
                user_name,
                r#type,
                bi,
                ..
            } => {
                let ty = slean_leanobj::abstract_::abstract_range(r#type, &Nat::small(i), &xs);
                b = if is_lambda {
                    Expr::lam(user_name.clone(), ty, b, bi)
                } else {
                    Expr::forall_e(user_name.clone(), ty, b, bi)
                };
            }
            LocalDeclView::Ldecl {
                user_name,
                r#type,
                value,
                nondep,
                ..
            } => {
                if slean_leanobj::loose_bvars::has_loose_bvar_at(&b, &Nat::small(0)) {
                    let ty = slean_leanobj::abstract_::abstract_range(r#type, &Nat::small(i), &xs);
                    let val = slean_leanobj::abstract_::abstract_range(value, &Nat::small(i), &xs);
                    b = Expr::let_e(user_name.clone(), ty, val, b, nondep);
                } else {
                    b = slean_leanobj::loose_bvars::lower(&b, &Nat::small(1), &Nat::small(1));
                }
            }
            _ => unreachable!("LocalDecl: a constructor"),
        }
    }
    b
}

/// `withTrackingZetaDelta x`: a fresh cache, `trackZetaDelta := true` and an empty
/// `zetaDeltaFVarIds`, the cache and the set put back afterwards.
pub fn with_tracking_zeta_delta<R>(
    m: &mut MetaM<'_>,
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    use lean_types::lean::meta::basic::{ContextApi as _, StateApi as _};
    let cache_saved = m.with_state(|s| s.cache().clone());
    let empty = crate::lean_globals::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
        .get()
        .clone();
    m.state().update(|s| s.with_cache(empty));
    let ctx = crate::core::rt::core_m::copy_of(m.ctx()).with_track_zeta_delta(true);
    let r = m.with_ctx(&ctx, |m| {
        let saved = m.with_state(|s| s.zeta_delta_f_var_ids().clone());
        m.state()
            .update(|s| s.with_zeta_delta_f_var_ids(slean_rt::containers::TreeSetExt::empty()));
        let r = k(m);
        m.state().update(|s| s.with_zeta_delta_f_var_ids(saved));
        r
    });
    m.state().update(|s| s.with_cache(cache_saved));
    r
}

fn trace_closure(m: &mut MetaM<'_>, msg: impl FnOnce() -> MessageData) -> MetaResult<()> {
    if crate::core::rt::trace::is_tracing_enabled_for(m.inner(), C_CLOSURE.get()) {
        let msg = msg();
        crate::core::rt::trace::add_trace(m, C_CLOSURE.get(), msg)?;
    }
    Ok(())
}

/// `sortDecls sortedDecls sortedArgs toSortDecls toSortArgs`: the abstracted variables in a
/// dependency order (a depth-first topological sort over their types' free variables).
fn sort_decls(
    m: &mut MetaM<'_>,
    sorted_decls: Vec<LocalDecl>,
    sorted_args: Vec<Expr>,
    to_sort_decls: Vec<LocalDecl>,
    to_sort_args: Vec<Expr>,
) -> MetaResult<(Vec<LocalDecl>, Vec<Expr>)> {
    if to_sort_decls.is_empty() {
        return Ok((sorted_decls, sorted_args));
    }
    trace_closure(m, || {
        m!("MVars to abstract, topologically sorting the abstracted variables")
    })?;
    use crate::meta::basic::LocalDeclExt as _;
    let mut map: FxHashMap<FVarId, (LocalDecl, Expr)> = FxHashMap::default();
    for (d, a) in sorted_decls.iter().zip(sorted_args.iter()) {
        map.insert(d.fvar_id().clone(), (d.clone(), a.clone()));
    }
    for (d, a) in to_sort_decls.iter().zip(to_sort_args.iter()) {
        map.insert(d.fvar_id().clone(), (d.clone(), a.clone()));
    }
    struct Topo {
        temp: FxHashSet<FVarId>,
        done: FxHashSet<FVarId>,
        decls: Vec<LocalDecl>,
        args: Vec<Expr>,
    }
    fn visit(
        m: &mut MetaM<'_>,
        map: &FxHashMap<FVarId, (LocalDecl, Expr)>,
        t: &mut Topo,
        fvar_id: &FVarId,
    ) -> MetaResult<()> {
        use crate::meta::basic::LocalDeclExt as _;
        let Some((decl, arg)) = map.get(fvar_id) else {
            return Ok(());
        };
        if t.done.contains(decl.fvar_id()) {
            return Ok(());
        }
        trace_closure(m, || {
            m!(
                "Sorting decl ",
                Expr::fvar(decl.fvar_id().clone()),
                " : ",
                decl.type_().clone()
            )
        })?;
        if t.temp.contains(decl.fvar_id()) {
            return crate::meta::imports::throw_error_meta(
                m,
                m!("cycle detected in sorting abstracted variables"),
            );
        }
        if crate::data::vocab::local_context::is_let(decl, true) {
            crate::core::rt::monad_env::report_panic(lean_obj::LString::new(
                "PANIC at _private.Lean.Meta.Closure.0.Lean.Meta.Closure.sortDecls.visit Lean.Meta.Closure:390:4: assertion violation: !decl.isLet (allowNondep := true) -- should all be cdecls\n    ",
            ));
            return Ok(());
        }
        t.temp.insert(decl.fvar_id().clone());
        // `type.forEach'`: the free variables in visiting order, each subterm once.
        let mut order = Vec::new();
        let mut seen = FxHashSet::default();
        fn fvars_in_order(e: &Expr, seen: &mut FxHashSet<ExprStructEq>, out: &mut Vec<FVarId>) {
            if !seen.insert(ExprStructEq(e.clone())) {
                return;
            }
            if !e.has_fvar() {
                return;
            }
            match e.view() {
                ExprView::Fvar { fvar_id } => out.push(fvar_id.clone()),
                ExprView::ForallE {
                    binder_type, body, ..
                }
                | ExprView::Lam {
                    binder_type, body, ..
                } => {
                    fvars_in_order(binder_type, seen, out);
                    fvars_in_order(body, seen, out);
                }
                ExprView::LetE {
                    r#type,
                    value,
                    body,
                    ..
                } => {
                    fvars_in_order(r#type, seen, out);
                    fvars_in_order(value, seen, out);
                    fvars_in_order(body, seen, out);
                }
                ExprView::App { r#fn, arg } => {
                    fvars_in_order(r#fn, seen, out);
                    fvars_in_order(arg, seen, out);
                }
                ExprView::Mdata { expr, .. } => fvars_in_order(expr, seen, out),
                ExprView::Proj { r#struct, .. } => fvars_in_order(r#struct, seen, out),
                _ => {}
            }
        }
        fvars_in_order(decl.type_(), &mut seen, &mut order);
        for id in &order {
            visit(m, map, t, id)?;
        }
        t.decls.push(decl.clone());
        t.args.push(arg.clone());
        t.done.insert(decl.fvar_id().clone());
        Ok(())
    }
    let mut t = Topo {
        temp: FxHashSet::default(),
        done: FxHashSet::default(),
        decls: Vec::with_capacity(map.len()),
        args: Vec::with_capacity(map.len()),
    };
    for d in &sorted_decls {
        visit(m, &map, &mut t, d.fvar_id())?;
    }
    for d in &to_sort_decls {
        visit(m, &map, &mut t, d.fvar_id())?;
    }
    let ids: Vec<Expr> = t
        .decls
        .iter()
        .map(|d| Expr::fvar(d.fvar_id().clone()))
        .collect();
    trace_closure(m, || {
        m!(
            "Sorted fvars: ",
            crate::core::rt::message::of_list(List::from_vec(
                ids.iter().map(|x| m!(x.clone())).collect()
            ))
        )
    })?;
    Ok((t.decls, t.args))
}

/// `Closure.mkValueTypeClosure type value zetaDelta`, as Rust values.
pub struct ValueTypeClosure {
    pub level_params: Vec<Name>,
    pub r#type: Expr,
    pub value: Expr,
    pub level_args: Vec<Level>,
    pub expr_args: Vec<Expr>,
}

/// `Closure.mkValueTypeClosure type value zetaDelta`.
pub fn mk_value_type_closure(
    m: &mut MetaM<'_>,
    ty: &Expr,
    value: &Expr,
    zeta_delta: bool,
) -> MetaResult<ValueTypeClosure> {
    let has_let_decls = crate::meta::depends_on::local_decls(m.lctx())
        .iter()
        .any(|d| crate::data::vocab::local_context::is_let(d, false));
    let mut cl = Cl {
        ctx: Ctx {
            zeta_delta,
            has_let_decls,
        },
        s: St {
            next_level_idx: 1,
            next_expr_idx: 1,
            ..Default::default()
        },
    };
    let (ty, value) = with_tracking_zeta_delta(m, |m| {
        let ty = cl.collect_expr(m, ty)?;
        let value = cl.collect_expr(m, value)?;
        cl.process(m)?;
        Ok((ty, value))
    })?;
    let s = cl.s;
    let mut new_local_decls = s.new_local_decls;
    new_local_decls.reverse();
    let mut fvar_args = s.expr_fvar_args;
    fvar_args.reverse();
    let (new_local_decls, new_args) = sort_decls(
        m,
        new_local_decls,
        fvar_args,
        s.new_local_decls_for_mvars,
        s.expr_mvar_args,
    )?;
    let mut new_let_decls = s.new_let_decls;
    new_let_decls.reverse();
    let ty = mk_binding(
        false,
        &new_local_decls,
        &mk_binding(false, &new_let_decls, &ty),
    );
    let value = mk_binding(
        true,
        &new_local_decls,
        &mk_binding(true, &new_let_decls, &value),
    );
    if value.has_fvar() {
        return crate::meta::imports::panic_meta(
            m,
            "Lean.Meta.Closure.mkValueTypeClosure",
            "Lean.Meta.Closure",
            424,
            2,
            "assertion violation: !value.hasFVar  -- In case https://github.com/leanprover/lean4/issues/10705 resurfaces in a new way\n  ",
        );
    }
    Ok(ValueTypeClosure {
        level_params: s.level_params,
        r#type: ty,
        value,
        level_args: s.level_args,
        expr_args: new_args,
    })
}

/// `mkAuxTheorem type value zetaDelta kind? cache`.
pub fn mk_aux_theorem(
    m: &mut MetaM<'_>,
    ty: &Expr,
    value: &Expr,
    zeta_delta: bool,
    kind: lean_types::Option<Name>,
    cache: bool,
) -> MetaResult<Expr> {
    let r = mk_value_type_closure(m, ty, value, zeta_delta)?;
    let name = crate::tactic_meta::meta::tactic::aux_lemma::exports::mk_aux_lemma(
        m,
        List::from_vec(r.level_params),
        r.r#type,
        r.value,
        kind,
        cache,
        false,
        false,
        false,
    )?;
    let c = Expr::r#const(name, List::from_vec(r.level_args));
    Ok(r.expr_args.into_iter().fold(c, Expr::app))
}

/// `mkAuxDefinitionFor name value zetaDelta compile logCompileErrors`: `mkAuxDefinition` at the
/// value's inferred type, head-beta reduced.
pub fn mk_aux_definition_for(
    m: &mut MetaM<'_>,
    name: &Name,
    value: &Expr,
    zeta_delta: bool,
    compile: bool,
    log_compile_errors: bool,
) -> MetaResult<Expr> {
    let ty = m.infer_type(value.clone())?;
    let ty = crate::data::vocab::expr2::head_beta(ty);
    mk_aux_definition(m, name, &ty, value, zeta_delta, compile, log_compile_errors)
}

/// `mkAuxDefinition name type value zetaDelta compile logCompileErrors`.
pub fn mk_aux_definition(
    m: &mut MetaM<'_>,
    name: &Name,
    ty: &Expr,
    value: &Expr,
    zeta_delta: bool,
    compile: bool,
    log_compile_errors: bool,
) -> MetaResult<Expr> {
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi as _, Declaration, DeclarationApi as _, DefinitionSafety,
        DefinitionVal, DefinitionValApi as _, ReducibilityHints, ReducibilityHintsApi as _,
    };
    let r = mk_value_type_closure(m, ty, value, zeta_delta)?;
    let env = m.env();
    let height =
        crate::env::environment::get_max_height(env.clone(), r.value.clone()).wrapping_add(1);
    let hints = ReducibilityHints::regular(height);
    // `mkDefinitionValInferringUnsafe name levelParams type value hints`.
    let safety = if crate::env::environment::has_unsafe(env.clone(), &r.r#type)
        || crate::env::environment::has_unsafe(env, &r.value)
    {
        DefinitionSafety::Unsafe
    } else {
        DefinitionSafety::Safe
    };
    let defn = DefinitionVal::mk(
        ConstantVal::mk(
            name.clone(),
            List::from_vec(r.level_params.clone()),
            r.r#type.clone(),
        ),
        r.value.clone(),
        hints,
        safety,
        List::cons(name.clone(), List::nil()),
    );
    let decl = Declaration::defn_decl(defn);
    crate::env::add_decl::add_decl(m.core_mut(), decl.clone(), false)?;
    if compile {
        crate::env::core_m_ops::compile_decl(m.core_mut(), decl, log_compile_errors)?;
    }
    let c = Expr::r#const(name.clone(), List::from_vec(r.level_args));
    Ok(r.expr_args.into_iter().fold(c, Expr::app))
}

/// The compiled entries.
pub mod exports {

    /// `Lean.Meta.mkAuxDefinitionFor`.
    #[lean_obj::lean_export("Lean.Meta.mkAuxDefinitionFor", boxed)]
    pub fn mk_aux_definition_for(
        m: &mut MetaM<'_>,
        name: Name,
        value: Expr,
        zeta_delta: bool,
        compile: bool,
        log_compile_errors: bool,
    ) -> MetaResult<Expr> {
        super::mk_aux_definition_for(m, &name, &value, zeta_delta, compile, log_compile_errors)
    }

    /// `Closure.mkBinding isLambda decls b`.
    pub fn mk_binding_e(
        is_lambda: bool,
        decls: lean_obj::LArray<lean_types::lean::local_context::LocalDecl>,
        b: &Expr,
    ) -> Expr {
        let decls: Vec<_> = decls.iter().cloned().collect();
        super::mk_binding(is_lambda, &decls, b)
    }
    /// `Closure.mkLambda decls b`.
    #[lean_obj::lean_export("Lean.Meta.Closure.mkLambda", boxed)]
    pub fn mk_lambda_e(
        decls: lean_obj::LArray<lean_types::lean::local_context::LocalDecl>,
        b: &Expr,
    ) -> Expr {
        mk_binding_e(true, decls, b)
    }
    /// `Closure.mkForall decls b`.
    pub fn mk_forall_e(
        decls: lean_obj::LArray<lean_types::lean::local_context::LocalDecl>,
        b: &Expr,
    ) -> Expr {
        mk_binding_e(false, decls, b)
    }
    use super::*;

    /// `Lean.Meta.Closure.mkValueTypeClosure`.
    pub fn mk_value_type_closure(
        m: &mut MetaM<'_>,
        ty: Expr,
        value: Expr,
        zeta_delta: bool,
    ) -> MetaResult<lean_types::lean::meta::closure::MkValueTypeClosureResult> {
        use lean_types::lean::meta::closure::MkValueTypeClosureResultApi as _;
        let r = super::mk_value_type_closure(m, &ty, &value, zeta_delta)?;
        Ok(
            lean_types::lean::meta::closure::MkValueTypeClosureResult::mk(
                LArray::from_vec(r.level_params),
                r.r#type,
                r.value,
                LArray::from_vec(r.level_args),
                LArray::from_vec(r.expr_args),
            ),
        )
    }

    /// `Lean.Meta.mkAuxDefinition`.
    pub fn mk_aux_definition(
        m: &mut MetaM<'_>,
        name: Name,
        ty: Expr,
        value: Expr,
        zeta_delta: bool,
        compile: bool,
        log_compile_errors: bool,
    ) -> MetaResult<Expr> {
        super::mk_aux_definition(
            m,
            &name,
            &ty,
            &value,
            zeta_delta,
            compile,
            log_compile_errors,
        )
    }

    /// `Lean.Meta.mkAuxTheorem`.
    #[lean_obj::lean_export("Lean.Meta.mkAuxTheorem", boxed)]
    pub fn mk_aux_theorem(
        m: &mut MetaM<'_>,
        ty: Expr,
        value: Expr,
        zeta_delta: bool,
        kind: lean_types::Option<Name>,
        cache: bool,
    ) -> MetaResult<Expr> {
        super::mk_aux_theorem(m, &ty, &value, zeta_delta, kind, cache)
    }
}
