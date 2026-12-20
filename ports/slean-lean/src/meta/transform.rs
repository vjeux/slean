//! Port of Lean v4.37.0's `src/Lean/Meta/Transform.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `Core.transform` and `Meta.transformWithCache`/`transform`
//! as Rust traversals over closures (the compiled versions are specialized at each Lean call site,
//! so Rust ports call these), and the module's concrete transformations (`Core.betaReduce`,
//! `zetaReduce`, `zetaDeltaFVars`, `unfoldDeclsFrom`, `unfoldIfArgIsAppOf`,
//! `eraseInaccessibleAnnotations`, `erasePatternRefAnnotations`).

#![forbid(unsafe_code)]

use crate::core::rt::core_m::{CoreM, CoreOps, CoreResult};
use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, Nat, Value};
use lean_types::lean::expr::BinderInfo;
use slean_leanobj::fx::FxHashMap;

/// `TransformStep`.
#[derive(Clone)]
pub enum Step {
    Done(Expr),
    Visit(Expr),
    Continue(Option<Expr>),
}

/// `ExprStructEq`: an expression up to `Expr.equal`, hashed by `Expr.hash`.
#[derive(Clone)]
pub struct ExprStructEq(pub Expr);

impl PartialEq for ExprStructEq {
    fn eq(&self, o: &Self) -> bool {
        self.0.as_obj().addr() == o.0.as_obj().addr()
            || slean_leanobj::expr_eq::expr_equal(&self.0, &o.0)
    }
}
impl Eq for ExprStructEq {}
impl std::hash::Hash for ExprStructEq {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(lean_types::expr_data::ExprDataApi::hash(&self.0));
    }
}

/// A transformation cache (`MonadCacheT ExprStructEq Expr`).
pub type Cache = FxHashMap<ExprStructEq, Expr>;

/// spec 001 FR5: the heartbeats of a node `Core.transform`/`Meta.transform` visit (Lean code in
/// `MonadCacheT` over `StateRefT`: the monadic frames, `checkCache`'s key and insert, the `pre` and
/// `post` steps, `withApp`'s arrays) beyond the allocations this walk makes itself, which Lean
/// counts and this walk does not: measured at 7 to 10 per visited node and 2 per cache hit
/// (`betaReduce`/`zetaReduce` on app chains, wide apps, binders, projections and literals), so a
/// visit charges 6 and a hit 1, under Lean's counts.
const VISIT_HEARTBEATS: u64 = 6;
const HIT_HEARTBEATS: u64 = 1;

fn mk_app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

// -------------------------------------------------------------------------------------------------
// `Core.transform`.

/// The `pre`/`post` callbacks of [`core_transform`].
pub type CoreFn<'f> = dyn FnMut(&mut CoreM<'_>, &Expr) -> CoreResult<Step> + 'f;

struct CoreT<'a, 'f> {
    pre: &'a mut CoreFn<'f>,
    post: &'a mut CoreFn<'f>,
    cache: Cache,
}

impl CoreT<'_, '_> {
    fn visit(&mut self, m: &mut CoreM<'_>, e: &Expr) -> CoreResult<Expr> {
        let key = ExprStructEq(e.clone());
        if let Some(r) = self.cache.get(&key) {
            slean_leanobj::abi::add_heartbeats(HIT_HEARTBEATS);
            return Ok(r.clone());
        }
        slean_leanobj::abi::add_heartbeats(VISIT_HEARTBEATS);
        let r = m.with_inc_rec_depth(|m| {
            m.check_system("transform")?;
            match (self.pre)(m, e)? {
                Step::Done(e) => Ok(e),
                Step::Visit(e) => {
                    let e = self.visit(m, &e)?;
                    self.visit_post(m, e)
                }
                Step::Continue(e2) => {
                    let e = e2.unwrap_or_else(|| e.clone());
                    let r = match e.view() {
                        ExprView::ForallE {
                            binder_type, body, ..
                        } => {
                            let d = self.visit(m, binder_type)?;
                            let b = self.visit(m, body)?;
                            e.update_forall(d, b)
                        }
                        ExprView::Lam {
                            binder_type, body, ..
                        } => {
                            let d = self.visit(m, binder_type)?;
                            let b = self.visit(m, body)?;
                            e.update_lambda(d, b)
                        }
                        ExprView::LetE {
                            r#type,
                            value,
                            body,
                            ..
                        } => {
                            let t = self.visit(m, r#type)?;
                            let v = self.visit(m, value)?;
                            let b = self.visit(m, body)?;
                            e.update_let(t, v, b)
                        }
                        ExprView::App { .. } => {
                            // v4.37: `e.mapAppN fun f args => return (← visit f, ← args.mapM
                            // visit)`: the spine rebuilt by `updateAppN`, each application node
                            // of `e` kept where its function and argument came back pointer-equal.
                            let f = self.visit(m, e.get_app_fn())?;
                            let mut args = Vec::new();
                            for a in e.get_app_args().iter() {
                                args.push(self.visit(m, a)?);
                            }
                            crate::data::vocab::expr_odb::app_spine_entries::update_app_n(
                                &e,
                                f,
                                &LArray::from_vec(args),
                            )
                        }
                        ExprView::Mdata { expr, .. } => {
                            let b = self.visit(m, expr)?;
                            e.update_mdata(b)
                        }
                        ExprView::Proj { r#struct, .. } => {
                            let b = self.visit(m, r#struct)?;
                            e.update_proj(b)
                        }
                        _ => e.clone(),
                    };
                    self.visit_post(m, r)
                }
            }
        })?;
        self.cache.insert(key, r.clone());
        Ok(r)
    }

    fn visit_post(&mut self, m: &mut CoreM<'_>, e: Expr) -> CoreResult<Expr> {
        match (self.post)(m, &e)? {
            Step::Done(e) => Ok(e),
            Step::Visit(e) => self.visit(m, &e),
            Step::Continue(e2) => Ok(e2.unwrap_or(e)),
        }
    }
}

/// `Core.transform input pre post`.
pub fn core_transform(
    m: &mut CoreM<'_>,
    input: &Expr,
    pre: &mut CoreFn<'_>,
    post: &mut CoreFn<'_>,
) -> CoreResult<Expr> {
    let mut t = CoreT {
        pre,
        post,
        cache: Cache::default(),
    };
    t.visit(m, input)
}

/// `fun _ => return .continue`.
pub fn core_continue(_: &mut CoreM<'_>, _: &Expr) -> CoreResult<Step> {
    Ok(Step::Continue(None))
}

/// `fun e => return .done e`.
pub fn core_done(_: &mut CoreM<'_>, e: &Expr) -> CoreResult<Step> {
    Ok(Step::Done(e.clone()))
}

// -------------------------------------------------------------------------------------------------
// `Meta.transformWithCache`.

/// The `pre`/`post` callbacks of [`transform_with_cache`].
pub type MetaFn<'f> = dyn FnMut(&mut MetaM<'_>, &Expr) -> MetaResult<Step> + 'f;

/// The flags of `Meta.transformWithCache`.
#[derive(Clone, Copy, Default)]
pub struct Flags {
    pub used_let_only: bool,
    pub skip_const_in_app: bool,
    pub skip_instances: bool,
}

struct MetaT<'a, 'f> {
    pre: &'a mut MetaFn<'f>,
    post: &'a mut MetaFn<'f>,
    flags: Flags,
    cache: Cache,
}

impl MetaT<'_, '_> {
    fn visit(&mut self, m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
        let key = ExprStructEq(e.clone());
        if let Some(r) = self.cache.get(&key) {
            slean_leanobj::abi::add_heartbeats(HIT_HEARTBEATS);
            return Ok(r.clone());
        }
        slean_leanobj::abi::add_heartbeats(VISIT_HEARTBEATS);
        let r = m.with_inc_rec_depth(|m| {
            m.check_system("transform")?;
            match (self.pre)(m, e)? {
                Step::Done(e) => Ok(e),
                Step::Visit(e) => self.visit(m, &e),
                Step::Continue(e2) => {
                    let e = e2.unwrap_or_else(|| e.clone());
                    match e.view() {
                        ExprView::ForallE { .. } => self.visit_forall(m, Vec::new(), &e),
                        ExprView::Lam { .. } => self.visit_lambda(m, Vec::new(), &e),
                        ExprView::LetE { .. } => self.visit_let(m, Vec::new(), &e),
                        ExprView::App { .. } => self.visit_app(m, &e),
                        ExprView::Mdata { expr, .. } => {
                            let b = self.visit(m, expr)?;
                            self.visit_post(m, e.update_mdata(b))
                        }
                        ExprView::Proj { r#struct, .. } => {
                            let b = self.visit(m, r#struct)?;
                            self.visit_post(m, e.update_proj(b))
                        }
                        _ => self.visit_post(m, e.clone()),
                    }
                }
            }
        })?;
        self.cache.insert(key, r.clone());
        Ok(r)
    }

    fn visit_post(&mut self, m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        match (self.post)(m, &e)? {
            Step::Done(e) => Ok(e),
            Step::Visit(e) => self.visit(m, &e),
            Step::Continue(e2) => Ok(e2.unwrap_or(e)),
        }
    }

    fn visit_lambda(
        &mut self,
        m: &mut MetaM<'_>,
        mut fvars: Vec<Expr>,
        e: &Expr,
    ) -> MetaResult<Expr> {
        match e.view() {
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let xs = LArray::from_vec(fvars.clone());
                let d = self.visit(
                    m,
                    &slean_leanobj::instantiate::instantiate_rev(binder_type, &xs),
                )?;
                let body = body.clone();
                m.with_local_decl(binder_name.clone(), binder_info, d, |m, x| {
                    fvars.push(x);
                    self.visit_lambda(m, fvars, &body)
                })
            }
            _ => {
                let xs = LArray::from_vec(fvars);
                let b = self.visit(m, &slean_leanobj::instantiate::instantiate_rev(e, &xs))?;
                let r = crate::meta::imports::mk_lambda_fvars(
                    m,
                    &xs,
                    b,
                    false,
                    self.flags.used_let_only,
                    false,
                    true,
                    BinderInfo::Implicit,
                )?;
                self.visit_post(m, r)
            }
        }
    }

    fn visit_forall(
        &mut self,
        m: &mut MetaM<'_>,
        mut fvars: Vec<Expr>,
        e: &Expr,
    ) -> MetaResult<Expr> {
        match e.view() {
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let xs = LArray::from_vec(fvars.clone());
                let d = self.visit(
                    m,
                    &slean_leanobj::instantiate::instantiate_rev(binder_type, &xs),
                )?;
                let body = body.clone();
                m.with_local_decl(binder_name.clone(), binder_info, d, |m, x| {
                    fvars.push(x);
                    self.visit_forall(m, fvars, &body)
                })
            }
            _ => {
                let xs = LArray::from_vec(fvars);
                let b = self.visit(m, &slean_leanobj::instantiate::instantiate_rev(e, &xs))?;
                let r = crate::meta::imports::mk_forall_fvars(
                    m,
                    &xs,
                    b,
                    false,
                    self.flags.used_let_only,
                    true,
                    BinderInfo::Implicit,
                )?;
                self.visit_post(m, r)
            }
        }
    }

    fn visit_let(&mut self, m: &mut MetaM<'_>, mut fvars: Vec<Expr>, e: &Expr) -> MetaResult<Expr> {
        match e.view() {
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                nondep,
            } => {
                let xs = LArray::from_vec(fvars.clone());
                let t = self.visit(m, &slean_leanobj::instantiate::instantiate_rev(r#type, &xs))?;
                let v = self.visit(m, &slean_leanobj::instantiate::instantiate_rev(value, &xs))?;
                let body = body.clone();
                m.with_let_decl(decl_name.clone(), t, v, nondep, 0, |m, x| {
                    fvars.push(x);
                    self.visit_let(m, fvars, &body)
                })
            }
            _ => {
                let xs = LArray::from_vec(fvars);
                let b = self.visit(m, &slean_leanobj::instantiate::instantiate_rev(e, &xs))?;
                let r = crate::meta::imports::mk_lambda_fvars(
                    m,
                    &xs,
                    b,
                    false,
                    self.flags.used_let_only,
                    false,
                    false,
                    BinderInfo::Implicit,
                )?;
                self.visit_post(m, r)
            }
        }
    }

    fn visit_app(&mut self, m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
        let f0 = e.get_app_fn().clone();
        let args: Vec<Expr> = e.get_app_args().to_vec();
        let f = if self.flags.skip_const_in_app && f0.is_const() {
            f0
        } else {
            self.visit(m, &f0)?
        };
        if self.flags.skip_instances {
            let info = crate::meta::fun_info::exports::get_fun_info_n_args(
                m,
                f.clone(),
                Nat::small(args.len()),
            )?;
            let infos = {
                use lean_types::lean::meta::basic::FunInfoApi as _;
                info.param_info().clone()
            };
            let mut out = args.clone();
            for (i, arg) in args.iter().enumerate() {
                if let Some(pi) = infos.get(i) {
                    use lean_types::lean::meta::basic::ParamInfoApi as _;
                    // `info.isInstance`: the parameter's type is a class (whatever its binder).
                    if pi.is_instance() {
                        continue;
                    }
                }
                out[i] = self.visit(m, arg)?;
            }
            self.visit_post(m, mk_app_n(f, &out))
        } else {
            let mut out = Vec::with_capacity(args.len());
            for a in &args {
                out.push(self.visit(m, a)?);
            }
            self.visit_post(m, mk_app_n(f, &out))
        }
    }
}

/// `Meta.transformWithCache input cache pre post usedLetOnly skipConstInApp skipInstances`.
pub fn transform_with_cache(
    m: &mut MetaM<'_>,
    input: &Expr,
    cache: Cache,
    pre: &mut MetaFn<'_>,
    post: &mut MetaFn<'_>,
    flags: Flags,
) -> MetaResult<(Expr, Cache)> {
    let mut t = MetaT {
        pre,
        post,
        flags,
        cache,
    };
    let r = t.visit(m, input)?;
    Ok((r, t.cache))
}

/// `Meta.transform input pre post usedLetOnly skipConstInApp`.
pub fn transform(
    m: &mut MetaM<'_>,
    input: &Expr,
    pre: &mut MetaFn<'_>,
    post: &mut MetaFn<'_>,
    used_let_only: bool,
    skip_const_in_app: bool,
) -> MetaResult<Expr> {
    let flags = Flags {
        used_let_only,
        skip_const_in_app,
        skip_instances: false,
    };
    Ok(transform_with_cache(m, input, Cache::default(), pre, post, flags)?.0)
}

/// `fun _ => return .continue`.
pub fn meta_continue(_: &mut MetaM<'_>, _: &Expr) -> MetaResult<Step> {
    Ok(Step::Continue(None))
}

/// `fun e => return .done e`.
pub fn meta_done(_: &mut MetaM<'_>, e: &Expr) -> MetaResult<Step> {
    Ok(Step::Done(e.clone()))
}

// -------------------------------------------------------------------------------------------------
// The module's transformations.

/// `Core.betaReduce e`.
pub fn beta_reduce(m: &mut CoreM<'_>, e: &Expr) -> CoreResult<Expr> {
    let mut pre = |_: &mut CoreM<'_>, e: &Expr| -> CoreResult<Step> {
        Ok(
            if crate::data::vocab::expr2::is_head_beta_target(e, false) {
                Step::Visit(crate::data::vocab::expr2::head_beta(e.clone()))
            } else {
                Step::Continue(None)
            },
        )
    };
    core_transform(m, e, &mut pre, &mut core_done)
}

/// `zetaReduce e zetaDelta zetaHave beta`.
pub fn zeta_reduce(
    m: &mut MetaM<'_>,
    e: &Expr,
    zeta_delta: bool,
    zeta_have: bool,
    beta: bool,
) -> MetaResult<Expr> {
    let n = crate::data::vocab::local_context::num_indices(m.lctx().clone());
    let unfold = move |m: &mut MetaM<'_>, fvar_id: &FVarId| -> MetaResult<Option<Expr>> {
        let Some(decl) = crate::meta::meta_basic::fvar_id_find_decl_q(m, fvar_id) else {
            return Ok(None);
        };
        let index = crate::data::vocab::local_context::index(&decl);
        if !zeta_delta && index < n {
            return Ok(None);
        }
        let allow_nondep = zeta_have && index >= n;
        Ok(
            lean_types::OptionApi::get(&crate::data::vocab::local_context::value_q(
                &decl,
                allow_nondep,
            ))
            .cloned(),
        )
    };
    if beta {
        let mut pre = |m: &mut MetaM<'_>, e: &Expr| -> MetaResult<Step> {
            let ExprView::Fvar { fvar_id } = e.get_app_fn().view() else {
                return Ok(Step::Continue(None));
            };
            let Some(value) = unfold(m, fvar_id)? else {
                return Ok(Step::Continue(None));
            };
            let v = m.instantiate_mvars(value);
            Ok(Step::Visit(crate::data::vocab::expr2::beta(
                v,
                LArray::from_vec(e.get_app_args().to_vec()),
            )))
        };
        transform(m, e, &mut pre, &mut meta_done, true, false)
    } else {
        let mut pre = |m: &mut MetaM<'_>, e: &Expr| -> MetaResult<Step> {
            let ExprView::Fvar { fvar_id } = e.view() else {
                return Ok(Step::Continue(None));
            };
            let Some(value) = unfold(m, fvar_id)? else {
                return Ok(Step::Done(e.clone()));
            };
            Ok(Step::Visit(m.instantiate_mvars(value)))
        };
        transform(m, e, &mut pre, &mut meta_done, true, false)
    }
}

/// `zetaDeltaFVars e fvars`.
pub fn zeta_delta_fvars(m: &mut MetaM<'_>, e: &Expr, fvars: &LArray<FVarId>) -> MetaResult<Expr> {
    let mut pre = |m: &mut MetaM<'_>, e: &Expr| -> MetaResult<Step> {
        let ExprView::Fvar { fvar_id } = e.get_app_fn().view() else {
            return Ok(Step::Continue(None));
        };
        if !fvars.iter().any(|f| f == fvar_id) {
            return Ok(Step::Continue(None));
        }
        let val = crate::meta::meta_basic::exports::fvar_id_get_value_q(m, fvar_id.clone(), false)?;
        let Some(val) = lean_types::OptionApi::get(&val).cloned() else {
            return Ok(Step::Continue(None));
        };
        let v = m.instantiate_mvars(val);
        Ok(Step::Visit(crate::data::vocab::expr2::beta(
            v,
            LArray::from_vec(e.get_app_args().to_vec()),
        )))
    };
    transform(m, e, &mut pre, &mut meta_done, false, false)
}

/// `eraseInaccessibleAnnotations e`.
pub fn erase_inaccessible_annotations(m: &mut CoreM<'_>, e: &Expr) -> CoreResult<Expr> {
    let mut post = |_: &mut CoreM<'_>, e: &Expr| -> CoreResult<Step> {
        let r = crate::data::vocab::expr3::inaccessible_q(e);
        Ok(Step::Done(
            lean_types::OptionApi::get(&r)
                .cloned()
                .unwrap_or_else(|| e.clone()),
        ))
    };
    core_transform(m, e, &mut core_continue, &mut post)
}

/// `erasePatternRefAnnotations e`.
pub fn erase_pattern_ref_annotations(m: &mut CoreM<'_>, e: &Expr) -> CoreResult<Expr> {
    let mut post = |_: &mut CoreM<'_>, e: &Expr| -> CoreResult<Step> {
        let r = crate::data::vocab::expr3::pattern_with_ref_q(e);
        Ok(Step::Done(match lean_types::OptionApi::get(&r) {
            Some(p) => p.snd().clone(),
            None => e.clone(),
        }))
    };
    core_transform(m, e, &mut core_continue, &mut post)
}

/// `withExporting (isExporting := b) x` in `CoreM`: nothing to do outside a module or when the
/// flag already has that value (`modifyEnv` resets `Core.State.cache`); the old flag comes back
/// after `x`, also when it throws (`try … finally`).
fn core_with_exporting<T>(
    m: &mut CoreM<'_>,
    is_exporting: bool,
    x: impl FnOnce(&mut CoreM<'_>) -> CoreResult<T>,
) -> CoreResult<T> {
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let (is_module, old) = m.with_env_ref(|env| {
        (
            crate::env::environment::header(env).is_module(),
            env.is_exporting(),
        )
    });
    if !is_module || old == is_exporting {
        return x(m);
    }
    m.modify_env(|env| crate::env::environment::set_exporting(env, is_exporting));
    let r = x(m);
    m.modify_env(|env| crate::env::environment::set_exporting(env, old));
    r
}

/// `unfoldDeclsFrom biggerEnv e`: the definitions and theorems of `e` missing from the current
/// environment unfolded from `biggerEnv` (not exporting), under `withoutModifyingEnv`.
pub fn unfold_decls_from(m: &mut CoreM<'_>, bigger_env: Environment, e: &Expr) -> CoreResult<Expr> {
    let saved = m.env();
    let r = unfold_decls_from_core(m, bigger_env, e);
    m.modify_env(|_| saved);
    r
}

fn unfold_decls_from_core(
    m: &mut CoreM<'_>,
    bigger_env: Environment,
    e: &Expr,
) -> CoreResult<Expr> {
    let env = m.env();
    let bigger_env = crate::env::environment::set_exporting(bigger_env, false);
    let installed = bigger_env.clone();
    m.modify_env(|_| installed);
    let mut pre = |m: &mut CoreM<'_>, e: &Expr| -> CoreResult<Step> {
        let ExprView::Const { decl_name, us } = e.view() else {
            return Ok(Step::Continue(None));
        };
        if crate::env::environment::contains(env.clone(), decl_name.clone(), true) {
            return Ok(Step::Done(e.clone()));
        }
        let Some(info) = crate::meta::imports::environment_find_q(&bigger_env, decl_name) else {
            return Ok(Step::Done(e.clone()));
        };
        if crate::data::vocab::declaration::has_value(&info, true) {
            let v =
                crate::env::core_m_ops::instantiate_value_level_params(m, &info, us.clone(), true)?;
            Ok(Step::Visit(v))
        } else {
            Ok(Step::Done(e.clone()))
        }
    };
    core_transform(m, e, &mut pre, &mut core_done)
}

/// `unfoldIfArgIsAppOf.isInterestingArg fnNames numSectionVars a`: an application of one of
/// `fnNames` to at most `numSectionVars` arguments.
pub fn is_interesting_arg(fn_names: &LArray<Name>, num_section_vars: &Nat, a: &Expr) -> bool {
    let ExprView::Const { decl_name, .. } = a.get_app_fn().view() else {
        return false;
    };
    fn_names.iter().any(|f| decl_name == f) && Nat::small(a.get_app_num_args()) <= *num_section_vars
}

/// `unfoldIfArgIsAppOf fnNames numSectionVars e`, not exporting: each theorem applied to an
/// interesting argument is unfolded and beta-reduced against its arguments.
pub fn unfold_if_arg_is_app_of(
    m: &mut CoreM<'_>,
    fn_names: &LArray<Name>,
    num_section_vars: &Nat,
    e: &Expr,
) -> CoreResult<Expr> {
    core_with_exporting(m, false, |m| {
        let env = m.env();
        let mut pre = |m: &mut CoreM<'_>, e: &Expr| -> CoreResult<Step> {
            if let ExprView::Const { decl_name, us } = e.get_app_fn().view() {
                let args = e.get_app_args();
                if args
                    .iter()
                    .any(|a| is_interesting_arg(fn_names, num_section_vars, a))
                {
                    if let Some(info) = crate::meta::imports::environment_find_q(&env, decl_name) {
                        if matches!(
                            info.view(),
                            lean_types::lean::declaration::ConstantInfoView::ThmInfo { .. }
                        ) {
                            let v = crate::env::core_m_ops::instantiate_value_level_params(
                                m,
                                &info,
                                us.clone(),
                                true,
                            )?;
                            let rev_args: LArray<Expr> = args.iter().rev().cloned().collect();
                            return Ok(Step::Visit(crate::data::vocab::expr2::beta_rev(
                                v, &rev_args, false, false,
                            )));
                        }
                    }
                }
            }
            Ok(Step::Continue(None))
        };
        core_transform(m, e, &mut pre, &mut core_done)
    })
}

/// The compiled entries.
pub mod exports {

    /// `Lean.Meta.unfoldDeclsFrom`.
    #[lean_obj::lean_export("Lean.Meta.unfoldDeclsFrom", boxed)]
    pub fn unfold_decls_from(
        m: &mut CoreM<'_>,
        bigger_env: Environment,
        e: Expr,
    ) -> CoreResult<Expr> {
        super::unfold_decls_from(m, bigger_env, &e)
    }
    /// `Lean.Meta.unfoldIfArgIsAppOf`.
    pub fn unfold_if_arg_is_app_of(
        m: &mut CoreM<'_>,
        fn_names: LArray<Name>,
        num_section_vars: Nat,
        e: Expr,
    ) -> CoreResult<Expr> {
        super::unfold_if_arg_is_app_of(m, &fn_names, &num_section_vars, &e)
    }

    /// Exported `Lean.Meta.unfoldIfArgIsAppOf` (v4.38 pairs `(fnName, numSectionVars)`).
    #[lean_obj::lean_export("Lean.Meta.unfoldIfArgIsAppOf", boxed)]
    pub fn unfold_if_arg_is_app_of_export(
        m: &mut CoreM<'_>,
        fns: LArray<lean_types::Prod<Name, Nat>>,
        e: Expr,
    ) -> CoreResult<Expr> {
        let names = LArray::from_vec(fns.iter().map(|p| p.fst().clone()).collect());
        let num = fns
            .get(0)
            .map_or_else(|| Nat::small(0), |p| p.snd().clone());
        super::unfold_if_arg_is_app_of(m, &names, &num, &e)
    }

    /// `unfoldIfArgIsAppOf.isInterestingArg` (v4.38 pairs `(fnName, numSectionVars)`).
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Transform.0.Lean.Meta.unfoldIfArgIsAppOf.isInterestingArg",
        boxed
    )]
    pub fn is_interesting_arg(fns: &LArray<lean_types::Prod<Name, Nat>>, a: Expr) -> bool {
        let names = LArray::from_vec(fns.iter().map(|p| p.fst().clone()).collect());
        let num = fns
            .get(0)
            .map_or_else(|| Nat::small(0), |p| p.snd().clone());
        super::is_interesting_arg(&names, &num, &a)
    }
    use super::*;

    /// `Lean.Core.betaReduce`.
    #[lean_obj::lean_export("Lean.Core.betaReduce", boxed)]
    pub fn beta_reduce(m: &mut CoreM<'_>, e: Expr) -> CoreResult<Expr> {
        super::beta_reduce(m, &e)
    }
    /// `Lean.Meta.zetaReduce`.
    #[lean_obj::lean_export("Lean.Meta.zetaReduce", boxed)]
    pub fn zeta_reduce(
        m: &mut MetaM<'_>,
        e: Expr,
        zeta_delta: bool,
        zeta_have: bool,
        beta: bool,
    ) -> MetaResult<Expr> {
        super::zeta_reduce(m, &e, zeta_delta, zeta_have, beta)
    }
    /// `Lean.Meta.zetaDeltaFVars`.
    #[lean_obj::lean_export("Lean.Meta.zetaDeltaFVars", boxed)]
    pub fn zeta_delta_fvars(m: &mut MetaM<'_>, e: Expr, fvars: LArray<FVarId>) -> MetaResult<Expr> {
        super::zeta_delta_fvars(m, &e, &fvars)
    }
    /// `Lean.Meta.eraseInaccessibleAnnotations`.
    #[lean_obj::lean_export("Lean.Meta.eraseInaccessibleAnnotations", boxed)]
    pub fn erase_inaccessible_annotations(m: &mut CoreM<'_>, e: Expr) -> CoreResult<Expr> {
        super::erase_inaccessible_annotations(m, &e)
    }
    /// `Lean.Meta.erasePatternRefAnnotations`.
    #[lean_obj::lean_export("Lean.Meta.erasePatternRefAnnotations", boxed)]
    pub fn erase_pattern_ref_annotations(m: &mut CoreM<'_>, e: Expr) -> CoreResult<Expr> {
        super::erase_pattern_ref_annotations(m, &e)
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "transform/derived.rs"]
pub mod derived;
