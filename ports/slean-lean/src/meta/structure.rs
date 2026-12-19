//! Port of Lean v4.36.0's `src/Lean/Meta/Structure.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `getStructureName`, `etaStruct?` and `etaStructReduce`
//! (every structure instance's value goes through it), and `mkProjections`.
//! `instantiateStructDefaultValueFn?` stays compiled.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::{Nat, Value as _};

fn nat_usize(n: &Nat) -> usize {
    n.to_u64().unwrap_or(u64::MAX) as usize
}

/// `getStructureName struct`.
pub fn get_structure_name(m: &mut MetaM<'_>, s: &Expr) -> MetaResult<Name> {
    match s.get_app_fn().view() {
        ExprView::Const { decl_name, .. } => {
            if !crate::env::structure::is_structure(m.env(), decl_name.clone()) {
                let msg = m!(
                    "`",
                    crate::data::vocab::message_format::of_const_name_port(
                        decl_name.clone(),
                        false
                    ),
                    "` is not a structure"
                );
                return crate::meta::imports::throw_error_meta(m, msg);
            }
            Ok(decl_name.clone())
        }
        _ => crate::meta::imports::throw_error_meta(m, m!("expected structure")),
    }
}

/// `isDefEqGuarded a b`: `try isExprDefEq a b catch _ => return false`.
fn is_def_eq_guarded(m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> MetaResult<bool> {
    match m.is_def_eq(a.clone(), b.clone()) {
        Ok(v) => Ok(v),
        Err(ex) if crate::meta::meta_basic::caught(&ex) => Ok(false),
        Err(ex) => Err(ex),
    }
}

/// `etaStruct?.sameParams params1 params2`.
fn same_params(m: &mut MetaM<'_>, p1: &[Expr], p2: &[Expr]) -> MetaResult<bool> {
    m.with_new_mctx_depth(false, |m| {
        if p1.len() != p2.len() {
            return Ok(false);
        }
        for (a, b) in p1.iter().zip(p2.iter()) {
            if !is_def_eq_guarded(m, a, b)? {
                return Ok(false);
            }
        }
        Ok(true)
    })
}

/// `etaStruct?.getProjectedExpr ctor induct params idx e x?`.
fn get_projected_expr(
    m: &mut MetaM<'_>,
    ctor: &Name,
    induct: &Name,
    params: &[Expr],
    idx: usize,
    e: &Expr,
    x0: Option<&Expr>,
) -> MetaResult<Option<Expr>> {
    if let ExprView::Proj {
        type_name,
        idx: i,
        r#struct: x,
    } = e.view()
    {
        if nat_usize(i) == idx && induct == type_name && x0.is_none_or(|x0| x0 == x) {
            let ty = m.infer_type(e.clone())?;
            let ety = m.whnf(ty)?;
            let params2 = ety.get_app_args();
            if same_params(m, params, &params2)? {
                return Ok(Some(x.clone()));
            }
        }
        return Ok(None);
    }
    if let ExprView::Const { decl_name: f, .. } = e.get_app_fn().view() {
        let info = crate::core::proj_fns::get_projection_fn_info_q(m.env(), f.clone());
        if let Some(info) = info.get() {
            use lean_types::lean::proj_fns::ProjectionFunctionInfoApi as _;
            if info.ctor_name() == ctor
                && nat_usize(info.i()) == idx
                && e.get_app_num_args() == nat_usize(info.num_params()) + 1
            {
                let ExprView::App { r#fn: efn, arg: x } = e.view() else {
                    unreachable!("an application")
                };
                if x0.is_none_or(|x0| x0 == x) {
                    let params2 = efn.get_app_args();
                    if same_params(m, params, &params2)? {
                        return Ok(Some(x.clone()));
                    }
                }
            }
        }
    }
    Ok(None)
}

/// `etaStruct? e p`.
pub fn eta_struct_q(
    m: &mut MetaM<'_>,
    e: &Expr,
    p: &dyn Fn(&Name) -> bool,
) -> MetaResult<Option<Expr>> {
    let ExprView::Const {
        decl_name: ctor, ..
    } = e.get_app_fn().view()
    else {
        return Ok(None);
    };
    use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi as _};
    let Some(ci) = crate::env::environment::find_non_thm(&m.env(), ctor, false) else {
        return Ok(None);
    };
    let ConstantInfoView::CtorInfo { val: fval } = ci.view() else {
        return Ok(None);
    };
    let fval = fval.clone();
    if !p(fval.induct()) {
        return Ok(None);
    }
    let num_params = nat_usize(fval.num_params());
    let num_fields = nat_usize(fval.num_fields());
    if !(0 < num_fields && e.get_app_num_args() == num_params + num_fields) {
        return Ok(None);
    }
    let args = e.get_app_args();
    let params = &args[..num_params];
    let induct = fval.induct().clone();
    let Some(x) = get_projected_expr(m, ctor, &induct, params, 0, &args[num_params], None)? else {
        return Ok(None);
    };
    for i in 1..num_fields {
        let arg = &args[num_params + i];
        let Some(x2) = get_projected_expr(m, ctor, &induct, params, i, arg, Some(&x))? else {
            return Ok(None);
        };
        if x2 != x {
            return Ok(None);
        }
    }
    Ok(Some(x))
}

/// `etaStructReduce e p`.
pub fn eta_struct_reduce(
    m: &mut MetaM<'_>,
    e: &Expr,
    p: &dyn Fn(&Name) -> bool,
) -> MetaResult<Expr> {
    let e = m.instantiate_mvars(e.clone());
    let mut post = |m: &mut MetaM<'_>, e: &Expr| -> MetaResult<crate::meta::transform::Step> {
        Ok(match eta_struct_q(m, e, p)? {
            Some(e) => crate::meta::transform::Step::Done(e),
            None => crate::meta::transform::Step::Continue(None),
        })
    };
    crate::meta::transform::transform(
        m,
        &e,
        &mut crate::meta::transform::meta_continue,
        &mut post,
        false,
        false,
    )
}

crate::static_name! {
    N_SELF = "self";
}

/// `withRef ref x` in `MetaM`: `x` with Core's reference at `ref` when it has a position.
fn with_ref<R>(m: &mut MetaM<'_>, r: &Syntax, f: impl FnOnce(&mut MetaM<'_>) -> R) -> R {
    use lean_types::lean::core_m::ContextApi as _;
    let core_ctx = m.inner().ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(new_ref);
    m.with_inner(|core| core.rebind(&core_ctx), |m| f(m))
}

/// `throwErrorAt ref msg`: `withRef ref (throwError msg)`.
fn throw_error_at<T>(m: &mut MetaM<'_>, r: &Syntax, msg: MessageData) -> MetaResult<T> {
    with_ref(m, r, |m| crate::meta::imports::throw_error_meta(m, msg))
}

/// `mkProjections n projDecls instImplicit`: the projection functions of the one-constructor
/// inductive `n`, in an empty local context. Each is a theorem (an unsafe opaque when its type
/// or value mentions an unsafe constant) when its field is a proof, and otherwise an `abbrev`
/// definition, reducible unless the projections are instance-implicit. Each is registered with
/// addProjectionFnInfo, and the next field's type is instantiated with the projection.
pub fn mk_projections(
    m: &mut MetaM<'_>,
    n: &Name,
    proj_decls: &lean_obj::LArray<lean_types::lean::meta::structure::StructProjDecl>,
    inst_implicit: bool,
) -> MetaResult<()> {
    use lean_types::lean::declaration::{
        ConstantInfoView, ConstantValApi as _, ConstructorValApi as _, InductiveValApi as _,
    };
    use lean_types::lean::expr::BinderInfo;
    use lean_types::lean::meta::structure::StructProjDeclApi as _;
    m.with_local_context(
        crate::core::rt::imports::local_context_empty(),
        lean_obj::LArray::new(),
        |m| {
            let not_inductive = |m: &mut MetaM<'_>, n: &Name| {
                crate::meta::imports::throw_error_meta(
                    m,
                    m!(
                        "`",
                        crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
                        "` is not an inductive type"
                    ),
                )
            };
            let ind_val = match crate::meta::imports::environment_find_q(&m.env(), n).as_ref().map(|c| c.view()) {
                Some(ConstantInfoView::InductInfo { val }) => val.clone(),
                _ => return not_inductive(m, n),
            };
            if ind_val.ctors().len() != 1 {
                return crate::meta::imports::throw_error_meta(
                    m,
                    m!(
                        "cannot generate projections for `",
                        crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
                        "`, does not have exactly one constructor"
                    ),
                );
            }
            let ctor_name = ind_val.ctors().iter().next().cloned().unwrap_or_else(Name::anonymous);
            let ctor_val = match crate::meta::imports::environment_find_q(&m.env(), &ctor_name).as_ref().map(|c| c.view()) {
                Some(ConstantInfoView::CtorInfo { val }) => val.clone(),
                _ => {
                    return crate::meta::imports::throw_error_meta(
                        m,
                        m!(
                            "`",
                            crate::data::vocab::message_format::of_const_name_port(ctor_name.clone(), false),
                            "` is not a constructor"
                        ),
                    );
                }
            };
            let is_predicate = crate::meta::infer_type::is_prop_former_type(m, ind_val.to_constant_val().r#type())?;
            let level_params = ind_val.to_constant_val().level_params().clone();
            let lvls: lean_types::List<Level> =
                lean_types::List::from_vec(level_params.iter().map(|p| Level::param(p.clone())).collect());
            let num_params = nat_usize(ind_val.num_params());
            let ctor_type0 = ctor_val.to_constant_val().r#type().clone();
            m.forall_telescope_reducing_aux(ctor_type0, Some(num_params), false, false, |m, params, ctor_type| {
                if params.len() != num_params {
                    return crate::meta::imports::throw_error_meta(
                        m,
                        m!(
                            "projection generation failed, `",
                            crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
                            "` is an ill-formed inductive datatype"
                        ),
                    );
                }
                let self_type = params
                    .iter()
                    .fold(Expr::r#const(n.clone(), lvls.clone()), |f, a| Expr::app(f, a.clone()));
                let self_bi = if inst_implicit { BinderInfo::InstImplicit } else { BinderInfo::Default };
                m.with_local_decl(N_SELF.get().clone(), self_bi, self_type, |m, self_| {
                    let mut proj_args: Vec<Expr> = params.to_vec();
                    proj_args.push(self_.clone());
                    let proj_args = lean_obj::LArray::from_vec(proj_args);
                    // The parameters' binder infos for every projection: implicit ones are
                    // re-inferred by inferImplicit, but outParams stay implicit.
                    let mut lctx = m.lctx().clone();
                    for param in params {
                        use crate::meta::basic::LocalDeclExt as _;
                        let fvar_id = crate::data::vocab::expr::fvar_id_bang(param);
                        let decl = crate::meta::imports::fvar_id_get_decl(m, fvar_id.clone())?;
                        let bi = decl.binder_info();
                        if bi != BinderInfo::InstImplicit && !crate::data::vocab::expr2::is_out_param(decl.type_()) {
                            lctx = crate::data::vocab::local_context::lctx_set_binder_info(lctx, fvar_id, BinderInfo::Default);
                        } else if bi == BinderInfo::InstImplicit && inst_implicit {
                            lctx = crate::data::vocab::local_context::lctx_set_binder_info(lctx, fvar_id, BinderInfo::Implicit);
                        }
                    }
                    let mut ctor_type = ctor_type;
                    for (i, pd) in proj_decls.iter().enumerate() {
                        let r = pd.r#ref().clone();
                        let proj_name = pd.proj_name().clone();
                        let overrides = pd.param_info_overrides().clone();
                        let is_private = crate::core::private_name::is_private_name(&proj_name);
                        let ct = ctor_type.clone();
                        let lctx = lctx.clone();
                        let lvls = lvls.clone();
                        let level_params = level_params.clone();
                        let proj_args = proj_args.clone();
                        let ctor_name = ctor_val.to_constant_val().name().clone();
                        let self_ = self_.clone();
                        let body = move |m: &mut MetaM<'_>| -> MetaResult<Expr> {
                            if !ct.is_forall() {
                                return throw_error_at(
                                    m,
                                    &r,
                                    m!(
                                        "failed to generate projection `",
                                        crate::core::rt::message::of_name(&proj_name),
                                        "` for `",
                                        crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
                                        "`, not enough constructor fields"
                                    ),
                                );
                            }
                            if overrides.iter().count() > params.len() {
                                return throw_error_at(
                                    m,
                                    &r,
                                    m!(
                                        "failed to generate projection `",
                                        crate::core::rt::message::of_name(&proj_name),
                                        "` for `",
                                        crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
                                        "`, too many structure parameter overrides"
                                    ),
                                );
                            }
                            let result_type = crate::data::vocab::expr2::consume_type_annotations(crate::data::vocab::expr::binding_domain_bang(&ct));
                            let is_prop = crate::meta::infer_type::is_prop(m, &result_type)?;
                            if is_predicate && !is_prop {
                                return throw_error_at(
                                    m,
                                    &r,
                                    m!(
                                        "failed to generate projection `",
                                        crate::core::rt::message::of_name(&proj_name),
                                        "` for the 'Prop'-valued type `",
                                        crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
                                        "`, field must be a proof, but it has type",
                                        crate::core::rt::message::indent_expr(&result_type)
                                    ),
                                );
                            }
                            let proj_type = crate::data::vocab::local_context::binding_entries::mk_forall(lctx.clone(), &proj_args, &result_type, true, false);
                            let proj_type = crate::data::vocab::expr2::infer_implicit(proj_type, &Nat::small(num_params), true);
                            let proj_type = crate::data::vocab::expr2::update_forall_binder_infos(proj_type, &overrides);
                            let proj_val = crate::data::vocab::local_context::binding_entries::mk_lambda(
                                lctx.clone(),
                                &proj_args,
                                &Expr::proj(n.clone(), Nat::small(i), self_.clone()),
                                true,
                                false,
                            );
                            let cval = lean_types::lean::declaration::ConstantVal::mk(
                                proj_name.clone(),
                                level_params.clone(),
                                proj_type.clone(),
                            );
                            with_ref(m, &r, |m| -> MetaResult<()> {
                                let all = lean_types::List::cons(proj_name.clone(), lean_types::List::nil());
                                let env = m.env();
                                if is_prop {
                                    let decl = if crate::env::environment::has_unsafe(env.clone(), &proj_type)
                                        || crate::env::environment::has_unsafe(env, &proj_val)
                                    {
                                        lean_types::lean::declaration::Declaration::opaque_decl(
                                            lean_types::lean::declaration::OpaqueVal::mk(cval, proj_val.clone(), true, all),
                                        )
                                    } else {
                                        lean_types::lean::declaration::Declaration::thm_decl(
                                            lean_types::lean::declaration::TheoremVal::mk(cval, proj_val.clone(), all),
                                        )
                                    };
                                    crate::env::add_decl::add_decl(m.core_mut(), decl, false)?;
                                } else {
                                    let safety = if crate::env::environment::has_unsafe(env.clone(), &proj_type)
                                        || crate::env::environment::has_unsafe(env, &proj_val)
                                    {
                                        lean_types::lean::declaration::DefinitionSafety::Unsafe
                                    } else {
                                        lean_types::lean::declaration::DefinitionSafety::Safe
                                    };
                                    let dval = lean_types::lean::declaration::DefinitionVal::mk(
                                        cval,
                                        proj_val.clone(),
                                        lean_types::lean::declaration::ReducibilityHints::abbrev(),
                                        safety,
                                        all,
                                    );
                                    // Projections have special compiler support: no compilation.
                                    crate::env::add_decl::add_decl(
                                        m.core_mut(),
                                        lean_types::lean::declaration::Declaration::defn_decl(dval),
                                        false,
                                    )?;
                                    if !inst_implicit {
                                        let pn = proj_name.clone();
                                        crate::meta::imports::meta_modify_env(m, move |env| {
                                            crate::env::reducibility_attrs::set_reducibility_status_core(
                                                env,
                                                pn,
                                                lean_types::lean::reducibility_attrs::ReducibilityStatus::Reducible,
                                                lean_types::lean::attributes::AttributeKind::from_repr(0),
                                                Name::anonymous(),
                                            )
                                        });
                                    }
                                }
                                Ok(())
                            })?;
                            let pn = proj_name.clone();
                            crate::meta::imports::meta_modify_env(m, move |env| {
                                crate::core::proj_fns::add_projection_fn_info(
                                    env,
                                    pn,
                                    ctor_name,
                                    Nat::small(num_params),
                                    Nat::small(i),
                                    inst_implicit,
                                )
                            });
                            let proj = Expr::app(
                                params
                                    .iter()
                                    .fold(Expr::r#const(proj_name, lvls), |f, a| Expr::app(f, a.clone())),
                                self_,
                            );
                            Ok(slean_leanobj::instantiate::instantiate1(&crate::data::vocab::expr::binding_body_bang(&ct), &proj))
                        };
                        ctor_type = if is_private {
                            crate::meta::imports::without_exporting(m, body)?
                        } else {
                            body(m)?
                        };
                    }
                    Ok(())
                })
            })
        },
    )
}

/// The compiled entries.
pub mod exports {

    #[lean_obj::lean_export("Lean.Meta.mkProjections", boxed)]
    pub fn mk_projections(
        m: &mut MetaM<'_>,
        n: Name,
        proj_decls: lean_obj::LArray<lean_types::lean::meta::structure::StructProjDecl>,
        inst_implicit: bool,
    ) -> MetaResult<()> {
        super::mk_projections(m, &n, &proj_decls, inst_implicit)
    }
    use super::*;

    fn pred(p: lean_obj::Obj) -> impl Fn(&Name) -> bool {
        let p = lean_obj::closure::Closure::from_obj(p);
        move |n: &Name| p.apply1(n.clone().into_obj()).unbox() == Some(1)
    }

    /// `Lean.Meta.getStructureName`.
    #[lean_obj::lean_export("Lean.Meta.getStructureName", boxed)]
    pub fn get_structure_name(m: &mut MetaM<'_>, s: &Expr) -> MetaResult<Name> {
        super::get_structure_name(m, s)
    }

    /// `Lean.Meta.etaStruct?`.
    #[lean_obj::lean_export("Lean.Meta.etaStruct?", boxed)]
    pub fn eta_struct_q(
        m: &mut MetaM<'_>,
        e: Expr,
        p: lean_obj::Obj,
    ) -> MetaResult<lean_types::Option<Expr>> {
        let p = pred(p);
        Ok(lean_types::Option::from_option(super::eta_struct_q(
            m, &e, &p,
        )?))
    }

    /// `etaStruct?.sameParams params1 params2`: the parameters pairwise defeq, at a new metavariable
    /// context depth.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Structure.0.Lean.Meta.etaStruct?.sameParams",
        boxed
    )]
    pub fn eta_struct_same_params(
        m: &mut MetaM<'_>,
        params1: lean_obj::LArray<Expr>,
        params2: lean_obj::LArray<Expr>,
    ) -> MetaResult<bool> {
        let (p1, p2): (Vec<Expr>, Vec<Expr>) = (
            params1.iter().cloned().collect(),
            params2.iter().cloned().collect(),
        );
        super::same_params(m, &p1, &p2)
    }

    /// `etaStruct?.getProjectedExpr ctor induct params idx e x?`: the object `e` projects field
    /// `idx` of (a native projection or a projection function), checked against `params` and `x?`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Structure.0.Lean.Meta.etaStruct?.getProjectedExpr",
        boxed
    )]
    pub fn eta_struct_get_projected_expr(
        m: &mut MetaM<'_>,
        ctor: &Name,
        induct: &Name,
        params: lean_obj::LArray<Expr>,
        idx: &lean_obj::Nat,
        e: Expr,
        x_q: &lean_types::Option<Expr>,
    ) -> MetaResult<lean_types::Option<Expr>> {
        let params: Vec<Expr> = params.iter().cloned().collect();
        // An index past usize cannot match a projection's.
        let Some(idx) = idx.to_u64().and_then(|i| usize::try_from(i).ok()) else {
            return Ok(lean_types::Option::none());
        };
        Ok(lean_types::Option::from_option(super::get_projected_expr(
            m,
            ctor,
            induct,
            &params,
            idx,
            &e,
            x_q.get(),
        )?))
    }

    /// `Lean.Meta.etaStructReduce`.
    #[lean_obj::lean_export("Lean.Meta.etaStructReduce", boxed)]
    pub fn eta_struct_reduce(m: &mut MetaM<'_>, e: Expr, p: lean_obj::Obj) -> MetaResult<Expr> {
        let p = pred(p);
        super::eta_struct_reduce(m, &e, &p)
    }
}
