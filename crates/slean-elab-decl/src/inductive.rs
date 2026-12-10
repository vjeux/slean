//! Port of Lean v4.36.0's `src/Lean/Elab/Inductive.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): the `inductive` command's helpers on the safe API (inductive families, binder names,
//! constructor argument reordering).
//! Stay compiled: `inductiveSyntaxToView` (it builds a `by` term with a quotation), `elabCtors`
//! with its helpers, `mkInductiveElabDescr` and the `@[builtin_inductive_elab]` descriptors.

use crate::term;
use crate::util::*;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::{MetaM, TermM};
use lean_types::prelude::*;

/// `isInductiveFamily numParams indFVar`: the type former has indices.
pub fn is_inductive_family(m: &mut TermM<'_>, num_params: Nat, ind_f_var: Expr) -> R<bool> {
    let ty = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), ind_f_var)?;
    let (_, xs, _) = term::forall_telescope_reducing_ctx(m.inner_mut(), ty, false, false)?;
    Ok(xs.len() > nat_usize(&num_params))
}

/// `getArrowBinderNames type`: the binder names of the type's arrows.
pub fn get_arrow_binder_names(ty: Expr) -> LArray<Name> {
    get_arrow_binder_names_go(ty, LArray::new())
}

/// `getArrowBinderNames.go type acc`.
pub fn get_arrow_binder_names_go(ty: Expr, acc: LArray<Name>) -> LArray<Name> {
    let mut ty = ty;
    let mut acc = acc;
    loop {
        match ty.view() {
            ExprView::ForallE {
                binder_name, body, ..
            } => {
                acc = acc.push(binder_name.clone());
                ty = body.clone();
            }
            ExprView::Mdata { expr, .. } => ty = expr.clone(),
            _ => return acc,
        }
    }
}

/// `replaceArrowBinderNames type newNames`: the binder names with macro scopes replaced by the
/// new ones.
pub fn replace_arrow_binder_names(ty: Expr, new_names: &LArray<Name>) -> Expr {
    replace_arrow_binder_names_go(new_names, ty, &nat(0))
}

/// `replaceArrowBinderNames.go type i`.
pub fn replace_arrow_binder_names_go(new_names: &LArray<Name>, ty: Expr, i: &Nat) -> Expr {
    let idx = nat_usize(i);
    let Some(new_name) = new_names.get(idx).cloned() else {
        return ty;
    };
    match ty.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let bi = binder_info as u8;
            let b = replace_arrow_binder_names_go(new_names, body.clone(), &nat(idx + 1));
            let n = if lean_calls::init::prelude::has_macro_scopes(binder_name) {
                new_name
            } else {
                binder_name.clone()
            };
            lean_calls::lean::expr::mk_forall(n, bi, binder_type.clone(), b)
        }
        _ => ty,
    }
}

/// `reorderCtorArgs ctorType`: the longest prefix of the result's arguments that are implicit
/// auto-bound constructor arguments (each depending only on the earlier ones) moved to the front.
pub fn reorder_ctor_args(m: &mut MetaM<'_>, ctor_type: Expr) -> R<Expr> {
    let (ctx, as_, ty) = term::forall_telescope_reducing_ctx(m, ctor_type.clone(), false, false)?;
    m.with_ctx(&ctx, |m| {
        let bs = lean_calls::lean::expr::get_app_args(ty.clone());
        let mut as_: Vec<Expr> = as_.iter().cloned().collect();
        let mut bs_prefix: Vec<Expr> = Vec::new();
        for b in bs.iter() {
            if !(matches!(b.view(), ExprView::Fvar { .. })
                && as_.iter().any(|a| lean_calls::lean::expr::eqv(a, b)))
            {
                break;
            }
            let local_decl = term::get_fvar_local_decl(m, b)?;
            if lean_calls::lean::local_context::binder_info(&local_decl)
                == lean_types::lean::expr::BinderInfo::Default as u8
            {
                break;
            }
            if !lean_calls::init::prelude::has_macro_scopes(
                &lean_calls::lean::local_context::user_name(&local_decl),
            ) {
                break;
            }
            let as2 = LArray::from_vec(as_.clone());
            let pf = Closure::from_fn(1, move |args| {
                let id = lean_types::lean::expr::FVarId::from_obj(
                    args.into_iter().next().expect("a free variable"),
                );
                let r = as2
                    .iter()
                    .any(|p| name_eq(lean_calls::lean::expr::fvar_id_bang(p).name(), id.name()));
                Obj::boxed(r as usize)
            });
            let pm = Closure::from_fn(1, |_| Obj::boxed(0));
            if lean_calls::lean::elab::inductive::local_decl_depends_on_pred_at_reorder_ctor_args(
                m,
                local_decl,
                pf.into_obj(),
                pm.into_obj(),
                true,
            )? {
                break;
            }
            bs_prefix.push(b.clone());
            // `as.erase b`: the first occurrence removed.
            if let Some(pos) = as_.iter().position(|a| lean_calls::lean::expr::eqv(a, b)) {
                as_.remove(pos);
            }
        }
        if bs_prefix.is_empty() {
            return Ok(ctor_type);
        }
        let n_prefix = bs_prefix.len();
        let mut xs = bs_prefix;
        xs.extend(as_);
        let r = lean_calls::lean::meta::basic::mk_forall_f_vars(
            m,
            &LArray::from_vec(xs),
            ty.clone(),
            false,
            true,
            true,
            lean_types::lean::expr::BinderInfo::Implicit as u8,
        )?;
        let c = lean_calls::lean::expr::get_app_fn(&ty);
        let c_ty = lean_calls::lean::meta::basic::infer_type(m, c)?;
        let c_ty = term::instantiate_mvars(m, c_ty);
        let binder_names = get_arrow_binder_names(c_ty);
        let names: Vec<Name> = binder_names.iter().take(n_prefix).cloned().collect();
        Ok(replace_arrow_binder_names(r, &LArray::from_vec(names)))
    })
}

static_names! {
    ELAB_INDUCTIVE = "Elab.inductive";
}

/// `elabCtors indFVars params r`: the constructors of one type of the block elaborated.
pub fn elab_ctors(
    m: &mut TermM<'_>,
    ind_f_vars: LArray<Expr>,
    params: LArray<Expr>,
    r: lean_types::lean::elab::mutual_inductive::ElabHeaderResult,
) -> R<lean_types::List<lean_types::lean::declaration::Constructor>> {
    use lean_types::ListApi;
    use lean_types::lean::elab::mutual_inductive::{
        ElabHeaderResultApi, InductiveViewApi, PreElabHeaderResultApi,
    };
    let view = r.to_pre_elab_header_result().view_().clone();
    let rf = view.r#ref().clone();
    term::with_ref(m, &rf, move |m| {
        let params2 = params.clone();
        crate::mutual_inductive::with_explicit_to_implicit_core(m, &params2, move |m| {
            let ind_f_var = r.ind_f_var().clone();
            let ind_family = is_inductive_family(m, nat(params.len()), ind_f_var.clone())?;
            let mut out = Vec::new();
            for ctor_view in view.ctors().iter() {
                use lean_types::lean::elab::mutual_inductive::CtorViewApi;
                let private =
                    lean_calls::lean::private_name::is_private_name(ctor_view.decl_name());
                let (cv, ps, fvs, fv) = (
                    ctor_view.clone(),
                    params.clone(),
                    ind_f_vars.clone(),
                    ind_f_var.clone(),
                );
                let c = term::without_exporting_when(m, private, move |m| {
                    elab_ctor(m, &cv, &ps, &fvs, &fv, ind_family)
                })?;
                out.push(c);
            }
            Ok(lean_types::List::from_vec(out))
        })
    })
}

/// The body of `elabCtors`' `mapM` for one constructor view.
fn elab_ctor(
    m: &mut TermM<'_>,
    ctor_view: &lean_types::lean::elab::mutual_inductive::CtorView,
    params: &LArray<Expr>,
    ind_f_vars: &LArray<Expr>,
    ind_f_var: &Expr,
    ind_family: bool,
) -> R<lean_types::lean::declaration::Constructor> {
    use lean_types::ProdApi;
    use lean_types::lean::elab::mutual_inductive::CtorViewApi;
    let maybe_param =
        Closure::from_monadic_fn::<lean_types::monad::TermFamily>(1, |_, _| Ok(Obj::boxed(1)));
    let p = lean_calls::lean::elab::inductive::elab_param_info_updates_at_elab_ctors(
        m,
        params.clone(),
        args(ctor_view.binders()),
        maybe_param.into_obj(),
    )?;
    let (binders, overrides) = (p.fst().clone(), p.snd().clone());
    let (cv, ps, fvs, fv) = (
        ctor_view.clone(),
        params.clone(),
        ind_f_vars.clone(),
        ind_f_var.clone(),
    );
    let k = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(1, move |m, args| {
        let ctor_params = LArray::<Expr>::from_obj(args.into_iter().next().expect("the binders"));
        elab_ctor_body(m, &cv, &ps, &fvs, &fv, ind_family, &overrides, ctor_params)
            .map(|c| c.into_obj())
            .map_err(|e| e.into_obj())
    });
    let inner = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
        lean_calls::lean::elab::binders::elab_binders::<Obj>(
            m,
            binders.clone(),
            k.clone().into_obj(),
        )
        .map_err(|e| e.into_obj())
    });
    let r = lean_calls::lean::elab::term::term_elab_m::with_auto_bound_implicit::<Obj>(
        m,
        inner.into_obj(),
    )?;
    Ok(lean_types::lean::declaration::Constructor::from_obj(r))
}

/// The `Term.elabBinders` continuation of `elabCtors`: the constructor's type elaborated, its
/// auto-bound implicits and remaining metavariables abstracted, its arguments reordered.
#[allow(clippy::too_many_arguments)]
fn elab_ctor_body(
    m: &mut TermM<'_>,
    ctor_view: &lean_types::lean::elab::mutual_inductive::CtorView,
    params: &LArray<Expr>,
    ind_f_vars: &LArray<Expr>,
    ind_f_var: &Expr,
    ind_family: bool,
    overrides: &Obj,
    ctor_params: LArray<Expr>,
) -> R<lean_types::lean::declaration::Constructor> {
    use lean_containers::hash_map::HashMapExt;
    use lean_types::ProdApi;
    use lean_types::lean::declaration::{Constructor, ConstructorApi};
    use lean_types::lean::elab::mutual_inductive::CtorViewApi;
    let rf = ctor_view.r#ref().clone();
    term::with_ref(m, &rf, |m| {
        let decl_name = ctor_view.decl_name().clone();
        let ty = match ctor_view.type_q().get().cloned() {
            None => {
                if ind_family {
                    let msg = slean_core::m!(
                        "Missing resulting type for constructor `",
                        decl_name.clone(),
                        "`: Its resulting type must be specified because it is part of an inductive family declaration"
                    );
                    return throw_error(m, msg);
                }
                lean_calls::lean::expr::mk_app_n(ind_f_var.clone(), params)
            }
            Some(ctor_type) => {
                let ty =
                    lean_calls::lean::elab::term::term_elab_m::elab_type(m, ctor_type.clone())?;
                let (dn, t2) = (decl_name.clone(), ty.clone());
                trace(m, ELAB_INDUCTIVE.get(), move || {
                    slean_core::m!("elabType ", dn, " : ", t2)
                })?;
                lean_calls::lean::elab::synthetic_m_vars::synthesize_synthetic_m_vars(m, 0, false)?;
                let ty = term::instantiate_mvars(m.inner_mut(), ty);
                let ty = lean_calls::lean::elab::inductive::check_param_occs(
                    m.inner_mut(),
                    ind_f_vars.clone(),
                    params.clone(),
                    ty,
                )?;
                let (dn, t2) = (decl_name.clone(), ty.clone());
                trace(m, ELAB_INDUCTIVE.get(), move || {
                    slean_core::m!("checkParamOccs ", dn, " : ", t2)
                })?;
                let (ctx, _, resulting_type) =
                    term::forall_telescope_reducing_ctx(m.inner_mut(), ty.clone(), false, false)?;
                term::with_meta_ctx(m, &ctx, |m| -> R<()> {
                    if !lean_calls::lean::expr::eqv(
                        &lean_calls::lean::expr::get_app_fn(&resulting_type),
                        ind_f_var,
                    ) {
                        lean_calls::lean::elab::inductive::throw_unexpected_resulting_type_mismatch(
                            m,
                            resulting_type.clone(),
                            ind_f_var.clone(),
                            decl_name.clone(),
                            &ctor_type,
                        )?;
                    }
                    if !lean_calls::lean::meta::infer_type::is_type(
                        m.inner_mut(),
                        resulting_type.clone(),
                    )? {
                        lean_calls::lean::elab::inductive::throw_unexpected_resulting_type_not_type(
                            m,
                            resulting_type,
                            decl_name.clone(),
                            &ctor_type,
                        )?;
                    }
                    Ok(())
                })?;
                ty
            }
        };
        lean_calls::lean::elab::synthetic_m_vars::synthesize_synthetic_m_vars_no_postponing(
            m, false,
        )?;
        let pos = lean_calls::init::prelude::syntax_get_tail_pos_q(ctor_view.decl_id(), true);
        let ctor_params = lean_calls::lean::elab::term::term_elab_m::add_auto_bound_implicits(
            m,
            &ctor_params,
            pos,
        )?;
        let cps = ctor_params.clone();
        let except = Closure::from_fn(1, move |args| {
            let id = lean_types::lean::expr::MVarId::from_obj(
                args.into_iter().next().expect("a metavariable"),
            );
            let r = cps.iter().any(|p| match p.view() {
                ExprView::Mvar { mvar_id } => name_eq(mvar_id.name(), id.name()),
                _ => false,
            });
            Obj::boxed(r as usize)
        });
        let ty2 = term::instantiate_mvars(m.inner_mut(), ty.clone());
        let extra_ctor_params =
            lean_calls::lean::elab::term::term_elab_m::collect_unassigned_m_vars(
                m,
                ty2,
                LArray::new(),
                except.into_obj(),
            )?;
        let ecp = extra_ctor_params.clone();
        trace(m, ELAB_INDUCTIVE.get(), move || {
            let ms: Vec<lean_types::lean::message::MessageData> = ecp
                .iter()
                .map(|x| lean_calls::lean::message::of_expr(x.clone()))
                .collect();
            cat(
                text("extraCtorParams: "),
                lean_calls::lean::message::of_list(lean_types::ListApi::from_vec(ms)),
            )
        })?;
        let all: Vec<Expr> = extra_ctor_params
            .iter()
            .chain(ctor_params.iter())
            .cloned()
            .collect();
        let ty = lean_calls::lean::meta::basic::mk_forall_f_vars(
            m.inner_mut(),
            &LArray::from_vec(all),
            ty,
            false,
            true,
            true,
            lean_types::lean::expr::BinderInfo::Implicit as u8,
        )?;
        let ty = reorder_ctor_args(m.inner_mut(), ty)?;
        let ty = lean_calls::lean::meta::basic::mk_forall_f_vars(
            m.inner_mut(),
            params,
            ty,
            false,
            true,
            true,
            lean_types::lean::expr::BinderInfo::Implicit as u8,
        )?;
        let map = lean_types::lean_std::data::hash_map::basic::HashMap::<
            Expr,
            lean_types::Prod<
                lean_types::init::prelude::Syntax,
                lean_types::Boxed<lean_types::lean::expr::BinderInfo>,
            >,
        >::from_obj(overrides.clone());
        let infos: Vec<lean_types::Option<lean_types::Boxed<lean_types::lean::expr::BinderInfo>>> =
            params
                .iter()
                .map(|p| match map.get(p) {
                    Some(v) => lean_types::Option::some(v.snd().clone()),
                    None => lean_types::Option::none(),
                })
                .collect();
        let ty = lean_calls::lean::expr::update_forall_binder_infos(
            ty,
            &lean_types::ListApi::from_vec(infos),
        );
        let (dn, t2) = (decl_name.clone(), ty.clone());
        trace(m, ELAB_INDUCTIVE.get(), move || {
            slean_core::m!(dn, " : ", t2)
        })?;
        Ok(Constructor::mk(decl_name, ty))
    })
}
