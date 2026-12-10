//! `Lean.Meta.Match.MatcherApp.Transform` (`Lean/Meta/Match/MatcherApp/Transform.lean`): adding an
//! argument to a matcher application, and refining an expression through one. The
//! monad-generic `transform`, `withUserNames` and `inferMatchType` (a `transform` instance) stay
//! compiled.

use crate::util::*;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::basic::ContextApi;
use lean_types::lean::meta::r#match::matcher_app::basic::{MatcherApp, MatcherAppApi};
use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi;
use lean_types::prelude::*;
use slean_core::m;
use slean_meta::basic::{MetaM, MetaOps};

/// `lambdaTelescope e k`.
fn lambda_telescope<T>(
    m: &mut MetaM<'_>,
    e: &Expr,
    k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> R<T>,
) -> R<T> {
    slean_meta::imports::lambda_telescope_imp(
        m,
        e.clone(),
        true,
        false,
        true,
        false,
        None,
        false,
        k,
    )
}

/// `lambdaBoundedTelescope e maxFVars k`.
fn lambda_bounded_telescope<T>(
    m: &mut MetaM<'_>,
    e: &Expr,
    max_fvars: usize,
    k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> R<T>,
) -> R<T> {
    slean_meta::imports::lambda_telescope_imp(
        m,
        e.clone(),
        true,
        false,
        true,
        false,
        Some(max_fvars),
        false,
        k,
    )
}

/// `withLocalDeclNoLocalInstanceUpdate name bi type x`.
fn with_local_decl_no_local_instance_update<T>(
    m: &mut MetaM<'_>,
    name: &lean_types::init::prelude::Name,
    bi: BinderInfo,
    ty: &Expr,
    x: impl FnOnce(&mut MetaM<'_>, Expr) -> R<T>,
) -> R<T> {
    let fvar_id = m.mk_fresh_fvar_id();
    let ctx = m.context().clone();
    let lctx = lean_calls::lean::local_context::mk_local_decl(
        ctx.lctx().clone(),
        fvar_id.clone(),
        name.clone(),
        ty.clone(),
        bi as u8,
        0,
    );
    let ctx = ctx.with_lctx(lctx);
    m.with_meta_ctx(&ctx, |m| x(m, mk_fvar(&fvar_id)))
}

/// `updateAlts unrefinedArgType typeNew altNumParams alts refined i` (for `addArg`).
fn update_alts(
    m: &mut MetaM<'_>,
    unrefined_arg_type: &Expr,
    type_new: Expr,
    alt_num_params: &[usize],
    alts: Vec<Expr>,
    refined: bool,
    i: usize,
) -> R<Vec<Expr>> {
    let (mut type_new, mut alts, mut refined, mut i) = (type_new, alts, refined, i);
    while i < alts.len() {
        let alt = alts[i].clone();
        let num_params = alt_num_params.get(i).copied().unwrap_or(0);
        let t = whnf_d(m, &type_new)?;
        let ExprView::ForallE {
            binder_type: d,
            body: b,
            ..
        } = t.view()
        else {
            return throw_error(m, m!("unexpected type at MatcherApp.addArg"));
        };
        let (d, b) = (d.clone(), b.clone());
        let (alt, refined2) = lambda_bounded_telescope(m, &alt, num_params, |m, xs, alt| {
            if xs.len() != num_params {
                return throw_error(
                    m,
                    m!(
                        "unexpected matcher application, alternative must have ",
                        num_params,
                        " parameters"
                    ),
                );
            }
            let xs_arr = larray(xs);
            let d = lean_obj::except::try_catch(
                m,
                |m| lean_calls::lean::meta::basic::instantiate_forall(m, d.clone(), &xs_arr),
                |m, _| {
                    throw_error(
                        m,
                        m!(
                            "unexpected matcher application, insufficient number of parameters in alternative"
                        ),
                    )
                },
            )?;
            let d = lean_calls::lean::meta::basic::whnf_forall(m, d)?;
            let ExprView::ForallE {
                binder_name: n,
                binder_type: t,
                binder_info: bi,
                ..
            } = d.view()
            else {
                return throw_error(m, m!("unexpected type at MatcherApp.addArg"));
            };
            let (n, t, bi) = (n.clone(), t.clone(), bi.clone());
            with_local_decl_no_local_instance_update(m, &n, bi, &t, |m, x| {
                let refined = if refined {
                    refined
                } else {
                    !is_def_eq(m, unrefined_arg_type, &t)?
                };
                let mut ys = xs.to_vec();
                ys.push(x);
                Ok((mk_lambda_fvars(m, &ys, alt)?, refined))
            })
        })?;
        type_new = lean_calls::lean::expr::instantiate1(&b, &alt);
        alts[i] = alt;
        refined = refined2;
        i += 1;
    }
    if refined {
        Ok(alts)
    } else {
        throw_error(
            m,
            m!(
                "failed to add argument to matcher application, argument type was not refined by `casesOn`"
            ),
        )
    }
}

fn set_level(levels: &LArray<Level>, pos: &Nat, u: Level) -> LArray<Level> {
    let mut v = vec_of_array(levels);
    if let Some(slot) = v.get_mut(small(pos)) {
        *slot = u;
    }
    LArray::from_vec(v)
}

/// The matcher of `ma` at `matcherLevels`, applied to its parameters, `motive` and discriminants.
fn mk_aux(ma: &MatcherApp, matcher_levels: &LArray<Level>, motive: Expr) -> Expr {
    let aux = mk_app_n(
        mk_const(
            ma.matcher_name().clone(),
            list(vec_of_array(matcher_levels)),
        ),
        &vec_of_array(ma.params()),
    );
    let aux = Expr::app(aux, motive);
    mk_app_n(aux, &vec_of_array(ma.discrs()))
}

/// `matcherApp.addArg e`: the matcher application with `e` passed through it as an extra
/// argument whose type each alternative refines.
pub fn add_arg(m: &mut MetaM<'_>, ma: &MatcherApp, e: &Expr) -> R<MatcherApp> {
    let motive0 = ma.motive().clone();
    lambda_telescope(m, &motive0, |m, motive_args, motive_body| {
        let discrs = vec_of_array(ma.discrs());
        if motive_args.len() != discrs.len() {
            return throw_error(
                m,
                m!(
                    "unexpected matcher application, motive must be lambda expression with #",
                    discrs.len(),
                    " arguments"
                ),
            );
        }
        let e_type = infer_type(m, e)?;
        let mut e_type_abst = e_type.clone();
        for i in (0..discrs.len()).rev() {
            let discr = &discrs[i];
            if is_fvar(discr) {
                let motive_arg = motive_args.get(i).cloned().unwrap_or_else(default_expr);
                e_type_abst =
                    lean_calls::lean::expr::replace_f_var(&e_type_abst, discr.clone(), &motive_arg);
            }
        }
        let motive_body = mk_arrow(m, e_type_abst, motive_body)?;
        let matcher_levels = match ma.to_matcher_info().u_elim_pos_q().get() {
            None => ma.matcher_levels().clone(),
            Some(pos) => {
                let u_elim = get_level(m, &motive_body)?;
                set_level(ma.matcher_levels(), pos, u_elim)
            }
        };
        let motive = mk_lambda_fvars(m, motive_args, motive_body)?;
        let aux = mk_aux(ma, &matcher_levels, motive.clone());
        if !lean_calls::lean::meta::check::is_type_correct(m, aux.clone())? {
            return throw_error(
                m,
                m!(
                    "failed to add argument to matcher application, type error when constructing the new motive"
                ),
            );
        }
        let aux_type = infer_type(m, &aux)?;
        let alt_num_params: Vec<usize> = crate::match_::matcher_app::basic::alt_num_params(ma);
        let alts = update_alts(
            m,
            &e_type,
            aux_type,
            &alt_num_params,
            vec_of_array(ma.alts()),
            false,
            0,
        )?;
        let mut remaining = vec![e.clone()];
        remaining.extend(vec_of_array(ma.remaining()));
        Ok(ma
            .clone()
            .with_matcher_levels(matcher_levels)
            .with_motive(motive)
            .with_alts(LArray::from_vec(alts))
            .with_remaining(LArray::from_vec(remaining)))
    })
}

/// `matcherApp.addArg? e`.
pub fn add_arg_q(m: &mut MetaM<'_>, ma: &MatcherApp, e: &Expr) -> R<Option<MatcherApp>> {
    lean_obj::except::try_catch(m, |m| add_arg(m, ma, e).map(Some), |_, _| Ok(None))
}

/// `matcherApp.refineThrough e`: `e` refined through each alternative of the matcher application.
pub fn refine_through(m: &mut MetaM<'_>, ma: &MatcherApp, e: &Expr) -> R<Vec<Expr>> {
    let motive0 = ma.motive().clone();
    lambda_telescope(m, &motive0, |m, motive_args, _| {
        let discrs = vec_of_array(ma.discrs());
        if motive_args.len() != discrs.len() {
            return throw_error(
                m,
                m!(
                    "failed to transfer argument through matcher application, motive must be lambda expression with #",
                    discrs.len(),
                    " arguments"
                ),
            );
        }
        let mut e_abst = e.clone();
        for i in (0..discrs.len()).rev() {
            let motive_arg = motive_args.get(i).cloned().unwrap_or_else(default_expr);
            let e_type_abst = slean_meta::kabstract::kabstract(
                m,
                &e_abst,
                &discrs[i],
                &lean_types::init::meta_types::Occurrences::all(),
            )?;
            e_abst = lean_calls::lean::expr::instantiate1(&e_type_abst, &motive_arg);
        }
        let e_eq = mk_eq(m, e_abst.clone(), e_abst)?;
        let matcher_levels = match ma.to_matcher_info().u_elim_pos_q().get() {
            None => ma.matcher_levels().clone(),
            Some(pos) => set_level(ma.matcher_levels(), pos, Level::zero()),
        };
        let motive = mk_lambda_fvars(m, motive_args, e_eq)?;
        let aux = mk_aux(ma, &matcher_levels, motive);
        if !lean_calls::lean::meta::check::is_type_correct(m, aux.clone())? {
            return throw_error(
                m,
                m!(
                    "failed to transfer argument through matcher application, type error when constructing the new motive"
                ),
            );
        }
        let aux_type = infer_type(m, &aux)?;
        m.forall_telescope(aux_type, false, |m, alt_auxs, _| {
            let mut alt_aux_tys = Vec::new();
            for a in alt_auxs {
                alt_aux_tys.push(infer_type(m, a)?);
            }
            let mut out = Vec::new();
            for (n, alt_aux_ty) in crate::match_::matcher_app::basic::alt_num_params(ma).into_iter().zip(alt_aux_tys) {

                out.push(m.forall_telescope_reducing_aux(alt_aux_ty, Some(n), false, false, |m, fvs, body| {
                    if fvs.len() != n {
                        return throw_error(
                            m,
                            m!(
                                "failed to transfer argument through matcher application, alt type must be telescope with #",
                                n,
                                " arguments"
                            ),
                        );
                    }
                    let body = lean_calls::lean::expr::get_arg_bang(&body, &Nat::small(2), &nat(get_app_num_args(&body)));
                    mk_lambda_fvars(m, fvs, body)
                })?);
            }
            Ok(out)
        })
    })
}

/// `matcherApp.refineThrough? e`.
pub fn refine_through_q(m: &mut MetaM<'_>, ma: &MatcherApp, e: &Expr) -> R<Option<Vec<Expr>>> {
    lean_obj::except::try_catch(m, |m| refine_through(m, ma, e).map(Some), |_, _| Ok(None))
}

/// `withUserNamesImpl fvars names k`: runs `k` with the user names of `fvars` set to `names` (the
/// shorter array wins).
fn with_user_names_impl<T>(
    m: &mut MetaM<'_>,
    fvars: &[Expr],
    names: &[Name],
    k: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::local_context::LocalContext;
    let ctx = m.ctx().clone();
    let mut lctx: LocalContext = ctx.lctx().clone();
    for (fvar, name) in fvars.iter().zip(names.iter()) {
        lctx = lean_calls::lean::local_context::local_context_set_user_name(
            lctx,
            fvar_id_of(fvar),
            name.clone(),
        );
    }
    // `withLCtx' lctx k`: only the local context changes.
    let ctx = ctx.with_lctx(lctx);
    m.with_meta_ctx(&ctx, k)
}

/// `TransformAltFVars.altParams fvars`: the `altParams` used for `instantiateLambda alt
/// altParams` inside `transform`.
fn transform_alt_fvars_alt_params(
    fvars: &lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVars,
) -> Vec<Expr> {
    use lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVarsApi;
    let mut r = vec_of_array(fvars.args());
    r.extend(vec_of_array(fvars.discr_eqs()));
    r
}

/// `TransformAltFVars.all fvars`: all proper fvars in binding order.
fn transform_alt_fvars_all(
    fvars: &lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVars,
) -> Vec<Expr> {
    use lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVarsApi;
    let mut r = vec_of_array(fvars.fields());
    r.extend(vec_of_array(fvars.overlaps()));
    r.extend(vec_of_array(fvars.discr_eqs()));
    r.extend(vec_of_array(fvars.extra_eqs()));
    r
}

/// The compiled entries.
pub mod exports {
    use super::*;

    pub fn with_user_names_impl(
        m: &mut MetaM<'_>,
        fvars: &LArray<Expr>,
        names: &LArray<Name>,
        k: lean_obj::Obj,
    ) -> R<lean_obj::Obj> {
        let k: lean_obj::closure::Closure = lean_obj::Value::from_obj(k);
        super::with_user_names_impl(m, &vec_of_array(fvars), &vec_of_array(names), |m| {
            k.call(m, Vec::new())
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    pub fn alt_params(
        fvars: lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVars,
    ) -> LArray<Expr> {
        LArray::from_vec(super::transform_alt_fvars_alt_params(&fvars))
    }

    pub fn all(
        fvars: lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVars,
    ) -> LArray<Expr> {
        LArray::from_vec(super::transform_alt_fvars_all(&fvars))
    }

    pub fn add_arg(m: &mut MetaM<'_>, ma: MatcherApp, e: Expr) -> R<MatcherApp> {
        super::add_arg(m, &ma, &e)
    }

    pub fn add_arg_q(
        m: &mut MetaM<'_>,
        ma: MatcherApp,
        e: Expr,
    ) -> R<lean_types::Option<MatcherApp>> {
        Ok(lean_types::Option::from_option(super::add_arg_q(
            m, &ma, &e,
        )?))
    }

    pub fn refine_through(m: &mut MetaM<'_>, ma: MatcherApp, e: Expr) -> R<LArray<Expr>> {
        Ok(LArray::from_vec(super::refine_through(m, &ma, &e)?))
    }

    pub fn refine_through_q(
        m: &mut MetaM<'_>,
        ma: MatcherApp,
        e: Expr,
    ) -> R<lean_types::Option<LArray<Expr>>> {
        Ok(lean_types::Option::from_option(
            super::refine_through_q(m, &ma, &e)?.map(LArray::from_vec),
        ))
    }
}
