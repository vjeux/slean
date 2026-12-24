//! `Lean.Meta.Match.MatcherApp.Transform` (`Lean/Meta/Match/MatcherApp/Transform.lean`): adding an
//! argument to a matcher application, refining an expression through one, and `transform` at
//! `MetaM` (the monad-generic `transform` in its `MetaM` callers' monad) with `inferMatchType`.
//! The generic `transform` and `withUserNames` stay compiled for their compiled callers.

use crate::core::rt::message::{indent_expr, of_name};
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta_match::util::*;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::basic::ContextApi;
use lean_types::lean::meta::r#match::matcher_app::basic::{MatcherApp, MatcherAppApi};
use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi;
use lean_types::prelude::*;

names! {
    pub(super) UNIT_UNIT = "Unit.unit";
    pub(super) UNIT = "Unit";
    pub(super) FUNCTION_CONST = "Function.const";
}

/// `lambdaTelescope e k`.
fn lambda_telescope<T>(
    m: &mut MetaM<'_>,
    e: &Expr,
    k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> R<T>,
) -> R<T> {
    crate::meta::imports::lambda_telescope_imp(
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
    crate::meta::imports::lambda_telescope_imp(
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
    let lctx = crate::data::vocab::local_context::mk_local_decl(
        ctx.lctx().clone(),
        fvar_id.clone(),
        name.clone(),
        ty.clone(),
        lean_types::lean::expr::BinderInfo::from_repr(bi as u8),
        lean_types::lean::local_context::LocalDeclKind::from_repr(0),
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
                |m| crate::meta::basic_misc::exports::instantiate_forall(m, d.clone(), &xs_arr),
                |m, _| {
                    throw_error(
                        m,
                        m!(
                            "unexpected matcher application, insufficient number of parameters in alternative"
                        ),
                    )
                },
            )?;
            let d = crate::meta::meta_basic::exports::whnf_forall(m, d)?;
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
        type_new = slean_leanobj::instantiate::instantiate1(&b, &alt);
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

pub(super) fn set_level(levels: &LArray<Level>, pos: &Nat, u: Level) -> LArray<Level> {
    let mut v = vec_of_array(levels);
    match v.get_mut(small(pos)) {
        Some(slot) => *slot = u,
        None => crate::compiler_ir::array_set_bang_out_of_bounds(),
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
                e_type_abst = crate::data::vocab::expr2::replace_fvar(
                    &e_type_abst,
                    discr.clone(),
                    &motive_arg,
                );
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
        if !crate::meta::check::exports::is_type_correct(m, aux.clone())? {
            return throw_error(
                m,
                m!(
                    "failed to add argument to matcher application, type error when constructing the new motive"
                ),
            );
        }
        let aux_type = infer_type(m, &aux)?;
        let alt_num_params: Vec<usize> =
            crate::meta_match::match_::matcher_app::basic::alt_num_params(ma);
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
            let e_type_abst = crate::meta::kabstract::kabstract(
                m,
                &e_abst,
                &discrs[i],
                &lean_types::init::meta_types::Occurrences::all(),
            )?;
            e_abst = slean_leanobj::instantiate::instantiate1(&e_type_abst, &motive_arg);
        }
        let e_eq = mk_eq(m, e_abst.clone(), e_abst)?;
        let matcher_levels = match ma.to_matcher_info().u_elim_pos_q().get() {
            None => ma.matcher_levels().clone(),
            Some(pos) => set_level(ma.matcher_levels(), pos, Level::zero()),
        };
        let motive = mk_lambda_fvars(m, motive_args, e_eq)?;
        let aux = mk_aux(ma, &matcher_levels, motive);
        if !crate::meta::check::exports::is_type_correct(m, aux.clone())? {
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
            for (n, alt_aux_ty) in crate::meta_match::match_::matcher_app::basic::alt_num_params(ma).into_iter().zip(alt_aux_tys) {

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
                    let body = crate::data::vocab::expr_odb::more_entries::get_arg_bang(&body, &Nat::small(2), &nat(get_app_num_args(&body)));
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
        lctx = crate::data::vocab::local_context::lctx_set_user_name(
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

// ---------------------------------------------------------------------------------------------
// `transform` at `MetaM` (the monad-generic `transform` in its `MetaM` callers' monad) and
// `inferMatchType`.

/// The callbacks of `transform` (its defaults: `pure`, `fun _ e => pure e`, `fun _ _ _ e => pure
/// e` and `pure`).
pub struct TransformCallbacks<'c> {
    /// `onParams`: run on each parameter and discriminant.
    pub on_params: Option<&'c dyn Fn(&mut MetaM<'_>, &Expr) -> R<Expr>>,
    /// `onMotive`: run on the motive's body, given the motive's parameters.
    pub on_motive: Option<&'c dyn Fn(&mut MetaM<'_>, &[Expr], &Expr) -> R<Expr>>,
    /// `onAlt`: run on each alternative, given its index, its expected type and its fvars.
    #[allow(clippy::type_complexity)]
    pub on_alt: Option<
        &'c dyn Fn(
            &mut MetaM<'_>,
            usize,
            &Expr,
            &lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVars,
            &Expr,
        ) -> R<Expr>,
    >,
    /// `onRemaining`: run on the remaining arguments.
    pub on_remaining: Option<&'c dyn Fn(&mut MetaM<'_>, &[Expr]) -> R<Vec<Expr>>>,
}

fn larray_of(v: &[Expr]) -> LArray<Expr> {
    LArray::from_vec(v.to_vec())
}

fn forall_bounded_telescope<T>(
    m: &mut MetaM<'_>,
    ty: &Expr,
    max: usize,
    k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> R<T>,
) -> R<T> {
    m.forall_telescope_reducing_aux(ty.clone(), Some(max), false, false, k)
}

pub(super) fn instantiate_forall(m: &mut MetaM<'_>, ty: &Expr, ps: &[Expr]) -> R<Expr> {
    crate::meta::basic_misc::exports::instantiate_forall(m, ty.clone(), &larray_of(ps))
}

pub(super) fn instantiate_lambda(m: &mut MetaM<'_>, e: &Expr, ps: &[Expr]) -> R<Expr> {
    crate::meta::basic_misc::exports::instantiate_lambda(m, e.clone(), &larray_of(ps))
}

/// `assert! c`'s failure at `Lean/Meta/Match/MatcherApp/Transform.lean` (the message as Lean's
/// `assert!` renders it).
pub(super) fn assertion_violation(msg: &str, line: usize, col: usize) {
    let inst: lean_types::init::prelude::Inhabited<lean_obj::Obj> =
        lean_obj::Value::from_obj(lean_obj::Obj::boxed(0));
    let _: lean_obj::Obj = slean_init::system::init::util::panic_with_pos_with_decl(
        &inst,
        &lean_obj::LString::new("Lean.Meta.Match.MatcherApp.Transform"),
        &lean_obj::LString::new("Lean.Meta.MatcherApp.transform"),
        Nat::small(line),
        Nat::small(col),
        &lean_obj::LString::new(msg),
    );
}

/// `matcherApp.transform useSplitter addEqualities onParams onMotive onAlt onRemaining` at
/// `MetaM`: a possibly type-changing transformation of a matcher application (see Lean's
/// docstring).
pub fn transform(
    m: &mut MetaM<'_>,
    ma: &MatcherApp,
    use_splitter: bool,
    add_equalities: bool,
    cb: &TransformCallbacks<'_>,
) -> R<MatcherApp> {
    use lean_types::lean::meta::r#match::match_eqs_ext::MatchEqnsApi;
    use lean_types::lean::meta::r#match::matcher_app::transform::{
        TransformAltFVars, TransformAltFVarsApi,
    };
    use lean_types::lean::meta::r#match::matcher_info::{AltParamInfoApi, DiscrInfo, DiscrInfoApi};
    let on_params = |m: &mut MetaM<'_>, e: &Expr| -> R<Expr> {
        match cb.on_params {
            Some(f) => f(m, e),
            None => Ok(e.clone()),
        }
    };
    let matcher_name = ma.matcher_name().clone();
    // `isCasesOnRecursor (← getEnv) matcherApp.matcherName`
    let is_cases_on =
        crate::core::aux_recursor::is_cases_on_recursor(m.env(), matcher_name.clone());
    let num_discr_eqs = if is_cases_on {
        0
    } else {
        match crate::meta_match::match_::matcher_info::get_matcher_info_core_q(
            &m.env(),
            &matcher_name,
        ) {
            Some(info) => crate::meta_match::match_::matcher_info::get_num_discr_eqs(&info),
            None => {
                return throw_error(
                    m,
                    m!(
                        "matcher ",
                        of_name(&matcher_name),
                        " has no MatchInfo found"
                    ),
                );
            }
        }
    };
    let mut params2 = Vec::new();
    for p in ma.params().iter() {
        params2.push(on_params(m, p)?);
    }
    let mut discrs2 = Vec::new();
    for d in ma.discrs().iter() {
        discrs2.push(on_params(m, d)?);
    }
    let discr_infos = vec_of_array(ma.to_matcher_info().discr_infos());
    let num_discrs = ma.discrs().len();
    let (motive2, u_elim, add_h_equalities, discr_infos2) =
        lambda_telescope(m, ma.motive(), |m, motive_args, motive_body| {
            if motive_args.len() != num_discrs {
                return throw_error(
                    m,
                    m!(
                        "unexpected matcher application, motive must be lambda expression with #",
                        num_discrs.to_string(),
                        " arguments"
                    ),
                );
            }
            let mut body = match cb.on_motive {
                Some(f) => f(m, motive_args, &motive_body)?,
                None => motive_body.clone(),
            };
            // `(x = e) →` or `(x ≍ e) →` prepended when an equality is requested and missing.
            let mut add_heqs: Vec<Option<bool>> = Vec::new();
            let mut infos2: Vec<DiscrInfo> = Vec::new();
            for ((arg, discr), di) in motive_args
                .iter()
                .zip(discrs2.iter())
                .zip(discr_infos.iter())
            {
                if add_equalities && di.h_name_q().get().is_none() {
                    if crate::meta::infer_type::is_proof(m, arg)? {
                        add_heqs.push(None);
                        infos2.push(di.clone());
                    } else {
                        let heq = mk_eq_heq(m, discr.clone(), arg.clone())?;
                        body = mk_arrow(m, heq.clone(), body)?;
                        add_heqs.push(Some(crate::data::util::recognizers::is_heq(&heq)));
                        infos2.push(DiscrInfo::mk(lean_types::Option::some(Name::from_obj(
                            lean_obj::Obj::boxed(0),
                        ))));
                    }
                } else {
                    add_heqs.push(None);
                    infos2.push(di.clone());
                }
            }
            let motive = mk_lambda_fvars(m, motive_args, body.clone())?;
            let u = get_level(m, &body)?;
            Ok((motive, u, add_heqs, infos2))
        })?;
    let matcher_levels = match ma.to_matcher_info().u_elim_pos_q().get() {
        None => ma.matcher_levels().clone(),
        Some(pos) => set_level(ma.matcher_levels(), pos, u_elim),
    };
    // `Eq.refl`s for the added equations, as extra arguments (counted).
    let mut remaining2: Vec<Expr> = Vec::new();
    let mut extra_equalities = 0usize;
    for (discr, b) in discrs2.iter().rev().zip(add_h_equalities.iter().rev()) {
        match b {
            None => {}
            Some(is_heq) => {
                remaining2.push(if *is_heq {
                    mk_heq_refl(m, discr.clone())?
                } else {
                    mk_eq_refl(m, discr.clone())?
                });
                extra_equalities += 1;
            }
        }
    }
    let on_remaining = |m: &mut MetaM<'_>| -> R<Vec<Expr>> {
        let rem = vec_of_array(ma.remaining());
        match cb.on_remaining {
            Some(f) => f(m, &rem),
            None => Ok(rem),
        }
    };
    let mk_head = |name: &Name, motive: &Expr| -> Expr {
        let e = mk_app_n(
            mk_const(
                name.clone(),
                lean_types::List::from_vec(vec_of_array(&matcher_levels)),
            ),
            &params2,
        );
        let e = mk_app_n(e, std::slice::from_ref(motive));
        mk_app_n(e, &discrs2)
    };
    let alts = vec_of_array(ma.alts());
    if use_splitter && !is_cases_on {
        let aux1 = mk_head(&matcher_name, &motive2);
        crate::meta_match::constructions::ctor_idx::prepend_error(
            m,
            m!(
                "failed to transform matcher, type error when constructing new pre-splitter motive:",
                indent_expr(&aux1),
                "\nfailed with"
            ),
            |m| crate::meta::check::check(m, &aux1, crate::meta::basic::TransparencyMode::All),
        )?;
        let orig_alt_types = vec_of_array(&crate::meta::infer_type::infer_argument_types_n(
            m,
            alts.len(),
            &aux1,
        )?);
        // The matcher replaced with its splitter.
        let match_eqns =
            crate::meta_match::match_::match_eqs::get_equations_for_impl(m, &matcher_name)?;
        let splitter = match_eqns.splitter_name().clone();
        let aux2 = mk_head(&splitter, &motive2);
        crate::meta_match::constructions::ctor_idx::prepend_error(
            m,
            m!(
                "failed to transform matcher, type error when constructing splitter motive:",
                indent_expr(&aux2),
                "\nfailed with"
            ),
            |m| crate::meta::check::check(m, &aux2, crate::meta::basic::TransparencyMode::All),
        )?;
        let alt_types = vec_of_array(&crate::meta::infer_type::infer_argument_types_n(
            m,
            alts.len(),
            &aux2,
        )?);
        let alt_infos = vec_of_array(ma.to_matcher_info().alt_infos());
        let splitter_alt_infos = vec_of_array(match_eqns.splitter_match_info().alt_infos());
        let mut alts2 = Vec::new();
        let n = alts
            .len()
            .min(alt_infos.len())
            .min(splitter_alt_infos.len())
            .min(orig_alt_types.len())
            .min(alt_types.len());
        for alt_idx in 0..n {
            let alt = &alts[alt_idx];
            let alt_info = &alt_infos[alt_idx];
            let splitter_alt_info = &splitter_alt_infos[alt_idx];
            let alt_type = &alt_types[alt_idx];
            if small(alt_info.num_overlaps()) != 0 {
                let what = "assertion violation: altInfo.numOverlaps = 0\n      ";
                assertion_violation(what, 361, 6);
                // (the default of what a round of the loop gives: the end, with nothing done)
                alts2.clear();
                break;
            }
            let mut k = |m: &mut MetaM<'_>,
                         ys: Vec<Expr>,
                         args: Vec<Expr>,
                         _mask: Vec<bool>,
                         _body_type: Expr|
             -> R<Expr> {
                if ys.len() != small(splitter_alt_info.num_fields()) {
                    let what =
                        "assertion violation: ys.size == splitterAltInfo.numFields\n        ";
                    assertion_violation(what, 363, 8);
                    return Ok(default_expr());
                }
                let alt_type = instantiate_forall(m, alt_type, &ys)?;
                // Past the thunking unit parameter, if present: v4.37 reads the splitter's (which
                // can have one even if the matcher has none, e.g. when it eliminates `n@5`'s
                // variables); up to v4.36 the matcher's.
                let unit_thunk = alt_info.has_unit_thunk();
                let alt_type = if unit_thunk {
                    instantiate_forall(m, &alt_type, &[mk_const0(UNIT_UNIT.get())])?
                } else {
                    alt_type
                };
                // The splitter's extra parameters follow the first `ys.size` parameters, before
                // those for the `numDiscrEqs`.
                let alt2 = forall_bounded_telescope(
                    m,
                    &alt_type,
                    small(splitter_alt_info.num_overlaps()),
                    |m, ys2, alt_type| {
                        forall_bounded_telescope(m, &alt_type, num_discr_eqs, |m, ys3, alt_type| {
                            forall_bounded_telescope(
                                m,
                                &alt_type,
                                extra_equalities,
                                |m, ys4, alt_type| {
                                    let mut alt_params = args.clone();
                                    alt_params.extend(ys3.iter().cloned());
                                    let alt = lean_obj::except::try_catch(
                                        m,
                                        |m| instantiate_lambda(m, alt, &alt_params),
                                        |m, _| {
                                            throw_error(
                                                m,
                                                m!(
                                                    "unexpected matcher application, insufficient number of parameters in alternative"
                                                ),
                                            )
                                        },
                                    )?;
                                    let fvars = TransformAltFVars::mk(
                                        larray_of(&args),
                                        larray_of(&ys),
                                        larray_of(ys2),
                                        larray_of(ys3),
                                        larray_of(ys4),
                                    );
                                    let alt2 = match cb.on_alt {
                                        Some(f) => f(m, alt_idx, &alt_type, &fvars, &alt)?,
                                        None => alt,
                                    };
                                    let mut all = ys.clone();
                                    all.extend(ys2.iter().cloned());
                                    all.extend(ys3.iter().cloned());
                                    all.extend(ys4.iter().cloned());
                                    mk_lambda_fvars(m, &all, alt2)
                                },
                            )
                        })
                    },
                )?;
                if splitter_alt_info.has_unit_thunk() {
                    // The splitter expects a thunked alternative; `Function.const` keeps the
                    // `x : Unit` out of the context.
                    mk_app_m(m, FUNCTION_CONST.get(), &[mk_const0(UNIT.get()), alt2])
                } else {
                    Ok(alt2)
                }
            };
            let alt2 = crate::meta_match::match_::alt_telescopes::forall_alt_vars_telescope(
                m,
                &orig_alt_types[alt_idx],
                alt_info,
                &mut k,
            )?;
            alts2.push(alt2);
        }
        remaining2.extend(on_remaining(m)?);
        let info = ma
            .to_matcher_info()
            .clone()
            .with_discr_infos(LArray::from_vec(discr_infos2));
        Ok(ma
            .clone()
            .with_to_matcher_info(info)
            .with_matcher_name(splitter)
            .with_matcher_levels(matcher_levels)
            .with_params(LArray::from_vec(params2))
            .with_motive(motive2)
            .with_discrs(LArray::from_vec(discrs2))
            .with_alts(LArray::from_vec(alts2))
            .with_remaining(LArray::from_vec(remaining2)))
    } else {
        let aux = mk_head(&matcher_name, &motive2);
        crate::meta_match::constructions::ctor_idx::prepend_error(
            m,
            m!(
                "failed to transform matcher, type error when constructing new motive:",
                indent_expr(&aux)
            ),
            |m| crate::meta::check::check(m, &aux, crate::meta::basic::TransparencyMode::All),
        )?;
        let alt_types = vec_of_array(&crate::meta::infer_type::infer_argument_types_n(
            m,
            alts.len(),
            &aux,
        )?);
        let alt_num_params = crate::meta_match::match_::matcher_app::basic::alt_num_params(ma);
        let mut alts2 = Vec::new();
        let n = alts.len().min(alt_num_params.len()).min(alt_types.len());
        for alt_idx in 0..n {
            let alt = &alts[alt_idx];
            let alt2 = forall_bounded_telescope(
                m,
                &alt_types[alt_idx],
                alt_num_params[alt_idx],
                |m, xs, alt_type| {
                    forall_bounded_telescope(m, &alt_type, extra_equalities, |m, ys4, alt_type| {
                        // The alternative's variable names, kept.
                        let names = lambda_telescope(m, alt, |m, xs, _| {
                            let mut names = Vec::new();
                            for x in xs {
                                names.push(fvar_user_name(m, x)?);
                            }
                            Ok(names)
                        })?;
                        with_user_names_impl(m, xs, &names, |m| {
                            let alt = instantiate_lambda(m, alt, xs)?;
                            let fvars = TransformAltFVars::mk(
                                larray_of(xs),
                                larray_of(xs),
                                LArray::new(),
                                LArray::new(),
                                larray_of(ys4),
                            );
                            let alt2 = match cb.on_alt {
                                Some(f) => f(m, alt_idx, &alt_type, &fvars, &alt)?,
                                None => alt,
                            };
                            let mut all = xs.to_vec();
                            all.extend(ys4.iter().cloned());
                            mk_lambda_fvars(m, &all, alt2)
                        })
                    })
                },
            )?;
            alts2.push(alt2);
        }
        remaining2.extend(on_remaining(m)?);
        let info = ma
            .to_matcher_info()
            .clone()
            .with_discr_infos(LArray::from_vec(discr_infos2));
        Ok(ma
            .clone()
            .with_to_matcher_info(info)
            .with_matcher_levels(matcher_levels)
            .with_params(LArray::from_vec(params2))
            .with_motive(motive2)
            .with_discrs(LArray::from_vec(discrs2))
            .with_alts(LArray::from_vec(alts2))
            .with_remaining(LArray::from_vec(remaining2)))
    }
}

/// `inferMatchType matcherApp`: the motive replaced with one inferred from the alternatives'
/// types (through the splitter, each alternative's type equation closed by
/// `Split.simpMatchTarget` and `refl`, or admitted with a message).
pub fn infer_match_type(m: &mut MetaM<'_>, ma: &MatcherApp) -> R<MatcherApp> {
    let n_extra = ma.remaining().len();
    let on_motive = |m: &mut MetaM<'_>, motive_args: &[Expr], body: &Expr| -> R<Expr> {
        let extra_params =
            vec_of_array(&crate::meta::infer_type::arrow_domains_n(m, n_extra, body)?);
        let prop_motive = mk_lambda_fvars(
            m,
            motive_args,
            crate::data::vocab::expr::mk_sort(Level::from_obj(lean_obj::Obj::boxed(0))),
        )?;
        let mut prop_alts = Vec::new();
        for term_alt in ma.alts().iter() {
            let a = lambda_telescope(m, term_alt, |m, xs, term_alt_body| {
                // The alternative's parameters, then those of the extra arguments.
                let split = xs.len() - n_extra.min(xs.len());
                let (xs1, xs2) = xs.split_at(split);
                let alt_type = infer_type(m, &term_alt_body)?;
                for x in xs2 {
                    let id = fvar_id_of(x);
                    if contains_fvar(&alt_type, &id) {
                        return throw_error(
                            m,
                            m!(
                                "Type ",
                                alt_type.clone(),
                                " of alternative ",
                                term_alt.clone(),
                                " still depends on ",
                                x.clone()
                            ),
                        );
                    }
                }
                mk_lambda_fvars(m, xs1, alt_type)
            })?;
            prop_alts.push(a);
        }
        let matcher_levels = match ma.to_matcher_info().u_elim_pos_q().get() {
            None => ma.matcher_levels().clone(),
            Some(pos) => set_level(
                ma.matcher_levels(),
                pos,
                crate::data::vocab::level::mk_level_succ(Level::from_obj(lean_obj::Obj::boxed(0))),
            ),
        };
        let type_matcher_app = ma
            .clone()
            .with_motive(prop_motive)
            .with_matcher_levels(matcher_levels)
            .with_discrs(larray_of(motive_args))
            .with_alts(LArray::from_vec(prop_alts))
            .with_remaining(LArray::new());
        mk_arrow_n(
            m,
            &extra_params,
            crate::meta_match::match_::matcher_app::basic::to_expr(&type_matcher_app),
        )
    };
    let on_alt =
        |m: &mut MetaM<'_>,
         _alt_idx: usize,
         exp_alt_type: &Expr,
         _fvars: &lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVars,
         alt: &Expr|
         -> R<Expr> {
            let alt_type = infer_type(m, alt)?;
            let eq = mk_eq(m, exp_alt_type.clone(), alt_type)?;
            let proof = mk_fresh_expr_synthetic_opaque_mvar(
                m,
                eq,
                Name::from_obj(lean_obj::Obj::boxed(0)),
            )?;
            let goal = mvar_id_of(&proof);
            let goal = crate::tactic::meta::tactic::split::exports::simp_match_target(m, goal)?;
            lean_obj::except::try_catch(
                m,
                |m| crate::meta::meta_tactic::refl::exports::refl(m, goal.clone(), true).map(drop),
                |m, _| {
                    crate::core::rt::log::log_info(
                        m,
                        m!("Cannot close goal after splitting: ", of_goal(&goal)),
                    )?;
                    crate::meta::tactic_util::exports::admit(m, goal.clone(), true).map(drop)
                },
            )?;
            crate::meta::app_builder::exports::mk_eq_mpr(m, proof, alt.clone())
        };
    transform(
        m,
        ma,
        true,
        false,
        &TransformCallbacks {
            on_params: None,
            on_motive: Some(&on_motive),
            on_alt: Some(&on_alt),
            on_remaining: None,
        },
    )
}

/// `fvar.fvarId!.getUserName`.
pub(super) fn fvar_user_name(m: &mut MetaM<'_>, x: &Expr) -> R<Name> {
    crate::meta::meta_basic::exports::fvar_id_get_user_name(m, fvar_id_of(x))
}

/// `e.hasAnyFVar (· == id)`.
fn contains_fvar(e: &Expr, id: &lean_types::lean::expr::FVarId) -> bool {
    if !has_fvar(e) {
        return false;
    }
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id == id,
        ExprView::App { r#fn, arg } => contains_fvar(r#fn, id) || contains_fvar(arg, id),
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => contains_fvar(binder_type, id) || contains_fvar(body, id),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => contains_fvar(r#type, id) || contains_fvar(value, id) || contains_fvar(body, id),
        ExprView::Mdata { expr, .. } => contains_fvar(expr, id),
        ExprView::Proj { r#struct, .. } => contains_fvar(r#struct, id),
        _ => false,
    }
}
/// The compiled entries.
pub mod exports {
    use super::*;

    /// `updateAlts unrefinedArgType typeNew altNumParams alts refined i` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.MatcherApp.Transform.0.Lean.Meta.MatcherApp.updateAlts",
        boxed
    )]
    pub fn update_alts_e(
        m: &mut MetaM<'_>,
        unrefined_arg_type: Expr,
        type_new: Expr,
        alt_num_params: &LArray<Nat>,
        alts: LArray<Expr>,
        refined: bool,
        i: Nat,
    ) -> R<LArray<Expr>> {
        let nums: Vec<usize> = alt_num_params
            .iter()
            .map(|n| n.to_u64().map_or(usize::MAX, |n| n as usize))
            .collect();
        let r = super::update_alts(
            m,
            &unrefined_arg_type,
            type_new,
            &nums,
            alts.iter().cloned().collect(),
            refined,
            i.to_u64().map_or(usize::MAX, |i| i as usize),
        )?;
        Ok(LArray::from_vec(r))
    }

    #[lean_obj::lean_export("_private.Lean.Meta.Match.MatcherApp.Transform.0.Lean.Meta.MatcherApp.withUserNamesImpl", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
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

    #[lean_obj::lean_export("Lean.Meta.MatcherApp.TransformAltFVars.altParams")]
    pub fn alt_params(
        fvars: lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVars,
    ) -> LArray<Expr> {
        LArray::from_vec(super::transform_alt_fvars_alt_params(&fvars))
    }

    #[lean_obj::lean_export("Lean.Meta.MatcherApp.TransformAltFVars.all")]
    pub fn all(
        fvars: lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVars,
    ) -> LArray<Expr> {
        LArray::from_vec(super::transform_alt_fvars_all(&fvars))
    }

    #[lean_obj::lean_export("Lean.Meta.MatcherApp.addArg", boxed)]
    pub fn add_arg(m: &mut MetaM<'_>, ma: MatcherApp, e: Expr) -> R<MatcherApp> {
        super::add_arg(m, &ma, &e)
    }

    #[lean_obj::lean_export("Lean.Meta.MatcherApp.addArg?", boxed)]
    pub fn add_arg_q(
        m: &mut MetaM<'_>,
        ma: MatcherApp,
        e: Expr,
    ) -> R<lean_types::Option<MatcherApp>> {
        Ok(lean_types::Option::from_option(super::add_arg_q(
            m, &ma, &e,
        )?))
    }

    #[lean_obj::lean_export("Lean.Meta.MatcherApp.refineThrough", boxed)]
    pub fn refine_through(m: &mut MetaM<'_>, ma: MatcherApp, e: Expr) -> R<LArray<Expr>> {
        Ok(LArray::from_vec(super::refine_through(m, &ma, &e)?))
    }

    #[lean_obj::lean_export("Lean.Meta.MatcherApp.inferMatchType", boxed)]
    pub fn infer_match_type(m: &mut MetaM<'_>, ma: MatcherApp) -> R<MatcherApp> {
        super::infer_match_type(m, &ma)
    }

    #[lean_obj::lean_export("Lean.Meta.MatcherApp.refineThrough?", boxed)]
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

/// The monad-generic `withUserNames` (over the caller's `MonadControlT MetaM n` and `Monad n`
/// dictionaries): `mapMetaM (withUserNamesImpl fvars names) k`.
pub mod generic {
    use super::*;
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};

    #[lean_obj::lean_export("Lean.Meta.MatcherApp.withUserNames", erased = [0, 3], red_arg(x1, x2, x4, x5, x6))]
    pub fn with_user_names(
        inst_control: lean_types::init::control::basic::MonadControlT<Obj, Obj>,
        inst_monad: lean_types::init::prelude::Monad<Obj>,
        fvars: LArray<Expr>,
        names: LArray<Name>,
        k: Obj,
    ) -> Obj {
        // `f : ∀ {α}, MetaM α → MetaM α` (its type argument erased), over the free variables and
        // the names as its captures (spec 003 FR13).
        let caps = vec![fvars.into_obj(), names.into_obj()];
        let f = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
            caps,
            2,
            |m, caps, mut args| {
                let x: Closure = Value::from_obj(args.remove(1));
                let fvars = LArray::<Expr>::cast_ref(&caps[0]);
                let names = LArray::<Name>::cast_ref(&caps[1]);
                with_user_names_impl(m, &vec_of_array(fvars), &vec_of_array(names), |m| {
                    x.call(m, Vec::new())
                        .map_err(lean_types::lean::exception::Exception::from_obj)
                })
                .map_err(Value::into_obj)
            },
        );
        crate::meta::generic::map_meta_m_e(inst_control, inst_monad, f.into_obj(), k)
    }
}
