//! `Lean.Meta.Match.MatcherApp.Basic` (`Lean/Meta/Match/MatcherApp/Basic.lean`): matcher
//! applications destructured into `MatcherApp`. `matchMatcherApp?` is monad-generic and stays
//! compiled; [`match_matcher_app_q`] is its `MetaM` instance for the ports.

use crate::match_::matcher_info::{arity, get_matcher_info_core_q, num_alts, overlaps_empty};
use crate::util::*;
use lean_obj::{LArray, Nat};
use lean_types::lean::declaration::{
    ConstantInfoView, ConstantValApi, ConstructorValApi, InductiveValApi,
};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::r#match::matcher_app::basic::{MatcherApp, MatcherAppApi};
use lean_types::lean::meta::r#match::matcher_info::{
    AltParamInfo, AltParamInfoApi, DiscrInfo, DiscrInfoApi, MatcherInfo, MatcherInfoApi,
};
use lean_types::prelude::*;
use slean_meta::basic::{MetaM, MetaOps};

fn slice(args: &[Expr], a: usize, b: usize) -> LArray<Expr> {
    let a = a.min(args.len());
    let b = b.min(args.len()).max(a);
    larray(&args[a..b])
}

/// `matchMatcherApp? e alsoCasesOn` at `MetaM`.
pub fn match_matcher_app_q(
    m: &mut MetaM<'_>,
    e: &Expr,
    also_cases_on: bool,
) -> R<Option<MatcherApp>> {
    if !is_app(e) {
        return Ok(None);
    }
    let ExprView::Const { decl_name, us } = get_app_fn(e).view() else {
        return Ok(None);
    };
    if let Some(info) = get_matcher_info_core_q(&m.env(), decl_name) {
        let args = get_app_args(e);
        if args.len() < arity(&info) {
            return Ok(None);
        }
        let np = small(info.num_params());
        let nd = small(info.num_discrs());
        let na = num_alts(&info);
        let motive = args.get(np).cloned().unwrap_or_else(default_expr);
        return Ok(Some(MatcherApp::mk(
            info.clone(),
            decl_name.clone(),
            LArray::from_vec(us.iter().cloned().collect()),
            slice(&args, 0, np),
            motive,
            slice(&args, np + 1, np + 1 + nd),
            slice(&args, np + 1 + nd, np + 1 + nd + na),
            slice(&args, np + 1 + nd + na, args.len()),
        )));
    }
    if also_cases_on
        && lean_calls::lean::aux_recursor::is_cases_on_recursor(m.env(), decl_name.clone())
    {
        let ind_name = name_get_prefix(decl_name);
        let ind_info = get_const_info(m, &ind_name)?;
        let ConstantInfoView::InductInfo { val: info } = ind_info.view() else {
            return Ok(None);
        };
        let info = info.clone();
        let args = get_app_args(e);
        let np = small(info.num_params());
        let ni = small(info.num_indices());
        let ctors: Vec<_> = info.ctors().iter().cloned().collect();
        let nc = ctors.len();
        if args.len() < np + 1 + ni + 1 + nc {
            return Ok(None);
        }
        let params = slice(&args, 0, np);
        let motive = args.get(np).cloned().unwrap_or_else(default_expr);
        let discrs = slice(&args, np + 1, np + 1 + ni + 1);
        let discr_infos = LArray::replicate(ni + 1, DiscrInfo::mk(lean_types::Option::none()));
        let alts = slice(&args, np + 1 + ni + 1, np + 1 + ni + 1 + nc);
        let remaining = slice(&args, np + 1 + ni + 1 + nc, args.len());
        let u_elim_pos = if info.to_constant_val().level_params().len() == us.len() {
            lean_types::Option::none()
        } else {
            lean_types::Option::some(Nat::small(0))
        };
        let mut alt_infos: Vec<AltParamInfo> = Vec::with_capacity(nc);
        for ctor in &ctors {
            let ctor_info = get_const_info(m, ctor)?;
            let ConstantInfoView::CtorInfo { val } = ctor_info.view() else {
                panic!("expected constructor");
            };
            alt_infos.push(AltParamInfo::mk(
                val.num_fields().clone(),
                Nat::small(0),
                false,
            ));
        }
        let mi = MatcherInfo::mk(
            Nat::small(params.len()),
            Nat::small(discrs.len()),
            LArray::from_vec(alt_infos),
            u_elim_pos,
            discr_infos,
            overlaps_empty(),
        );
        return Ok(Some(MatcherApp::mk(
            mi,
            decl_name.clone(),
            LArray::from_vec(us.iter().cloned().collect()),
            params,
            motive,
            discrs,
            alts,
            remaining,
        )));
    }
    Ok(None)
}

/// `matcherApp.altNumParams`.
pub fn alt_num_params(ma: &MatcherApp) -> Vec<usize> {
    crate::match_::matcher_info::alt_num_params(ma.to_matcher_info())
}

/// `matcherApp.toExpr`.
pub fn to_expr(ma: &MatcherApp) -> Expr {
    let us = list(ma.matcher_levels().iter().cloned().collect());
    let result = mk_app_n(
        mk_const(ma.matcher_name().clone(), us),
        &vec_of_array(ma.params()),
    );
    let result = Expr::app(result, ma.motive().clone());
    let result = mk_app_n(result, &vec_of_array(ma.discrs()));
    let result = mk_app_n(result, &vec_of_array(ma.alts()));
    mk_app_n(result, &vec_of_array(ma.remaining()))
}

/// The compiled entries.
pub mod exports {
    use super::*;

    pub fn alt_num_params(ma: MatcherApp) -> LArray<Nat> {
        LArray::from_vec(super::alt_num_params(&ma).into_iter().map(nat).collect())
    }

    pub fn to_expr(ma: MatcherApp) -> Expr {
        super::to_expr(&ma)
    }
}

/// `matchMatcherApp? e alsoCasesOn` (monad-generic, over the caller's `Monad`, `MonadEnv` and
/// `MonadError` dictionaries).
pub mod generic {
    use super::*;
    use lean_obj::{Obj, Value};
    use lean_types::init::prelude::Monad;
    use lean_types::lean::declaration::ConstantInfo;
    use lean_types::lean::environment::{LeanEnvironment, MonadEnv, MonadEnvApi};
    use lean_types::lean::exception::MonadError;
    use slean_data::monad::Dict;
    use std::rc::Rc;

    fn none() -> Obj {
        lean_types::Option::<Obj>::none().into_obj()
    }

    /// The `MatcherApp` of a matcher's application, `none` when it is applied to too few
    /// arguments.
    fn of_matcher(
        decl_name: &lean_types::init::prelude::Name,
        us: &[lean_types::lean::level::Level],
        info: MatcherInfo,
        args: &[Expr],
    ) -> Option<MatcherApp> {
        if args.len() < arity(&info) {
            return None;
        }
        let np = small(info.num_params());
        let nd = small(info.num_discrs());
        let na = num_alts(&info);
        let motive = args.get(np).cloned().unwrap_or_else(default_expr);
        Some(MatcherApp::mk(
            info,
            decl_name.clone(),
            LArray::from_vec(us.to_vec()),
            slice(args, 0, np),
            motive,
            slice(args, np + 1, np + 1 + nd),
            slice(args, np + 1 + nd, np + 1 + nd + na),
            slice(args, np + 1 + nd + na, args.len()),
        ))
    }

    pub fn match_matcher_app_q(
        inst_monad: Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_error: MonadError<Obj>,
        e: Expr,
        also_cases_on: bool,
    ) -> Obj {
        let d = Rc::new(Dict::new(&inst_monad));
        if !is_app(&e) {
            return d.pure(none());
        }
        let ExprView::Const { decl_name, us } = get_app_fn(&e).view() else {
            return d.pure(none());
        };
        let decl_name = decl_name.clone();
        let us: Vec<_> = us.iter().cloned().collect();
        let get_env = inst_env.get_env().clone();
        let d2 = d.clone();
        // `if let some info ← getMatcherInfo? declName then …`
        d.bind(get_env.clone(), move |env| {
            let env = LeanEnvironment::from_obj(env);
            let args = get_app_args(&e);
            if let Some(info) = get_matcher_info_core_q(&env, &decl_name) {
                let r = of_matcher(&decl_name, &us, info, &args);
                return d2.pure(lean_types::Option::from_option(r).into_obj());
            }
            // `if alsoCasesOn && isCasesOnRecursor (← getEnv) declName then …`
            let (d3, decl_name, us, args) = (d2.clone(), decl_name.clone(), us.clone(), args.clone());
            let (inst_monad, inst_env, inst_error) =
                (inst_monad.clone(), inst_env.clone(), inst_error.clone());
            d2.bind(get_env.clone(), move |env| {
                let env = LeanEnvironment::from_obj(env);
                if !(also_cases_on
                    && lean_calls::lean::aux_recursor::is_cases_on_recursor(env, decl_name.clone()))
                {
                    return d3.pure(none());
                }
                let ind_name = name_get_prefix(&decl_name);
                let get_info = lean_calls::lean::monad_env::get_const_info::<Obj>(
                    inst_monad.clone(),
                    inst_env.clone(),
                    inst_error.clone(),
                    ind_name,
                );
                let (d4, decl_name, us, args) = (d3.clone(), decl_name.clone(), us.clone(), args.clone());
                let (inst_monad, inst_env, inst_error) =
                    (inst_monad.clone(), inst_env.clone(), inst_error.clone());
                d3.bind(get_info, move |ci| {
                    let ci = ConstantInfo::from_obj(ci);
                    let ConstantInfoView::InductInfo { val: info } = ci.view() else {
                        return d4.pure(none());
                    };
                    let info = info.clone();
                    let np = small(info.num_params());
                    let ni = small(info.num_indices());
                    let ctors: Vec<lean_types::init::prelude::Name> = info.ctors().iter().cloned().collect();
                    let nc = ctors.len();
                    if args.len() < np + 1 + ni + 1 + nc {
                        return d4.pure(none());
                    }
                    let params = slice(&args, 0, np);
                    let motive = args.get(np).cloned().unwrap_or_else(default_expr);
                    let discrs = slice(&args, np + 1, np + 1 + ni + 1);
                    let discr_infos =
                        LArray::replicate(ni + 1, DiscrInfo::mk(lean_types::Option::none()));
                    let alts = slice(&args, np + 1 + ni + 1, np + 1 + ni + 1 + nc);
                    let remaining = slice(&args, np + 1 + ni + 1 + nc, args.len());
                    let u_elim_pos = if info.to_constant_val().level_params().len() == us.len() {
                        lean_types::Option::none()
                    } else {
                        lean_types::Option::some(Nat::small(0))
                    };
                    // `info.ctors.toArray.mapM fun ctor => …`, in order.
                    let step: Rc<dyn Fn(&Rc<Dict>, Obj, &lean_types::init::prelude::Name) -> Obj> = {
                        let (inst_monad, inst_env, inst_error) =
                            (inst_monad.clone(), inst_env.clone(), inst_error.clone());
                        Rc::new(move |d: &Rc<Dict>, acc: Obj, ctor: &lean_types::init::prelude::Name| {
                            let get = lean_calls::lean::monad_env::get_const_info::<Obj>(
                                inst_monad.clone(),
                                inst_env.clone(),
                                inst_error.clone(),
                                ctor.clone(),
                            );
                            let d2 = d.clone();
                            d.bind(get, move |ci| {
                                let mut acc: Vec<AltParamInfo> = vec_of_array(&LArray::from_obj(acc.clone()));
                                let ci = ConstantInfo::from_obj(ci);
                                let alt = match ci.view() {
                                    ConstantInfoView::CtorInfo { val } => AltParamInfo::mk(
                                        val.num_fields().clone(),
                                        Nat::small(0),
                                        false,
                                    ),
                                    _ => {
                                        // `panic! "expected constructor"`, then `pure default`.
                                        let inst: lean_types::init::prelude::Inhabited<Obj> =
                                            Value::from_obj(Obj::boxed(0));
                                        let _: Obj = lean_calls::init::util::panic_with_pos_with_decl(
                                            &inst,
                                            &lean_obj::LString::new("Lean.Meta.Match.MatcherApp.Basic"),
                                            &lean_obj::LString::new("Lean.Meta.matchMatcherApp?"),
                                            Nat::small(62),
                                            Nat::small(53),
                                            &lean_obj::LString::new("expected constructor"),
                                        );
                                        AltParamInfo::mk(Nat::small(0), Nat::small(0), false)
                                    }
                                };
                                acc.push(alt);
                                d2.pure(LArray::from_vec(acc).into_obj())
                            })
                        })
                    };
                    let (decl_name, us) = (decl_name.clone(), us.clone());
                    let d5 = d4.clone();
                    let folded = d4.fold(Rc::new(ctors), 0, LArray::<AltParamInfo>::new().into_obj(), step);
                    d4.bind(folded, move |alt_infos| {
                        let mi = MatcherInfo::mk(
                            Nat::small(params.len()),
                            Nat::small(discrs.len()),
                            LArray::from_obj(alt_infos),
                            u_elim_pos.clone(),
                            discr_infos.clone(),
                            overlaps_empty(),
                        );
                        d5.pure(
                            lean_types::Option::some(MatcherApp::mk(
                                mi,
                                decl_name.clone(),
                                LArray::from_vec(us.clone()),
                                params.clone(),
                                motive.clone(),
                                discrs.clone(),
                                alts.clone(),
                                remaining.clone(),
                            ))
                            .into_obj(),
                        )
                    })
                })
            })
        })
    }
}
