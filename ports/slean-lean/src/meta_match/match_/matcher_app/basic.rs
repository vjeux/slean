//! `Lean.Meta.Match.MatcherApp.Basic` (`Lean/Meta/Match/MatcherApp/Basic.lean`): matcher
//! applications destructured into `MatcherApp`. `matchMatcherApp?` is monad-generic and stays
//! compiled; [`match_matcher_app_q`] is its `MetaM` instance for the ports.

use crate::meta::basic::{MetaM, MetaOps};
use crate::meta_match::match_::matcher_info::{
    arity, get_matcher_info_core_q, num_alts, overlaps_empty,
};
use crate::meta_match::util::*;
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

fn slice(args: &[Expr], a: usize, b: usize) -> LArray<Expr> {
    let a = a.min(args.len());
    let b = b.min(args.len()).max(a);
    larray(&args[a..b])
}

/// `matchMatcherApp? e alsoCasesOn` at `MetaM`, its result a Lean `Option` (the shape of the
/// compiled `MetaM` specializations that Rust callers used before).
pub fn match_matcher_app_q_opt(
    m: &mut MetaM<'_>,
    e: Expr,
    also_cases_on: bool,
) -> R<lean_types::Option<MatcherApp>> {
    Ok(lean_types::Option::from_option(match_matcher_app_q(
        m,
        &e,
        also_cases_on,
    )?))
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
        if arity(&info) > args.len() {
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
    if also_cases_on && crate::core::aux_recursor::is_cases_on_recursor(m.env(), decl_name.clone())
    {
        let ind_name = name_get_prefix(decl_name);
        let ind_info = crate::core::rt::monad_env::get_const_info(m, (&ind_name).clone())?;
        let ConstantInfoView::InductInfo { val: info } = ind_info.view() else {
            return Ok(None);
        };
        let info = info.clone();
        let args = get_app_args(e);
        let np = small(info.num_params());
        let ni = small(info.num_indices());
        let ctors: Vec<_> = info.ctors().iter().cloned().collect();
        let nc = ctors.len();
        if args.len() < np.saturating_add(ni).saturating_add(nc + 2) {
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
            let ctor_info = crate::core::rt::monad_env::get_const_info(m, (ctor).clone())?;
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
    crate::meta_match::match_::matcher_info::alt_num_params(ma.to_matcher_info())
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

    #[lean_obj::lean_export("Lean.Meta.MatcherApp.altNumParams")]
    pub fn alt_num_params(ma: MatcherApp) -> LArray<Nat> {
        crate::meta_match::match_::matcher_info::exports::alt_num_params(
            ma.to_matcher_info().clone(),
        )
    }

    #[lean_obj::lean_export("Lean.Meta.MatcherApp.toExpr")]
    pub fn to_expr(ma: MatcherApp) -> Expr {
        super::to_expr(&ma)
    }
}

/// `matchMatcherApp? e alsoCasesOn` (monad-generic, over the caller's `Monad`, `MonadEnv` and
/// `MonadError` dictionaries).
pub mod generic {
    use super::*;
    use crate::data::monad::Dict;
    use lean_obj::{Obj, Value};
    use lean_types::init::prelude::Monad;
    use lean_types::init::prelude::Name;
    use lean_types::lean::declaration::ConstantInfo;
    use lean_types::lean::environment::{LeanEnvironment, MonadEnv, MonadEnvApi};
    use lean_types::lean::exception::MonadError;
    use lean_types::lean::level::Level;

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
        if arity(&info) > args.len() {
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

    #[lean_obj::lean_export("Lean.Meta.matchMatcherApp?", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5), red_arg_boxed)]
    pub fn match_matcher_app_q(
        inst_monad: Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_error: MonadError<Obj>,
        e: Expr,
        also_cases_on: bool,
    ) -> Obj {
        let d = Dict::new(&inst_monad);
        if !is_app(&e) {
            return d.pure(none());
        }
        let ExprView::Const { decl_name, us } = get_app_fn(&e).view() else {
            return d.pure(none());
        };
        let us: Vec<Level> = us.iter().cloned().collect();
        let caps = vec![
            d.inst(),
            inst_env.as_obj().clone(),
            inst_error.into_obj(),
            e.clone().into_obj(),
            decl_name.clone().into_obj(),
            LArray::from_vec(us).into_obj(),
        ];
        // `if let some info ← getMatcherInfo? declName then …`
        let info = crate::meta_match::match_::matcher_info::generic::get_matcher_info_q(
            inst_monad,
            inst_env,
            decl_name.clone(),
        );
        d.bind_with(info, caps, move |c, info| {
            after_matcher_info(c, info, also_cases_on)
        })
    }

    /// The continuations' captures: `[Monad, MonadEnv, MonadError, e, declName, us]`, then the
    /// application's arguments.
    fn caps_decl_name(c: &[Obj]) -> &Name {
        Name::cast_ref(&c[4])
    }
    fn caps_us(c: &[Obj]) -> Vec<Level> {
        LArray::<Level>::cast_ref(&c[5]).iter().cloned().collect()
    }

    fn after_matcher_info(c: &[Obj], info: Obj, also_cases_on: bool) -> Obj {
        let d = Dict::of(&c[0]);
        let args = get_app_args(Expr::cast_ref(&c[3]));
        let decl_name = caps_decl_name(c);
        if let Some(info) = lean_types::Option::<MatcherInfo>::cast_ref(&info)
            .get()
            .cloned()
        {
            let r = of_matcher(decl_name, &caps_us(c), info, &args);
            return d.pure(lean_types::Option::from_option(r).into_obj());
        }
        // `if alsoCasesOn && isCasesOnRecursor (← getEnv) declName then …`
        let get_env = MonadEnv::<Obj>::cast_ref(&c[1]).get_env().clone();
        let mut caps = c.to_vec();
        caps.push(LArray::from_vec(args).into_obj());
        d.bind_with(get_env, caps, move |c, env| {
            after_cases_on_check(c, env, also_cases_on)
        })
    }

    fn after_cases_on_check(c: &[Obj], env: Obj, also_cases_on: bool) -> Obj {
        let d = Dict::of(&c[0]);
        let env = LeanEnvironment::from_obj(env);
        let decl_name = caps_decl_name(c);
        if !(also_cases_on
            && crate::core::aux_recursor::is_cases_on_recursor(env, decl_name.clone()))
        {
            return d.pure(none());
        }
        let get_info = crate::env::monad_env::get_const_info(
            Value::from_obj(c[0].clone()),
            Value::from_obj(c[1].clone()),
            Value::from_obj(c[2].clone()),
            name_get_prefix(decl_name),
        );
        d.bind_with(get_info, c.to_vec(), after_ind_info)
    }

    fn after_ind_info(c: &mut [Obj], ci: Obj) -> Obj {
        let d = Dict::of(&c[0]);
        let ci = ConstantInfo::from_obj(ci);
        let ConstantInfoView::InductInfo { val: info } = ci.view() else {
            return d.pure(none());
        };
        let args: Vec<Expr> = LArray::<Expr>::cast_ref(&c[6]).iter().cloned().collect();
        let us = caps_us(c);
        let np = small(info.num_params());
        let ni = small(info.num_indices());
        let ctors: Vec<Obj> = info.ctors().iter().map(|n| n.clone().into_obj()).collect();
        let nc = ctors.len();
        if args.len() < np.saturating_add(ni).saturating_add(nc + 2) {
            return d.pure(none());
        }
        let params = slice(&args, 0, np);
        let motive = args.get(np).cloned().unwrap_or_else(default_expr);
        let discrs = slice(&args, np + 1, np + 1 + ni + 1);
        let discr_infos = LArray::replicate(ni + 1, DiscrInfo::mk(lean_types::Option::none()));
        let alts = slice(&args, np + 1 + ni + 1, np + 1 + ni + 1 + nc);
        let remaining = slice(&args, np + 1 + ni + 1 + nc, args.len());
        let u_elim_pos: lean_types::Option<Nat> =
            if info.to_constant_val().level_params().len() == us.len() {
                lean_types::Option::none()
            } else {
                lean_types::Option::some(Nat::small(0))
            };
        // `info.ctors.toArray.mapM fun ctor => …`, in order.
        let of_ctor =
            lean_obj::closure::Closure::from_fn_with(c[..3].to_vec(), 1, |c, mut args| {
                ctor_alt_info(c, args[0].take())
            });
        let folded = slean_init::core_data::init::data::array::basic::array_map_m_unsafe(
            Value::from_obj(c[0].clone()),
            of_ctor.into_obj(),
            LArray::from_vec(ctors),
        );
        let caps = vec![
            c[0].clone(),
            c[4].clone(),
            c[5].clone(),
            params.into_obj(),
            motive.into_obj(),
            discrs.into_obj(),
            alts.into_obj(),
            remaining.into_obj(),
            u_elim_pos.into_obj(),
            discr_infos.into_obj(),
        ];
        d.bind_with(folded, caps, |c, alt_infos| {
            let params = LArray::<Expr>::cast_ref(&c[3]).clone();
            let discrs = LArray::<Expr>::cast_ref(&c[5]).clone();
            let mi = MatcherInfo::mk(
                Nat::small(params.len()),
                Nat::small(discrs.len()),
                LArray::from_obj(alt_infos),
                Value::from_obj(c[8].take()),
                Value::from_obj(c[9].take()),
                overlaps_empty(),
            );
            Dict::of(&c[0]).pure(
                lean_types::Option::some(MatcherApp::mk(
                    mi,
                    Name::cast_ref(&c[1]).clone(),
                    LArray::<Level>::cast_ref(&c[2]).clone(),
                    params,
                    Expr::cast_ref(&c[4]).clone(),
                    discrs,
                    LArray::<Expr>::cast_ref(&c[6]).clone(),
                    LArray::<Expr>::cast_ref(&c[7]).clone(),
                ))
                .into_obj(),
            )
        })
    }

    /// `fun ctor => do let .ctorInfo info ← getConstInfo ctor | panic! …; return { numFields … }`,
    /// appended to the accumulator (captures `[MonadEnv, MonadError]`).
    fn ctor_alt_info(c: &mut [Obj], ctor: Obj) -> Obj {
        let get = crate::env::monad_env::get_const_info(
            Value::from_obj(c[0].clone()),
            Value::from_obj(c[1].take()),
            Value::from_obj(c[2].take()),
            Name::from_obj(ctor),
        );
        Dict::of(&c[0]).bind_with(get, vec![c[0].clone()], |c, ci| {
            let ci = ConstantInfo::from_obj(ci);
            let alt = match ci.view() {
                ConstantInfoView::CtorInfo { val } => {
                    AltParamInfo::mk(val.num_fields().clone(), Nat::small(0), false)
                }
                _ => {
                    // `panic! "expected constructor"`, then `pure default`.
                    let inst: lean_types::init::prelude::Inhabited<Obj> =
                        Value::from_obj(Obj::boxed(0));
                    let _: Obj = slean_init::system::init::util::panic_with_pos_with_decl(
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
            Dict::of(&c[0]).pure(alt.into_obj())
        })
    }
}
