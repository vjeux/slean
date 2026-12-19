//! Port of Lean v4.36.0's `src/Lean/Meta/Coe.lean` (Copyright Microsoft Corporation, Apache 2.0)
//! on SAFETY.md's safe API: the coercion entry points elaboration calls (`coerce?`,
//! `coerceSimple?`, `coerceToFunction?`, `coerceToSort?`, `coerceMonadLift?` and their helpers).
//! `expandCoe`, which records module uses through the monad-generic
//! `recordExtraModUseFromDecl`, and the `coe_decl` attribute stay compiled.

#![forbid(unsafe_code)]

use crate::core::rt::message::{MessageData, indent_expr};
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{LOption, MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, LString};
use lean_types::lean::data::l_option::LOption as LeanLOption;

type R<T> = MetaResult<T>;

crate::static_name! {
    N_COE_COE = "Coe.coe";
    N_COE_T = "CoeT";
    N_COE_T_COE = "CoeT.coe";
    N_COE_FUN = "CoeFun";
    N_COE_FUN_COE = "CoeFun.coe";
    N_COE_SORT = "CoeSort";
    N_COE_SORT_COE = "CoeSort.coe";
    N_COE_M = "Lean.Internal.coeM";
    N_MONAD_LIFT_T = "MonadLiftT";
    N_LIFT_M = "liftM";
    N_LIFT_COE_M = "Lean.Internal.liftCoeM";
    N_A = "a";
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

fn levels(us: &[Level]) -> List<Level> {
    us.iter()
        .rev()
        .fold(List::nil(), |l, u| List::cons(u.clone(), l))
}

fn mk_const(n: &Name, us: &[Level]) -> Expr {
    Expr::r#const(n.clone(), levels(us))
}

/// `expandCoe e` (compiled).
fn expand_coe(m: &mut MetaM<'_>, e: Expr) -> R<(Expr, List<Name>)> {
    expand_coe_ported(m, e)
}

/// `recProjTarget e nm`: through projection functions (`(f a b c).fst.snd` gives `f`).
fn rec_proj_target(m: &mut MetaM<'_>, e: &Expr, nm: Name) -> R<Name> {
    use lean_types::lean::proj_fns::ProjectionFunctionInfoApi as _;
    let Some(info) = crate::core::proj_fns::get_projection_fn_info_q(m.env(), nm.clone())
        .get()
        .cloned()
    else {
        return Ok(nm);
    };
    let n = info
        .num_params()
        .to_u64()
        .map_or(usize::MAX, |n| n as usize);
    let args = e.get_app_args();
    let target = args
        .get(n)
        .cloned()
        .unwrap_or_else(|| Expr::sort(Level::zero()));
    match target.get_app_fn().view() {
        ExprView::Const { decl_name, .. } => {
            let d = decl_name.clone();
            rec_proj_target(m, &target, d)
        }
        _ => Ok(nm),
    }
}

/// `expandCoe e`, ported: coercion declarations unfolded (at reducible-and-instances
/// transparency), each one's projection target recorded as an extra module use, and the
/// instance of every `Coe.coe` unfolded collected (most recent first).
pub fn expand_coe_ported(m: &mut MetaM<'_>, e: Expr) -> R<(Expr, List<Name>)> {
    let mut names: Vec<Name> = Vec::new();
    let r = m.with_transparency(crate::meta::basic::TransparencyMode::Instances, |m| {
        let mut pre = |m: &mut MetaM<'_>, e: &Expr| -> MetaResult<crate::meta::transform::Step> {
            if let ExprView::Const { decl_name, .. } = e.get_app_fn().view() {
                let decl_name = decl_name.clone();
                if is_coe_decl(m.env(), decl_name.clone()) {
                    let target = rec_proj_target(m, e, decl_name.clone())?;
                    crate::env::extra_mod_uses::record_extra_mod_use_from_decl(m, &target, false)?;
                    if let Some(e2) = crate::meta::whnf::unfold_definition_q(m, e, false)? {
                        if decl_name == *N_COE_COE.get() {
                            if let Some(inst) = e.get_app_args().get(2) {
                                if let ExprView::Const {
                                    decl_name: inst_name,
                                    ..
                                } = inst.get_app_fn().view()
                                {
                                    names.insert(0, inst_name.clone());
                                }
                            }
                        }
                        return Ok(crate::meta::transform::Step::Visit(
                            crate::data::vocab::expr2::head_beta(e2),
                        ));
                    }
                }
            }
            Ok(crate::meta::transform::Step::Continue(None))
        };
        crate::meta::transform::transform(
            m,
            &e,
            &mut pre,
            &mut crate::meta::transform::meta_done,
            false,
            false,
        )
    })?;
    Ok((r, List::from_vec(names)))
}

/// `throwError msg`.
fn throw<T>(m: &mut MetaM<'_>, msg: MessageData) -> R<T> {
    crate::meta::imports::throw_error_meta(m, msg)
}

/// `coerceSimpleRecordingNames? expr expectedType`.
pub fn coerce_simple_recording_names_q(
    m: &mut MetaM<'_>,
    expr: &Expr,
    expected_type: &Expr,
) -> R<LOption<(Expr, List<Name>)>> {
    let e_type = m.infer_type(expr.clone())?;
    let u = crate::meta::infer_type::get_level(m, &e_type)?;
    let v = crate::meta::infer_type::get_level(m, expected_type)?;
    let coe_t_inst_type = app_n(
        mk_const(N_COE_T.get(), &[u.clone(), v.clone()]),
        &[e_type.clone(), expr.clone(), expected_type.clone()],
    );
    match crate::meta::synth_instance::try_synth_instance(m, coe_t_inst_type, None)? {
        LOption::Some(inst) => {
            let result = expand_coe(
                m,
                app_n(
                    mk_const(N_COE_T_COE.get(), &[u, v]),
                    &[e_type, expr.clone(), expected_type.clone(), inst],
                ),
            )?;
            let ty = m.infer_type(result.0.clone())?;
            if !m.is_def_eq(ty, expected_type.clone())? {
                let msg = m!(
                    "Could not coerce",
                    indent_expr(expr),
                    "\nto",
                    indent_expr(expected_type),
                    "\ncoerced expression has wrong type:",
                    indent_expr(&result.0)
                );
                return throw(m, msg);
            }
            Ok(LOption::Some(result))
        }
        LOption::Undef => Ok(LOption::Undef),
        LOption::None => Ok(LOption::None),
    }
}

/// `coerceSimple? expr expectedType`.
pub fn coerce_simple_q(m: &mut MetaM<'_>, expr: &Expr, expected_type: &Expr) -> R<LOption<Expr>> {
    Ok(
        match coerce_simple_recording_names_q(m, expr, expected_type)? {
            LOption::Some((r, _)) => LOption::Some(r),
            LOption::None => LOption::None,
            LOption::Undef => LOption::Undef,
        },
    )
}

/// `coerceToFunction? expr`.
pub fn coerce_to_function_q(m: &mut MetaM<'_>, expr: &Expr) -> R<Option<Expr>> {
    let alpha = m.infer_type(expr.clone())?;
    let u = crate::meta::infer_type::get_level(m, &alpha)?;
    let v = m.mk_fresh_level_mvar()?;
    let arrow =
        crate::env::core_m_ops::mk_arrow(m.core_mut(), alpha.clone(), Expr::sort(v.clone()))?;
    let gamma = crate::meta::imports::mk_fresh_expr_mvar(
        m,
        Some(arrow),
        MetavarKind::Natural,
        Name::anonymous(),
    )?;
    let LOption::Some(inst) = crate::meta::synth_instance::try_synth_instance(
        m,
        app_n(
            mk_const(N_COE_FUN.get(), &[u.clone(), v.clone()]),
            &[alpha.clone(), gamma.clone()],
        ),
        None,
    )?
    else {
        return Ok(None);
    };
    let (expanded, _) = expand_coe(
        m,
        app_n(
            mk_const(N_COE_FUN_COE.get(), &[u, v]),
            &[alpha, gamma, inst.clone(), expr.clone()],
        ),
    )?;
    let ty = m.infer_type(expanded.clone())?;
    let ty = m.whnf(ty)?;
    if !ty.is_forall() {
        let msg = m!(
            "Failed to coerce",
            indent_expr(expr),
            "\nto a function: After applying `CoeFun.coe`, result is still not a function",
            indent_expr(&expanded)
        );
        let hint = crate::data::vocab::message::message_hint_prime(m!(
            "This is often due to incorrect `CoeFun` instances; the synthesized instance was",
            indent_expr(&inst)
        ));
        return throw(m, m!(msg, hint));
    }
    Ok(Some(expanded))
}

/// `coerceToSort? expr`.
pub fn coerce_to_sort_q(m: &mut MetaM<'_>, expr: &Expr) -> R<Option<Expr>> {
    let alpha = m.infer_type(expr.clone())?;
    let u = crate::meta::infer_type::get_level(m, &alpha)?;
    let v = m.mk_fresh_level_mvar()?;
    let beta = crate::meta::imports::mk_fresh_expr_mvar(
        m,
        Some(Expr::sort(v.clone())),
        MetavarKind::Natural,
        Name::anonymous(),
    )?;
    let LOption::Some(inst) = crate::meta::synth_instance::try_synth_instance(
        m,
        app_n(
            mk_const(N_COE_SORT.get(), &[u.clone(), v.clone()]),
            &[alpha.clone(), beta.clone()],
        ),
        None,
    )?
    else {
        return Ok(None);
    };
    let (expanded, _) = expand_coe(
        m,
        app_n(
            mk_const(N_COE_SORT_COE.get(), &[u, v]),
            &[alpha, beta, inst.clone(), expr.clone()],
        ),
    )?;
    let ty = m.infer_type(expanded.clone())?;
    let ty = m.whnf(ty)?;
    if !matches!(ty.view(), ExprView::Sort { .. }) {
        let msg = m!(
            "Failed to coerce",
            indent_expr(expr),
            "\nto a type: After applying `CoeSort.coe`, result is still not a type",
            indent_expr(&expanded)
        );
        let hint = crate::data::vocab::message::message_hint_prime(m!(
            "This is often due to incorrect `CoeSort` instances; the synthesized instance was",
            indent_expr(&inst)
        ));
        return throw(m, m!(msg, hint));
    }
    Ok(Some(expanded))
}

/// `isTypeApp? type`.
pub fn is_type_app_q(m: &mut MetaM<'_>, ty: &Expr) -> R<Option<(Expr, Expr)>> {
    let ty = m.with_reducible(|m| m.whnf(ty.clone()))?;
    match ty.view() {
        ExprView::App { r#fn, arg } => {
            let f = m.instantiate_mvars(r#fn.clone());
            let a = m.instantiate_mvars(arg.clone());
            Ok(Some((f, a)))
        }
        _ => Ok(None),
    }
}

/// `isMonadApp type`.
pub fn is_monad_app(m: &mut MetaM<'_>, ty: &Expr) -> R<bool> {
    let Some((mo, _)) = is_type_app_q(m, ty)? else {
        return Ok(false);
    };
    Ok(crate::meta::app_builder::exports::is_monad_q(m, mo)?
        .get()
        .is_some())
}

/// `try x catch _ => h` in `MetaM` (`Core.tryCatch`: runtime exceptions and interrupts pass).
fn try_catch<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> R<T>,
    h: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    match x(m) {
        Err(ex) if crate::meta::meta_basic::caught(&ex) => h(m),
        r => r,
    }
}

/// `coerceMonadLift? e expectedType`.
pub fn coerce_monad_lift_q(m: &mut MetaM<'_>, e: &Expr, expected_type: &Expr) -> R<Option<Expr>> {
    let expected_type = m.instantiate_mvars(expected_type.clone());
    let e_type = m.infer_type(e.clone())?;
    let e_type = m.instantiate_mvars(e_type);
    let Some((n, beta)) = is_type_app_q(m, &expected_type)? else {
        return Ok(None);
    };
    let Some((mo, alpha)) = is_type_app_q(m, &e_type)? else {
        return Ok(None);
    };
    let saved = m.save_state()?;
    if m.is_def_eq(mo.clone(), n.clone())? {
        let Some(monad_inst) = crate::meta::app_builder::exports::is_monad_q(m, n.clone())?
            .get()
            .cloned()
        else {
            m.restore(&saved)?;
            return Ok(None);
        };
        return try_catch(
            m,
            |m| {
                let args = LArray::from_vec(vec![
                    lean_types::Option::some(mo.clone()),
                    lean_types::Option::some(alpha.clone()),
                    lean_types::Option::some(beta.clone()),
                    lean_types::Option::none(),
                    lean_types::Option::some(monad_inst.clone()),
                    lean_types::Option::some(e.clone()),
                ]);
                let app = crate::meta::app_builder::exports::mk_app_opt_m(
                    m,
                    N_COE_M.get().clone(),
                    args,
                )?;
                let (result, _) = expand_coe(m, app)?;
                Ok(Some(result))
            },
            |m| {
                m.restore(&saved)?;
                Ok(None)
            },
        );
    }
    let auto_lift = {
        use lean_types::lean::data::options::OptionApi as _;
        let opt = crate::lean_globals::lean::meta::coe::AUTO_LIFT.get();
        let opts = m.options().clone();
        crate::data::data::options::get_bool(&opts, opt.name(), opt.def_value().get())
    };
    if !auto_lift {
        return Ok(None);
    }
    try_catch(
        m,
        |m| {
            let sorts = |m: &mut MetaM<'_>, x: &Expr| -> R<Option<(Level, Level)>> {
                let t = m.infer_type(x.clone())?;
                let t = m.whnf(t)?;
                if let ExprView::ForallE {
                    binder_type, body, ..
                } = t.view()
                {
                    if let (ExprView::Sort { u: a }, ExprView::Sort { u: b }) =
                        (binder_type.view(), body.view())
                    {
                        return Ok(Some((a.clone(), b.clone())));
                    }
                }
                Ok(None)
            };
            let Some((um1, um2)) = sorts(m, &mo)? else {
                return Ok(None);
            };
            let Some((un1, un2)) = sorts(m, &n)? else {
                return Ok(None);
            };
            let u = crate::meta::dec_level::exports::dec_level(m, um1)?;
            let du = crate::meta::dec_level::exports::dec_level(m, un1)?;
            if !crate::meta::meta_basic::exports::is_level_def_eq(m, u.clone(), du)? {
                return Ok(None);
            }
            let v = crate::meta::dec_level::exports::dec_level(m, um2)?;
            let w = crate::meta::dec_level::exports::dec_level(m, un2)?;
            let monad_lift_type = app_n(
                mk_const(N_MONAD_LIFT_T.get(), &[u, v, w]),
                &[mo.clone(), n.clone()],
            );
            let LOption::Some(monad_lift_val) =
                crate::meta::synth_instance::try_synth_instance(m, monad_lift_type, None)?
            else {
                return Ok(None);
            };
            let u1 = crate::meta::dec_level::exports::get_dec_level(m, alpha.clone())?;
            let u2 = crate::meta::dec_level::exports::get_dec_level(m, e_type.clone())?;
            let u3 = crate::meta::dec_level::exports::get_dec_level(m, expected_type.clone())?;
            let e_new = app_n(
                mk_const(N_LIFT_M.get(), &[u1.clone(), u2.clone(), u3.clone()]),
                &[
                    mo.clone(),
                    n.clone(),
                    monad_lift_val.clone(),
                    alpha.clone(),
                    e.clone(),
                ],
            );
            let e_new_type = m.infer_type(e_new.clone())?;
            if m.is_def_eq(expected_type.clone(), e_new_type)? {
                return Ok(Some(e_new));
            }
            let Some(monad_inst) = crate::meta::app_builder::exports::is_monad_q(m, n.clone())?
                .get()
                .cloned()
            else {
                return Ok(None);
            };
            let u = crate::meta::infer_type::get_level(m, &alpha)?;
            let v = crate::meta::infer_type::get_level(m, &beta)?;
            let coe_t_inst_type = Expr::forall_e(
                N_A.get().clone(),
                alpha.clone(),
                app_n(
                    mk_const(N_COE_T.get(), &[u, v]),
                    &[
                        alpha.clone(),
                        Expr::bvar(lean_obj::Nat::small(0)),
                        beta.clone(),
                    ],
                ),
                BinderInfo::Default,
            );
            let LOption::Some(coe_t_inst_val) =
                crate::meta::synth_instance::try_synth_instance(m, coe_t_inst_type, None)?
            else {
                return Ok(None);
            };
            let (e_new, _) = expand_coe(
                m,
                app_n(
                    mk_const(N_LIFT_COE_M.get(), &[u1, u2, u3]),
                    &[
                        mo.clone(),
                        n.clone(),
                        alpha.clone(),
                        beta.clone(),
                        monad_lift_val,
                        coe_t_inst_val,
                        monad_inst,
                        e.clone(),
                    ],
                ),
            )?;
            let e_new_type = m.infer_type(e_new.clone())?;
            if !m.is_def_eq(expected_type.clone(), e_new_type)? {
                return Ok(None);
            }
            Ok(Some(e_new))
        },
        |_| Ok(None),
    )
}

/// `coerceCollectingNames? expr expectedType`.
pub fn coerce_collecting_names_q(
    m: &mut MetaM<'_>,
    expr: &Expr,
    expected_type: &Expr,
) -> R<LOption<(Expr, List<Name>)>> {
    if let Some(lifted) = coerce_monad_lift_q(m, expr, expected_type)? {
        return Ok(LOption::Some((lifted, List::nil())));
    }
    if m.whnf_r(expected_type.clone())?.is_forall() {
        if let Some(f) = coerce_to_function_q(m, expr)? {
            let ty = m.infer_type(f.clone())?;
            if m.is_def_eq(ty, expected_type.clone())? {
                return Ok(LOption::Some((f, List::nil())));
            }
        }
    }
    coerce_simple_recording_names_q(m, expr, expected_type)
}

/// `coerce? expr expectedType`.
pub fn coerce_q(m: &mut MetaM<'_>, expr: &Expr, expected_type: &Expr) -> R<LOption<Expr>> {
    Ok(match coerce_collecting_names_q(m, expr, expected_type)? {
        LOption::Some((r, _)) => LOption::Some(r),
        LOption::None => LOption::None,
        LOption::Undef => LOption::Undef,
    })
}

/// `isCoeDecl env declName`: tagged `@[coe_decl]`.
pub fn is_coe_decl(env: lean_types::lean::environment::LeanEnvironment, decl_name: Name) -> bool {
    crate::env::attributes::has_tag(
        crate::lean_globals::lean::meta::coe::COE_DECL_ATTR.get(),
        env,
        decl_name,
    )
}

/// The compiled entries.
pub mod exports {

    #[lean_obj::lean_export("Lean.Meta.expandCoe", boxed)]
    pub fn expand_coe(m: &mut MetaM<'_>, e: Expr) -> R<lean_types::Prod<Expr, List<Name>>> {
        let (r, names) = super::expand_coe_ported(m, e)?;
        Ok(lean_types::Prod::new(r, names))
    }

    #[lean_obj::lean_export("Lean.Meta.isCoeDecl", boxed)]
    pub fn is_coe_decl(
        env: lean_types::lean::environment::LeanEnvironment,
        decl_name: Name,
    ) -> bool {
        super::is_coe_decl(env, decl_name)
    }
    use super::*;
    use lean_types::Prod;

    fn lopt<T: lean_obj::Value>(o: LOption<T>) -> LeanLOption<T> {
        match o {
            LOption::None => LeanLOption::none(),
            LOption::Undef => LeanLOption::undef(),
            LOption::Some(x) => LeanLOption::some(x),
        }
    }

    fn named(o: LOption<(Expr, List<Name>)>) -> LeanLOption<Prod<Expr, List<Name>>> {
        lopt(match o {
            LOption::Some((e, ns)) => LOption::Some(Prod::new(e, ns)),
            LOption::None => LOption::None,
            LOption::Undef => LOption::Undef,
        })
    }

    #[lean_obj::lean_export("Lean.Meta.coerceSimpleRecordingNames?", boxed)]
    pub fn coerce_simple_recording_names_q(
        m: &mut MetaM<'_>,
        expr: Expr,
        expected_type: Expr,
    ) -> R<LeanLOption<Prod<Expr, List<Name>>>> {
        Ok(named(super::coerce_simple_recording_names_q(
            m,
            &expr,
            &expected_type,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.coerceSimple?", boxed)]
    pub fn coerce_simple_q(
        m: &mut MetaM<'_>,
        expr: Expr,
        expected_type: Expr,
    ) -> R<LeanLOption<Expr>> {
        Ok(lopt(super::coerce_simple_q(m, &expr, &expected_type)?))
    }
    #[lean_obj::lean_export("Lean.Meta.coerceToFunction?", boxed)]
    pub fn coerce_to_function_q(m: &mut MetaM<'_>, expr: Expr) -> R<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(
            super::coerce_to_function_q(m, &expr)?,
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.coerceToSort?", boxed)]
    pub fn coerce_to_sort_q(m: &mut MetaM<'_>, expr: Expr) -> R<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(super::coerce_to_sort_q(
            m, &expr,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.isTypeApp?", boxed)]
    pub fn is_type_app_q(m: &mut MetaM<'_>, ty: Expr) -> R<lean_types::Option<Prod<Expr, Expr>>> {
        Ok(lean_types::Option::from_option(
            super::is_type_app_q(m, &ty)?.map(|(a, b)| Prod::new(a, b)),
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.isMonadApp", boxed)]
    pub fn is_monad_app(m: &mut MetaM<'_>, ty: Expr) -> R<bool> {
        super::is_monad_app(m, &ty)
    }
    #[lean_obj::lean_export("Lean.Meta.coerceMonadLift?", boxed)]
    pub fn coerce_monad_lift_q(
        m: &mut MetaM<'_>,
        e: Expr,
        expected_type: Expr,
    ) -> R<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(super::coerce_monad_lift_q(
            m,
            &e,
            &expected_type,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.coerceCollectingNames?", boxed)]
    pub fn coerce_collecting_names_q(
        m: &mut MetaM<'_>,
        expr: Expr,
        expected_type: Expr,
    ) -> R<LeanLOption<Prod<Expr, List<Name>>>> {
        Ok(named(super::coerce_collecting_names_q(
            m,
            &expr,
            &expected_type,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.coerce?", boxed)]
    pub fn coerce_q(m: &mut MetaM<'_>, expr: Expr, expected_type: Expr) -> R<LeanLOption<Expr>> {
        Ok(lopt(super::coerce_q(m, &expr, &expected_type)?))
    }
}

#[allow(dead_code)]
fn _unused(_: LString) {}
