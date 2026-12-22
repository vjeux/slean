//! Port of Lean v4.36.0's `src/Lean/Elab/Do/Control.lean` (Copyright (c) 2025 Lean FRO LLC,
//! Apache 2.0; authors Leonardo de Moura, Sebastian Graf): the monad-transformer stacks that
//! carry `return`, `break`, `continue` and reassigned `mut` variables through a body that is
//! not tail-resumptive (`try`, `do←` wrappers).

use crate::elab_decl::dm::{self, DoElabM, R, do_fn, msg, name_of, text};
use crate::elab_decl::do_::basic::{
    ExprK, add_term_info_prime, bind_mut_vars_from_tuple_r, get_break_cont, get_continue_cont,
    get_fvar_from_user_name, get_return_cont, infer_type, is_def_eq, mk_fresh_result_type_n,
    mk_fresh_user_name, mk_lambda_fvars, mk_monad_app, mut_var_get_id, mut_var_state_type,
    mut_var_state_value, reassigns_contains, throw_error,
};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanLazy, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::r#do::basic::{
    ContInfo, ContInfoApi, ContextApi, DoElemCont, DoElemContApi, DoElemContKind, MonadInfo,
    MonadInfoApi, MutVar, ReturnCont, ReturnContApi,
};
use lean_types::lean::elab::r#do::control::{
    ControlStack, ControlStackApi, EffectForwarder, EffectForwarderApi,
};
use lean_types::lean::elab::r#do::infer_control_info::{ControlInfo, ControlInfoApi};
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::message::MessageData;
use lean_types::monad::TermM;
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi};

fn c(parts: &[&str], us: Vec<Level>) -> Expr {
    crate::data::vocab::expr::mk_const(name_of(parts), List::from_vec(us))
}

fn uv(mi: &MonadInfo) -> Vec<Level> {
    vec![mi.u().clone(), mi.v().clone()]
}

static UNIT: LeanLazy<Expr> = LeanLazy::new(|| c(&["Unit"], vec![]));

/// `s.description ()`.
fn description(s: &ControlStack) -> MessageData {
    MessageData::from_obj(Closure::cast_ref(s.description()).apply1(Obj::boxed(0)))
}

/// `s.m`.
fn stack_m(m: &mut DoElabM<'_>, s: &ControlStack) -> R<Expr> {
    Ok(Expr::from_obj(dm::run(m, s.m().clone(), vec![])?))
}

/// `s.stM α`.
fn stack_st_m(m: &mut DoElabM<'_>, s: &ControlStack, alpha: Expr) -> R<Expr> {
    Ok(Expr::from_obj(dm::run(
        m,
        s.st_m().clone(),
        vec![alpha.into_obj()],
    )?))
}

/// `s.runInBase e`.
fn stack_run_in_base(m: &mut DoElabM<'_>, s: &ControlStack, e: Expr) -> R<Expr> {
    Ok(Expr::from_obj(dm::run(
        m,
        s.run_in_base().clone(),
        vec![e.into_obj()],
    )?))
}

/// `s.restoreCont dec`.
fn stack_restore_cont(m: &mut DoElabM<'_>, s: &ControlStack, dec: DoElemCont) -> R<DoElemCont> {
    Ok(DoElemCont::from_obj(dm::run(
        m,
        s.restore_cont().clone(),
        vec![dec.into_obj()],
    )?))
}

fn larray<T: Value>(v: Vec<T>) -> LArray<T> {
    v.into_iter().fold(LArray::new(), |a, x| a.push(x))
}

/// `ControlStack.unStM m stMα`: the `α` with `m.stM α` defeq to `stMα`.
#[lean_obj::lean_export("Lean.Elab.Do.ControlStack.unStM", boxed)]
pub fn control_stack_un_st_m(m: &mut DoElabM<'_>, s: ControlStack, st_m_alpha: Expr) -> R<Expr> {
    let alpha = mk_fresh_result_type_n(m, name_of(&["α"]))?;
    let st_m_alpha_p = stack_st_m(m, &s, alpha.clone())?;
    if !is_def_eq(m, st_m_alpha.clone(), st_m_alpha_p.clone())? {
        return throw_error(
            m,
            msg(vec![
                text("Could not take apart "),
                dm::of_expr(&st_m_alpha),
                text(" as a `"),
                dm::of_expr(&st_m_alpha_p),
                text("`. This is a bug in the `do` elaborator."),
            ]),
        );
    }
    Ok(alpha)
}

/// `ControlStack.base mi`: the base monad itself.
#[lean_obj::lean_export("Lean.Elab.Do.ControlStack.base")]
pub fn control_stack_base(mi: MonadInfo) -> ControlStack {
    let description = Closure::from_fn(1, |_| text("base").into_obj());
    let mm = mi.m().clone();
    let m_ = do_fn(0, move |_, _| Ok(mm.clone().into_obj()));
    let st_m = do_fn(1, |_, args| Ok(args[0].clone()));
    let run_in_base = do_fn(1, |_, args| Ok(args[0].clone()));
    let restore_cont = do_fn(1, |_, args| Ok(args[0].clone()));
    ControlStack::mk(
        description.into_obj(),
        m_.into_obj(),
        st_m.into_obj(),
        run_in_base.into_obj(),
        restore_cont.into_obj(),
    )
}

/// `ControlStack.stateT baseMonadInfo muts σ base`: the reassigned `muts` as a state tuple.
#[lean_obj::lean_export("Lean.Elab.Do.ControlStack.stateT")]
pub fn control_stack_state_t(
    base_monad_info: MonadInfo,
    muts: LArray<MutVar>,
    sigma: Expr,
    base: ControlStack,
) -> ControlStack {
    // version-diff 4.34..4.35 (V4_35): v4.35 adds the experimental `erased` mutable variables; other
    // mutable variables elaborate the same (DIFFERENCES.md).
    let (b, s) = (base.clone(), sigma.clone());
    let description = Closure::from_fn_local(1, move |_| {
        msg(vec![
            text("StateT "),
            dm::of_expr(&s),
            text(" over "),
            description(&b),
        ])
        .into_obj()
    });
    let (mi, ms, b) = (base_monad_info.clone(), muts.clone(), base.clone());
    let m_ = do_fn(0, move |m, _| {
        let sig = control_stack_state_t_get_sigma(m, mi.clone(), ms.clone())?;
        let bm = stack_m(m, &b)?;
        Ok(crate::data::vocab::expr::mk_app2(c(&["StateT"], uv(&mi)), sig, bm).into_obj())
    });
    let (mi, ms, b) = (base_monad_info.clone(), muts.clone(), base.clone());
    let st_m = do_fn(1, move |m, args| {
        let a =
            control_stack_state_t_st_m(m, mi.clone(), ms.clone(), Expr::from_obj(args[0].clone()))?;
        Ok(stack_st_m(m, &b, a)?.into_obj())
    });
    let (mi, ms, b, s) = (base_monad_info.clone(), muts.clone(), base.clone(), sigma);
    let run_in_base = do_fn(1, move |m, args| {
        // `e : StateT σ m α`. Fetch the state tuple `s : σ` and apply it to `e`, `e.run s`.
        let e = Expr::from_obj(args[0].clone());
        let mut mut_exprs = Vec::with_capacity(ms.len());
        for x in ms.iter() {
            let f = get_fvar_from_user_name(m, mut_var_get_id(x))?;
            add_term_info_prime(m, x.ident().clone(), f)?;
            mut_exprs.push(mut_var_state_value(dm::meta(m), x)?);
        }
        let r = crate::meta::prod_n::exports::mk_prod_mk_n(
            dm::meta(m),
            larray(mut_exprs),
            mi.u().clone(),
        )?;
        let (tuple, tuple_ty) = r.view();
        let (tuple, tuple_ty) = (tuple.clone(), tuple_ty.clone());
        if !is_def_eq(m, tuple_ty.clone(), s.clone())? {
            return throw_error(
                m,
                msg(vec![
                    text("State tuple type mismatch: expected "),
                    dm::of_expr(&s),
                    text(", got "),
                    dm::of_expr(&tuple_ty),
                    text(". This is a bug in the `do` elaborator."),
                ]),
            );
        }
        Ok(stack_run_in_base(m, &b, crate::data::vocab::expr::mk_app(e, tuple))?.into_obj())
    });
    let (mi, ms, b) = (base_monad_info, muts, base);
    let restore_cont = do_fn(1, move |m, args| {
        // Wrap `dec` such that the result type is `(dec.resultType × σ)` by unpacking the state
        // tuple before calling `dec.k`.
        let dec = DoElemCont::from_obj(args[0].clone());
        let result_name = mk_fresh_user_name(m, name_of(&["p"]))?;
        let result_type =
            control_stack_state_t_st_m(m, mi.clone(), ms.clone(), dec.result_type().clone())?;
        let names = control_stack_state_t_mut_var_names(ms.clone());
        let (rn, d) = (result_name.clone(), dec.clone());
        let k = do_fn(0, move |m, _| {
            let p = get_fvar_from_user_name(m, rn.clone())?;
            let vars = List::cons(
                d.result_name().clone(),
                List::from_vec(names.iter().cloned().collect()),
            );
            let dk = d.k().clone();
            let k: ExprK = std::rc::Rc::new(move |m: &mut DoElabM<'_>| {
                Ok(Expr::from_obj(dm::run(m, dk.clone(), vec![])?))
            });
            Ok(bind_mut_vars_from_tuple_r(
                m,
                vars,
                crate::elab_decl::do_::basic::fvar_id_bang(&p),
                k,
            )?
            .into_obj())
        });
        let cont = DoElemCont::mk(
            result_name,
            result_type,
            k.into_obj(),
            DoElemContKind::NonDuplicable,
        );
        Ok(stack_restore_cont(m, &b, cont)?.into_obj())
    });
    ControlStack::mk(
        description.into_obj(),
        m_.into_obj(),
        st_m.into_obj(),
        run_in_base.into_obj(),
        restore_cont.into_obj(),
    )
}

/// `ControlStack.stateT.mutVarNames muts`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Control.0.Lean.Elab.Do.ControlStack.stateT.mutVarNames"
)]
pub fn control_stack_state_t_mut_var_names(muts: LArray<MutVar>) -> LArray<Name> {
    larray(muts.iter().map(mut_var_get_id).collect())
}

/// `ControlStack.stateT.getσ baseMonadInfo muts`: the state tuple's type.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Control.0.Lean.Elab.Do.ControlStack.stateT.getσ",
    boxed
)]
pub fn control_stack_state_t_get_sigma(
    m: &mut DoElabM<'_>,
    base_monad_info: MonadInfo,
    muts: LArray<MutVar>,
) -> R<Expr> {
    // version-diff 4.34..4.35 (V4_35): v4.35 adds the experimental `erased` mutable variables; other
    // mutable variables elaborate the same (DIFFERENCES.md).
    let mut tys = Vec::with_capacity(muts.len());
    for mv in muts.iter() {
        tys.push(mut_var_state_type(dm::meta(m), mv)?);
    }
    crate::meta::prod_n::exports::mk_prod_n(dm::meta(m), larray(tys), base_monad_info.u().clone())
}

/// `ControlStack.stateT.stM baseMonadInfo muts α`: `α × σ` (`σ` as the variables' types are now,
/// as dependent matches may have refined them).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Control.0.Lean.Elab.Do.ControlStack.stateT.stM",
    boxed
)]
pub fn control_stack_state_t_st_m(
    m: &mut DoElabM<'_>,
    base_monad_info: MonadInfo,
    muts: LArray<MutVar>,
    alpha: Expr,
) -> R<Expr> {
    let u = base_monad_info.u().clone();
    let sig = control_stack_state_t_get_sigma(m, base_monad_info, muts)?;
    Ok(crate::data::vocab::expr::mk_app2(
        c(&["Prod"], vec![u.clone(), u]),
        alpha,
        sig,
    ))
}

/// `ControlStack.optionT baseMonadInfo optionTWrapper casesOnWrapper getCont base`: a
/// `break` or `continue` layer.
#[lean_obj::lean_export("Lean.Elab.Do.ControlStack.optionT")]
pub fn control_stack_option_t(
    base_monad_info: MonadInfo,
    option_t_wrapper: Name,
    cases_on_wrapper: Name,
    get_cont: Obj,
    base: ControlStack,
) -> ControlStack {
    let b = base.clone();
    let description = Closure::from_fn_local(1, move |_| {
        msg(vec![text("OptionT over "), description(&b)]).into_obj()
    });
    let (mi, w, b) = (base_monad_info.clone(), option_t_wrapper, base.clone());
    let m_ = do_fn(0, move |m, _| {
        let bm = stack_m(m, &b)?;
        Ok(crate::data::vocab::expr::mk_app(
            crate::data::vocab::expr::mk_const(w.clone(), List::from_vec(uv(&mi))),
            bm,
        )
        .into_obj())
    });
    let (mi, b) = (base_monad_info.clone(), base.clone());
    let st_m = do_fn(1, move |m, args| {
        let a = control_stack_option_t_st_m(&mi, Expr::from_obj(args[0].clone()));
        Ok(stack_st_m(m, &b, a)?.into_obj())
    });
    let b = base.clone();
    let run_in_base = do_fn(1, move |m, args| {
        // `e : OptionT m α`. Return `e`, which is defeq to `OptionT.run e`.
        let e = Expr::from_obj(args[0].clone());
        let r = crate::meta::app_builder::exports::mk_app_m(
            dm::meta(m),
            name_of(&["OptionT", "run"]),
            LArray::new().push(e),
        )?;
        Ok(stack_run_in_base(m, &b, r)?.into_obj())
    });
    let (mi, b) = (base_monad_info, base);
    let restore_cont = do_fn(1, move |m, args| {
        let dec = DoElemCont::from_obj(args[0].clone());
        let result_name = mk_fresh_user_name(m, name_of(&["e"]))?;
        let result_type = control_stack_option_t_st_m(&mi, dec.result_type().clone());
        let (rn, d, gc, mi2, cw) = (
            result_name.clone(),
            dec.clone(),
            get_cont.clone(),
            mi.clone(),
            cases_on_wrapper.clone(),
        );
        let k = do_fn(0, move |m, _| {
            let e = get_fvar_from_user_name(m, rn.clone())?;
            let outer_cont = dm::run(m, gc.clone(), vec![])?;
            let r_name = mk_fresh_user_name(m, name_of(&["r"]))?;
            let kexit = dm::with_local_decl_d(m, r_name, UNIT.get().clone(), |m, r| {
                let body = Expr::from_obj(dm::run(m, outer_cont, vec![])?);
                mk_lambda_fvars(m, &LArray::new().push(r), body)
            })?;
            let ksuccess = dm::with_local_decl_d(
                m,
                d.result_name().clone(),
                d.result_type().clone(),
                |m, r| {
                    let body = Expr::from_obj(dm::run(m, d.k().clone(), vec![])?);
                    mk_lambda_fvars(m, &LArray::new().push(r), body)
                },
            )?;
            let gamma = dm::ctx(m).do_block_result_type().clone();
            let beta = mk_monad_app(m, gamma)?;
            Ok(crate::data::vocab::expr::mk_app5(
                crate::data::vocab::expr::mk_const(cw.clone(), List::from_vec(uv(&mi2))),
                d.result_type().clone(),
                beta,
                e,
                kexit,
                ksuccess,
            )
            .into_obj())
        });
        let cont = DoElemCont::mk(
            result_name,
            result_type,
            k.into_obj(),
            DoElemContKind::NonDuplicable,
        );
        Ok(stack_restore_cont(m, &b, cont)?.into_obj())
    });
    ControlStack::mk(
        description.into_obj(),
        m_.into_obj(),
        st_m.into_obj(),
        run_in_base.into_obj(),
        restore_cont.into_obj(),
    )
}

/// `ControlStack.optionT.stM baseMonadInfo α`: `Option α`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Control.0.Lean.Elab.Do.ControlStack.optionT.stM",
    boxed
)]
pub fn control_stack_option_t_st_m(base_monad_info: &MonadInfo, alpha: Expr) -> Expr {
    crate::data::vocab::expr::mk_app(c(&["Option"], vec![base_monad_info.u().clone()]), alpha)
}

/// `ControlStack.exceptT baseMonadInfo exceptTWrapper casesOnWrapper getCont ε base`: an early
/// return layer.
#[lean_obj::lean_export("Lean.Elab.Do.ControlStack.exceptT")]
pub fn control_stack_except_t(
    base_monad_info: MonadInfo,
    except_t_wrapper: Name,
    cases_on_wrapper: Name,
    get_cont: Obj,
    epsilon: Expr,
    base: ControlStack,
) -> ControlStack {
    let (b, eps) = (base.clone(), epsilon.clone());
    let description = Closure::from_fn_local(1, move |_| {
        msg(vec![
            text("ExceptT ("),
            dm::of_expr(&eps),
            text(") over "),
            description(&b),
        ])
        .into_obj()
    });
    let (mi, w, b, eps) = (
        base_monad_info.clone(),
        except_t_wrapper,
        base.clone(),
        epsilon.clone(),
    );
    let m_ = do_fn(0, move |m, _| {
        let bm = stack_m(m, &b)?;
        Ok(crate::data::vocab::expr::mk_app2(
            crate::data::vocab::expr::mk_const(w.clone(), List::from_vec(uv(&mi))),
            eps.clone(),
            bm,
        )
        .into_obj())
    });
    let (mi, b, gc) = (base_monad_info.clone(), base.clone(), get_cont.clone());
    let st_m = do_fn(1, move |m, args| {
        let a = control_stack_except_t_st_m(m, &mi, gc.clone(), Expr::from_obj(args[0].clone()))?;
        Ok(stack_st_m(m, &b, a)?.into_obj())
    });
    let b = base.clone();
    let run_in_base = do_fn(1, move |m, args| {
        // `e : ExceptT ε m α`. Return `e`, which is defeq to `ExceptT.run e`.
        let e = Expr::from_obj(args[0].clone());
        let r = crate::meta::app_builder::exports::mk_app_m(
            dm::meta(m),
            name_of(&["ExceptT", "run"]),
            LArray::new().push(e),
        )?;
        Ok(stack_run_in_base(m, &b, r)?.into_obj())
    });
    let (mi, b) = (base_monad_info, base);
    let restore_cont = do_fn(1, move |m, args| {
        let dec = DoElemCont::from_obj(args[0].clone());
        let result_name = mk_fresh_user_name(m, name_of(&["e"]))?;
        let (rn, d, gc, mi2, cw, eps) = (
            result_name.clone(),
            dec.clone(),
            get_cont.clone(),
            mi.clone(),
            cases_on_wrapper.clone(),
            epsilon.clone(),
        );
        let k = do_fn(0, move |m, _| {
            let e = get_fvar_from_user_name(m, rn.clone())?;
            let outer_cont = ReturnCont::from_obj(dm::run(m, gc.clone(), vec![])?);
            let r_name = mk_fresh_user_name(m, name_of(&["r"]))?;
            let kexit =
                dm::with_local_decl_d(m, r_name, outer_cont.result_type().clone(), |m, r| {
                    let body = Expr::from_obj(dm::run(
                        m,
                        outer_cont.k().clone(),
                        vec![r.clone().into_obj()],
                    )?);
                    mk_lambda_fvars(m, &LArray::new().push(r), body)
                })?;
            let (ksuccess, beta) = dm::with_local_decl_d(
                m,
                d.result_name().clone(),
                d.result_type().clone(),
                |m, r| {
                    let body = Expr::from_obj(dm::run(m, d.k().clone(), vec![])?);
                    let ksuccess = mk_lambda_fvars(m, &LArray::new().push(r), body.clone())?;
                    let beta = infer_type(m, body)?;
                    Ok((ksuccess, beta))
                },
            )?;
            Ok(crate::data::vocab::expr::mk_app6(
                crate::data::vocab::expr::mk_const(cw.clone(), List::from_vec(uv(&mi2))),
                eps.clone(),
                d.result_type().clone(),
                beta,
                e,
                kexit,
                ksuccess,
            )
            .into_obj())
        });
        let result_type =
            control_stack_except_t_st_m(m, &mi, get_cont.clone(), dec.result_type().clone())?;
        let cont = DoElemCont::mk(
            result_name,
            result_type,
            k.into_obj(),
            DoElemContKind::NonDuplicable,
        );
        Ok(stack_restore_cont(m, &b, cont)?.into_obj())
    });
    ControlStack::mk(
        description.into_obj(),
        m_.into_obj(),
        st_m.into_obj(),
        run_in_base.into_obj(),
        restore_cont.into_obj(),
    )
}

/// `ControlStack.exceptT.stM baseMonadInfo getCont α`: `Except ρ α`, `ρ` the early return's
/// current result type.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Control.0.Lean.Elab.Do.ControlStack.exceptT.stM",
    boxed
)]
pub fn control_stack_except_t_st_m(
    m: &mut DoElabM<'_>,
    base_monad_info: &MonadInfo,
    get_cont: Obj,
    alpha: Expr,
) -> R<Expr> {
    let u = base_monad_info.u().clone();
    let rc = ReturnCont::from_obj(dm::run(m, get_cont, vec![])?);
    Ok(crate::data::vocab::expr::mk_app2(
        c(&["Except"], vec![u.clone(), u]),
        rc.result_type().clone(),
        alpha,
    ))
}

/// `ControlStack.earlyReturnT baseMonadInfo ρ m`.
#[lean_obj::lean_export("Lean.Elab.Do.ControlStack.earlyReturnT")]
pub fn control_stack_early_return_t(
    base_monad_info: MonadInfo,
    rho: Expr,
    m: ControlStack,
) -> ControlStack {
    let get_cont = do_fn(0, |m, _| Ok(get_return_cont(m)?.into_obj()));
    control_stack_except_t(
        base_monad_info,
        name_of(&["EarlyReturnT"]),
        name_of(&["EarlyReturn", "runK"]),
        get_cont.into_obj(),
        rho,
        m,
    )
}

/// `ControlStack.breakT baseMonadInfo m`.
#[lean_obj::lean_export("Lean.Elab.Do.ControlStack.breakT")]
pub fn control_stack_break_t(base_monad_info: MonadInfo, m: ControlStack) -> ControlStack {
    let get_cont = do_fn(0, |m, _| match get_break_cont(m)?.get() {
        Some(k) => Ok(k.clone()),
        None => throw_error(m, text("`break` must be nested inside a loop")),
    });
    control_stack_option_t(
        base_monad_info,
        name_of(&["BreakT"]),
        name_of(&["Break", "runK"]),
        get_cont.into_obj(),
        m,
    )
}

/// `ControlStack.continueT baseMonadInfo m`.
#[lean_obj::lean_export("Lean.Elab.Do.ControlStack.continueT")]
pub fn control_stack_continue_t(base_monad_info: MonadInfo, m: ControlStack) -> ControlStack {
    let get_cont = do_fn(0, |m, _| match get_continue_cont(m)?.get() {
        Some(k) => Ok(k.clone()),
        None => throw_error(m, text("`continue` must be nested inside a loop")),
    });
    control_stack_option_t(
        base_monad_info,
        name_of(&["ContinueT"]),
        name_of(&["Continue", "runK"]),
        get_cont.into_obj(),
        m,
    )
}

/// `mkInstMonad mi` (private): an instance metavariable of `Monad mi.m`.
#[lean_obj::lean_export("_private.Lean.Elab.Do.Control.0.Lean.Elab.Do.mkInstMonad", boxed)]
pub fn mk_inst_monad(m: &mut TermM<'_>, mi: MonadInfo) -> R<Expr> {
    let ty = crate::data::vocab::expr::mk_app(c(&["Monad"], uv(&mi)), mi.m().clone());
    crate::elab::term::term_elab_m::mk_inst_mvar(m, ty, LOption::none())
}

/// `synthUsingDefEq msg expected actual` (private).
#[lean_obj::lean_export("_private.Lean.Elab.Do.Control.0.Lean.Elab.Do.synthUsingDefEq", boxed, red_arg(x0, x1, x2, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn synth_using_def_eq(
    m: &mut DoElabM<'_>,
    msg_: lean_obj::LString,
    expected: Expr,
    actual: Expr,
) -> R<()> {
    if !is_def_eq(m, expected.clone(), actual.clone())? {
        return throw_error(
            m,
            msg(vec![
                text("Failed to synthesize "),
                crate::data::vocab::message_format::string_to_message_data_port(msg_),
                text(". "),
                dm::of_expr(&expected),
                text(" is not definitionally equal to "),
                dm::of_expr(&actual),
                text("."),
            ]),
        );
    }
    Ok(())
}

/// `{ (← read).monadInfo with m := (← base.m) }`.
fn lifted_monad_info(m: &mut DoElabM<'_>, base: &ControlStack) -> R<MonadInfo> {
    let mi = dm::ctx(m).monad_info().clone();
    let bm = stack_m(m, base)?;
    Ok(mi.with_m(bm))
}

/// `ControlStack.mkBreak base hasContinue`: the `break` jump into the lifted stack.
#[lean_obj::lean_export("Lean.Elab.Do.ControlStack.mkBreak", boxed)]
pub fn control_stack_mk_break(
    m: &mut DoElabM<'_>,
    base: ControlStack,
    has_continue: bool,
) -> R<Expr> {
    let mi = lifted_monad_info(m, &base)?;
    let inst = mk_inst_monad(dm::term(m), mi.clone())?;
    let alpha = mk_fresh_result_type_n(m, name_of(&["α"]))?;
    // When there's an outer `continue` layer as well, we account for that by applying `stM` of
    // `OptionT` to `α`.
    let alpha = if has_continue {
        crate::data::vocab::expr::mk_app(c(&["Option"], vec![mi.u().clone()]), alpha)
    } else {
        alpha
    };
    let gamma = dm::ctx(m).do_block_result_type().clone();
    let m_gamma = mk_monad_app(m, gamma)?;
    let res = stack_run_in_base(
        m,
        &base,
        crate::data::vocab::expr::mk_app3(
            c(&["BreakT", "break"], uv(&mi)),
            alpha,
            mi.m().clone(),
            inst,
        ),
    )?;
    let ty = infer_type(m, res.clone())?;
    // Now instantiate `α`
    synth_using_def_eq(m, lean_obj::LString::new("break result type"), m_gamma, ty)?;
    Ok(res)
}

/// `ControlStack.mkContinue base`: the `continue` jump into the lifted stack.
#[lean_obj::lean_export("Lean.Elab.Do.ControlStack.mkContinue", boxed)]
pub fn control_stack_mk_continue(m: &mut DoElabM<'_>, base: ControlStack) -> R<Expr> {
    let mi = lifted_monad_info(m, &base)?;
    let inst = mk_inst_monad(dm::term(m), mi.clone())?;
    let alpha = mk_fresh_result_type_n(m, name_of(&["α"]))?;
    let gamma = dm::ctx(m).do_block_result_type().clone();
    let m_gamma = mk_monad_app(m, gamma)?;
    let res = stack_run_in_base(
        m,
        &base,
        crate::data::vocab::expr::mk_app3(
            c(&["ContinueT", "continue"], uv(&mi)),
            alpha,
            mi.m().clone(),
            inst,
        ),
    )?;
    let ty = infer_type(m, res.clone())?;
    synth_using_def_eq(
        m,
        lean_obj::LString::new("continue result type"),
        m_gamma,
        ty,
    )?;
    Ok(res)
}

/// `ControlStack.mkReturn base r`: the early return of `r` into the lifted stack.
#[lean_obj::lean_export("Lean.Elab.Do.ControlStack.mkReturn", boxed)]
pub fn control_stack_mk_return(m: &mut DoElabM<'_>, base: ControlStack, r: Expr) -> R<Expr> {
    let mi = lifted_monad_info(m, &base)?;
    let inst_monad = mk_inst_monad(dm::term(m), mi.clone())?;
    let rho = infer_type(m, r.clone())?;
    let delta = mk_fresh_result_type_n(m, name_of(&["δ"]))?;
    let gamma = dm::ctx(m).do_block_result_type().clone();
    let m_gamma = mk_monad_app(m, gamma)?;
    let m_gamma_p = crate::data::vocab::expr::mk_app(
        mi.m().clone(),
        crate::data::vocab::expr::mk_app2(c(&["Except"], uv(&mi)), rho.clone(), delta.clone()),
    );
    synth_using_def_eq(
        m,
        lean_obj::LString::new("early return result type"),
        m_gamma,
        m_gamma_p,
    )?;
    stack_run_in_base(
        m,
        &base,
        crate::data::vocab::expr::mk_app5(
            c(&["EarlyReturnT", "return"], uv(&mi)),
            rho,
            mi.m().clone(),
            delta,
            inst_monad,
            r,
        ),
    )
}

/// `ControlStack.mkPure base resultName`: `pure resultName` into the lifted stack.
#[lean_obj::lean_export("Lean.Elab.Do.ControlStack.mkPure", boxed)]
pub fn control_stack_mk_pure(
    m: &mut DoElabM<'_>,
    base: ControlStack,
    result_name: Name,
) -> R<Expr> {
    let mi = lifted_monad_info(m, &base)?;
    let inst_monad = mk_inst_monad(dm::term(m), mi.clone())?;
    let inst_pure = crate::data::vocab::expr::mk_app2(
        c(&["Applicative", "toPure"], uv(&mi)),
        mi.m().clone(),
        crate::data::vocab::expr::mk_app2(
            c(&["Monad", "toApplicative"], uv(&mi)),
            mi.m().clone(),
            inst_monad,
        ),
    );
    let r = get_fvar_from_user_name(m, result_name)?;
    let t = infer_type(m, r.clone())?;
    stack_run_in_base(
        m,
        &base,
        crate::data::vocab::expr::mk_app4(
            c(&["Pure", "pure"], uv(&mi)),
            mi.m().clone(),
            inst_pure,
            t,
            r,
        ),
    )
}

/// `EffectForwarder.ofCont info dec`: the transformer stack for a body whose effects `info`
/// summarizes.
#[lean_obj::lean_export("Lean.Elab.Do.EffectForwarder.ofCont", boxed)]
pub fn effect_forwarder_of_cont(
    m: &mut DoElabM<'_>,
    info: &ControlInfo,
    dec: DoElemCont,
) -> R<EffectForwarder> {
    // version-diff 4.34..4.35 (V4_35): v4.35 adds the experimental `erased` mutable variables; other
    // mutable variables elaborate the same (DIFFERENCES.md).
    let mi = dm::ctx(m).monad_info().clone();
    let reassigned: Vec<MutVar> = dm::ctx(m)
        .mut_vars()
        .iter()
        .filter(|mv| reassigns_contains(info, &mut_var_get_id(mv)))
        .cloned()
        .collect();
    let rho = get_return_cont(m)?.result_type().clone();
    let mut tys = Vec::with_capacity(reassigned.len());
    for mv in &reassigned {
        tys.push(mut_var_state_type(dm::meta(m), mv)?);
    }
    let sigma = crate::meta::prod_n::exports::mk_prod_n(dm::meta(m), larray(tys), mi.u().clone())?;
    let need_early_return = info.returns_early();
    let need_break = {
        let b = get_break_cont(m)?;
        info.breaks() && b.get().is_some()
    };
    let need_continue = {
        let c = get_continue_cont(m)?;
        info.continues() && c.get().is_some()
    };
    let mut return_base_q = None;
    let mut break_base_q = None;
    let mut continue_base_q = None;
    let mut control_stack = control_stack_base(mi.clone());
    if need_early_return {
        return_base_q = Some(control_stack.clone());
        control_stack = control_stack_early_return_t(mi.clone(), rho, control_stack);
    }
    if !reassigned.is_empty() {
        control_stack = control_stack_state_t(mi.clone(), larray(reassigned), sigma, control_stack);
    }
    if need_break {
        break_base_q = Some(control_stack.clone());
        control_stack = control_stack_break_t(mi.clone(), control_stack);
    }
    if need_continue {
        continue_base_q = Some(control_stack.clone());
        control_stack = control_stack_continue_t(mi, control_stack);
    }
    let lifted = stack_st_m(m, &control_stack, dec.result_type().clone())?;
    Ok(EffectForwarder::mk(
        dec,
        LOption::from_option(return_base_q),
        LOption::from_option(break_base_q),
        LOption::from_option(continue_base_q),
        control_stack,
        lifted,
    ))
}

/// `EffectForwarder.lift l elabElem`: `elabElem` in the lifted stack, its jumps funnelled into
/// it.
#[lean_obj::lean_export("Lean.Elab.Do.EffectForwarder.lift", boxed)]
pub fn effect_forwarder_lift(m: &mut DoElabM<'_>, l: EffectForwarder, elab_elem: Obj) -> R<Expr> {
    effect_forwarder_lift_r(m, l, |m, cont| {
        Ok(Expr::from_obj(dm::run(
            m,
            elab_elem,
            vec![cont.into_obj()],
        )?))
    })
}

pub(crate) fn effect_forwarder_lift_r(
    m: &mut DoElabM<'_>,
    l: EffectForwarder,
    elab_elem: impl FnOnce(&mut DoElabM<'_>, DoElemCont) -> R<Expr>,
) -> R<Expr> {
    let old_break_cont = get_break_cont(m)?;
    let old_continue_cont = get_continue_cont(m)?;
    let old_return_cont = get_return_cont(m)?;
    let break_cont = match (old_break_cont.get(), l.break_base_q().get()) {
        (Some(_), Some(break_base)) => {
            let (bb, hc) = (break_base.clone(), l.continue_base_q().get().is_some());
            LOption::some(
                do_fn(0, move |m, _| {
                    Ok(control_stack_mk_break(m, bb.clone(), hc)?.into_obj())
                })
                .into_obj(),
            )
        }
        _ => old_break_cont.clone(),
    };
    let continue_cont = match (old_continue_cont.get(), l.continue_base_q().get()) {
        (Some(_), Some(continue_base)) => {
            let cb = continue_base.clone();
            LOption::some(
                do_fn(0, move |m, _| {
                    Ok(control_stack_mk_continue(m, cb.clone())?.into_obj())
                })
                .into_obj(),
            )
        }
        _ => old_continue_cont.clone(),
    };
    let return_cont = match l.return_base_q().get() {
        Some(return_base) => {
            let rb = return_base.clone();
            let k = do_fn(1, move |m, args| {
                Ok(
                    control_stack_mk_return(m, rb.clone(), Expr::from_obj(args[0].clone()))?
                        .into_obj(),
                )
            });
            old_return_cont.with_k(k.into_obj())
        }
        None => old_return_cont,
    };
    let cont_info = ContInfo::mk(return_cont, break_cont, continue_cont);
    let (ls, rn) = (
        l.lifted_stack().clone(),
        l.orig_cont().result_name().clone(),
    );
    let k = do_fn(0, move |m, _| {
        Ok(control_stack_mk_pure(m, ls.clone(), rn.clone())?.into_obj())
    });
    let pure_cont = l
        .orig_cont()
        .clone()
        .with_k(k.into_obj())
        .with_kind(DoElemContKind::Duplicable);
    let lifted = l.lifted_do_block_result_type().clone();
    dm::with_do_ctx_map(
        m,
        |ctx| {
            ctx.with_cont_info(cont_info.into_obj())
                .with_do_block_result_type(lifted)
        },
        |m| elab_elem(m, pure_cont),
    )
}

/// `EffectForwarder.restoreCont l`: a continuation that unpacks the lifted body's result and
/// resumes `l.origCont`.
#[lean_obj::lean_export("Lean.Elab.Do.EffectForwarder.restoreCont", boxed)]
pub fn effect_forwarder_restore_cont(m: &mut DoElabM<'_>, l: EffectForwarder) -> R<DoElemCont> {
    stack_restore_cont(m, l.lifted_stack(), l.orig_cont().clone())
}
