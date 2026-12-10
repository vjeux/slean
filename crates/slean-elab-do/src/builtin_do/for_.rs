//! Port of Lean v4.36.0's `src/Lean/Elab/BuiltinDo/For.lean` (Copyright (c) 2025 Lean FRO LLC,
//! Apache 2.0; author Sebastian Graf): `for x in xs do body` as `forIn`. `expandDoFor` and the
//! loop-annotation machinery (`invariant`/`decreasing` clauses and their gadgets) build syntax by
//! quotation and stay compiled; a loop with an annotation is handed to the compiled `elabDoFor`
//! before any effect.

use crate::dm::{self, DoElabM, R, do_fn, name_of, text};
use crate::do_::basic::{
    ExprK, arg, bind_mut_vars_from_tuple_r, check_mut_vars_for_shadowing,
    do_elem_cont_continue_with_unit, do_elem_cont_ensure_unit_at, elab_do_seq, enter_loop_body_r,
    fvar_id_bang, get_fvar_from_user_name, get_id, get_return_cont, infer_type, mk_bind_app,
    mk_fresh_expr_mvar, mk_fresh_user_name, mk_lambda_fvars, mk_monad_app, mk_pure_app,
    mut_var_get_id, mut_var_state_value, reassigns_contains, term_throw_error,
    throw_unsupported_syntax, with_do_block_result_type_r,
};
use crate::do_::infer_control_info::infer_control_info_seq;
use crate::do_::pattern_var::is_kind;
use lean_obj::{LArray, LeanLazy, Nat, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::elab::r#do::basic::{
    ContextApi, DoElemCont, DoElemContApi, DoElemContKind, MonadInfo, MonadInfoApi, MutVar,
    MutVarApi, ReturnContApi,
};
use lean_types::lean::elab::r#do::infer_control_info::{ControlInfo, ControlInfoApi};
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::monad::TermM;
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi};

static K_DO_FOR: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doFor"]));
static K_DO_FOR_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doForDecl"]));
static K_IDENT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["ident"]));

fn t(s: Syntax) -> TSyntax {
    TSyntax::from_obj(s.into_obj())
}

fn raw<T: Value>(s: &T) -> Syntax {
    Syntax::cast_ref(s.as_obj()).clone()
}

fn matches_null(s: &Syntax, n: usize) -> bool {
    lean_calls::init::prelude::matches_null(s.clone(), &Nat::small(n))
}

fn is_none(s: &Syntax) -> bool {
    lean_calls::init::meta::defs::is_none(s)
}

fn c(parts: &[&str], us: Vec<Level>) -> Expr {
    lean_calls::lean::expr::mk_const(name_of(parts), List::from_vec(us))
}

fn larray<T: Value>(v: Vec<T>) -> LArray<T> {
    v.into_iter().fold(LArray::new(), |a, x| a.push(x))
}

/// The loop's state: what `useLoopMutVars` reads.
#[derive(Clone)]
struct Loop {
    info: ControlInfo,
    old_return_result_type: Expr,
    loop_mut_vars: Vec<MutVar>,
    mi: MonadInfo,
}

/// `useLoopMutVars e` (a local of `elabDoFor`): the state tuple's components, the early return
/// slot (`e`) first when the body returns early.
fn use_loop_mut_vars(m: &mut TermM<'_>, l: &Loop, e: Option<Expr>) -> R<Vec<Expr>> {
    let mut defs = Vec::new();
    if let Some(e) = &e {
        if !l.info.returns_early() {
            return term_throw_error(
                m,
                dm::msg(vec![
                    text("Early returning "),
                    dm::of_expr(e),
                    text(" but the info said there is no early return"),
                ]),
            );
        }
    }
    if l.info.returns_early() {
        let return_var = match e {
            None => lean_calls::lean::meta::app_builder::mk_none(
                m.inner_mut(),
                l.old_return_result_type.clone(),
            )?,
            Some(e) => lean_calls::lean::meta::app_builder::mk_some(
                m.inner_mut(),
                l.old_return_result_type.clone(),
                e,
            )?,
        };
        defs.push(return_var);
    }
    for x in &l.loop_mut_vars {
        let f = lean_calls::lean::meta::basic::get_f_var_from_user_name(
            m.inner_mut(),
            mut_var_get_id(x),
        )?;
        lean_calls::lean::elab::term::term_elab_m::add_term_info_prime(
            m,
            raw(x.ident()),
            f,
            LOption::none(),
            LOption::none(),
            Name::anonymous(),
            false,
            false,
        )?;
        let v = mut_var_state_value(m.inner_mut(), x)?;
        // ForIn forces the mut tuple into the universe mi.u: that of the do block result type.
        let ty = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), v.clone())?;
        let u = lean_calls::lean::meta::dec_level::get_dec_level(m.inner_mut(), ty)?;
        lean_calls::lean::meta::basic::is_level_def_eq(m.inner_mut(), u, l.mi.u().clone())?;
        defs.push(v);
    }
    if l.info.returns_early() && l.loop_mut_vars.is_empty() {
        defs.push(c(&["Unit", "unit"], vec![]));
    }
    Ok(defs)
}

/// `mkProdMkN (← useLoopMutVars e) mi.u`'s tuple.
fn loop_tuple(m: &mut TermM<'_>, l: &Loop, e: Option<Expr>) -> R<(Expr, Expr)> {
    let defs = use_loop_mut_vars(m, l, e)?;
    let r = lean_calls::lean::meta::prod_n::mk_prod_mk_n(
        m.inner_mut(),
        larray(defs),
        l.mi.u().clone(),
    )?;
    let (tuple, ty) = r.view();
    Ok((tuple.clone(), ty.clone()))
}

/// `elabDoFor`: `for $[$h :]? x in xs do body`, as `forIn xs init fun x s => …` over the state
/// tuple of the reassigned variables (and the early return), then the rest of the block.
pub fn elab_do_for(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doFor| for%$tk $[$h? : ]? $x:ident in $xs $[$inv?:doLoopInvariant]?
    //    $[$dec?:doLoopDecreasing]? do $body)`
    let s = raw(&stx);
    let decls = arg(&s, 1);
    let decl = arg(&decls, 0);
    let opt_h = arg(&decl, 0);
    if !(is_kind(&s, &K_DO_FOR)
        && matches_null(&decls, 1)
        && is_kind(&decl, &K_DO_FOR_DECL)
        && (is_none(&opt_h) || matches_null(&opt_h, 2))
        && is_kind(&arg(&decl, 1), &K_IDENT))
    {
        return throw_unsupported_syntax();
    }
    // A loop annotation elaborates through quotations (and `doLoopInvariant` checks in the
    // original's match).
    if !is_none(&arg(&s, 2)) || !is_none(&arg(&s, 3)) {
        return crate::orig::elab_do_for(m, stx, dec);
    }
    let tk = arg(&s, 0);
    let h_q = if is_none(&opt_h) {
        None
    } else {
        Some(arg(&opt_h, 0))
    };
    let x = t(arg(&decl, 1));
    let xs_stx = arg(&decl, 3);
    let body_stx = t(arg(&s, 5));
    let dec = do_elem_cont_ensure_unit_at(m, dec, &tk)?;
    check_mut_vars_for_shadowing(m, &LArray::new().push(x.clone()))?;
    let u_alpha = lean_calls::lean::meta::basic::mk_fresh_level_m_var(dm::meta(m))?;
    let u_rho = lean_calls::lean::meta::basic::mk_fresh_level_m_var(dm::meta(m))?;
    let sort = |u: &Level| {
        lean_calls::lean::expr::mk_sort(lean_calls::lean::level::mk_level_succ(u.clone()))
    };
    // assigned by outParam
    let alpha = mk_fresh_expr_mvar(m, LOption::some(sort(&u_alpha)), 0, name_of(&["α"]))?;
    // assigned in the next line
    let rho = mk_fresh_expr_mvar(m, LOption::some(sort(&u_rho)), 0, name_of(&["ρ"]))?;
    let xs = lean_calls::lean::elab::term::term_elab_m::elab_term_ensuring_type(
        dm::term(m),
        xs_stx,
        LOption::some(rho.clone()),
        true,
        true,
        LOption::none(),
    )?;
    let mi = dm::ctx(m).monad_info().clone();
    let mut_vars = dm::ctx(m).mut_vars().clone();
    let info = infer_control_info_seq(dm::term(m), body_stx.clone())?;
    let old_return_cont = get_return_cont(m)?;
    let return_var_name = mk_fresh_user_name(m, name_of(&["__r"]))?;
    let loop_mut_vars: Vec<MutVar> = mut_vars
        .iter()
        .filter(|x| reassigns_contains(&info, &mut_var_get_id(x)))
        .cloned()
        .collect();
    let mut names: Vec<Name> = Vec::new();
    if info.returns_early() {
        names.push(return_var_name.clone());
    }
    names.extend(loop_mut_vars.iter().map(mut_var_get_id));
    let loop_mut_var_names = List::from_vec(names);
    let l = Loop {
        info: info.clone(),
        old_return_result_type: old_return_cont.result_type().clone(),
        loop_mut_vars: loop_mut_vars.clone(),
        mi: mi.clone(),
    };
    let (pre_s, sigma) = loop_tuple(dm::term(m), &l, None)?;
    let us = vec![
        u_rho.clone(),
        u_alpha.clone(),
        mi.u().clone(),
        mi.v().clone(),
    ];
    let (app, p_q) = match &h_q {
        None => {
            let ty = lean_calls::lean::expr::mk_app3(
                c(&["ForIn"], us.clone()),
                mi.m().clone(),
                rho.clone(),
                alpha.clone(),
            );
            let inst_for_in = lean_calls::lean::elab::term::term_elab_m::mk_inst_m_var(
                dm::term(m),
                ty,
                LOption::none(),
            )?;
            // ForIn.forIn : {m ρ α : _} → [ForIn m ρ α] → {β : _} → ρ → β → (α → β → m (ForInStep β)) → m β
            let app = lean_calls::lean::expr::mk_app7(
                c(&["ForIn", "forIn"], us.clone()),
                mi.m().clone(),
                rho.clone(),
                alpha.clone(),
                inst_for_in,
                sigma.clone(),
                xs.clone(),
                pre_s.clone(),
            );
            (app, None)
        }
        Some(_) => {
            let mem_ty = lean_calls::lean::expr::mk_app2(
                c(&["Membership"], vec![u_alpha.clone(), u_rho.clone()]),
                alpha.clone(),
                rho.clone(),
            );
            // outParam
            let d = mk_fresh_expr_mvar(m, LOption::some(mem_ty), 0, name_of(&["d"]))?;
            let ty = lean_calls::lean::expr::mk_app4(
                c(&["ForIn'"], us.clone()),
                mi.m().clone(),
                rho.clone(),
                alpha.clone(),
                d.clone(),
            );
            let inst_for_in = lean_calls::lean::elab::term::term_elab_m::mk_inst_m_var(
                dm::term(m),
                ty,
                LOption::none(),
            )?;
            let app = lean_calls::lean::expr::mk_app8(
                c(&["ForIn'", "forIn'"], us.clone()),
                mi.m().clone(),
                rho.clone(),
                alpha.clone(),
                d.clone(),
                inst_for_in,
                sigma.clone(),
                xs.clone(),
                pre_s.clone(),
            );
            (app, Some(d))
        }
    };
    let s_name = mk_fresh_user_name(m, name_of(&["__s"]))?;
    let alpha2 = alpha.clone();
    let alpha_ctor = move |_: &mut DoElabM<'_>, _: &[Expr]| Ok(alpha2.clone());
    let mem_ctor = {
        let (ua, ur, a, r, xs) = (
            u_alpha.clone(),
            u_rho.clone(),
            alpha.clone(),
            rho.clone(),
            xs.clone(),
        );
        let d = p_q.clone();
        move |_: &mut DoElabM<'_>, x: &[Expr]| {
            Ok(lean_calls::lean::expr::mk_app5(
                c(&["Membership", "mem"], vec![ua.clone(), ur.clone()]),
                a.clone(),
                r.clone(),
                d.clone().expect("the membership instance"),
                xs.clone(),
                x[0].clone(),
            ))
        }
    };
    let mut xh_infos: Vec<(Name, u8, &dyn Fn(&mut DoElabM<'_>, &[Expr]) -> R<Expr>)> =
        vec![(get_id(&x), 0, &alpha_ctor)];
    let h_ident = match (&h_q, &p_q) {
        (Some(h), Some(_)) => {
            xh_infos.push((get_id(h), 0, &mem_ctor));
            Some(h.clone())
        }
        _ => None,
    };
    let body = dm::with_local_decls(m, &xh_infos, 0, |m, xh| {
        crate::do_::basic::add_local_var_info(m, x.clone(), xh[0].clone())?;
        if let Some(h) = &h_ident {
            crate::do_::basic::add_local_var_info(m, h.clone(), xh[1].clone())?;
        }
        dm::with_local_decl(m, s_name.clone(), 0, sigma.clone(), 1, |m, loop_s| {
            let mut fvars = xh.clone();
            fvars.push(loop_s.clone());
            let (l2, sig, dec2, body2) = (l.clone(), sigma.clone(), dec.clone(), body_stx.clone());
            let orc = old_return_cont.clone();
            let inner: ExprK = std::rc::Rc::new(move |m: &mut DoElabM<'_>| {
                let mi = l2.mi.clone();
                let new_do_block_result_type = lean_calls::lean::expr::mk_app(
                    c(&["ForInStep"], vec![mi.u().clone()]),
                    sig.clone(),
                );
                let (l3, sig3, nd3, dec3, body3, orc3) = (
                    l2.clone(),
                    sig.clone(),
                    new_do_block_result_type.clone(),
                    dec2.clone(),
                    body2.clone(),
                    orc.clone(),
                );
                with_do_block_result_type_r(m, new_do_block_result_type, move |m| {
                    let step = |ctor: &'static str, l: Loop, sig: Expr, nd: Expr| {
                        do_fn(0, move |m, _| {
                            let (tuple, _) = loop_tuple(dm::term(m), &l, None)?;
                            let v = lean_calls::lean::expr::mk_app2(
                                c(&["ForInStep", ctor], vec![l.mi.u().clone()]),
                                sig.clone(),
                                tuple,
                            );
                            Ok(mk_pure_app(m, nd.clone(), v)?.into_obj())
                        })
                    };
                    let continue_cont = step("yield", l3.clone(), sig3.clone(), nd3.clone());
                    let break_cont = step("done", l3.clone(), sig3.clone(), nd3.clone());
                    let return_k = {
                        let (l4, sig4, nd4) = (l3.clone(), sig3.clone(), nd3.clone());
                        do_fn(1, move |m, args| {
                            let e = Expr::from_obj(args[0].clone());
                            let (tuple, _) = loop_tuple(dm::term(m), &l4, Some(e))?;
                            let v = lean_calls::lean::expr::mk_app2(
                                c(&["ForInStep", "done"], vec![l4.mi.u().clone()]),
                                sig4.clone(),
                                tuple,
                            );
                            Ok(mk_pure_app(m, nd4.clone(), v)?.into_obj())
                        })
                    };
                    let return_cont = orc3.with_k(return_k.into_obj());
                    let cc = continue_cont.clone();
                    enter_loop_body_r(
                        m,
                        break_cont.into_obj(),
                        continue_cont.into_obj(),
                        return_cont,
                        move |m| {
                            // Elaborate the loop body, which must have result type `PUnit`, just like
                            // the whole `for` loop.
                            let d = dec3
                                .with_k(cc.into_obj())
                                .with_kind(DoElemContKind::Duplicable);
                            elab_do_seq(m, body3, d, true)
                        },
                    )
                })
            });
            let b = bind_mut_vars_from_tuple_r(
                m,
                loop_mut_var_names.clone(),
                fvar_id_bang(&loop_s),
                inner,
            )?;
            mk_lambda_fvars(m, &larray(fvars), b)
        })
    })?;
    let for_in = lean_calls::lean::expr::mk_app(app, body);
    let gamma = dm::ctx(m).do_block_result_type().clone();
    let rest = dm::with_local_decl_d(m, s_name, sigma.clone(), |m, post_s| {
        let (dec4, orc, ret_name, mi4, gamma4, lmv_empty) = (
            dec.clone(),
            old_return_cont.clone(),
            return_var_name.clone(),
            mi.clone(),
            gamma.clone(),
            loop_mut_vars.is_empty(),
        );
        let returns_early = info.returns_early();
        let inner: ExprK = std::rc::Rc::new(move |m: &mut DoElabM<'_>| {
            if returns_early {
                let ret = get_fvar_from_user_name(m, ret_name.clone())?;
                let ret = if lmv_empty {
                    lean_calls::lean::meta::app_builder::mk_app_m(
                        dm::meta(m),
                        name_of(&["Prod", "fst"]),
                        LArray::new().push(ret),
                    )?
                } else {
                    ret
                };
                let ret_ty = infer_type(m, ret.clone())?;
                let m_gamma = mk_monad_app(m, gamma4.clone())?;
                let motive = lean_calls::lean::expr::mk_lambda(name_of(&["_"]), 0, ret_ty, m_gamma);
                let app = lean_calls::lean::expr::mk_app3(
                    c(
                        &["Break", "runK", "match_1"],
                        vec![
                            mi4.u().clone(),
                            lean_calls::lean::level::mk_level_succ(mi4.v().clone()),
                        ],
                    ),
                    orc.result_type().clone(),
                    motive,
                    ret,
                );
                let none = lean_calls::lean::expr::mk_simple_thunk(
                    do_elem_cont_continue_with_unit(m, dec4.clone())?,
                );
                let r_name = mk_fresh_user_name(m, name_of(&["r"]))?;
                let some = dm::with_local_decl_d(m, r_name, orc.result_type().clone(), |m, r| {
                    let b = Expr::from_obj(dm::run(m, orc.k(), vec![r.clone().into_obj()])?);
                    mk_lambda_fvars(m, &LArray::new().push(r), b)
                })?;
                Ok(lean_calls::lean::expr::mk_app2(app, some, none))
            } else {
                do_elem_cont_continue_with_unit(m, dec4.clone())
            }
        });
        let b = bind_mut_vars_from_tuple_r(
            m,
            loop_mut_var_names.clone(),
            fvar_id_bang(&post_s),
            inner,
        )?;
        mk_lambda_fvars(m, &LArray::new().push(post_s), b)
    })?;
    mk_bind_app(m, sigma, gamma, for_in, rest)
}
