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
use crate::quote::{Q, pre_decl, tk_atom};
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

// ---- `expandDoFor` (a `Macro`; the quotations build their syntax through `crate::quote`). ----

/// The current namespace and `open`s of `Lean/Elab/BuiltinDo/For.lean`, latest first.
const FOR_NS: &[&str] = &["Lean.Elab.Do", "Lean.Meta", "Lean.Parser.Term"];

type MacroResult = lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
>;

static K_DO_LOOP_INVARIANT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doLoopInvariant"]));
static K_DO_LOOP_DECREASING: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doLoopDecreasing"]));
static K_IDENT_KIND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["ident"]));
static K_HOLE_KIND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "hole"]));
static K_SEQ_INDENT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doSeqIndent"]));
static K_SEQ_ITEM: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doSeqItem"]));
static K_DO_MATCH: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doMatch"]));
static K_MATCH_DISCR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchDiscr"]));
static K_MATCH_ALTS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchAlts"]));
static K_MATCH_ALT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchAlt"]));
static K_APP: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "app"]));
static K_EXPLICIT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "explicit"]));
static K_DO_LET: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doLet"]));
static K_LET_CONFIG: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letConfig"]));
static K_LET_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letDecl"]));
static K_LET_ID_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letIdDecl"]));
static K_LET_ID: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letId"]));
static K_DO_BREAK: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doBreak"]));
static K_TUPLE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "tuple"]));
static K_HYG_LPAREN: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "hygienicLParen"]));
static K_DO_REASSIGN: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doReassign"]));
static K_LET_ID_DECL_NO_BINDERS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letIdDeclNoBinders"]));
static K_DO_NESTED: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doNested"]));

fn m_null(s: &Syntax, n: usize) -> bool {
    lean_calls::init::prelude::matches_null(s.clone(), &Nat::small(n))
}

/// `$[$x:k]?`: `Ok(None)`, `Ok(Some x)`, or `Err(())`.
fn m_opt_kind(s: &Syntax, k: &'static LeanLazy<Name>) -> Result<Option<Syntax>, ()> {
    if lean_calls::init::meta::defs::is_none(s) {
        Ok(None)
    } else if m_null(s, 1) && is_kind(&arg(s, 0), k) {
        Ok(Some(arg(s, 0)))
    } else {
        Err(())
    }
}

/// `(doForDecl| $[$h? : ]? $pattern in $xs)`.
fn match_for_decl(d: &Syntax) -> Option<(Option<Syntax>, Syntax, Syntax)> {
    if !is_kind(d, &K_DO_FOR_DECL) {
        return None;
    }
    let h = arg(d, 0);
    let h_q = if lean_calls::init::meta::defs::is_none(&h) {
        None
    } else if m_null(&h, 2) {
        Some(arg(&h, 0))
    } else {
        return None;
    };
    Some((h_q, arg(d, 1), arg(d, 3)))
}

/// `withFreshMacroScope (MonadQuotation.addMacroScope n)` in `MacroM`: the name and the state.
fn macro_fresh_name(
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
    n: Name,
) -> (Name, lean_types::init::prelude::State) {
    use lean_types::init::prelude::{ContextApi as _, StateApi as _};
    let fresh = st.macro_scope().clone();
    let st = st.with_macro_scope(Nat::add(&fresh, &Nat::small(1)));
    (
        lean_calls::init::prelude::lean_add_macro_scope(ctx.quot_context().clone(), n, fresh),
        st,
    )
}

fn q_item(q: &Q, e: Syntax) -> Syntax {
    q.node(K_SEQ_ITEM.get(), vec![e, q.null(vec![])])
}

/// `expandDoFor`: a `for` over several collections or a pattern, as `for x in xs` loops over
/// streams.
pub fn expand_do_for(
    stx: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> MacroResult {
    use lean_types::init::prelude::{ContextApi as _, ExceptionApi, ResultApi};
    let unsupported = |st| {
        MacroResult::error(
            lean_types::init::prelude::Exception::unsupported_syntax(),
            st,
        )
    };
    let error_at = |r: &Syntax, msg: &str, st| {
        MacroResult::error(
            lean_types::init::prelude::Exception::error(r.clone(), lean_obj::LString::new(msg)),
            st,
        )
    };
    if !is_kind(&stx, &K_DO_FOR) {
        return unsupported(st);
    }
    let (Ok(inv), Ok(dec)) = (
        m_opt_kind(&arg(&stx, 2), &K_DO_LOOP_INVARIANT),
        m_opt_kind(&arg(&stx, 3), &K_DO_LOOP_DECREASING),
    ) else {
        return unsupported(st);
    };
    let decls_node = arg(&stx, 1);
    // `(doFor| for $[$_ : ]? $_:ident in $_ $[$_inv:doLoopInvariant]? $[$_dec:doLoopDecreasing]? do $_)`:
    // the target form of the expander, handled by `elabDoFor`.
    if m_null(&decls_node, 1) {
        if let Some((_, p, _)) = match_for_decl(&arg(&decls_node, 0)) {
            if is_kind(&p, &K_IDENT_KIND) {
                return unsupported(st);
            }
        }
    }
    // `(doFor| for%$tk $decls:doForDecl,* $[$inv:doLoopInvariant]? $[$dec:doLoopDecreasing]? do $body)`
    let tk = arg(&stx, 0);
    let mut body = arg(&stx, 5);
    let decls: Vec<Syntax> = lean_calls::init::prelude::get_args(&decls_node)
        .iter()
        .step_by(2)
        .cloned()
        .collect();
    if let Some(inv) = &inv {
        if decls.len() > 1 {
            return error_at(
                inv,
                "The `invariant` clause takes a `for` loop over a single collection.",
                st,
            );
        }
    }
    let Some((h_q, pattern, xs)) = decls.first().and_then(match_for_decl) else {
        return unsupported(st);
    };
    let q = Q::of_macro(ctx);
    let mut st = st;
    let mut do_elems = Vec::new();
    // Expand `pattern` into an `Ident` `x`:
    let x = if lean_calls::init::prelude::is_ident(&pattern) {
        pattern.clone()
    } else {
        // `Term.mkFreshIdent pattern`
        let (n, st2) = macro_fresh_name(ctx, st, name_of(&["x"]));
        st = st2;
        let x = Syntax::from_obj(
            lean_calls::init::meta::defs::mk_ident_from(&pattern, n, false).into_obj(),
        );
        if !is_kind(&pattern, &K_HOLE_KIND) {
            // This case is a last resort, because it introduces a `match` and that will cause
            // eager defaulting.
            // `(doSeq| match $x:term with | $pattern => $body)`
            let alt = q.node(
                K_MATCH_ALT.get(),
                vec![
                    q.atom("|"),
                    q.null(vec![q.null(vec![pattern.clone()])]),
                    q.atom("=>"),
                    body,
                ],
            );
            let mat = q.node(
                K_DO_MATCH.get(),
                vec![
                    q.atom("match"),
                    q.null(vec![]),
                    q.null(vec![]),
                    q.null(vec![]),
                    q.null(vec![
                        q.node(K_MATCH_DISCR.get(), vec![q.null(vec![]), x.clone()]),
                    ]),
                    q.atom("with"),
                    q.node(K_MATCH_ALTS.get(), vec![q.null(vec![alt])]),
                ],
            );
            body = q.node(K_SEQ_INDENT.get(), vec![q.null(vec![q_item(&q, mat)])]);
        }
        x
    };
    // Expand the remaining `doForDecl`s:
    for d in decls.iter().skip(1) {
        let Some((h2, y, ys)) = match_for_decl(d) else {
            return unsupported(st);
        };
        if let Some(h) = h2 {
            return error_at(
                &h,
                "The proof annotation here has not been implemented yet.",
                st,
            );
        }
        // `withRef ys `(@Std.toStream _ _ _ $ys)`
        let to_stream_app = {
            let r = lean_calls::init::prelude::replace_ref(&ys, ctx.r#ref());
            let c2 = ctx.clone().with_ref(r);
            let q2 = Q::of_macro(&c2);
            let f = q2.node(
                K_EXPLICIT.get(),
                vec![
                    q2.atom("@"),
                    q2.ident(
                        "Std.toStream",
                        name_of(&["Std", "toStream"]),
                        vec![pre_decl("Std.ToStream.toStream")],
                    ),
                ],
            );
            let hole = || q2.node(K_HOLE_KIND.get(), vec![q2.atom("_")]);
            q2.node(
                K_APP.get(),
                vec![f, q2.null(vec![hole(), hole(), hole(), ys.clone()])],
            )
        };
        let (sn, st2) = macro_fresh_name(ctx, st, name_of(&["__s"]));
        st = st2;
        let s = Syntax::from_obj(
            lean_calls::init::meta::defs::mk_ident_from(&ys, sn, false).into_obj(),
        );
        // `(doSeqItem| let mut $s := $toStreamApp:term)`
        let let_decl = q.node(
            K_LET_DECL.get(),
            vec![q.node(
                K_LET_ID_DECL.get(),
                vec![
                    q.node(K_LET_ID.get(), vec![s.clone()]),
                    q.null(vec![]),
                    q.null(vec![]),
                    q.atom(":="),
                    to_stream_app,
                ],
            )],
        );
        do_elems.push(q_item(
            &q,
            q.node(
                K_DO_LET.get(),
                vec![
                    q.atom("let"),
                    q.null(vec![q.atom("mut")]),
                    q.node(K_LET_CONFIG.get(), vec![q.null(vec![])]),
                    let_decl,
                ],
            ),
        ));
        // `(doSeq| match @Std.Stream.next? _ _ _ $s with | none => break | some ($y, s') => $s:ident := s' do $body)`
        let hole = || q.node(K_HOLE_KIND.get(), vec![q.atom("_")]);
        let next = q.node(
            K_APP.get(),
            vec![
                q.node(
                    K_EXPLICIT.get(),
                    vec![
                        q.atom("@"),
                        q.ident(
                            "Std.Stream.next?",
                            name_of(&["Std", "Stream", "next?"]),
                            vec![pre_decl("Std.Stream.next?")],
                        ),
                    ],
                ),
                q.null(vec![hole(), hole(), hole(), s.clone()]),
            ],
        );
        let s_prime = || q.ident("s'", name_of(&["s'"]), vec![]);
        let alt = |p: Syntax, rhs: Syntax| {
            q.node(
                K_MATCH_ALT.get(),
                vec![
                    q.atom("|"),
                    q.null(vec![q.null(vec![p])]),
                    q.atom("=>"),
                    rhs,
                ],
            )
        };
        let none_alt = alt(
            q.ident("none", name_of(&["none"]), vec![pre_decl("Option.none")]),
            q.node(
                K_SEQ_INDENT.get(),
                vec![q.null(vec![q_item(
                    &q,
                    q.node(K_DO_BREAK.get(), vec![q.atom("break")]),
                )])],
            ),
        );
        let lparen = q.node(
            K_HYG_LPAREN.get(),
            vec![q.atom("("), q.hygiene_info(FOR_NS)],
        );
        let tuple = q.node(
            K_TUPLE.get(),
            vec![
                lparen,
                q.null(vec![y, q.atom(","), q.null(vec![s_prime()])]),
                q.atom(")"),
            ],
        );
        let some_pat = q.node(
            K_APP.get(),
            vec![
                q.ident("some", name_of(&["some"]), vec![pre_decl("Option.some")]),
                q.null(vec![tuple]),
            ],
        );
        let reassign = q.node(
            K_DO_REASSIGN.get(),
            vec![q.node(
                K_LET_ID_DECL_NO_BINDERS.get(),
                vec![
                    q.node(K_LET_ID.get(), vec![s.clone()]),
                    q.null(vec![]),
                    q.null(vec![]),
                    q.atom(":="),
                    s_prime(),
                ],
            )],
        );
        let nested = q.node(K_DO_NESTED.get(), vec![q.atom("do"), body]);
        let some_alt = alt(
            some_pat,
            q.node(
                K_SEQ_INDENT.get(),
                vec![q.null(vec![q_item(&q, reassign), q_item(&q, nested)])],
            ),
        );
        let mat = q.node(
            K_DO_MATCH.get(),
            vec![
                q.atom("match"),
                q.null(vec![]),
                q.null(vec![]),
                q.null(vec![]),
                q.null(vec![
                    q.node(K_MATCH_DISCR.get(), vec![q.null(vec![]), next]),
                ]),
                q.atom("with"),
                q.node(K_MATCH_ALTS.get(), vec![q.null(vec![none_alt, some_alt])]),
            ],
        );
        body = q.node(K_SEQ_INDENT.get(), vec![q.null(vec![q_item(&q, mat)])]);
    }
    // `(doSeqItem| for%$tk $[$h? : ]? $x:ident in $xs $[$inv:doLoopInvariant]? $[$dec:doLoopDecreasing]? do $body)`
    let h_part = match h_q {
        Some(h) => q.null(vec![h, q.atom(":")]),
        None => q.null(vec![]),
    };
    let for_decl = q.node(K_DO_FOR_DECL.get(), vec![h_part, x, q.atom("in"), xs]);
    do_elems.push(q_item(
        &q,
        q.node(
            K_DO_FOR.get(),
            vec![
                tk_atom(&tk, "for"),
                q.null(vec![for_decl]),
                q.null(inv.into_iter().collect()),
                q.null(dec.into_iter().collect()),
                q.atom("do"),
                body,
            ],
        ),
    ));
    // `(doElem| do $doElems*)`
    let seq = q.node(K_SEQ_INDENT.get(), vec![q.null(do_elems)]);
    MacroResult::ok(q.node(K_DO_NESTED.get(), vec![q.atom("do"), seq]), st)
}
