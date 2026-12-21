//! Port of Lean v4.37.0's `src/Lean/Elab/BuiltinDo/For.lean` (Copyright (c) 2025 Lean FRO LLC,
//! Apache 2.0; author Sebastian Graf): `for x in xs do body` as `forIn`. `expandDoFor` and the
//! loop-annotation machinery (`invariant`/`decreasing` clauses and their gadgets) build syntax by
//! quotation and stay compiled; a loop with an annotation is handed to the compiled `elabDoFor`
//! before any effect.

use crate::elab_decl::dm::{self, DoElabM, R, do_fn, name_of, text};
use crate::elab_decl::do_::basic::{
    ExprK, arg, bind_mut_vars_from_tuple_r, check_mut_vars_for_shadowing,
    do_elem_cont_continue_with_unit, do_elem_cont_ensure_unit_at, elab_do_seq, enter_loop_body_r,
    fvar_id_bang, get_fvar_from_user_name, get_id, get_return_cont, infer_type, mk_bind_app,
    mk_fresh_expr_mvar, mk_fresh_user_name, mk_lambda_fvars, mk_monad_app, mk_pure_app,
    mut_var_get_id, mut_var_state_value, reassigns_contains, term_throw_error,
    throw_unsupported_syntax, with_do_block_result_type_r,
};
use crate::elab_decl::do_::infer_control_info::infer_control_info_seq;
use crate::elab_decl::do_::pattern_var::is_kind;
use crate::elab_decl::quote::{Q, pre_decl, tk_atom};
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
    slean_init::core_data::init::prelude::syntax_matches_null(s.clone(), &Nat::small(n))
}

fn is_none(s: &Syntax) -> bool {
    slean_init::core_data::init::meta::defs::syntax_is_none(s)
}

fn c(parts: &[&str], us: Vec<Level>) -> Expr {
    crate::data::vocab::expr::mk_const(name_of(parts), List::from_vec(us))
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
            None => crate::meta::app_builder::exports::mk_none(
                m.inner_mut(),
                l.old_return_result_type.clone(),
            )?,
            Some(e) => crate::meta::app_builder::exports::mk_some(
                m.inner_mut(),
                l.old_return_result_type.clone(),
                e,
            )?,
        };
        defs.push(return_var);
    }
    for x in &l.loop_mut_vars {
        let f = crate::meta::basic_misc::exports::get_fvar_from_user_name(
            m.inner_mut(),
            mut_var_get_id(x),
        )?;
        crate::elab::term::term_elab_m::add_term_info_prime(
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
        let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), v.clone())?;
        let u = crate::meta::dec_level::exports::get_dec_level(m.inner_mut(), ty)?;
        crate::meta::meta_basic::exports::is_level_def_eq(m.inner_mut(), u, l.mi.u().clone())?;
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
    let r =
        crate::meta::prod_n::exports::mk_prod_mk_n(m.inner_mut(), larray(defs), l.mi.u().clone())?;
    let (tuple, ty) = r.view();
    Ok((tuple.clone(), ty.clone()))
}

/// `elabDoFor`: `for $[$h :]? x in xs do body`, as `forIn xs init fun x s => …` over the state
/// tuple of the reassigned variables (and the early return), then the rest of the block.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doFor",
    decl = "Lean.Elab.Do.elabDoFor",
    lean_src = "Lean/Elab/BuiltinDo/For.lean:274"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoFor", boxed)]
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
    // `$[$inv?:doLoopInvariant]? $[$dec?:doLoopDecreasing]?`
    let opt_clause = |o: Syntax, k: &'static LeanLazy<Name>| -> Result<Option<Syntax>, ()> {
        if is_none(&o) {
            Ok(None)
        } else if matches_null(&o, 1) && is_kind(&arg(&o, 0), k) {
            Ok(Some(arg(&o, 0)))
        } else {
            Err(())
        }
    };
    let (Ok(inv_q), Ok(dec_q)) = (
        opt_clause(arg(&s, 2), &GK_DO_LOOP_INVARIANT),
        opt_clause(arg(&s, 3), &GK_DO_LOOP_DECREASING),
    ) else {
        return throw_unsupported_syntax();
    };
    if let Some(inv_clause) = &inv_q {
        warn_intrinsic_experimental(m, &arg(inv_clause, 0), text("`invariant` clause"))?;
    }
    if let Some(dec_clause) = &dec_q {
        warn_intrinsic_experimental(m, &arg(dec_clause, 0), text("`decreasing` clause"))?;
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
    let mut shadow_check = Vec::new();
    if let Some(h) = &h_q {
        shadow_check.push(t(h.clone()));
    }
    shadow_check.push(x.clone());
    check_mut_vars_for_shadowing(m, &LArray::from_vec(shadow_check))?;
    let u_alpha = crate::meta::meta_basic::exports::mk_fresh_level_mvar(dm::meta(m))?;
    let u_rho = crate::meta::meta_basic::exports::mk_fresh_level_mvar(dm::meta(m))?;
    let sort = |u: &Level| {
        crate::data::vocab::expr::mk_sort(crate::data::vocab::level::mk_level_succ(u.clone()))
    };
    // assigned by outParam
    let alpha = mk_fresh_expr_mvar(m, LOption::some(sort(&u_alpha)), 0, name_of(&["α"]))?;
    // assigned in the next line
    let rho = mk_fresh_expr_mvar(m, LOption::some(sort(&u_rho)), 0, name_of(&["ρ"]))?;
    let xs = crate::elab::term::term_elab_m::elab_term_ensuring_type(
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
            let ty = crate::data::vocab::expr::mk_app3(
                c(&["ForIn"], us.clone()),
                mi.m().clone(),
                rho.clone(),
                alpha.clone(),
            );
            let inst_for_in =
                crate::elab::term::term_elab_m::mk_inst_mvar(dm::term(m), ty, LOption::none())?;
            // ForIn.forIn : {m ρ α : _} → [ForIn m ρ α] → {β : _} → ρ → β → (α → β → m (ForInStep β)) → m β
            let app = crate::data::vocab::expr::mk_app7(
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
            let mem_ty = crate::data::vocab::expr::mk_app2(
                c(&["Membership"], vec![u_alpha.clone(), u_rho.clone()]),
                alpha.clone(),
                rho.clone(),
            );
            // outParam
            let d = mk_fresh_expr_mvar(m, LOption::some(mem_ty), 0, name_of(&["d"]))?;
            let ty = crate::data::vocab::expr::mk_app4(
                c(&["ForIn'"], us.clone()),
                mi.m().clone(),
                rho.clone(),
                alpha.clone(),
                d.clone(),
            );
            let inst_for_in =
                crate::elab::term::term_elab_m::mk_inst_mvar(dm::term(m), ty, LOption::none())?;
            let app = crate::data::vocab::expr::mk_app8(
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
            Ok(crate::data::vocab::expr::mk_app5(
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
        crate::elab_decl::do_::basic::add_local_var_info(m, x.clone(), xh[0].clone())?;
        if let Some(h) = &h_ident {
            crate::elab_decl::do_::basic::add_local_var_info(m, h.clone(), xh[1].clone())?;
        }
        dm::with_local_decl(m, s_name.clone(), 0, sigma.clone(), 1, |m, loop_s| {
            let mut fvars = xh.clone();
            fvars.push(loop_s.clone());
            let (l2, sig, dec2, body2) = (l.clone(), sigma.clone(), dec.clone(), body_stx.clone());
            let orc = old_return_cont.clone();
            let inner: ExprK = std::rc::Rc::new(move |m: &mut DoElabM<'_>| {
                let mi = l2.mi.clone();
                let new_do_block_result_type = crate::data::vocab::expr::mk_app(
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
                            let v = crate::data::vocab::expr::mk_app2(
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
                            let v = crate::data::vocab::expr::mk_app2(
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
    let mut for_in = crate::data::vocab::expr::mk_app(app, body.clone());
    // A loop over `Lean.Loop` is what `repeat` and `while` expand to, and it is the only one whose
    // termination the program has to state.
    if inv_q.is_some() || dec_q.is_some() {
        let lmv = larray(loop_mut_vars.clone());
        let state_pat = mk_state_pat(m, &lmv, info.returns_early())?;
        let erased = larray(
            loop_mut_vars
                .iter()
                .filter(|x| x.erased())
                .cloned()
                .collect(),
        );
        let g = ForInApp::mk(
            xs.clone(),
            pre_s.clone(),
            body,
            sigma.clone(),
            state_pat,
            erased,
        );
        let rho_i = {
            use crate::meta::basic::MetaOps;
            dm::meta(m).instantiate_mvars(rho.clone())
        };
        if crate::data::vocab::expr::is_const_of(&rho_i, &name_of(&["Lean", "Loop"])) {
            let (iq, dq) = (
                LOption::from_option(inv_q.clone().map(t)),
                LOption::from_option(dec_q.clone().map(t)),
            );
            if let Some(e) = mk_for_in_loop_gadget(m, g, iq, dq)?.get() {
                for_in = e.clone();
            }
        } else if let Some(dec_clause) = &dec_q {
            return crate::elab_decl::do_::basic::throw_error_at(
                m,
                dec_clause,
                text(
                    "A `for` loop terminates with the collection it iterates; `decreasing` states the termination measure of a `repeat` or `while` loop.",
                ),
            );
        } else if let Some(inv_clause) = &inv_q {
            let hq = LOption::from_option(h_q.clone().map(t));
            for_in =
                mk_for_in_pure_with_invariant(m, g, t(inv_clause.clone()), &hq, alpha.clone())?;
        }
    }
    let gamma = dm::ctx(m).do_block_result_type().clone();
    // Lean v4.38 (`Lean/Elab/BuiltinDo/For.lean`): when `info.returnsEarly`, the state is
    // `(r?, muts)` — match on `r? = postS.fst` first and bind `muts` inside each branch!
    let mut_var_only_names: List<Name> = loop_mut_vars
        .iter()
        .map(mut_var_get_id)
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
        .fold(List::nil(), |acc, n| List::cons(n, acc));
    let rest = dm::with_local_decl_d(m, s_name, sigma.clone(), |m, post_s| {
        let b = if info.returns_early() {
            let fields = crate::meta::prod_n::exports::get_prod_fields(
                dm::meta(m),
                post_s.clone(),
                sigma.clone(),
            )?;
            let (ret, rest_p) = fields.view();
            let (ret_ty, rest_p) = rest_p.view();
            let (muts, muts_ty) = rest_p.view();
            let (ret, ret_ty, muts, muts_ty) =
                (ret.clone(), ret_ty.clone(), muts.clone(), muts_ty.clone());
            let post_s_name = crate::meta::meta_basic::exports::fvar_id_get_user_name(
                dm::meta(m),
                fvar_id_bang(&post_s),
            )?;
            let with_muts = |m: &mut DoElabM<'_>, k: ExprK| {
                crate::elab_decl::do_::basic::bind_mut_vars_from_tuple_expr_r(
                    m,
                    mut_var_only_names.clone(),
                    muts.clone(),
                    muts_ty.clone(),
                    post_s_name.clone(),
                    k,
                )
            };
            let m_gamma = mk_monad_app(m, gamma.clone())?;
            let motive = crate::data::vocab::expr::mk_lambda(
                name_of(&["_"]),
                lean_types::lean::expr::BinderInfo::from_repr(0),
                ret_ty,
                m_gamma,
            );
            let app = crate::data::vocab::expr::mk_app3(
                c(
                    &["Break", "runK", "match_1"],
                    vec![
                        mi.u().clone(),
                        crate::data::vocab::level::mk_level_succ(mi.v().clone()),
                    ],
                ),
                old_return_cont.result_type().clone(),
                motive,
                ret,
            );
            let dec4 = dec.clone();
            let none_body = with_muts(
                m,
                std::rc::Rc::new(move |m| do_elem_cont_continue_with_unit(m, dec4.clone())),
            )?;
            let none = crate::data::vocab::expr::mk_simple_thunk(none_body);
            let r_name = mk_fresh_user_name(m, name_of(&["r"]))?;
            let orc = old_return_cont.clone();
            let some = dm::with_local_decl_d(m, r_name, orc.result_type().clone(), |m, r| {
                let r2 = r.clone();
                let orc2 = orc.clone();
                let b = with_muts(
                    m,
                    std::rc::Rc::new(move |m| {
                        Ok(Expr::from_obj(dm::run(
                            m,
                            orc2.k(),
                            vec![r2.clone().into_obj()],
                        )?))
                    }),
                )?;
                mk_lambda_fvars(m, &LArray::new().push(r), b)
            })?;
            crate::data::vocab::expr::mk_app2(app, some, none)
        } else {
            let dec4 = dec.clone();
            let inner: ExprK =
                std::rc::Rc::new(move |m| do_elem_cont_continue_with_unit(m, dec4.clone()));
            bind_mut_vars_from_tuple_r(m, loop_mut_var_names.clone(), fvar_id_bang(&post_s), inner)?
        };
        mk_lambda_fvars(m, &LArray::new().push(post_s), b)
    })?;
    mk_bind_app(m, sigma, gamma, for_in, rest)
}

// ---- `expandDoFor` (a `Macro`; the quotations build their syntax through `crate::elab_decl::quote`). ----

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
    slean_init::core_data::init::prelude::syntax_matches_null(s.clone(), &Nat::small(n))
}

/// `$[$x:k]?`: `Ok(None)`, `Ok(Some x)`, or `Err(())`.
fn m_opt_kind(s: &Syntax, k: &'static LeanLazy<Name>) -> Result<Option<Syntax>, ()> {
    if slean_init::core_data::init::meta::defs::syntax_is_none(s) {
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
    let h_q = if slean_init::core_data::init::meta::defs::syntax_is_none(&h) {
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
        slean_init::core_data::init::prelude::add_macro_scope(ctx.quot_context().clone(), n, fresh),
        st,
    )
}

fn q_item(q: &Q, e: Syntax) -> Syntax {
    q.node(K_SEQ_ITEM.get(), vec![e, q.null(vec![])])
}

/// `expandDoFor`: a `for` over several collections or a pattern, as `for x in xs` loops over
/// streams.
#[lean_obj::builtin_macro(
    "Lean.Parser.Term.doFor",
    decl = "Lean.Elab.Do.expandDoFor",
    lean_src = "Lean/Elab/BuiltinDo/For.lean:24"
)]
#[lean_obj::lean_export("Lean.Elab.Do.expandDoFor", boxed)]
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
    let decls: Vec<Syntax> = slean_init::core_data::init::prelude::syntax_get_args(&decls_node)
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
    let x = if slean_init::core_data::init::prelude::syntax_is_ident(&pattern) {
        pattern.clone()
    } else {
        // `Term.mkFreshIdent pattern`
        let (n, st2) = macro_fresh_name(ctx, st, name_of(&["x"]));
        st = st2;
        let x = Syntax::from_obj(
            slean_init::core_data::init::meta::defs::mk_ident_from(&pattern, n, false).into_obj(),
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
            let r = slean_init::core_data::init::prelude::replace_ref(&ys, ctx.r#ref());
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
            slean_init::core_data::init::meta::defs::mk_ident_from(&ys, sn, false).into_obj(),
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

// ---- Loop annotations: the `invariant` and `decreasing` clauses' `vcgen` gadgets. ----

use lean_types::lean::elab::builtin_do::r#for::{ForInApp, ForInAppApi};
use lean_types::lean::message::MessageData;

macro_rules! fkinds {
    ($($id:ident = [$($p:literal),*];)*) => {
        $(static $id: LeanLazy<Name> = LeanLazy::new(|| name_of(&[$($p),*]));)*
    };
}
fkinds! {
    GK_DO_LOOP_INVARIANT = ["Lean", "Parser", "Term", "doLoopInvariant"];
    GK_DO_LOOP_DECREASING = ["Lean", "Parser", "Term", "doLoopDecreasing"];
    GK_BASIC_FUN = ["Lean", "Parser", "Term", "basicFun"];
    GK_TYPE_SPEC = ["Lean", "Parser", "Term", "typeSpec"];
    GK_HOLE = ["Lean", "Parser", "Term", "hole"];
    GK_FUN = ["Lean", "Parser", "Term", "fun"];
    GK_APP = ["Lean", "Parser", "Term", "app"];
    GK_ARROW = ["Lean", "Parser", "Term", "arrow"];
    GK_ANON_CTOR = ["Lean", "Parser", "Term", "anonymousCtor"];
    GK_TERM_OPEN = ["Lean", "Parser", "Term", "open"];
    GK_OPEN_SCOPED = ["Lean", "Parser", "Command", "openScoped"];
    GK_LET = ["Lean", "Parser", "Term", "let"];
    GK_LET_CONFIG = ["Lean", "Parser", "Term", "letConfig"];
    GK_LET_POS_OPT = ["Lean", "Parser", "Term", "letPosOpt"];
    GK_LET_OPTS = ["Lean", "Parser", "Term", "letOpts"];
    GK_LET_OPT_ZETA = ["Lean", "Parser", "Term", "letOptZeta"];
    GK_LET_DECL = ["Lean", "Parser", "Term", "letDecl"];
    GK_LET_ID_DECL = ["Lean", "Parser", "Term", "letIdDecl"];
    GK_LET_ID = ["Lean", "Parser", "Term", "letId"];
    GK_MATCH = ["Lean", "Parser", "Term", "match"];
    GK_MATCH_DISCR = ["Lean", "Parser", "Term", "matchDiscr"];
    GK_MATCH_ALTS = ["Lean", "Parser", "Term", "matchAlts"];
    GK_MATCH_ALT = ["Lean", "Parser", "Term", "matchAlt"];
}

/// `warnIntrinsicExperimental kw what` in `DoElabM`.
fn warn_intrinsic_experimental(m: &mut DoElabM<'_>, kw: &Syntax, what: MessageData) -> R<()> {
    let (name, default) = crate::core::rt::imports::bool_option(
        crate::lean_globals::lean::elab::r#do::basic::INTRINSIC.get(),
    );
    if crate::core::rt::options::get_bool(&dm::options(m), &name, default) {
        return Ok(());
    }
    let msg = dm::msg(vec![
        text("The "),
        what,
        text(
            " is part of the experimental intrinsic verification syntax; `set_option experimental.intrinsic true` acknowledges its experimental status and silences this warning.",
        ),
    ]);
    crate::core::rt::log::log_warning_at(m, kw, msg)
}

fn hole(q: &Q) -> Syntax {
    q.node(GK_HOLE.get(), vec![q.atom("_")])
}

fn q_app(q: &Q, f: Syntax, args: Vec<Syntax>) -> Syntax {
    q.node(GK_APP.get(), vec![f, q.null(args)])
}

fn q_fun(q: &Q, binders: Vec<Syntax>, body: Syntax) -> Syntax {
    q.node(
        GK_FUN.get(),
        vec![
            q.atom("fun"),
            q.node(
                GK_BASIC_FUN.get(),
                vec![q.null(binders), q.null(vec![]), q.atom("=>"), body],
            ),
        ],
    )
}

fn mk_ident(n: Name) -> Syntax {
    Syntax::from_obj(slean_init::core_data::init::meta::defs::mk_ident(n).into_obj())
}

fn expr_to_syntax(m: &mut DoElabM<'_>, e: Expr) -> R<Syntax> {
    Ok(raw(&crate::elab::term::term_elab_m::expr_to_syntax(
        dm::term(m),
        e,
    )?))
}

fn env_contains(m: &DoElabM<'_>, n: &Name) -> bool {
    crate::env::environment::contains(dm::env(m), n.clone(), false)
}

/// `checkPureForIn invClause h? xs α mi` (private): the class the `invariant` clause is stated over.
#[lean_obj::lean_export("_private.Lean.Elab.BuiltinDo.For.0.Lean.Elab.Do.checkPureForIn", boxed, red_arg(x0 borrowed, x1 borrowed, x2, x3, x4, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn check_pure_for_in(
    m: &mut DoElabM<'_>,
    inv_clause: &Syntax,
    h_q: &LOption<Syntax>,
    xs: Expr,
    alpha: Expr,
    mi: MonadInfo,
) -> R<()> {
    dm::with_ref(m, inv_clause, move |m| {
        let cls = if h_q.get().is_some() {
            name_of(&["Std", "Internal", "PureForIn'"])
        } else {
            name_of(&["Std", "Internal", "PureForIn"])
        };
        if !env_contains(m, &cls) {
            return Ok(());
        }
        let m_stx = expr_to_syntax(m, mi.m().clone())?;
        let xs_ty = infer_type(m, xs)?;
        let xs_ty_stx = expr_to_syntax(m, xs_ty)?;
        let alpha_stx = expr_to_syntax(m, alpha)?;
        let q = Q::of_core(dm::core_ctx(m));
        let stx = q_app(&q, mk_ident(cls), vec![m_stx, xs_ty_stx, alpha_stx]);
        let ty = crate::elab::term::term_elab_m::elab_type(dm::term(m), stx)?;
        let msg = text(
            "The `invariant` clause is stated over this class, which says that iterating the container produces its elements without effects.",
        );
        crate::elab::term::term_elab_m::mk_inst_mvar(dm::term(m), ty, LOption::some(msg))?;
        Ok(())
    })
}

/// `assertionLanguage?` (private): the assertion language `WPMonad` computes for the block's monad.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.For.0.Lean.Elab.Do.assertionLanguage?",
    boxed
)]
pub fn assertion_language_q(m: &mut DoElabM<'_>) -> R<LOption<Expr>> {
    let wp = name_of(&["Std", "WP", "MonadicWP"]);
    if !env_contains(m, &wp) {
        return Ok(LOption::none());
    }
    let wp_monad =
        crate::meta::meta_basic::exports::mk_const_with_fresh_mvar_levels(dm::meta(m), wp)?;
    let ty = infer_type(m, wp_monad.clone())?;
    let r = crate::meta::meta_telescope::exports::forall_meta_telescope(
        dm::meta(m),
        ty,
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
    )?;
    let args: Vec<Expr> = r.view().0.iter().cloned().collect();
    let Some(mm) = args.first().cloned() else {
        return Ok(LOption::none());
    };
    let monad = dm::ctx(m).monad_info().m().clone();
    if !crate::meta::meta_basic::exports::is_expr_def_eq(dm::meta(m), mm, monad)? {
        return Ok(LOption::none());
    }
    let app = crate::data::vocab::expr::mk_app_n(wp_monad, &larray(args.clone()));
    let inst = crate::meta::synth_instance::exports::try_synth_instance(
        dm::meta(m),
        app,
        LOption::none(),
    )?;
    if !matches!(
        inst.view(),
        lean_types::lean::data::l_option::LOptionView::Some { .. }
    ) {
        return Ok(LOption::none());
    }
    let Some(pred) = args.get(1).cloned() else {
        return Ok(LOption::none());
    };
    let pred = {
        use crate::meta::basic::MetaOps;
        dm::meta(m).instantiate_mvars(pred)
    };
    Ok(if crate::data::vocab::expr::has_expr_mvar(&pred) {
        LOption::none()
    } else {
        LOption::some(pred)
    })
}

/// `checkAssertionBinders ref what binders pred?` (private).
pub fn check_assertion_binders(
    m: &mut DoElabM<'_>,
    r: &Syntax,
    what: lean_obj::LString,
    binders: Nat,
    pred_q: LOption<Expr>,
) -> R<()> {
    check_assertion_binders_export(m, r, what, &binders, pred_q)
}

#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.For.0.Lean.Elab.Do.checkAssertionBinders",
    boxed
)]
pub fn check_assertion_binders_export(
    m: &mut DoElabM<'_>,
    r: &Syntax,
    what: lean_obj::LString,
    binders: &Nat,
    pred_q: LOption<Expr>,
) -> R<()> {
    let binders = binders.clone();
    let binders = binders.to_u64().unwrap_or(u64::MAX);
    if binders == 0 {
        return Ok(());
    }
    let Some(pred) = pred_q.get() else {
        return Ok(());
    };
    let arity = crate::data::vocab::expr2::get_forall_arity(pred.clone())
        .to_u64()
        .unwrap_or(u64::MAX);
    if binders > arity {
        let nat = |n: u64| text(&n.to_string());
        let takes = if arity == 1 {
            text("one argument")
        } else {
            dm::msg(vec![nat(arity), text(" arguments")])
        };
        let has = if binders == 1 {
            text("one binder")
        } else {
            dm::msg(vec![nat(binders), text(" binders")])
        };
        let msg = dm::msg(vec![
            text("The "),
            crate::data::vocab::message_format::string_to_message_data_port(what),
            text(" of a loop in this monad takes "),
            takes,
            text(", and this clause has "),
            has,
            text(". The loop's mutable variables are named without binding them."),
        ]);
        return crate::elab_decl::do_::basic::throw_error_at(m, r, msg);
    }
    Ok(())
}

/// `mkAssertionFun binders body pred?` (private): `fun binders => body`, ascribed with the
/// assertion language's argument types.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.For.0.Lean.Elab.Do.mkAssertionFun",
    boxed
)]
pub fn mk_assertion_fun(
    m: &mut DoElabM<'_>,
    binders: &lean_obj::Obj,
    body: TSyntax,
    pred_q: &LOption<Expr>,
) -> R<TSyntax> {
    let bs: Vec<Syntax> = LArray::<Syntax>::cast_ref(binders)
        .iter()
        .cloned()
        .collect();
    if bs.is_empty() {
        return Ok(body);
    }
    let q = Q::of_core(dm::core_ctx(m));
    let f = q_fun(&q, bs.clone(), raw(&body));
    let Some(pred) = pred_q.get() else {
        return Ok(t(f));
    };
    let mut tys = Vec::new();
    let mut pred = pred.clone();
    for _ in &bs {
        let (d, b) = match pred.view() {
            lean_types::lean::expr::ExprView::ForallE {
                binder_type, body, ..
            } => (binder_type.clone(), body.clone()),
            _ => return Ok(t(f)),
        };
        tys.push(expr_to_syntax(m, d)?);
        pred = b;
    }
    let q = Q::of_core(dm::core_ctx(m));
    // `tys.foldrM (init := ← `(_)) fun ty acc => `($ty → $acc)`
    let mut acc = hole(&q);
    for ty in tys.into_iter().rev() {
        acc = q.node(GK_ARROW.get(), vec![ty, q.atom("→"), acc]);
    }
    // `(($f : $ty))`
    Ok(t(q.type_ascription(f, acc, FOR_NS)))
}

/// `mkStatePat loopMutVars returnsEarly` (private): the pattern of the state tuple
/// `[return?, mutVars…, unit?]`.
#[lean_obj::lean_export("_private.Lean.Elab.BuiltinDo.For.0.Lean.Elab.Do.mkStatePat", boxed)]
pub fn mk_state_pat(
    m: &mut DoElabM<'_>,
    loop_mut_vars: &LArray<MutVar>,
    returns_early: bool,
) -> R<TSyntax> {
    let q = Q::of_core(dm::core_ctx(m));
    let mut binders = Vec::new();
    if returns_early {
        binders.push(hole(&q));
    }
    for mv in loop_mut_vars.iter() {
        binders.push(raw(mv.ident()));
    }
    if returns_early && loop_mut_vars.len() == 0 {
        binders.push(hole(&q));
    }
    Ok(t(match binders.len() {
        0 => hole(&q),
        1 => binders.pop().unwrap(),
        _ => {
            // `(⟨$binders,*⟩)`
            let mut sep = Vec::new();
            for (i, b) in binders.into_iter().enumerate() {
                if i > 0 {
                    sep.push(slean_init::core_data::init::prelude::mk_atom(
                        lean_obj::LString::new(","),
                    ));
                }
                sep.push(b);
            }
            q.node(
                GK_ANON_CTOR.get(),
                vec![q.atom("⟨"), q.null(sep), q.atom("⟩")],
            )
        }
    }))
}

/// `ForInApp.wrapErasedProjs g e` (private): `let +zeta x := Erased.out x; e` per erased variable.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.For.0.Lean.Elab.Do.ForInApp.wrapErasedProjs",
    boxed
)]
pub fn for_in_app_wrap_erased_projs(m: &mut DoElabM<'_>, g: &ForInApp, e: TSyntax) -> R<TSyntax> {
    let mut e = raw(&e);
    for mv in g.erased_mut_vars().iter() {
        let q = Q::of_core(dm::core_ctx(m));
        let id = raw(mv.ident());
        let cfg = q.node(
            GK_LET_CONFIG.get(),
            vec![q.null(vec![q.node(
                GK_LET_POS_OPT.get(),
                vec![
                    q.atom("+"),
                    q.node(
                        GK_LET_OPTS.get(),
                        vec![q.node(GK_LET_OPT_ZETA.get(), vec![q.atom("zeta")])],
                    ),
                ],
            )])],
        );
        let out = q.ident(
            "Erased.out",
            name_of(&["Erased", "out"]),
            vec![pre_decl("Erased.out")],
        );
        let decl = q.node(
            GK_LET_ID_DECL.get(),
            vec![
                q.node(GK_LET_ID.get(), vec![id.clone()]),
                q.null(vec![]),
                q.null(vec![]),
                q.atom(":="),
                q_app(&q, out, vec![id]),
            ],
        );
        e = q.node(
            GK_LET.get(),
            vec![
                q.atom("let"),
                cfg,
                q.node(GK_LET_DECL.get(), vec![decl]),
                q.atom(";"),
                e,
            ],
        );
    }
    Ok(t(e))
}

/// `ForInApp.mkStateFun g e` (private): `fun statePat => e`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.For.0.Lean.Elab.Do.ForInApp.mkStateFun",
    boxed
)]
pub fn for_in_app_mk_state_fun(m: &mut DoElabM<'_>, g: ForInApp, e: TSyntax) -> R<TSyntax> {
    let body = raw(&for_in_app_wrap_erased_projs(m, &g, e)?);
    let q = Q::of_core(dm::core_ctx(m));
    Ok(t(q_fun(&q, vec![raw(g.state_pat())], body)))
}

/// `ForInApp.mkCall g ref gadget annotations` (private): the elaborated gadget application.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.For.0.Lean.Elab.Do.ForInApp.mkCall",
    boxed
)]
pub fn for_in_app_mk_call(
    m: &mut DoElabM<'_>,
    g: ForInApp,
    r: &Syntax,
    gadget: Name,
    annotations: &LArray<TSyntax>,
) -> R<Expr> {
    if !env_contains(m, &gadget) {
        return crate::elab_decl::do_::basic::throw_error_at(
            m,
            r,
            text(
                "a loop annotation elaborates to a `vcgen` gadget; add `import Std.WP` to use it.",
            ),
        );
    }
    let xs = expr_to_syntax(m, g.xs().clone())?;
    let init = expr_to_syntax(m, g.init().clone())?;
    let body = expr_to_syntax(m, g.body().clone())?;
    let q = Q::of_core(dm::core_ctx(m));
    let ns = |s: &str| {
        q.ident(
            s,
            crate::elab_decl::quote::name_of_dotted(s),
            vec![crate::elab_decl::quote::pre_ns(s)],
        )
    };
    let scoped = q.node(
        GK_OPEN_SCOPED.get(),
        vec![
            q.atom("scoped"),
            q.null(vec![ns("Std.WP"), ns("Lean.Order")]),
        ],
    );
    let mut args = vec![xs, init, body];
    args.extend(annotations.iter().map(raw));
    let app = q_app(&q, mk_ident(gadget), args);
    let call = q.node(
        GK_TERM_OPEN.get(),
        vec![q.atom("open"), scoped, q.atom("in"), app],
    );
    let ty =
        crate::data::vocab::expr::mk_app(dm::ctx(m).monad_info().m().clone(), g.u3c3().clone());
    crate::elab::term::term_elab_m::elab_term_ensuring_type(
        dm::term(m),
        call,
        LOption::some(ty),
        true,
        false,
        LOption::none(),
    )
}

/// `destructInvariant invClause` (private): the clause's binders and body.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.For.0.Lean.Elab.Do.destructInvariant",
    boxed
)]
pub fn destruct_invariant(
    m: &mut DoElabM<'_>,
    inv_clause: TSyntax,
) -> R<lean_types::Prod<lean_obj::Obj, TSyntax>> {
    use lean_types::ProdApi;
    let s = raw(&inv_clause);
    let f = arg(&s, 1);
    // `(doLoopInvariant| invariant $_* : $ty => $_)`
    if is_kind(&s, &GK_DO_LOOP_INVARIANT)
        && is_kind(&f, &GK_BASIC_FUN)
        && matches_null(&arg(&f, 1), 1)
        && is_kind(&arg(&arg(&f, 1), 0), &GK_TYPE_SPEC)
    {
        let ty = arg(&arg(&arg(&f, 1), 0), 1);
        return crate::elab_decl::do_::basic::throw_error_at(
            m,
            &ty,
            text(
                "The `invariant` clause takes no type ascription covering all its binders; ascribe the type on an individual binder, as in `invariant (pref : List α) suff => ...`.",
            ),
        );
    }
    // `(doLoopInvariant| invariant $binders* => $body)`
    if !(is_kind(&s, &GK_DO_LOOP_INVARIANT)
        && is_kind(&f, &GK_BASIC_FUN)
        && matches_null(&arg(&f, 1), 0))
    {
        return throw_unsupported_syntax();
    }
    let binders = slean_init::core_data::init::prelude::syntax_get_args(&arg(&f, 0));
    Ok(lean_types::Prod::new(binders.into_obj(), t(arg(&f, 3))))
}

/// `mkForInPureWithInvariant g invClause h? α` (private): the loop as a
/// `forInPureWithInvariant(')` call carrying the `invariant` clause.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.For.0.Lean.Elab.Do.mkForInPureWithInvariant",
    boxed
)]
pub fn mk_for_in_pure_with_invariant(
    m: &mut DoElabM<'_>,
    g: ForInApp,
    inv_clause: TSyntax,
    h_q: &LOption<TSyntax>,
    alpha: Expr,
) -> R<Expr> {
    let p = destruct_invariant(m, inv_clause.clone())?;
    let (binders, inv_body) = (
        LArray::<Syntax>::cast_ref(&p.view().0).clone(),
        p.view().1.clone(),
    );
    let ic = raw(&inv_clause);
    let mi = dm::ctx(m).monad_info().clone();
    let h_syn: LOption<Syntax> = LOption::from_option(h_q.get().map(raw));
    check_pure_for_in(m, &ic, &h_syn, g.xs().clone(), alpha, mi)?;
    let bs: Vec<Syntax> = binders.iter().cloned().collect();
    if bs.len() < 2 {
        return crate::elab_decl::do_::basic::throw_error_at(
            m,
            &ic,
            text(
                "The `invariant` clause takes at least two binders: the elements consumed so far and the elements remaining.",
            ),
        );
    }
    let loop_binders = bs[..2].to_vec();
    let assertion_binders = larray(bs[2..].to_vec());
    let pred_q = assertion_language_q(m)?;
    check_assertion_binders(
        m,
        &ic,
        lean_obj::LString::new("invariant"),
        Nat::small(assertion_binders.len()),
        pred_q.clone(),
    )?;
    let inv_body = mk_assertion_fun(m, assertion_binders.as_obj(), inv_body, &pred_q)?;
    let sf = raw(&for_in_app_mk_state_fun(m, g.clone(), inv_body)?);
    let q = Q::of_core(dm::core_ctx(m));
    let inv_lam = t(q_fun(&q, loop_binders, sf));
    let gadget = if h_q.get().is_some() {
        name_of(&["Std", "WP", "Gadget", "forInPureWithInvariant'"])
    } else {
        name_of(&["Std", "WP", "Gadget", "forInPureWithInvariant"])
    };
    for_in_app_mk_call(m, g, &ic, gadget, &larray(vec![inv_lam]))
}

/// `mkForInLoopGadget g inv? dec?` (private): the loop of a `repeat` as the gadget call carrying
/// its annotations.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.For.0.Lean.Elab.Do.mkForInLoopGadget",
    boxed
)]
pub fn mk_for_in_loop_gadget(
    m: &mut DoElabM<'_>,
    g: ForInApp,
    inv_q: LOption<TSyntax>,
    dec_q: LOption<TSyntax>,
) -> R<LOption<Expr>> {
    let pred_q = assertion_language_q(m)?;
    let inv_arg = match inv_q.get() {
        None => None,
        Some(inv_clause) => {
            let p = destruct_invariant(m, inv_clause.clone())?;
            let (binders, inv_body) = (
                LArray::<Syntax>::cast_ref(&p.view().0).clone(),
                p.view().1.clone(),
            );
            let bs: Vec<Syntax> = binders.iter().cloned().collect();
            let exit_binder = bs.first().cloned().unwrap_or_else(Syntax::missing);
            let assertion_binders = larray(bs.get(1..).map(|s| s.to_vec()).unwrap_or_default());
            let ic = raw(inv_clause);
            check_assertion_binders(
                m,
                &ic,
                lean_obj::LString::new("invariant"),
                Nat::small(assertion_binders.len()),
                pred_q.clone(),
            )?;
            let inv_body = mk_assertion_fun(m, assertion_binders.as_obj(), inv_body, &pred_q)?;
            let n = mk_fresh_user_name(m, name_of(&["__exit"]))?;
            let exit_var = raw(&slean_init::core_data::init::meta::defs::mk_ident_from(
                &ic, n, false,
            ));
            let inv_body = if is_kind(&exit_binder, &GK_HOLE) {
                inv_body
            } else {
                // `(match $exitVar:ident with | $exitPat => $invBody)`
                let q = Q::of_core(dm::core_ctx(m));
                let alt = q.node(
                    GK_MATCH_ALT.get(),
                    vec![
                        q.atom("|"),
                        q.null(vec![q.null(vec![exit_binder])]),
                        q.atom("=>"),
                        raw(&inv_body),
                    ],
                );
                t(q.node(
                    GK_MATCH.get(),
                    vec![
                        q.atom("match"),
                        q.null(vec![]),
                        q.null(vec![]),
                        q.null(vec![q.node(
                            GK_MATCH_DISCR.get(),
                            vec![q.null(vec![]), exit_var.clone()],
                        )]),
                        q.atom("with"),
                        q.node(GK_MATCH_ALTS.get(), vec![q.null(vec![alt])]),
                    ],
                ))
            };
            // `($(mkIdent ``Std.WP.WhileInvariant.mk) fun $exitVar:ident $(g.statePat) => …)`
            let body = raw(&for_in_app_wrap_erased_projs(m, &g, inv_body)?);
            let q = Q::of_core(dm::core_ctx(m));
            let f = q_fun(&q, vec![exit_var, raw(g.state_pat())], body);
            let wim = q_app(
                &q,
                mk_ident(name_of(&["Std", "WP", "WhileInvariant", "mk"])),
                vec![f],
            );
            Some((ic, t(wim)))
        }
    };
    let var_arg = match dec_q.get() {
        None => None,
        Some(dec_clause) => {
            let s = raw(dec_clause);
            if !is_kind(&s, &GK_DO_LOOP_DECREASING) {
                return throw_unsupported_syntax();
            }
            let a = arg(&s, 1);
            // `(doLoopDecreasing| decreasing $binders* => $body)` / `(doLoopDecreasing| decreasing $measure:term)`
            let (binders, body) = if is_kind(&a, &GK_BASIC_FUN) && matches_null(&arg(&a, 1), 0) {
                (
                    slean_init::core_data::init::prelude::syntax_get_args(&arg(&a, 0)),
                    arg(&a, 3),
                )
            } else {
                (LArray::new(), a)
            };
            check_assertion_binders(
                m,
                &s,
                lean_obj::LString::new("measure"),
                Nat::small(binders.len()),
                pred_q.clone(),
            )?;
            let f = mk_assertion_fun(m, binders.as_obj(), t(body), &pred_q)?;
            Some((s, for_in_app_mk_state_fun(m, g.clone(), f)?))
        }
    };
    let (r, gadget, annotations) = match (inv_arg, var_arg) {
        (Some((r, inv)), Some((_, var))) => (r, "forInLoopWithInvariantAndVariant", vec![inv, var]),
        (Some((r, inv)), None) => (r, "forInLoopWithInvariant", vec![inv]),
        (None, Some((r, var))) => (r, "forInLoopWithVariant", vec![var]),
        (None, None) => return Ok(LOption::none()),
    };
    let e = for_in_app_mk_call(
        m,
        g,
        &r,
        name_of(&["Std", "WP", "Gadget", gadget]),
        &larray(annotations),
    )?;
    Ok(LOption::some(e))
}
