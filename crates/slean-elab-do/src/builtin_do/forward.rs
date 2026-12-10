//! Port of Lean v4.36.0's `src/Lean/Elab/BuiltinDo/Forward.lean` (Copyright (c) 2026 Lean FRO
//! LLC, Apache 2.0; author Sebastian Graf): `do←` bodies forwarding their effects. An
//! application with a `do←` argument reaches `tryElabForwardApp?`'s syntax quotations, so it is
//! built through [`crate::quote`].

use crate::dm::{self, DoElabM, R, name_of, text};
use crate::quote::Q;
use lean_obj::{LArray, Value};
use lean_types::init::prelude::{Syntax, TSyntax};
use lean_types::lean::elab::r#do::basic::DoElemCont;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::monad::{MetaM, TermM};
use lean_types::{Option as LOption, OptionApi};

/// `elabDoForward`: `do←` outside of a wrapper's last argument is an error.
pub fn elab_do_forward(m: &mut TermM<'_>, _stx: &Syntax, _ty: &LOption<Expr>) -> R<Expr> {
    crate::do_::basic::term_throw_error(
        m,
        text(
            "`do←` may only appear as the last argument of a function application inside an enclosing `do` block, optionally inside a `fun` binder",
        ),
    )
}

/// `forwardHint headApp reason`.
pub fn forward_hint(head_app: TSyntax, reason: MessageData) -> MessageData {
    dm::msg(vec![
        text("`"),
        dm::of_syntax(&Syntax::from_obj(head_app.into_obj())),
        text("` is not a valid `do←` wrapper: "),
        reason,
        text(
            ". The wrapper must have type `(… → m α) → m α` for some `α` that is universally quantified in the wrapper's signature and does not appear elsewhere.",
        ),
    ])
}

/// `tryElabForwardApp? e dec`: `none` unless `e` applies a wrapper to a `do←` body.
pub fn try_elab_forward_app_q(
    m: &mut DoElabM<'_>,
    e: TSyntax,
    dec: DoElemCont,
) -> R<LOption<Expr>> {
    use lean_types::BoxedApi;
    use lean_types::lean::elab::r#do::forward_syntax::ForwardArgApi;
    let Some(p) = crate::do_::forward_syntax::forward_match_app_q(e)
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let (head_app, fwd_arg) = (p.view().0.clone(), p.view().1.clone());
    let head = Syntax::from_obj(head_app.clone().into_obj());
    // `controlAtTermElabM fun _ => withFreshMacroScope do …`
    let (forwarded, probe_expr) = dm::with_fresh_macro_scope(m, |m| -> R<(Expr, Expr)> {
        let q = Q::of_core(dm::core_ctx(m));
        // `(?forwarded)`
        let forwarded_stx = q.node(
            K_SYNTHETIC_HOLE.get(),
            vec![
                q.atom("?"),
                q.ident("forwarded", name_of(&["forwarded"]), vec![]),
            ],
        );
        let forwarded = lean_calls::lean::elab::term::term_elab_m::elab_term(
            dm::term(m),
            forwarded_stx.clone(),
            LOption::none(),
            true,
            true,
        )?;
        // `($headApp $forwardedStx)`
        let app = q.node(K_APP.get(), vec![head.clone(), q.null(vec![forwarded_stx])]);
        let probe = lean_calls::lean::elab::term::term_elab_m::elab_term(
            dm::term(m),
            app,
            LOption::none(),
            true,
            true,
        )?;
        Ok((forwarded, probe))
    })?;
    validate_forwarder(dm::meta(m), head_app, forwarded.clone(), probe_expr.clone())?;
    let body_info = crate::do_::infer_control_info::of_seq(dm::term(m), fwd_arg.body().clone())?;
    let forwarder = crate::do_::control::effect_forwarder_of_cont(m, &body_info, dec)?;
    // `controlAtTermElabM fun runInBase => do …`
    // The binders take their types from the wrapper's body slot.
    let ty = lean_calls::lean::meta::basic::infer_type(dm::meta(m), forwarded.clone())?;
    let slot_type =
        lean_calls::lean::elab::term::term_elab_m::term_instantiate_mvars(dm::term(m), ty)?;
    // `(← `(_))`
    let hole = {
        let q = Q::of_core(dm::core_ctx(m));
        q.node(K_HOLE.get(), vec![q.atom("_")])
    };
    let binders: LArray<Syntax> = fwd_arg.binders().iter().fold(LArray::new(), |a, b| {
        a.push(Syntax::from_obj(b.clone().into_obj()))
    });
    let x = lean_obj::closure::Closure::from_fn_local(2, move |args| {
        lean_calls::lean::elab::binders::expand_fun_binders(
            &binders,
            hole.clone(),
            lean_types::init::prelude::Context::cast_ref(&args[0]),
            lean_types::init::prelude::State::from_obj(args[1].clone()),
        )
        .into_obj()
    });
    let r = lean_types::Prod::<LArray<Syntax>, lean_types::Prod<Syntax, lean_types::Boxed<bool>>>::from_obj(
        lean_calls::lean::elab::r#do::legacy::lift_macro_m_legacy(dm::term(m), x.into_obj())?,
    );
    let (binders, rest) = r.view();
    let is_pattern = rest.view().1.get();
    if is_pattern {
        return crate::do_::basic::term_throw_error(
            dm::term(m),
            text(
                "A `do←` binder must be a variable. Bind a variable and `match` on it in the body.",
            ),
        );
    }
    let ctx = dm::ctx(m).clone();
    let (fw, body) = (forwarder.clone(), fwd_arg.body().clone());
    let k = dm::term_fn(ctx, 2, move |m, args| {
        let bs_expr = LArray::<Expr>::from_obj(args[0].clone());
        let b = body.clone();
        let lifted = crate::do_::control::effect_forwarder_lift_r(m, fw.clone(), move |m, dec| {
            crate::do_::basic::elab_do_seq(m, b, dec, true)
        })?;
        Ok(crate::do_::basic::mk_lambda_fvars(m, &bs_expr, lifted)?.into_obj())
    });
    let lifted_body: Expr = lean_calls::lean::elab::binders::elab_fun_binders(
        dm::term(m),
        binders,
        LOption::some(slot_type),
        k.into_obj(),
    )?;
    let mvar_id = lean_calls::lean::expr::mvar_id_bang(&forwarded);
    if !lean_calls::lean::meta::basic::checked_assign(dm::meta(m), mvar_id, lifted_body)? {
        return crate::do_::basic::throw_error(
            m,
            text("the lifted body's type does not match the wrapper's body slot type"),
        );
    }
    // NB: No `withDeadCode` wrap on `restoreCont`'s result, because it is unclear whether `body`
    // is even called.
    let dec = crate::do_::control::effect_forwarder_restore_cont(m, forwarder)?;
    Ok(LOption::some(
        crate::do_::basic::do_elem_cont_mk_bind_unless_pure(m, dec, probe_expr)?,
    ))
}

static K_SYNTHETIC_HOLE: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "syntheticHole"]));
static K_APP: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "app"]));
static K_HOLE: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "hole"]));

/// `validateForwarder headApp forwarded probeExpr`: `headApp ?forwarded` has the shape `do←`
/// needs (its result type `m α` for an unassigned `α`, matching the forwarded slot's, and `α`
/// nowhere else).
pub fn validate_forwarder(
    m: &mut MetaM<'_>,
    head_app: TSyntax,
    forwarded: Expr,
    probe_expr: Expr,
) -> R<()> {
    use lean_types::lean::expr::ExprView;
    fn reject<T>(m: &mut MetaM<'_>, head_app: &TSyntax, reason: MessageData) -> R<T> {
        lean_calls::lean::elab::builtin_do::forward::throw_error_fwd(
            m,
            forward_hint(head_app.clone(), reason),
        )?;
        unreachable!("throwError returns no value")
    }
    let probe_ty = lean_calls::lean::meta::basic::infer_type(m, probe_expr.clone())?;
    let probe_ty = slean_meta::basic::MetaOps::instantiate_mvars(m, probe_ty);
    let probe_type = lean_calls::lean::meta::basic::whnf_d(m, probe_ty)?;
    let ExprView::App { arg: alpha_ret, .. } = probe_type.view() else {
        let msg = dm::msg(vec![
            text("its return type `"),
            dm::of_expr(&probe_type),
            text("` is not of the form `m α`"),
        ]);
        return reject(m, &head_app, msg);
    };
    let alpha_ret = alpha_ret.clone();
    if !lean_calls::lean::expr::is_m_var(&alpha_ret) {
        return reject(
            m,
            &head_app,
            text("its return type pins `α` to a concrete type"),
        );
    }
    let alpha_id = lean_calls::lean::expr::mvar_id_bang(&alpha_ret);
    // `argMentionsAlpha arg`
    let arg_mentions_alpha = move |m: &mut MetaM<'_>, arg: Expr| -> R<Option<Expr>> {
        let ty = lean_calls::lean::meta::basic::infer_type(m, arg)?;
        let i = slean_meta::basic::MetaOps::instantiate_mvars(m, ty.clone());
        // `(← instantiateMVars ty).findMVar? (· == alphaRet.mvarId!) |>.isSome`
        if find_mvar(&i, &alpha_id) {
            Ok(Some(ty))
        } else {
            Ok(None)
        }
    };
    let ama = std::rc::Rc::new(arg_mentions_alpha);
    let fwd_ty = lean_calls::lean::meta::basic::infer_type(m, forwarded.clone())?;
    let (pt, ha, ama1) = (probe_type.clone(), head_app.clone(), ama.clone());
    let k1 = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(
        2,
        move |m, args| {
            let r = (|| -> R<()> {
                let args_ = LArray::<Expr>::from_obj(args[0].clone());
                let body = Expr::from_obj(args[1].clone());
                let b = slean_meta::basic::MetaOps::instantiate_mvars(m, body);
                let b = lean_calls::lean::meta::basic::whnf_d(m, b)?;
                if !lean_calls::lean::meta::basic::is_def_eq(m, pt.clone(), b)? {
                    return reject(
                        m,
                        &ha,
                        text("the forwarded body's `α` differs from the wrapper's return `α`"),
                    );
                }
                for arg in args_.iter() {
                    if let Some(ty) = ama1(m, arg.clone())? {
                        let msg = dm::msg(vec![
                            text("`α` appears in the forwarded body's input type `"),
                            dm::of_expr(&ty),
                            text("`"),
                        ]);
                        return reject(m, &ha, msg);
                    }
                }
                Ok(())
            })();
            r.map(|()| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
        },
    );
    lean_calls::lean::elab::builtin_do::forward::forall_telescope_reducing_fwd(
        m,
        fwd_ty,
        k1.into_obj(),
        false,
        false,
    )?;
    let fn_ty = lean_calls::lean::meta::basic::infer_type(
        m,
        lean_calls::lean::expr::get_app_fn(&probe_expr),
    )?;
    let (pe, fw, ha, ama2) = (
        probe_expr.clone(),
        forwarded.clone(),
        head_app.clone(),
        ama.clone(),
    );
    let k2 = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(
        2,
        move |m, args| {
            let r = (|| -> R<()> {
                let fvars = LArray::<Expr>::from_obj(args[0].clone());
                let app_args = lean_calls::lean::expr::get_app_args(pe.clone());
                for (fvar, app_arg) in fvars.iter().zip(app_args.iter()) {
                    let decl = lean_calls::lean::meta::basic::f_var_id_get_decl(
                        m,
                        crate::do_::basic::fvar_id_bang(fvar),
                    )?;
                    if lean_calls::lean::local_context::binder_info(&decl) != 0 {
                        continue;
                    }
                    let app_arg_inst =
                        slean_meta::basic::MetaOps::instantiate_mvars(m, app_arg.clone());
                    if lean_calls::lean::expr::eqv(&app_arg_inst, &fw) {
                        continue;
                    }
                    if let Some(ty) = ama2(m, app_arg_inst)? {
                        let msg = dm::msg(vec![
                            text("`α` appears in an applied explicit argument of type `"),
                            dm::of_expr(&ty),
                            text("`"),
                        ]);
                        return reject(m, &ha, msg);
                    }
                }
                Ok(())
            })();
            r.map(|()| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
        },
    );
    lean_calls::lean::elab::builtin_do::forward::forall_telescope_reducing_fwd(
        m,
        fn_ty,
        k2.into_obj(),
        false,
        false,
    )?;
    Ok(())
}

/// `(e.findMVar? (· == id)).isSome`.
fn find_mvar(e: &Expr, id: &lean_types::lean::expr::MVarId) -> bool {
    use lean_types::lean::expr::{ExprView, MVarIdApi};
    if !lean_calls::lean::expr::has_m_var(e) {
        return false;
    }
    match e.view() {
        ExprView::Mvar { mvar_id } => dm::name_eq(mvar_id.name(), id.name()),
        ExprView::App { r#fn, arg } => find_mvar(r#fn, id) || find_mvar(arg, id),
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => find_mvar(binder_type, id) || find_mvar(body, id),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => find_mvar(r#type, id) || find_mvar(value, id) || find_mvar(body, id),
        ExprView::Mdata { expr, .. } => find_mvar(expr, id),
        ExprView::Proj { r#struct, .. } => find_mvar(r#struct, id),
        _ => false,
    }
}
