//! Port of Lean v4.37.0's `src/Lean/Elab/BuiltinDo/Forward.lean` (Copyright (c) 2026 Lean FRO
//! LLC, Apache 2.0; author Sebastian Graf): `do←` bodies forwarding their effects. An
//! application with a `do←` argument reaches `tryElabForwardApp?`'s syntax quotations, so it is
//! built through [`crate::elab_decl::quote`].

use crate::elab_decl::dm::{self, DoElabM, R, name_of, text};
use crate::elab_decl::quote::Q;
use lean_obj::{LArray, Value};
use lean_types::init::prelude::{Syntax, TSyntax};
use lean_types::lean::elab::r#do::basic::DoElemCont;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::monad::{MetaM, TermM};
use lean_types::{Option as LOption, OptionApi};

/// `elabDoForward`: `do←` outside of a wrapper's last argument is an error.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.doForward",
    decl = "Lean.Elab.Do.elabDoForward",
    lean_src = "Lean/Elab/BuiltinDo/Forward.lean:21"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoForward", boxed, red_arg(x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_do_forward(m: &mut TermM<'_>, _stx: &Syntax, _ty: &LOption<Expr>) -> R<Expr> {
    crate::elab_decl::do_::basic::term_throw_error(
        m,
        text(
            "`do←` may only appear as the last argument of a function application inside an enclosing `do` block, optionally inside a `fun` binder",
        ),
    )
}

/// `forwardHint headApp reason`.
#[lean_obj::lean_export("_private.Lean.Elab.BuiltinDo.Forward.0.Lean.Elab.Do.forwardHint")]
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
#[lean_obj::lean_export("Lean.Elab.Do.tryElabForwardApp?", boxed)]
pub fn try_elab_forward_app_q(
    m: &mut DoElabM<'_>,
    e: TSyntax,
    dec: DoElemCont,
) -> R<LOption<Expr>> {
    use lean_types::BoxedApi;
    use lean_types::lean::elab::r#do::forward_syntax::ForwardArgApi;
    let Some(p) = crate::elab_decl::do_::forward_syntax::forward_match_app_q(e)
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
        let forwarded = crate::elab::term::term_elab_m::elab_term(
            dm::term(m),
            forwarded_stx.clone(),
            LOption::none(),
            true,
            true,
        )?;
        // `($headApp $forwardedStx)`
        let app = q.node(K_APP.get(), vec![head.clone(), q.null(vec![forwarded_stx])]);
        let probe = crate::elab::term::term_elab_m::elab_term(
            dm::term(m),
            app,
            LOption::none(),
            true,
            true,
        )?;
        Ok((forwarded, probe))
    })?;
    validate_forwarder(dm::meta(m), head_app, forwarded.clone(), probe_expr.clone())?;
    let body_info =
        crate::elab_decl::do_::infer_control_info::of_seq(dm::term(m), fwd_arg.body().clone())?;
    let forwarder = crate::elab_decl::do_::control::effect_forwarder_of_cont(m, &body_info, dec)?;
    // `controlAtTermElabM fun runInBase => do …`
    let raw_binders: LArray<Syntax> = fwd_arg.binders().iter().fold(LArray::new(), |a, b| {
        a.push(Syntax::from_obj(b.clone().into_obj()))
    });
    let (binders, slot_type_q) = {
        // The binders take their types from the wrapper's body slot.
        let ty = crate::meta::infer_type::exports::infer_type_imp(dm::meta(m), forwarded.clone())?;
        let slot_type = crate::elab::term::term_elab_m::instantiate_mvars_spec(dm::term(m), ty)?;
        // `(← `(_))`
        let hole = {
            let q = Q::of_core(dm::core_ctx(m));
            q.node(K_HOLE.get(), vec![q.atom("_")])
        };
        let binders = raw_binders;
        let x = lean_obj::closure::Closure::from_fn_local(2, move |args| {
            crate::elab::binders::expand_fun_binders(
                &binders,
                hole.clone(),
                lean_types::init::prelude::Context::cast_ref(&args[0]),
                lean_types::init::prelude::State::from_obj(args[1].clone()),
            )
            .into_obj()
        });
        let r = lean_types::Prod::<LArray<Syntax>, lean_types::Prod<Syntax, lean_types::Boxed<bool>>>::from_obj(
            crate::elab::util::lift_macro_m(dm::term(m), &x.into_obj())?,
        );
        let (binders, rest) = r.view();
        let is_pattern = rest.view().1.get();
        if is_pattern {
            return crate::elab_decl::do_::basic::term_throw_error(
                dm::term(m),
                text(
                    "A `do←` binder must be a variable. Bind a variable and `match` on it in the body.",
                ),
            );
        }
        // Lean v4.38 (`Forward.lean`, lean4#17048): reject shadowing mutable variables in `do←` binders.
        let mut shadowed_check: Vec<TSyntax> = Vec::new();
        for b in binders.iter() {
            if matches!(
                b.view(),
                lean_types::init::prelude::SyntaxView::Ident { .. }
            ) {
                shadowed_check.push(TSyntax::from_obj(b.clone().into_obj()));
            } else {
                let a1 = slean_init::core_data::init::prelude::syntax_get_arg(
                    b,
                    &lean_obj::Nat::small(1),
                );
                for sub in slean_init::core_data::init::prelude::syntax_get_args(&a1).iter() {
                    if matches!(
                        sub.view(),
                        lean_types::init::prelude::SyntaxView::Ident { .. }
                    ) {
                        shadowed_check.push(TSyntax::from_obj(sub.clone().into_obj()));
                    }
                }
            }
        }
        if !shadowed_check.is_empty() {
            crate::elab_decl::do_::basic::check_mut_vars_for_shadowing(
                m,
                &LArray::from_vec(shadowed_check),
            )?;
        }
        (
            binders.clone(),
            LOption::some(::lean_obj::retype(slot_type)),
        )
    };
    let ctx = dm::ctx(m).clone();
    let (fw, body) = (forwarder.clone(), fwd_arg.body().clone());
    let k = dm::term_fn(ctx, 2, move |m, args| {
        let bs_expr = LArray::<Expr>::from_obj(args[0].clone());
        let b = body.clone();
        let lifted = crate::elab_decl::do_::control::effect_forwarder_lift_r(
            m,
            fw.clone(),
            move |m, dec| crate::elab_decl::do_::basic::elab_do_seq(m, b, dec, true),
        )?;
        Ok(crate::elab_decl::do_::basic::mk_lambda_fvars(m, &bs_expr, lifted)?.into_obj())
    });
    let lifted_body: Expr = ::lean_obj::retype(crate::elab::binders::elab_fun_binders(
        dm::term(m),
        &binders,
        slot_type_q,
        k.into_obj(),
    )?);
    let mvar_id = crate::data::vocab::expr::mvar_id_bang(&forwarded);
    if !crate::meta::expr_def_eq::exports::checked_assign_impl(dm::meta(m), mvar_id, lifted_body)? {
        return crate::elab_decl::do_::basic::throw_error(
            m,
            text("the lifted body's type does not match the wrapper's body slot type"),
        );
    }
    // NB: No `withDeadCode` wrap on `restoreCont`'s result, because it is unclear whether `body`
    // is even called.
    let dec = crate::elab_decl::do_::control::effect_forwarder_restore_cont(m, forwarder)?;
    Ok(LOption::some(
        crate::elab_decl::do_::basic::do_elem_cont_mk_bind_unless_pure(m, dec, probe_expr)?,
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.Forward.0.Lean.Elab.Do.validateForwarder",
    boxed
)]
pub fn validate_forwarder(
    m: &mut MetaM<'_>,
    head_app: TSyntax,
    forwarded: Expr,
    probe_expr: Expr,
) -> R<()> {
    use lean_types::lean::expr::ExprView;
    fn reject<T>(m: &mut MetaM<'_>, head_app: &TSyntax, reason: MessageData) -> R<T> {
        crate::meta::synth_instance::throw_error(m, forward_hint(head_app.clone(), reason))
    }
    let probe_ty = crate::meta::infer_type::exports::infer_type_imp(m, probe_expr.clone())?;
    let probe_ty = crate::meta::basic::MetaOps::instantiate_mvars(m, probe_ty);
    let probe_type = crate::meta::meta_basic::exports::whnf_d(m, probe_ty)?;
    let ExprView::App { arg: alpha_ret, .. } = probe_type.view() else {
        let msg = dm::msg(vec![
            text("its return type `"),
            dm::of_expr(&probe_type),
            text("` is not of the form `m α`"),
        ]);
        return reject(m, &head_app, msg);
    };
    let alpha_ret = alpha_ret.clone();
    if !crate::data::vocab::expr::is_mvar(&alpha_ret) {
        return reject(
            m,
            &head_app,
            text("its return type pins `α` to a concrete type"),
        );
    }
    let alpha_id = crate::data::vocab::expr::mvar_id_bang(&alpha_ret);
    // `argMentionsAlpha arg`
    let arg_mentions_alpha = move |m: &mut MetaM<'_>, arg: Expr| -> R<Option<Expr>> {
        let ty = crate::meta::infer_type::exports::infer_type_imp(m, arg)?;
        let i = crate::meta::basic::MetaOps::instantiate_mvars(m, ty.clone());
        // `(← instantiateMVars ty).findMVar? (· == alphaRet.mvarId!) |>.isSome`
        if find_mvar(&i, &alpha_id) {
            Ok(Some(ty))
        } else {
            Ok(None)
        }
    };
    let ama = std::rc::Rc::new(arg_mentions_alpha);
    let fwd_ty = crate::meta::infer_type::exports::infer_type_imp(m, forwarded.clone())?;
    let (pt, ha, ama1) = (probe_type.clone(), head_app.clone(), ama.clone());
    // the telescope's body under its binders, as a Rust continuation
    crate::meta::basic::MetaOps::forall_telescope_reducing(
        m,
        fwd_ty,
        false,
        false,
        |m, args_, body| -> R<()> {
            let b = crate::meta::basic::MetaOps::instantiate_mvars(m, body);
            let b = crate::meta::meta_basic::exports::whnf_d(m, b)?;
            if !crate::meta::basic_misc::exports::is_def_eq(m, pt.clone(), b)? {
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
        },
    )?;
    let fn_ty = crate::meta::infer_type::exports::infer_type_imp(
        m,
        crate::data::vocab::expr::get_app_fn(&probe_expr),
    )?;
    let (pe, fw, ha, ama2) = (
        probe_expr.clone(),
        forwarded.clone(),
        head_app.clone(),
        ama.clone(),
    );
    crate::meta::basic::MetaOps::forall_telescope_reducing(
        m,
        fn_ty,
        false,
        false,
        |m, fvars, _body| -> R<()> {
            let app_args = crate::data::vocab::expr::get_app_args(pe.clone());
            for (fvar, app_arg) in fvars.iter().zip(app_args.iter()) {
                let decl = crate::meta::meta_basic::exports::fvar_id_get_decl(
                    m,
                    crate::elab_decl::do_::basic::fvar_id_bang(fvar),
                )?;
                if (crate::data::vocab::local_context::binder_info(&decl) as u8) != 0 {
                    continue;
                }
                let app_arg_inst =
                    crate::meta::basic::MetaOps::instantiate_mvars(m, app_arg.clone());
                if slean_leanobj::expr_eq::expr_eqv(&app_arg_inst, &fw) {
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
        },
    )?;
    Ok(())
}

/// `(e.findMVar? (· == id)).isSome`.
fn find_mvar(e: &Expr, id: &lean_types::lean::expr::MVarId) -> bool {
    use lean_types::lean::expr::{ExprView, MVarIdApi};
    if !crate::data::vocab::expr::has_mvar(e) {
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
