//! Port of `Lean/Elab/LetRec.lean`: `let rec`.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::let_rec::{LetRecDeclView, LetRecDeclViewApi, LetRecViewApi};
use lean_types::lean::elab::term::term_elab_m::{LetRecToLift, LetRecToLiftApi, TermStateApi as _};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::monad::{TermFamily, TermM};
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption};

type Result<T> = core::result::Result<T, Exception>;

/// `withAuxLocalDecls views k`: `k` with an auxiliary local declaration per `let rec`.
#[lean_obj::lean_export("_private.Lean.Elab.LetRec.0.Lean.Elab.Term.withAuxLocalDecls", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn with_aux_local_decls(
    m: &mut TermM<'_>,
    views: LArray<LetRecDeclView>,
    k: Obj,
) -> Result<Obj> {
    with_aux_local_decls_loop(m, views, k, lean_obj::Nat::from_u64(0), LArray::new())
}

/// `withAuxLocalDecls.loop views k i fvars`.
#[lean_obj::lean_export("_private.Lean.Elab.LetRec.0.Lean.Elab.Term.withAuxLocalDecls.loop", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn with_aux_local_decls_loop(
    m: &mut TermM<'_>,
    views: LArray<LetRecDeclView>,
    k: Obj,
    i: lean_obj::Nat,
    fvars: LArray<Expr>,
) -> Result<Obj> {
    let idx = i.to_u64().map(|v| v as usize).unwrap_or(usize::MAX);
    let Some(view) = views.get(idx).cloned() else {
        return Closure::cast_ref(&k)
            .call(m, vec![fvars.into_obj()])
            .map_err(Exception::from_obj);
    };
    let (views2, k2) = (views.clone(), k.clone());
    let (cont, _scope_cont) =
        crate::elab::scoped::scoped_monadic_fn::<TermFamily>(1, move |m, args| {
            let fvar = Expr::from_obj(args[0].clone());
            with_aux_local_decls_loop(
                m,
                views2.clone(),
                k2.clone(),
                lean_obj::Nat::from_u64(idx as u64 + 1),
                fvars.clone().push(fvar),
            )
            .map_err(|e| e.into_obj())
        });
    crate::elab::term::term_elab_m::with_aux_decl(
        m,
        view.short_decl_name().clone(),
        view.r#type().clone(),
        view.decl_name().clone(),
        cont.into_obj(),
    )
}

/// `registerLetRecsToLift views fvars values`: the `let rec`s queued for lifting (an error for a
/// name already queued).
#[lean_obj::lean_export(
    "_private.Lean.Elab.LetRec.0.Lean.Elab.Term.registerLetRecsToLift",
    boxed
)]
pub fn register_let_recs_to_lift(
    m: &mut TermM<'_>,
    views: LArray<LetRecDeclView>,
    fvars: &LArray<Expr>,
    values: &LArray<Expr>,
) -> Result<()> {
    use lean_types::lean::meta::basic::ContextApi as _;
    let curr = m.with_state(|s| s.let_recs_to_lift().clone());
    for view in views.iter() {
        if curr
            .iter()
            .any(|t| lean_types::externs::init::prelude::name_beq(t.decl_name(), view.decl_name()))
        {
            let msg = MessageData::compose(
                MessageData::compose(
                    crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                        "`",
                    )),
                    crate::data::vocab::message::message_of_name(view.decl_name().clone()),
                ),
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "` has already been declared",
                )),
            );
            crate::elab::term::term_elab_m::with_ref(m, view.r#ref(), |m| {
                crate::core::rt::monad_env::throw_error(m, msg)
            })?;
            unreachable!("throwError returns no value");
        }
    }
    let lctx = m.inner().ctx().lctx().clone();
    let local_instances = m.inner().ctx().local_instances().clone();
    let mut to_lift: Vec<LetRecToLift> = Vec::with_capacity(views.len());
    for (i, view) in views.iter().enumerate() {
        let value = crate::elab_decl::util::get_bang(
            &values,
            i,
            crate::meta::meta_tactic::calls::default_expr,
        );
        let termination =
            crate::elab::pre_definition::termination_hint::termination_hints_remember_extra_params(
                &lean_obj::Nat::from_u64(view.binder_ids().len() as u64),
                view.termination().clone(),
                &value,
            );
        let fvar = crate::elab_decl::util::get_bang(
            fvars,
            i,
            crate::meta::meta_tactic::calls::default_expr,
        );
        to_lift.push(LetRecToLift::mk(
            view.r#ref().clone(),
            crate::data::vocab::expr::fvar_id_bang(&fvar),
            view.attrs().clone(),
            view.short_decl_name().clone(),
            view.decl_name().clone(),
            view.parent_name_q().clone(),
            lctx.clone(),
            local_instances.clone(),
            view.r#type().clone(),
            value,
            crate::data::vocab::expr::mvar_id_bang(view.mvar()),
            termination,
            view.binders().clone(),
            view.doc_string_q().clone(),
        ));
    }
    m.state().update(|s| {
        let mut all = to_lift;
        all.extend(s.let_recs_to_lift().iter().cloned());
        s.with_let_recs_to_lift(List::from_vec(all))
    });
    Ok(())
}

/// `elabLetRec`: `let rec` declarations: elaborated as auxiliary local declarations, the body
/// abstracted over them and applied to the metavariables the lifted declarations will assign.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.letrec",
    decl = "Lean.Elab.Term.elabLetRec",
    lean_src = "Lean/Elab/LetRec.lean:123",
    range = "123:30-132:52",
    selection = "123:34-123:44"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabLetRec", boxed)]
pub fn elab_let_rec(
    m: &mut TermM<'_>,
    stx: &Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    let view = mk_let_rec_decl_view(m, stx)?;
    let decls = view.decls().clone();
    let aux_decls = decls.clone();
    let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<TermFamily>(1, move |m, args| {
        let fvars = LArray::<Expr>::from_obj(args[0].clone());
        (|| -> Result<Expr> {
            for (decl, fvar) in decls.iter().zip(fvars.iter()) {
                crate::elab::binders::add_local_var_info(m, decl.r#ref().clone(), fvar.clone())?;
            }
            let values = elab_let_rec_decl_values(m, view.clone())?;
            let body = crate::elab::term::term_elab_m::elab_term_ensuring_type(
                m,
                view.body().clone(),
                expected_type_q.clone(),
                true,
                true,
                LOption::none(),
            )?;
            register_let_recs_to_lift(m, decls.clone(), &fvars, &values)?;
            let mvars: Vec<Expr> = decls.iter().map(|d| d.mvar().clone()).collect();
            let lam = crate::meta::binding::exports::mk_lambda_fvars(
                m.inner_mut(),
                &fvars,
                body,
                false,
                true,
                false,
                true,
                lean_types::lean::expr::BinderInfo::from_repr(1),
            )?;
            Ok(crate::data::vocab::expr::mk_app_n(
                lam,
                &LArray::from_vec(mvars),
            ))
        })()
        .map(Value::into_obj)
        .map_err(|e| e.into_obj())
    });
    let r = with_aux_local_decls(m, aux_decls, k.into_obj())?;
    Ok(Expr::from_obj(r))
}

/// `mkLetRecDeclView letRec`: the views of a `let rec`'s declarations (names, attributes, binder
/// names, types with their metavariable placeholders, bodies, termination hints) and its body.
#[lean_obj::lean_export("_private.Lean.Elab.LetRec.0.Lean.Elab.Term.mkLetRecDeclView", boxed)]
pub fn mk_let_rec_decl_view(
    m: &mut TermM<'_>,
    let_rec: &Syntax,
) -> Result<lean_types::lean::elab::let_rec::LetRecView> {
    use crate::elab::port_util::{
        arg, get_optional, is_none, is_of_kind, text, throw_error, throw_error_at,
    };
    use lean_types::init::prelude::{Name, TSyntax};
    use lean_types::lean::elab::let_rec::{LetRecView, LetRecViewApi as _};
    use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironmentApi};
    use lean_types::{Prod, ProdApi};
    let name = |s: &[&str]| crate::elab::options::name_of(s);
    let mut decls: Vec<LetRecDeclView> = Vec::new();
    for attr_decl_stx in
        slean_init::core_data::init::meta::defs::syntax_get_sep_args(&arg(&arg(let_rec, 1), 0))
            .iter()
    {
        let doc_str_q = match get_optional(&arg(attr_decl_stx, 0)) {
            Some(d) => LOption::some(TSyntax::from_obj(d.into_obj())),
            None => LOption::none(),
        };
        let attr_opt_stx = arg(attr_decl_stx, 1);
        let attrs = if is_none(&attr_opt_stx) {
            LArray::new()
        } else {
            crate::elab::attributes::elab_decl_attrs_term(m, &arg(&attr_opt_stx, 0))?
        };
        let decl = arg(&arg(attr_decl_stx, 2), 0);
        if is_of_kind(&decl, &name(&["Lean", "Parser", "Term", "letPatDecl"])) {
            return throw_error_at(
                m,
                &decl,
                text("patterns are not allowed in 'let rec' expressions"),
            );
        }
        let is_id_decl = is_of_kind(&decl, &name(&["Lean", "Parser", "Term", "letIdDecl"]));
        if !(is_id_decl || is_of_kind(&decl, &name(&["Lean", "Parser", "Term", "letEqnsDecl"]))) {
            return Err(crate::elab::exception::unsupported_syntax_exception());
        }
        let decl_id = arg(&arg(&decl, 0), 0);
        if !slean_init::core_data::init::prelude::syntax_is_ident(&decl_id) {
            return throw_error_at(m, &decl_id, text("'let rec' expressions must be named"));
        }
        let short_decl_name = slean_init::core_data::init::prelude::syntax_get_id(&decl_id);
        let parent_name_q = crate::elab::term::term_elab_m::get_decl_name_q(m)?;
        let parent = parent_name_q.get().cloned().unwrap_or_else(Name::anonymous);
        let mut decl_name =
            slean_init::core_data::init::prelude::name_append(parent, short_decl_name.clone());
        let env = {
            use lean_types::lean::core_m::StateApi as _;
            m.inner().inner().with_state(|s| s.env().clone())
        };
        if crate::env::environment::header(&env).is_module() && !env.is_exporting() {
            decl_name = crate::core::modifiers::mk_private_name(&env, decl_name);
        }
        if decls
            .iter()
            .any(|d| lean_types::externs::init::prelude::name_beq(d.decl_name(), &decl_name))
        {
            let dn = decl_name.clone();
            let msg = crate::m!(
                "`",
                crate::data::vocab::message_format::of_const_name_port(dn, false),
                "` has already been declared"
            );
            return crate::elab::term::term_elab_m::with_ref(m, &decl_id, move |m| {
                throw_error(m, msg)
            });
        }
        let binder_stx = arg(&decl, 1);
        crate::elab::decl_checks::check_not_already_declared(m, &decl_name)?;
        // `AttributeApplicationTime.beforeElaboration`
        crate::elab::term::term_elab_m::apply_attributes_at(
            m,
            decl_name.clone(),
            attrs.clone(),
            lean_types::lean::attributes::AttributeApplicationTime::from_repr(2),
        )?;
        crate::meta::declaration_range::add_declaration_ranges_from_syntax_meta(
            m.inner_mut(),
            decl_name.clone(),
            &decl,
            (&decl_id).clone(),
        )?;
        let binders = slean_init::core_data::init::prelude::syntax_get_args(&binder_stx);
        let type_stx = crate::elab::binders_util::expand_opt_type(&decl_id, &arg(&decl, 2));
        let ts = type_stx.clone();
        let (k, _scope_k) =
            crate::elab::scoped::scoped_monadic_fn::<TermFamily>(1, move |m, args| {
                let xs = LArray::<Prod<Syntax, Expr>>::from_obj(
                    args.into_iter().next().expect("the binders"),
                );
                (|| -> Result<Prod<Expr, LArray<Syntax>>> {
                    let ty = crate::elab::term::term_elab_m::elab_type(m, ts.clone())?;
                    crate::elab::term::term_elab_m::register_custom_error_if_mvar(
                        m,
                        &ty,
                        ts.clone(),
                        crate::elab::port_util::coerced_text(
                            "failed to infer 'let rec' declaration type",
                        ),
                    )?;
                    let binder_ids: Vec<Syntax> = xs.iter().map(|p| p.fst().clone()).collect();
                    let fvars: Vec<Expr> = xs.iter().map(|p| p.snd().clone()).collect();
                    let ty = crate::meta::binding::exports::mk_forall_fvars(
                        m.inner_mut(),
                        &LArray::from_vec(fvars),
                        ty,
                        false,
                        true,
                        true,
                        lean_types::lean::expr::BinderInfo::Implicit,
                    )?;
                    Ok(Prod::new(ty, LArray::from_vec(binder_ids)))
                })()
                .map(Value::into_obj)
                .map_err(|e| e.into_obj())
            });
        let r = crate::elab::binders::elab_binders_ex_as::<Prod<Expr, LArray<Syntax>>>(
            m,
            binders,
            k.into_obj(),
        )?;
        let (ty, binder_ids) = (r.fst().clone(), r.snd().clone());
        let mvar = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
            m.inner_mut(),
            LOption::some(ty.clone()),
            lean_types::lean::metavar_context::MetavarKind::from_repr(2),
            Name::anonymous(),
        )?;
        let val_stx = if is_id_decl {
            arg(&decl, 4)
        } else {
            let (d, alts) = (decl.clone(), arg(&decl, 3));
            let (action, _scope_action) = crate::elab::scoped::scoped_fn(2, move |args| {
                let mut it = args.into_iter();
                let ctx =
                    lean_types::init::prelude::Context::from_obj(it.next().expect("macro context"));
                let st =
                    lean_types::init::prelude::State::from_obj(it.next().expect("macro state"));
                crate::elab::binders::expand_match_alts_into_match(&d, alts.clone(), true, &ctx, st)
                    .into_obj()
            });
            Syntax::from_obj(crate::elab::util::lift_macro_m(m, &action.into_obj())?)
        };
        let termination = crate::elab::pre_definition::termination_hint::elab_termination_hints_t(
            m,
            arg(attr_decl_stx, 3),
        )?;
        decls.push(LetRecDeclView::mk(
            decl_id,
            attrs,
            short_decl_name,
            decl_name,
            parent_name_q,
            binder_ids,
            binder_stx,
            ty,
            mvar,
            val_stx,
            termination,
            doc_str_q,
        ));
    }
    Ok(LetRecView::mk(LArray::from_vec(decls), arg(let_rec, 3)))
}

/// `elabLetRecDeclValues view`: each declaration's body elaborated against its type, under its
/// binders and its declaration name (with a body info node), as a lambda.
#[lean_obj::lean_export(
    "_private.Lean.Elab.LetRec.0.Lean.Elab.Term.elabLetRecDeclValues",
    boxed
)]
pub fn elab_let_rec_decl_values(
    m: &mut TermM<'_>,
    view: lean_types::lean::elab::let_rec::LetRecView,
) -> Result<LArray<Expr>> {
    let mut values: Vec<Expr> = Vec::new();
    for decl in view.decls().iter() {
        let binder_ids = decl.binder_ids().clone();
        let (ctx, xs, ty) = crate::elab::port_util::forall_bounded_telescope_ctx(
            m.inner_mut(),
            decl.r#type().clone(),
            Some(binder_ids.len()),
            true,
            false,
        )?;
        let (decl2, xs2) = (decl.clone(), xs.clone());
        let value =
            crate::elab::term::term_elab_m::with_meta_ctx(m, &ctx, move |m| -> Result<Expr> {
                for (i, id) in binder_ids.iter().enumerate() {
                    let x = xs2.get(i).cloned().unwrap_or_else(|| {
                        use lean_types::init::prelude::InhabitedApi;
                        crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                            .get()
                            .default()
                            .clone()
                    });
                    crate::elab::binders::add_local_var_info(m, id.clone(), x)?;
                }
                let (d3, xs3, ty3) = (decl2.clone(), xs2.clone(), ty.clone());
                crate::elab::port_util::with_decl_name(m, decl2.decl_name().clone(), move |m| {
                    let val_stx = d3.val_stx().clone();
                    let (vs1, vs2, vs3) = (val_stx.clone(), val_stx.clone(), val_stx.clone());
                    let (xs4, ty4) = (xs3.clone(), ty3.clone());
                    let (x, _scope_x) =
                        crate::elab::scoped::scoped_monadic_fn::<TermFamily>(0, move |m, _| {
                            (|| -> Result<Expr> {
                                let value =
                                    crate::elab::term::term_elab_m::elab_term_ensuring_type(
                                        m,
                                        vs1.clone(),
                                        LOption::some(ty4.clone()),
                                        true,
                                        true,
                                        LOption::none(),
                                    )?;
                                crate::meta::binding::exports::mk_lambda_fvars(
                                    m.inner_mut(),
                                    &xs4,
                                    value,
                                    false,
                                    true,
                                    false,
                                    true,
                                    lean_types::lean::expr::BinderInfo::Implicit,
                                )
                            })()
                            .map(Value::into_obj)
                            .map_err(|e| e.into_obj())
                        });
                    let (mk_info, _scope_mk_info) =
                        crate::elab::scoped::scoped_monadic_fn::<TermFamily>(1, move |_m, args| {
                            let e = Expr::from_obj(args.into_iter().next().expect("the value"));
                            let info = crate::elab::term::term_elab_m::mk_body_info(
                                vs2.clone(),
                                LOption::some(e),
                            );
                            Ok(<lean_types::init::core::Sum<
                                lean_types::lean::elab::info_tree::types::Info,
                                Obj,
                            > as lean_types::init::core::SumApi<_, _>>::inl(
                                info
                            )
                            .into_obj())
                        });
                    let (mk_info_on_error, _scope_mk_info_on_error) =
                        crate::elab::scoped::scoped_monadic_fn::<TermFamily>(0, move |_m, _| {
                            Ok(crate::elab::term::term_elab_m::mk_body_info(
                                vs3.clone(),
                                LOption::none(),
                            )
                            .into_obj())
                        });
                    crate::elab::term::term_elab_m::with_info_context_prime(
                        m,
                        val_stx,
                        x.into_obj(),
                        mk_info.into_obj(),
                        mk_info_on_error.into_obj(),
                    )
                })
            })?;
        values.push(value);
    }
    Ok(LArray::from_vec(values))
}
