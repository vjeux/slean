//! Port of Lean v4.35.0's `src/Lean/Elab/Coinductive.lean` (Copyright 2025 Lean FRO, LLC, Apache
//! 2.0; author Wojciech Różowski): the `coinductive` keyword after the flat inductives are in the
//! environment. The predicates are defined through `partialFixpoint` over the flat inductives'
//! existential forms, then each gets its unfolding lemma, the user's constructors and a `casesOn`.
//! The trace class registration (`builtin_initialize`) is compiler-ir's.

use crate::elab_decl::term;
use crate::elab_decl::util::*;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::declaration::{
    ConstantValApi, ConstructorVal, ConstructorValApi, DefinitionVal, InductiveVal, InductiveValApi,
};
use lean_types::lean::elab::coinductive::{CoinductiveElabData, CoinductiveElabDataApi};
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::message::MessageData;
use lean_types::monad::{MetaM, TermM};
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi, ProdApi};
use slean_base::names::NameLit;

names! {
    ELAB_COINDUCTIVE = "Elab.coinductive";
}

/// `addFunctorPostfix n`: `n ++ `_functor`.
#[lean_obj::lean_export("Lean.Elab.Command.addFunctorPostfix")]
pub fn add_functor_postfix(n: Name) -> Name {
    slean_init::core_data::init::prelude::name_append(n, name_of(name!("_functor")))
}

/// `removeFunctorPostfix n`: `n.modifyBase Name.getPrefix` (the base name's last component
/// dropped, macro scopes kept).
#[lean_obj::lean_export("Lean.Elab.Command.removeFunctorPostfix")]
pub fn remove_functor_postfix(n: Name) -> Name {
    use lean_types::init::prelude::MacroScopesViewApi;
    if slean_init::core_data::init::prelude::name_has_macro_scopes(&n) {
        let view = slean_init::core_data::init::prelude::extract_macro_scopes(n);
        let base = crate::data::data::name::get_prefix(view.name());
        slean_init::core_data::init::prelude::macro_scopes_view_review(view.with_name(base))
    } else {
        crate::data::data::name::get_prefix(&n)
    }
}

/// `removeFunctorPostfixInCtor n`: a constructor name's namespace without the `_functor` postfix
/// (`panic!` on a non-string name).
#[lean_obj::lean_export("Lean.Elab.Command.removeFunctorPostfixInCtor")]
pub fn remove_functor_postfix_in_ctor(n: Name) -> Name {
    use lean_types::init::prelude::NameView;
    match n.view() {
        NameView::Str { pre, str } => Name::str(remove_functor_postfix(pre.clone()), str.clone()),
        _ => {
            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.Elab.Coinductive"),
                &LString::new("Lean.Elab.Command.removeFunctorPostfixInCtor"),
                nat(126),
                nat(13),
                &LString::new("UnexpectedName"),
            );
            panic_with(msg, Name::anonymous())
        }
    }
}

/// `{}`: the default `Rewrite.Config` (reducible transparency, offset constraints, every
/// occurrence, non-dependent goals first).
fn rewrite_config_default() -> lean_types::init::meta::defs::Config {
    use lean_types::init::meta::defs::{ApplyNewGoals, Config, ConfigApi};
    use lean_types::init::meta_types::{Occurrences, OccurrencesApi, TransparencyMode};
    Config::mk(
        TransparencyMode::Reducible,
        true,
        Occurrences::all(),
        ApplyNewGoals::NonDependentFirst,
    )
}

/// `rewriteGoalUsingEq goal eq symm`: the goal's target rewritten with `eq`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Coinductive.0.Lean.Elab.Command.rewriteGoalUsingEq",
    boxed
)]
pub fn rewrite_goal_using_eq(m: &mut MetaM<'_>, goal: MVarId, eq: Expr, symm: bool) -> R<MVarId> {
    use lean_types::lean::meta::tactic::rewrite::RewriteResultApi;
    let ty = crate::tactic::meta::tactic::util::exports::get_type(m, goal.clone())?;
    let r = crate::tactic::meta::tactic::rewrite::exports::rewrite(
        m,
        goal.clone(),
        ty,
        eq,
        symm,
        rewrite_config_default(),
    )?;
    crate::tactic::meta::tactic::replace::exports::replace_target_eq(
        m,
        goal,
        r.e_new().clone(),
        r.eq_proof().clone(),
    )
}

/// `mkDefinitionValInferringUnsafe name levelParams type value hints` (unsafe when the type or
/// the value uses an unsafe constant).
fn mk_definition_val_inferring_unsafe(
    m: &mut MetaM<'_>,
    name: Name,
    level_params: List<Name>,
    ty: Expr,
    value: Expr,
    hints: lean_types::lean::declaration::ReducibilityHints,
) -> DefinitionVal {
    use crate::core::rt::CoreOps;
    use lean_types::lean::declaration::{ConstantVal, DefinitionSafety, DefinitionValApi};
    let env = m.inner().env().clone();
    let is_unsafe = crate::env::environment::has_unsafe(env.clone(), &ty)
        || crate::env::environment::has_unsafe(env, &value);
    let safety = if is_unsafe {
        DefinitionSafety::Unsafe
    } else {
        DefinitionSafety::Safe
    };
    DefinitionVal::mk(
        ConstantVal::mk(name.clone(), level_params, ty),
        value,
        hints,
        safety,
        List::from_vec(vec![name]),
    )
}

/// `addDecl (.defnDecl (← mkDefinitionValInferringUnsafe name levelParams type value .opaque))`.
fn add_opaque_defn(
    m: &mut MetaM<'_>,
    name: Name,
    level_params: List<Name>,
    ty: Expr,
    value: Expr,
) -> R<()> {
    use lean_types::lean::declaration::{
        Declaration, DeclarationApi, ReducibilityHints, ReducibilityHintsApi,
    };
    let val = mk_definition_val_inferring_unsafe(
        m,
        name,
        level_params,
        ty,
        value,
        ReducibilityHints::opaque(),
    );
    crate::env::add_decl::add_decl(m.inner_mut(), Declaration::defn_decl(val), false)?;
    Ok(())
}

/// `infos[0]!`.
fn first_info(infos: &LArray<InductiveVal>) -> InductiveVal {
    get_bang(infos, 0, || {
        crate::lean_globals::lean::declaration::INST_INHABITED_INDUCTIVE_VAL_DEFAULT
            .get()
            .clone()
    })
}

/// `info.levelParams.map mkLevelParam`.
fn level_params_of(info: &InductiveVal) -> List<Level> {
    List::from_vec(
        info.to_constant_val()
            .level_params()
            .iter()
            .map(|n| crate::data::vocab::level::mk_level_param(n.clone()))
            .collect(),
    )
}

/// `mkAppN f xs`.
fn app_n(f: Expr, xs: &[Expr]) -> Expr {
    xs.iter().fold(f, |f, x| Expr::app(f, x.clone()))
}

/// `mkLambdaFVars xs e` (defaults: no `usedOnly`, `usedLetOnly`, no eta, generalized nondependent
/// lets, implicit binders for metavariables).
fn lambda_fvars(m: &mut MetaM<'_>, xs: &[Expr], e: Expr) -> R<Expr> {
    crate::meta::binding::exports::mk_lambda_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        e,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )
}

/// `mkForallFVars xs e` (the same defaults).
fn forall_fvars(m: &mut MetaM<'_>, xs: &[Expr], e: Expr) -> R<Expr> {
    crate::meta::binding::exports::mk_forall_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        e,
        false,
        true,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )
}

/// `mkFreshExprMVar type` (a natural, anonymous metavariable).
fn fresh_mvar(m: &mut MetaM<'_>, ty: Expr) -> R<Expr> {
    crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        m,
        LOption::some(ty),
        lean_types::lean::metavar_context::MetavarKind::Natural,
        Name::anonymous(),
    )
}

/// `mvarId.assign val`.
fn assign(m: &mut MetaM<'_>, mvar_id: MVarId, val: Expr) {
    use lean_types::lean::meta::basic::StateApi as MetaStateApi;
    m.state().update(|st| {
        let mctx = st.mctx().clone();
        st.with_mctx(crate::data::vocab::metavar_context::assign_exp(
            mctx, mvar_id, val,
        ))
    });
}

/// `instantiateMVars e`.
fn instantiate(m: &mut MetaM<'_>, e: Expr) -> Expr {
    term::instantiate_mvars(m, e)
}

/// `inferType e`.
fn infer_type(m: &mut MetaM<'_>, e: Expr) -> R<Expr> {
    crate::meta::infer_type::exports::infer_type_imp(m, e)
}

/// `xs[a:b]` (clamped as `Array.extract` does).
fn slice(xs: &LArray<Expr>, a: usize, b: usize) -> Vec<Expr> {
    let n = xs.len();
    let (a, b) = (a.min(n), b.min(n));
    if a >= b {
        return Vec::new();
    }
    xs.iter().skip(a).take(b - a).cloned().collect()
}

/// `trace[Elab.coinductive] msg`.
fn trace_coind<'a, M: crate::core::rt::trace::TraceM<'a>>(
    m: &mut M,
    msg: impl FnOnce() -> MessageData,
) -> R<()> {
    trace(m, ELAB_COINDUCTIVE.get(), msg)
}

/// `generateEqLemmas infos`: for each predicate, `pred.functor_unfold : pred ps xs = pred._functor
/// ps (preds ps) xs`, proved by its fixpoint equation rewritten with the flat inductive's
/// existential equivalence.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Coinductive.0.Lean.Elab.Command.generateEqLemmas",
    boxed
)]
pub fn generate_eq_lemmas(m: &mut MetaM<'_>, infos: LArray<InductiveVal>) -> R<()> {
    let levels = level_params_of(&first_info(&infos));
    for info in infos.iter() {
        let (ctx, args, _) = term::forall_telescope_reducing_ctx(
            m,
            info.to_constant_val().r#type().clone(),
            false,
            false,
        )?;
        let num_params = nat_usize(info.num_params());
        let res = {
            let mut mm = m.rebind(&ctx);
            let m = &mut mm;
            let params = slice(&args, 0, num_params.saturating_sub(infos.len()));
            let args = slice(&args, num_params, args.len());
            let pred_name = remove_functor_postfix(info.to_constant_val().name().clone());
            let lhs = crate::data::vocab::expr::mk_const(pred_name.clone(), levels.clone());
            let lhs = app_n(app_n(lhs, &params), &args);
            let calls: Vec<Expr> = infos
                .iter()
                .map(|i| {
                    app_n(
                        crate::data::vocab::expr::mk_const(
                            remove_functor_postfix(i.to_constant_val().name().clone()),
                            levels.clone(),
                        ),
                        &params,
                    )
                })
                .collect();
            let rhs = crate::data::vocab::expr::mk_const(
                info.to_constant_val().name().clone(),
                levels.clone(),
            );
            let mut rhs_args = params.clone();
            rhs_args.extend(calls);
            rhs_args.extend(args.iter().cloned());
            let rhs = app_n(rhs, &rhs_args);
            let goal_type = crate::meta::app_builder::exports::mk_eq(m, lhs, rhs)?;
            let goal = fresh_mvar(m, goal_type)?;
            let goal_mvar_id = crate::data::vocab::expr::mvar_id_bang(&goal);
            let eqns = crate::meta::eqns::exports::get_eqns_for_q(m, pred_name.clone())?;
            let fix_eq = match eqns.get() {
                Some(a) if a.len() == 1 => a.get(0).cloned().expect("one equation"),
                _ => return throw_error(m, text("did not generate unfolding theorem")),
            };
            let existential_equiv = crate::data::vocab::expr::mk_const(
                slean_init::core_data::init::prelude::name_append(
                    info.to_constant_val().name().clone(),
                    name_of(name!("existential_equiv")),
                ),
                levels.clone(),
            );
            let mut fix_eq = app_n(
                crate::data::vocab::expr::mk_const(fix_eq, levels.clone()),
                &params,
            );
            for arg in args.iter() {
                fix_eq = crate::meta::app_builder::exports::mk_congr_fun(m, fix_eq, arg.clone())?;
            }
            let new_goal = rewrite_goal_using_eq(m, goal_mvar_id, existential_equiv, false)?;
            assign(m, new_goal, fix_eq);
            let goal = instantiate(m, goal);
            let mut xs = params.clone();
            xs.extend(args.iter().cloned());
            lambda_fvars(m, &xs, goal)?
        };
        let res2 = res.clone();
        trace_coind(m, || {
            cat(
                text("res: "),
                crate::data::vocab::message_format::of_expr_port(res2),
            )
        })?;
        let ty = infer_type(m, res.clone())?;
        add_opaque_defn(
            m,
            slean_init::core_data::init::prelude::name_append(
                remove_functor_postfix(info.to_constant_val().name().clone()),
                name_of(name!("functor_unfold")),
            ),
            info.to_constant_val().level_params().clone(),
            ty,
            res,
        )?;
    }
    Ok(())
}

/// `generateCoinductiveConstructor infos ctorSyntax numParams name ctor`: the user's constructor
/// `ctor` of the predicate `name`, as the flat inductive's constructor under the unfolding lemma.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Coinductive.0.Lean.Elab.Command.generateCoinductiveConstructor",
    boxed
)]
pub fn generate_coinductive_constructor(
    m: &mut TermM<'_>,
    infos: LArray<InductiveVal>,
    ctor_syntax: Syntax,
    num_params: lean_obj::Nat,
    name: Name,
    ctor: ConstructorVal,
) -> R<()> {
    let (infos, ctor_syntax, name) = (&infos, &ctor_syntax, &name);
    let num_params = nat_usize(&num_params);
    let ctor_name = ctor.to_constant_val().name().clone();
    {
        let n = ctor_name.clone();
        trace_coind(m.inner_mut(), || {
            cat(
                text("Generating constructor: "),
                crate::data::vocab::message::message_of_name(remove_functor_postfix_in_ctor(n)),
            )
        })?;
    }
    let num_preds = infos.len();
    let pred_names: Vec<Name> = infos
        .iter()
        .map(|v| remove_functor_postfix(v.to_constant_val().name().clone()))
        .collect();
    let level_params = level_params_of(&first_info(infos));
    let (ctx, args, body) = term::forall_bounded_telescope_ctx(
        m.inner_mut(),
        ctor.to_constant_val().r#type().clone(),
        Some(num_params + num_preds),
        false,
        false,
    )?;
    let res = term::with_meta_ctx(m, &ctx, |m| -> R<Expr> {
        let params: Vec<Expr> = args.iter().take(num_params).cloned().collect();
        let pred_fvars = slice(&args, num_params, args.len());
        let predicates: Vec<Expr> = pred_names
            .iter()
            .map(|n| {
                app_n(
                    crate::data::vocab::expr::mk_const(n.clone(), level_params.clone()),
                    &params,
                )
            })
            .collect();
        let body = crate::data::vocab::expr2::replace_fvars(
            &body,
            &LArray::from_vec(pred_fvars),
            &LArray::from_vec(predicates.clone()),
        );
        let (ctx2, fields, body_expr) = term::forall_telescope_ctx(m.inner_mut(), body, false)?;
        term::with_meta_ctx(m, &ctx2, |m| -> R<Expr> {
            let m = m.inner_mut();
            let body_app_args = crate::data::vocab::expr::get_app_args(body_expr.clone());
            let body_app_args = slice(
                &body_app_args,
                num_params + infos.len(),
                body_app_args.len(),
            );
            let pred_name = remove_functor_postfix(name.clone());
            let goal_type = app_n(
                app_n(
                    crate::data::vocab::expr::mk_const(pred_name.clone(), level_params.clone()),
                    &params,
                ),
                &body_app_args,
            );
            {
                let (cn, gt) = (ctor_name.clone(), goal_type.clone());
                trace_coind(m, || {
                    crate::m!(
                        "The conclusion of the constructor ",
                        crate::data::vocab::message::message_of_name(cn),
                        " is ",
                        crate::data::vocab::message_format::of_expr_port(gt)
                    )
                })?;
            }
            let goal = fresh_mvar(m, goal_type)?;
            let hole = crate::data::vocab::expr::mvar_id_bang(&goal);
            let unfold_eq = app_n(
                crate::data::vocab::expr::mk_const(
                    slean_init::core_data::init::prelude::name_append(
                        pred_name,
                        name_of(name!("functor_unfold")),
                    ),
                    level_params.clone(),
                ),
                &params,
            );
            let new_hole = rewrite_goal_using_eq(m, hole, unfold_eq, false)?;
            let constructor =
                crate::data::vocab::expr::mk_const(ctor_name.clone(), level_params.clone());
            let constructor = app_n(
                app_n(app_n(constructor, &params), &predicates),
                &fields.iter().cloned().collect::<Vec<_>>(),
            );
            assign(m, new_hole, constructor);
            let conclusion = instantiate(m, goal);
            let conclusion =
                lambda_fvars(m, &fields.iter().cloned().collect::<Vec<_>>(), conclusion)?;
            lambda_fvars(m, &params, conclusion)
        })
    })?;
    let ty = infer_type(m.inner_mut(), res.clone())?;
    {
        let t = ty.clone();
        trace_coind(m.inner_mut(), || {
            cat(
                text("The elaborated constructor is of the type: "),
                crate::data::vocab::message_format::of_expr_port(t),
            )
        })?;
    }
    add_opaque_defn(
        m.inner_mut(),
        remove_functor_postfix_in_ctor(ctor_name),
        ctor.to_constant_val().level_params().clone(),
        ty,
        res.clone(),
    )?;
    crate::elab::term::term_elab_m::add_term_info_prime(
        m,
        ctor_syntax.clone(),
        res,
        LOption::none(),
        LOption::none(),
        Name::anonymous(),
        true,
        false,
    )?;
    Ok(())
}

/// `generateCoinductiveConstructors numParams infos coinductiveElabData`: every user constructor
/// of every predicate.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Coinductive.0.Lean.Elab.Command.generateCoinductiveConstructors",
    boxed
)]
pub fn generate_coinductive_constructors(
    m: &mut TermM<'_>,
    num_params: lean_obj::Nat,
    infos: LArray<InductiveVal>,
    data: LArray<CoinductiveElabData>,
) -> R<()> {
    for (ind_type, e) in infos.iter().zip(data.iter()) {
        for (ctor, ctor_syntax) in ind_type.ctors().iter().zip(e.ctor_syntax().iter()) {
            let c = crate::elab_decl::util::get_const_info_ctor(m, ctor.clone())?;
            generate_coinductive_constructor(
                m,
                infos.clone(),
                ctor_syntax.clone(),
                num_params.clone(),
                ind_type.to_constant_val().name().clone(),
                c,
            )?;
        }
    }
    Ok(())
}

/// `mkCasesOnCoinductive infos`: each predicate's `casesOn`, the flat inductive's `casesOn` with
/// its motive and major premise rewritten by the unfolding lemma, tagged `cases_eliminator` and
/// `elab_as_elim`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Coinductive.0.Lean.Elab.Command.mkCasesOnCoinductive",
    boxed
)]
pub fn mk_cases_on_coinductive(m: &mut MetaM<'_>, infos: LArray<InductiveVal>) -> R<()> {
    let info0 = first_info(&infos);
    let levels = level_params_of(&info0);
    let all_ctors: Vec<Name> = infos
        .iter()
        .flat_map(|i| i.ctors().iter().cloned().collect::<Vec<_>>())
        .collect();
    let n_params = nat_usize(info0.num_params()).saturating_sub(infos.len());
    let (ctx, params, _) = term::forall_bounded_telescope_ctx(
        m,
        info0.to_constant_val().r#type().clone(),
        Some(n_params),
        false,
        false,
    )?;
    let mut mm = m.rebind(&ctx);
    let m = &mut mm;
    let params: Vec<Expr> = params.iter().cloned().collect();
    let predicates: Vec<Expr> = infos
        .iter()
        .map(|info| {
            app_n(
                crate::data::vocab::expr::mk_const(
                    remove_functor_postfix(info.to_constant_val().name().clone()),
                    levels.clone(),
                ),
                &params,
            )
        })
        .collect();
    for info in infos.iter() {
        let info_name = info.to_constant_val().name().clone();
        let cases_on_name = crate::core::aux_recursor::mk_cases_on_name(info_name.clone());
        let cases_on_info = crate::core::rt::monad_env::get_const_info(m, cases_on_name.clone())?;
        let original_cases_on = {
            let c = crate::core::rt::monad_env::get_const_info(m, cases_on_name.clone())?;
            crate::data::vocab::expr::mk_const(
                cases_on_name.clone(),
                List::from_vec(
                    crate::data::vocab::declaration::to_constant_val(&c)
                        .level_params()
                        .iter()
                        .map(|n| crate::data::vocab::level::mk_level_param(n.clone()))
                        .collect(),
                ),
            )
        };
        let mut pp = params.clone();
        pp.extend(predicates.iter().cloned());
        let original_cases_on = app_n(original_cases_on, &pp);
        let goal_type_with_params = infer_type(m, original_cases_on.clone())?;
        let num_params = nat_usize(info.num_params());
        let goal_type_with_params = {
            let (info_name, levels, params, all_ctors) = (
                info_name.clone(),
                levels.clone(),
                params.clone(),
                all_ctors.clone(),
            );
            let (f, _scope_f) = crate::elab::scoped::scoped_fn(1, move |args| {
                let e = Expr::from_obj(args.into_iter().next().expect("an expression"));
                let r: LOption<Expr> = if crate::data::vocab::expr::is_app(&e) {
                    let app_args = crate::data::vocab::expr::get_app_args(e.clone());
                    let body_args = slice(&app_args, num_params, app_args.len());
                    let mut xs = params.clone();
                    xs.extend(body_args);
                    if crate::data::vocab::expr::is_app_of(&e, &info_name) {
                        LOption::some(app_n(
                            crate::data::vocab::expr::mk_const(
                                remove_functor_postfix(info_name.clone()),
                                levels.clone(),
                            ),
                            &xs,
                        ))
                    } else if all_ctors
                        .iter()
                        .any(|c| crate::data::vocab::expr::is_app_of(&e, c))
                    {
                        let fn_name = crate::data::vocab::expr::const_name(
                            &crate::data::vocab::expr::get_app_fn(&e),
                        );
                        LOption::some(app_n(
                            crate::data::vocab::expr::mk_const(
                                remove_functor_postfix_in_ctor(fn_name),
                                levels.clone(),
                            ),
                            &xs,
                        ))
                    } else {
                        LOption::none()
                    }
                } else {
                    LOption::none()
                };
                r.into_obj()
            });
            crate::data::util::replace_expr::expr_replace(&f.into_obj(), &goal_type_with_params)
        };
        let original_type = infer_type(m, original_cases_on.clone())?;
        let eq_proof = crate::data::vocab::expr::mk_const(
            slean_init::core_data::init::prelude::name_append(
                remove_functor_postfix(info_name.clone()),
                name_of(name!("functor_unfold")),
            ),
            levels.clone(),
        );
        let (ctx1, margs, goal_type) = term::forall_bounded_telescope_ctx(
            m,
            goal_type_with_params.clone(),
            Some(1),
            false,
            false,
        )?;
        let mut m1 = m.rebind(&ctx1);
        let m = &mut m1;
        if margs.len() != 1 {
            return throw_error(m, text("Expected one argument"));
        }
        let motive = margs.get(0).cloned().expect("the motive");
        let ExprView::ForallE {
            binder_type: motive_type,
            ..
        } = original_type.view()
        else {
            return throw_error(m, text("expected to be quantifier"));
        };
        let motive_mvar = fresh_mvar(m, motive_type.clone())?;
        let num_indices = nat_usize(info.num_indices());
        let p = crate::tactic::meta::tactic::intro::exports::intro_n(
            m,
            crate::data::vocab::expr::mvar_id_bang(&motive_mvar),
            info.num_indices().add(&nat(1)),
            List::nil(),
            false,
        )?;
        let (fvars, subgoal) = (p.fst().clone(), p.snd().clone());
        let sub_ctx = {
            use lean_types::lean::metavar_context::MetavarDeclApi;
            let decl = crate::meta::meta_basic::exports::mvar_id_get_decl(m, subgoal.clone())?;
            m.ctx()
                .clone()
                .with_lctx(decl.lctx().clone())
                .with_local_instances(decl.local_instances().clone())
        };
        let mut m2 = m.rebind(&sub_ctx);
        let m = &mut m2;
        let last = get_bang(&fvars, fvars.len().wrapping_sub(1), || {
            lean_types::lean::expr::FVarId::mk(Name::anonymous())
        });
        let rewrite_target = {
            let decl = term::get_local_decl(m, last.clone())?;
            crate::data::vocab::local_context::ty(&decl)
        };
        let rr = crate::tactic::meta::tactic::rewrite::exports::rewrite(
            m,
            subgoal.clone(),
            rewrite_target,
            eq_proof.clone(),
            true,
            rewrite_config_default(),
        )?;
        let replacement = {
            use lean_types::lean::meta::tactic::rewrite::RewriteResultApi;
            crate::tactic::meta::tactic::replace::exports::replace_local_decl(
                m,
                subgoal,
                last,
                rr.e_new().clone(),
                rr.eq_proof().clone(),
            )?
        };
        let (rep_fvar, rep_mvar) = {
            use lean_types::lean::meta::tactic::assert::AssertAfterResultApi;
            (replacement.fvar_id().clone(), replacement.mvar_id().clone())
        };
        let new_fvars: Vec<lean_types::lean::expr::FVarId> = fvars
            .iter()
            .enumerate()
            .map(|(i, f)| {
                if i + 1 == fvars.len() {
                    rep_fvar.clone()
                } else {
                    f.clone()
                }
            })
            .collect();
        let rv = crate::tactic::meta::tactic::revert::exports::revert(
            m,
            rep_mvar,
            LArray::from_vec(new_fvars),
            false,
            false,
        )?;
        assign(m, rv.snd().clone(), motive.clone());
        let original_cases_on = Expr::app(original_cases_on, motive_mvar);
        let (ctx3, indices, goal_type) =
            term::forall_bounded_telescope_ctx(m, goal_type, Some(num_indices), false, false)?;
        let mut m3 = m.rebind(&ctx3);
        let m = &mut m3;
        let original_cases_on = app_n(
            original_cases_on,
            &indices.iter().cloned().collect::<Vec<_>>(),
        );
        let (ctx4, target_args, _) =
            term::forall_bounded_telescope_ctx(m, goal_type, Some(1), false, false)?;
        let mut m4 = m.rebind(&ctx4);
        let m = &mut m4;
        if target_args.len() != 1 {
            return throw_error(m, text("Expected one argument"));
        }
        let target = target_args.get(0).cloned().expect("the target");
        let oct = infer_type(m, original_cases_on.clone())?;
        let ExprView::ForallE {
            binder_type: target_type,
            ..
        } = oct.view()
        else {
            return throw_error(m, text("expected to be quantifier"));
        };
        let target_mvar = fresh_mvar(m, target_type.clone())?;
        let target_subgoal = rewrite_goal_using_eq(
            m,
            crate::data::vocab::expr::mvar_id_bang(&target_mvar),
            eq_proof,
            true,
        )?;
        assign(m, target_subgoal, target);
        let original_cases_on = Expr::app(original_cases_on, target_mvar);
        let mut xs = params.clone();
        xs.extend(margs.iter().cloned());
        xs.extend(indices.iter().cloned());
        xs.extend(target_args.iter().cloned());
        let original_cases_on = lambda_fvars(m, &xs, original_cases_on)?;
        let original_cases_on = instantiate(m, original_cases_on);
        let level_params = crate::data::vocab::declaration::to_constant_val(&cases_on_info)
            .level_params()
            .clone();
        let cases_on_name =
            crate::core::aux_recursor::mk_cases_on_name(remove_functor_postfix(info_name.clone()));
        let cases_on_type = forall_fvars(m, &params, goal_type_with_params.clone())?;
        add_opaque_defn(
            m,
            cases_on_name.clone(),
            level_params,
            cases_on_type,
            original_cases_on,
        )?;
        apply_cases_attributes(m, cases_on_name)?;
    }
    Ok(())
}

/// `Term.TermElabM.run' <| Term.applyAttributes casesOnName #[{name := `cases_eliminator},
/// {name := `elab_as_elim}]`.
fn apply_cases_attributes(m: &mut MetaM<'_>, cases_on_name: Name) -> R<()> {
    let attr = |n: NameLit| {
        lean_types::compat::attribute_mk(
            lean_types::lean::attributes::AttributeKind::Global,
            name_of(n),
            Syntax::missing(),
        )
    };
    let attrs = LArray::from_vec(vec![
        attr(name!("cases_eliminator")),
        attr(name!("elab_as_elim")),
    ]);
    let (k, _scope_k) =
        crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
            crate::elab::term::term_elab_m::apply_attributes(
                m,
                cases_on_name.clone(),
                attrs.clone(),
            )
            .map(|()| lean_obj::Obj::boxed(0))
            .map_err(|e| e.into_obj())
        });
    crate::elab::term::term_elab_m::term_elab_m_run_prime(
        m,
        k.into_obj(),
        term::default_term_context(),
        crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_STATE_DEFAULT
            .get()
            .clone(),
    )?;
    Ok(())
}

/// `elabCoinductive coinductiveElabData`: the predicates of a mutual block with `coinductive`
/// members, defined through `partialFixpoint` from their flat inductives (already in the
/// environment), then their unfolding lemmas, constructors and `casesOn`.
#[lean_obj::lean_export("Lean.Elab.Command.elabCoinductive", boxed)]
pub fn elab_coinductive(m: &mut TermM<'_>, data: LArray<CoinductiveElabData>) -> R<()> {
    // version-diff 4.34..4.35 (V4_35): the `monotonicity_by` term (from v4.35) is passed by its partial
    // fixpoint hint (`if_else_ge_4_35!`).
    use lean_types::lean::elab::pre_definition::basic::PreDefinition;
    {
        let d = data.clone();
        trace_coind(m.inner_mut(), || {
            let names: Vec<MessageData> = d
                .iter()
                .map(|x| crate::data::vocab::message::message_of_name(x.decl_name().clone()))
                .collect();
            cat(
                text("Elaborating: "),
                crate::data::vocab::message::message_of_list(List::from_vec(names)),
            )
        })?;
    }
    let mut infos = Vec::with_capacity(data.len());
    for d in data.iter() {
        infos.push(crate::elab_decl::util::get_const_info_induct(
            m,
            d.decl_name().clone(),
        )?);
    }
    let infos = LArray::from_vec(infos);
    let info0 = first_info(&infos);
    let level_params = level_params_of(&info0);
    let original_num_params = nat_usize(info0.num_params()).saturating_sub(infos.len());
    let mut names_and_types: Vec<(Name, Expr)> = Vec::with_capacity(infos.len());
    for info in infos.iter() {
        let (ctx, args, body) = term::forall_telescope_ctx(
            m.inner_mut(),
            info.to_constant_val().r#type().clone(),
            false,
        )?;
        let ty = {
            let mut mm = m.inner_mut().rebind(&ctx);
            let mut xs = slice(&args, 0, original_num_params);
            xs.extend(slice(&args, nat_usize(info.num_params()), args.len()));
            forall_fvars(&mut mm, &xs, body)?
        };
        names_and_types.push((
            remove_functor_postfix(info.to_constant_val().name().clone()),
            ty,
        ));
    }
    let consts: Vec<Expr> = names_and_types
        .iter()
        .map(|(n, _)| crate::data::vocab::expr::mk_const(n.clone(), level_params.clone()))
        .collect();
    let (ctx, params, _) = term::forall_bounded_telescope_ctx(
        m.inner_mut(),
        info0.to_constant_val().r#type().clone(),
        Some(original_num_params),
        false,
        false,
    )?;
    let pre_def_vals: Vec<Expr> = {
        let mut mm = m.inner_mut().rebind(&ctx);
        let m = &mut mm;
        let params: Vec<Expr> = params.iter().cloned().collect();
        let mut out = Vec::with_capacity(infos.len());
        for info in infos.iter() {
            let functor = crate::data::vocab::expr::mk_const(
                slean_init::core_data::init::prelude::name_append(
                    info.to_constant_val().name().clone(),
                    name_of(name!("existential")),
                ),
                level_params.clone(),
            );
            let functor = crate::meta::whnf::exports::unfold_definition(m, functor)?;
            let mut xs = params.clone();
            xs.extend(consts.iter().map(|c| app_n(c.clone(), &params)));
            let functor = app_n(functor, &xs);
            out.push(lambda_fvars(m, &params, functor)?);
        }
        out
    };
    let env = {
        use crate::core::rt::CoreOps;
        m.inner().inner().env().clone()
    };
    let mut pre_defs = Vec::with_capacity(pre_def_vals.len());
    for (idx, defn) in pre_def_vals.into_iter().enumerate() {
        // `coinductiveElabData[idx]!`: `preDefVals` has one value per element
        let d = data
            .get(idx)
            .cloned()
            .expect("one predicate per elaboration datum");
        let modifiers = d.modifiers().clone().with_doc_string_q(LOption::none());
        let env2 = env.clone();
        let (keep, _scope_keep) = crate::elab::scoped::scoped_fn(1, move |args| {
            use lean_types::lean::attributes::AttributeImplCoreApi;
            use lean_types::lean::elab::attributes::AttributeApi;
            let attr = lean_types::lean::elab::attributes::Attribute::from_obj(
                args.into_iter().next().expect("an attribute"),
            );
            let keep =
                match crate::env::attributes::get_attribute_impl(env2.clone(), attr.name().clone())
                    .view()
                {
                    lean_types::init::prelude::ExceptView::Ok { a0 } => a0
                        .to_attribute_impl_core()
                        .application_time()
                        != lean_types::lean::attributes::AttributeApplicationTime::AfterCompilation,
                    lean_types::init::prelude::ExceptView::Error { .. } => true,
                };
            Obj::boxed(keep as usize)
        });
        let modifiers =
            crate::elab::decl_modifiers::modifiers_filter_attrs(modifiers, keep.into_obj());
        let (decl_name, ty) = names_and_types[idx].clone();
        pre_defs.push(mk_coinductive_pre_def(
            &d, &info0, modifiers, decl_name, ty, defn,
        ));
    }
    let lctx = m.inner().ctx().lctx().clone();
    let insts = m.inner().ctx().local_instances().clone();
    crate::sym::elab::pre_definition::partial_fixpoint::driver::partial_fixpoint(
        m,
        lean_types::Prod::new(lctx, insts),
        LArray::<PreDefinition>::from_vec(pre_defs),
    )?;
    generate_eq_lemmas(m.inner_mut(), infos.clone())?;
    generate_coinductive_constructors(m, nat(original_num_params), infos.clone(), data)?;
    mk_cases_on_coinductive(m.inner_mut(), infos)?;
    Ok(())
}

/// The `PreDefinition` of a coinductive predicate: its fixpoint value, `partial_fixpoint` (or
/// `coinductive_fixpoint`) termination with the user's monotonicity proof.
fn mk_coinductive_pre_def(
    d: &CoinductiveElabData,
    info0: &InductiveVal,
    modifiers: lean_types::lean::elab::decl_modifiers::Modifiers,
    decl_name: Name,
    ty: Expr,
    value: Expr,
) -> lean_types::lean::elab::pre_definition::basic::PreDefinition {
    use lean_types::lean::elab::pre_definition::basic::{PreDefinition, PreDefinitionApi};
    use lean_types::lean::elab::pre_definition::termination_hint::{
        PartialFixpoint, PartialFixpointApi, TerminationHints, TerminationHintsApi,
    };
    let r = d.r#ref().clone();
    let fixpoint_type = if d.is_greatest() {
        lean_types::lean::elab::pre_definition::termination_hint::PartialFixpointType::CoinductiveFixpoint
    } else {
        lean_types::lean::elab::pre_definition::termination_hint::PartialFixpointType::InductiveFixpoint
    };
    let partial_fixpoint = LOption::some(PartialFixpoint::mk(
        r.clone(),
        // v4.34's `elabCoinductive` has `term? := .none` (Lean/Elab/Coinductive.lean)
        d.monotonicity_q().clone(),
        fixpoint_type,
    ));
    // `warnIfRedundant` arrived in v4.35 (Lean/Elab/PreDefinition/TerminationHint.lean)
    let termination = TerminationHints::mk(
        r.clone(),
        LOption::none(),
        LOption::none(),
        partial_fixpoint,
        LOption::none(),
        nat(0),
        true,
    );
    PreDefinition::mk(
        r.clone(),
        lean_types::lean::elab::def_view::DefKind::Def,
        info0.to_constant_val().level_params().clone(),
        modifiers,
        decl_name,
        r,
        nat(0),
        ty,
        value,
        termination,
    )
}
