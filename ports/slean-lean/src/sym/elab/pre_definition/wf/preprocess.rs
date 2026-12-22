//! Port of `isWfParam?`, `mkWfParam`, `anyLetValueIsWfParam`, `numLetsWithValueNotIsWfParam`
//! and `processParamLet` from Lean v4.36.0's `src/Lean/Elab/PreDefinition/WF/Preprocess.lean`
//! (Copyright (c) 2025 Lean FRO, LLC, Apache 2.0): the `wfParam` markers of well-founded
//! preprocessing, and `preprocess`. The simprocs' registrations and `nonPropHaveToLet` stay
//! compiled.

use crate::core::rt::message::{indent_expr, of_str};
use crate::sym::elab::pre_definition::util::{Res, c};
use lean_obj::{LArray, Nat};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

crate::name! {
    WF_PARAM = "wfParam",
}

/// `isWfParam? e`: `x` when `e` is `wfParam x`.
pub fn is_wf_param_q(e: &Expr) -> Option<Expr> {
    if crate::data::vocab::expr::is_app_of_arity(e, WF_PARAM.get(), Nat::small(2)) {
        Some(crate::data::vocab::expr::app_arg_bang(e))
    } else {
        None
    }
}

/// `mkWfParam e`: `wfParam e`.
pub fn mk_wf_param(m: &mut MetaM<'_>, e: &Expr) -> Res<Expr> {
    crate::meta::app_builder::exports::mk_app_m(
        m,
        WF_PARAM.get().clone(),
        LArray::from_vec(vec![e.clone()]),
    )
}

/// `anyLetValueIsWfParam e`: whether a value of `e`'s leading `let`s is a `wfParam`.
pub fn any_let_value_is_wf_param(e: &Expr) -> bool {
    let mut e = e.clone();
    loop {
        let ExprView::LetE { value, body, .. } = e.view() else {
            return false;
        };
        if is_wf_param_q(value).is_some() {
            return true;
        }
        let b = body.clone();
        e = b;
    }
}

/// `numLetsWithValueNotIsWfParam e acc`: the leading `let`s before the first `wfParam` value.
pub fn num_lets_with_value_not_is_wf_param(e: &Expr, acc: &Nat) -> Nat {
    let mut acc = acc.to_u64().unwrap_or(u64::MAX);
    let mut e = e.clone();
    loop {
        let ExprView::LetE { value, body, .. } = e.view() else {
            return Nat::from_u64(acc);
        };
        if is_wf_param_q(value).is_some() {
            return Nat::from_u64(acc);
        }
        acc = acc.saturating_add(1);
        let b = body.clone();
        e = b;
    }
}

/// `processParamLet e`: `let x : T := wfParam v; b[x]` becomes `let x : T := v; b[wfParam x]`
/// (`b[x]` when `T` is a proposition), along `e`'s let telescope.
pub fn process_param_let(m: &mut MetaM<'_>, e: &Expr) -> Res<Expr> {
    let ExprView::LetE {
        r#type,
        value,
        body,
        ..
    } = e.view()
    else {
        return Ok(e.clone());
    };
    let (t, v, b) = (r#type.clone(), value.clone(), body.clone());
    if let Some(v2) = is_wf_param_q(&v) {
        if crate::meta::infer_type::is_prop(m, &t)? {
            let e2 = crate::data::vocab::expr3::update_let_e_bang(e.clone(), t, v2, b);
            return process_param_let(m, &e2);
        }
        let u = crate::meta::infer_type::exports::get_level(m, t.clone())?;
        let wf = Expr::app(
            Expr::app(
                Expr::r#const(
                    WF_PARAM.get().clone(),
                    lean_types::List::cons(u, lean_types::List::nil()),
                ),
                t.clone(),
            ),
            Expr::bvar(Nat::small(0)),
        );
        let b2 = slean_leanobj::instantiate::instantiate1(&b, &wf);
        let e2 = crate::data::vocab::expr3::update_let_e_bang(e.clone(), t, v2, b2);
        return process_param_let(m, &e2);
    }
    let num = num_lets_with_value_not_is_wf_param(e, &Nat::small(0));
    if num.is_zero() {
        return crate::core::rt::monad_env::panic_throw_default(lean_obj::LString::new(
            "PANIC at _private.Lean.Elab.PreDefinition.WF.Preprocess.0.Lean.Elab.WF.processParamLet Lean.Elab.PreDefinition.WF.Preprocess:142:6: assertion violation: num > 0\n      ",
        ));
    }
    let n = num
        .to_u64()
        .map_or(usize::MAX, |v| usize::try_from(v).unwrap_or(usize::MAX));
    crate::meta::imports::lambda_telescope_imp(
        m,
        e.clone(),
        false,
        true,
        true,
        false,
        Some(n),
        false,
        |m, xs, b| {
            let b2 = process_param_let(m, &b)?;
            crate::meta::binding::exports::mk_let_fvars(
                m,
                &LArray::from_vec(xs.to_vec()),
                b2,
                false,
                false,
                lean_types::lean::expr::BinderInfo::Implicit,
            )
        },
    )
}

// ----- C entries (the compiled signatures' argument forms)

/// `isWfParam? e`.
#[lean_obj::lean_export("Lean.Elab.WF.isWfParam?", boxed)]
pub fn entry_is_wf_param_q(e: &Expr) -> lean_types::Option<Expr> {
    lean_types::Option::from_option(is_wf_param_q(e))
}

/// `mkWfParam e`.
#[lean_obj::lean_export("Lean.Elab.WF.mkWfParam", boxed)]
pub fn entry_mk_wf_param(m: &mut MetaM<'_>, e: Expr) -> Res<Expr> {
    mk_wf_param(m, &e)
}

/// `anyLetValueIsWfParam e`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.WF.Preprocess.0.Lean.Elab.WF.anyLetValueIsWfParam",
    boxed
)]
pub fn entry_any_let_value_is_wf_param(e: &Expr) -> bool {
    any_let_value_is_wf_param(e)
}

/// `numLetsWithValueNotIsWfParam e acc`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.WF.Preprocess.0.Lean.Elab.WF.numLetsWithValueNotIsWfParam",
    boxed
)]
pub fn entry_num_lets_with_value_not_is_wf_param(e: &Expr, acc: Nat) -> Nat {
    num_lets_with_value_not_is_wf_param(e, &acc)
}

/// `processParamLet e`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.WF.Preprocess.0.Lean.Elab.WF.processParamLet",
    boxed
)]
pub fn entry_process_param_let(m: &mut MetaM<'_>, e: Expr) -> Res<Expr> {
    process_param_let(m, &e)
}

/// `getSimpContext`: the `wf_preprocess` simp set's theorems, no congruence theorems, and
/// `{ Simp.neutralConfig with dsimp := true, congrConsts := false }` (the user options empty).
#[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.WF.Preprocess.0.Lean.Elab.WF.getSimpContext", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn get_simp_context(
    m: &mut MetaM<'_>,
) -> Res<lean_types::lean::meta::tactic::simp::types::Context> {
    use lean_types::init::meta_types::SimpConfigApi;
    let ext = crate::lean_globals::lean::elab::pre_definition::wf::preprocess::WF_PREPROCESS_SIMP_EXTENSION
        .get()
        .clone();
    let simp_theorems =
        crate::simp::simp_theorems::exports::simp_extension_get_theorems(m.inner_mut(), &ext)?;
    let config = slean_init::lean_globals::init::meta_types::NEUTRAL_CONFIG
        .get()
        .clone()
        .with_dsimp(true)
        .with_congr_consts(false);
    let congr_theorems =
        crate::lean_globals::lean::meta::tactic::simp::simp_congr_theorems::INST_INHABITED_SIMP_CONGR_THEOREMS_DEFAULT
            .get()
            .clone();
    crate::simp::types::exports::mk_context(
        m,
        config,
        LArray::from_vec(vec![simp_theorems]),
        congr_theorems,
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
    )
}

crate::name! {
    WF_PREPROCESS = "wf.preprocess",
    PARAM_PROJ = "Lean.Elab.WF.paramProj",
    PARAM_MATCHER = "Lean.Elab.WF.paramMatcher",
    PARAM_LET = "Lean.Elab.WF.paramLet",
    ELAB_DEFINITION_WF = "Elab.definition.wf",
}

/// `preprocess e` (with `wf.preprocess` on): `e`'s `let`s made `have`s, its parameters marked
/// `wfParam`, simplified with the `wf_preprocess` set and the `paramProj`, `paramMatcher` and
/// `paramLet` simprocs, the markers left over removed and the non-propositional `have`s made
/// `nonPropHaveToLet e` (private): every `have` (a nondependent `let`) whose type is not a
/// proposition turned back into a `let`, proofs left alone; `Meta.transform` hands each `let`
/// telescope over whole, rebuilt from its declarations with their flags cleared (`mkLetFVars
/// (usedLetOnly := false) (generalizeNondepLet := false)` under `withLCtx'`).
fn non_prop_have_to_let(m: &mut MetaM<'_>, e: &Expr) -> Res<Expr> {
    use crate::meta::basic::MetaOps as _;
    use crate::meta::transform::Step;
    use lean_types::lean::local_context::{LocalDecl, LocalDeclView};
    crate::meta::transform::transform(
        m,
        e,
        &mut |m, e| {
            if crate::meta::infer_type::is_proof(m, e)? {
                return Ok(Step::Done(e.clone()));
            }
            if !matches!(e.view(), ExprView::LetE { .. }) {
                return Ok(Step::Continue(None));
            }
            let lctx = m.lctx().clone();
            let e2 = crate::meta::imports::lambda_telescope_imp(
                m,
                e.clone(),
                false,
                true,
                true,
                false,
                None,
                false,
                |m, xs, b| {
                    let mut lctx2 = lctx;
                    for x in xs {
                        let decl = m.get_fvar_local_decl(x)?;
                        // `decl.setNondep <| ← pure decl.isNondep <&&> Meta.isProp decl.type`
                        let decl2 = match decl.view() {
                            LocalDeclView::Ldecl {
                                index,
                                fvar_id,
                                user_name,
                                r#type,
                                value,
                                nondep,
                                kind,
                            } => {
                                let keep = nondep && crate::meta::infer_type::is_prop(m, r#type)?;
                                LocalDecl::ldecl(
                                    index.clone(),
                                    fvar_id.clone(),
                                    user_name.clone(),
                                    r#type.clone(),
                                    value.clone(),
                                    keep,
                                    kind,
                                )
                            }
                            _ => decl.clone(),
                        };
                        lctx2 = crate::data::vocab::local_context::add_decl(lctx2, decl2);
                    }
                    m.with_lctx(lctx2, |m| {
                        crate::meta::binding::exports::mk_let_fvars(
                            m,
                            &LArray::from_vec(xs.to_vec()),
                            b,
                            false,
                            false,
                            lean_types::lean::expr::BinderInfo::Implicit,
                        )
                    })
                },
            )?;
            Ok(Step::Continue(Some(e2)))
        },
        &mut crate::meta::transform::meta_done,
        false,
        false,
    )
}

/// `let`s again, with the proof abstracted over the parameters.
#[lean_obj::lean_export("Lean.Elab.WF.preprocess", boxed)]
pub fn preprocess(
    m: &mut MetaM<'_>,
    e: Expr,
) -> Res<lean_types::lean::meta::tactic::simp::types::Result> {
    use lean_types::lean::meta::tactic::simp::types::{Result as SimpResult, ResultApi};
    let opts = crate::env::core_m_ops::checked_options(m.inner().ctx());
    if !crate::core::rt::options::get_bool(&opts, WF_PREPROCESS.get(), true) {
        return Ok(SimpResult::mk(e, lean_types::Option::none(), true));
    }
    let e = crate::meta::let_to_have::exports::let_to_have(m, e)?;
    crate::meta::imports::lambda_telescope_imp(
        m,
        e.clone(),
        true,
        false,
        true,
        false,
        None,
        false,
        |m, xs, _| {
            let mut xs2 = Vec::with_capacity(xs.len());
            for x in xs {
                xs2.push(mk_wf_param(m, x)?);
            }
            let e1 = crate::data::vocab::expr2::beta(e.clone(), LArray::from_vec(xs2));
            let sp = crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_SIMPROCS_DEFAULT
                .get()
                .clone();
            let sp = crate::simp::simproc::simprocs_add(
                m.inner_mut(),
                sp,
                PARAM_PROJ.get().clone(),
                true,
            )?;
            let sp = crate::simp::simproc::simprocs_add(
                m.inner_mut(),
                sp,
                PARAM_MATCHER.get().clone(),
                false,
            )?;
            let sp = crate::simp::simproc::simprocs_add(
                m.inner_mut(),
                sp,
                PARAM_LET.get().clone(),
                true,
            )?;
            let ctx = get_simp_context(m)?;
            let stats =
                crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
                    .get()
                    .clone();
            let result = crate::simp::main::exports::meta_simp(
                m,
                e1.clone(),
                ctx,
                LArray::from_vec(vec![sp]),
                lean_types::Option::none(),
                &stats,
            )?
            .fst()
            .clone();
            let r_expr = result.expr().clone();
            // remove left-over markers
            let e2 = crate::meta::transform::core_transform(
                m.inner_mut(),
                &r_expr,
                &mut |_, e| {
                    let f = crate::data::vocab::expr::get_app_fn(e);
                    if crate::data::vocab::expr::is_const_of(&f, WF_PARAM.get()) {
                        let args = crate::data::vocab::expr::get_app_args(e.clone());
                        if args.len() >= 2 {
                            let rest: Vec<Expr> = args.iter().skip(2).cloned().collect();
                            let r = crate::data::vocab::expr::mk_app_n(
                                args.get(1).cloned().unwrap_or_else(|| e.clone()),
                                &LArray::from_vec(rest),
                            );
                            return Ok(crate::meta::transform::Step::Continue(Some(r)));
                        }
                    }
                    Ok(crate::meta::transform::Step::Continue(None))
                },
                &mut crate::meta::transform::core_done,
            )?;
            let e3 = non_prop_have_to_let(m, &e2)?;
            let (t1, t2, t3) = (e1.clone(), r_expr.clone(), e3.clone());
            crate::core::rt::trace::trace(m, ELAB_DEFINITION_WF.get(), || {
                c(
                    c(
                        c(
                            c(
                                c(of_str("Attach-introduction:"), indent_expr(&t1)),
                                of_str("\nto"),
                            ),
                            indent_expr(&t2),
                        ),
                        of_str("\ncleand up to "),
                    ),
                    indent_expr(&t3),
                )
            })?;
            let result = result.with_expr(e3);
            crate::simp::types::exports::result_add_lambdas(
                m,
                result,
                &LArray::from_vec(xs.to_vec()),
            )
        },
    )
}

/// The simprocs of well-founded preprocessing (`builtin_dsimproc_decl`s, which `preprocess` adds
/// to its `SimprocsArray`), at Meta's `SimpM`.
pub mod simprocs {
    use super::*;
    use crate::sym::elab::pre_definition::structural::b_rec_on::{
        lambda_telescope, mk_lambda_fvars,
    };
    use lean_types::lean::meta::transform::TransformStep;
    use lean_types::monad::MetaSimpM;

    fn meta<'a, 'b>(m: &'b mut MetaSimpM<'a>) -> &'b mut MetaM<'a> {
        m.inner_mut().inner_mut()
    }

    fn dcontinue() -> TransformStep {
        TransformStep::r#continue(lean_types::Option::none())
    }

    /// `paramProj`: `f (wfParam x) ==> wfParam (f x)` if `f` is a projection.
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Elab.WF.paramProj",
        lean_src = "Lean/Elab/PreDefinition/WF/Preprocess.lean:96",
        keys = "*",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Elab.WF.paramProj", boxed)]
    pub fn param_proj(m: &mut MetaSimpM<'_>, e: Expr) -> Res<TransformStep> {
        use crate::core::rt::core_m::CoreOps as _;
        let ExprView::App { r#fn, arg } = e.view() else {
            return Ok(dcontinue());
        };
        let Some(a2) = is_wf_param_q(arg) else {
            return Ok(dcontinue());
        };
        let f = crate::data::vocab::expr::get_app_fn(&e);
        let ExprView::Const { decl_name, .. } = f.view() else {
            return Ok(dcontinue());
        };
        let env = meta(m).inner().env();
        if !crate::core::proj_fns::is_projection_fn(env, decl_name.clone()) {
            return Ok(dcontinue());
        }
        let e2 = mk_wf_param(meta(m), &Expr::app(r#fn.clone(), a2))?;
        Ok(TransformStep::done(e2))
    }

    /// `paramMatcher`: `match (wfParam x) with con y => alt[y] ==> match x with con y =>
    /// alt[wfParam y]`.
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Elab.WF.paramMatcher",
        lean_src = "Lean/Elab/PreDefinition/WF/Preprocess.lean:108",
        keys = "*",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Elab.WF.paramMatcher", boxed)]
    pub fn param_matcher(m: &mut MetaSimpM<'_>, e: Expr) -> Res<TransformStep> {
        let mm = meta(m);
        let Some(ma) =
            crate::meta_match::match_::matcher_app::basic::match_matcher_app_q_opt(mm, e, true)?
                .get()
                .cloned()
        else {
            return Ok(dcontinue());
        };
        if !ma.discrs().iter().any(|d| is_wf_param_q(d).is_some()) {
            return Ok(dcontinue());
        }
        let discrs2: Vec<Expr> = ma
            .discrs()
            .iter()
            .map(|d| is_wf_param_q(d).unwrap_or_else(|| d.clone()))
            .collect();
        let mut alts2 = Vec::with_capacity(ma.alts().len());
        for alt in ma.alts().iter() {
            alts2.push(lambda_telescope(mm, alt.clone(), |m, xs, body| {
                // Annotate all xs with `wfParam`
                let mut xs2 = Vec::with_capacity(xs.len());
                for x in xs {
                    xs2.push(mk_wf_param(m, x)?);
                }
                let body2 = crate::data::vocab::expr2::replace_fvars(
                    &body,
                    &LArray::from_vec(xs.to_vec()),
                    &LArray::from_vec(xs2),
                );
                mk_lambda_fvars(m, xs, body2)
            })?);
        }
        let ma2 = ma
            .with_discrs(LArray::from_vec(discrs2))
            .with_alts(LArray::from_vec(alts2));
        let e2 = crate::meta_match::match_::matcher_app::basic::exports::to_expr(ma2);
        Ok(TransformStep::r#continue(lean_types::Option::some(e2)))
    }

    /// `paramLet`: `let x : T := (wfParam e); body[x] ==> let x : T := e; body[wfParam y]` if `T`
    /// is not a proposition, otherwise `... ==> let x : T := e; body[x]`.
    #[lean_obj::builtin_dsimproc(
        decl = "Lean.Elab.WF.paramLet",
        lean_src = "Lean/Elab/PreDefinition/WF/Preprocess.lean:155",
        keys = "*",
        sets = ""
    )]
    #[lean_obj::lean_export("Lean.Elab.WF.paramLet", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn param_let(m: &mut MetaSimpM<'_>, e: Expr) -> Res<TransformStep> {
        let is_let = matches!(e.view(), ExprView::LetE { .. });
        if !(is_let || any_let_value_is_wf_param(&e)) {
            return Ok(dcontinue());
        }
        let e2 = process_param_let(meta(m), &e)?;
        Ok(TransformStep::r#continue(lean_types::Option::some(e2)))
    }
}
