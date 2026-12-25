//! Port of `Lean/Elab/Calc.lean`: `calc` chains (the step views are built by the compiled
//! `mkCalcStepViews`, whose quotations stay compiled).

use crate::elab::port_util::text;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Syntax, TSyntaxApi};
use lean_types::lean::elab::calc::{CalcStepView, CalcStepViewApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::message::MessageData;
use lean_types::monad::{MetaFamily, MetaM, TermM};
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi, Prod, ProdApi};

type Result<T> = core::result::Result<T, Exception>;

fn compose_all<const N: usize>(parts: [MessageData; N]) -> MessageData {
    parts
        .into_iter()
        .reduce(MessageData::compose)
        .expect("nonempty")
}

/// `getCalcRelation? e`: `e` as `(r, a, b)` when it is an application with two or more
/// arguments (the last two assumed explicit).
#[lean_obj::lean_export("Lean.Elab.Term.getCalcRelation?", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_calc_relation_q(
    _m: &mut MetaM<'_>,
    e: &Expr,
) -> Result<LOption<Prod<Expr, Prod<Expr, Expr>>>> {
    Ok(match calc_relation(e) {
        Some((r, a, b)) => LOption::some(Prod::new(r, Prod::new(a, b))),
        None => LOption::none(),
    })
}

fn calc_relation(e: &Expr) -> Option<(Expr, Expr, Expr)> {
    if crate::data::vocab::expr::get_app_num_args(e)
        .to_u64()
        .unwrap_or(u64::MAX)
        < 2
    {
        return None;
    }
    let f = crate::data::vocab::expr::app_fn_bang(e);
    Some((
        crate::data::vocab::expr::app_fn_bang(&f),
        crate::data::vocab::expr::app_arg_bang(&f),
        crate::data::vocab::expr::app_arg_bang(e),
    ))
}

/// `getRelUniv r`: the universe of the relation's codomain sort.
#[lean_obj::lean_export("_private.Lean.Elab.Calc.0.Lean.Elab.Term.getRelUniv", boxed)]
pub fn get_rel_univ(m: &mut MetaM<'_>, r: Expr) -> Result<lean_types::lean::level::Level> {
    let r_type = crate::meta::infer_type::exports::infer_type_imp(m, r)?;
    let r_type2 = r_type.clone();
    // `forallTelescopeReducing rType fun _ sort => …` (MetaM's telescope).
    use crate::meta::basic::MetaOps as _;
    m.forall_telescope_reducing(r_type, false, false, move |m, _, sort| {
        let s = crate::meta::whnf::exports::whnf_imp(m, sort)?;
        match s.view() {
            ExprView::Sort { u } => Ok(u.clone()),
            _ => {
                let msg = MessageData::compose(
                    text("unexpected relation type"),
                    crate::data::vocab::message_format::indent_expr_port(r_type2.clone()),
                );
                crate::core::rt::monad_env::throw_error(m, msg)
            }
        }
    })
}

/// `mkPanicMessageWithDecl "Lean.Elab.Calc" decl line col "unreachable code has been reached"`.
fn unreachable_msg(decl: &str, line: u64, col: u64) -> LString {
    slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new("Lean.Elab.Calc"),
        &LString::new(decl),
        Nat::from_u64(line),
        Nat::from_u64(col),
        &LString::new("unreachable code has been reached"),
    )
}

/// `mkCalcTrans result resultType step stepType`: `Trans.trans result step` through a
/// synthesized `Trans` instance, with its (beta-reduced) relation type.
#[lean_obj::lean_export("Lean.Elab.Term.mkCalcTrans", boxed)]
pub fn mk_calc_trans(
    m: &mut MetaM<'_>,
    result: Expr,
    result_type: &Expr,
    step: Expr,
    step_type: Expr,
) -> Result<Prod<Expr, Expr>> {
    let Some((r, a, b)) = calc_relation(result_type) else {
        let r: Obj = crate::core::rt::monad_env::panic_throw_default(unreachable_msg(
            "Lean.Elab.Term.mkCalcTrans",
            34,
            53,
        ))?;
        return Ok(Prod::from_obj(r));
    };
    let step_type =
        ::lean_obj::retype(crate::elab::app::instantiate_mvars_meta_spec(m, step_type)?);
    let Some((s, _, c)) = calc_relation(&step_type) else {
        let r: Obj = crate::core::rt::monad_env::panic_throw_default(unreachable_msg(
            "Lean.Elab.Term.mkCalcTrans",
            35,
            72,
        ))?;
        return Ok(Prod::from_obj(r));
    };
    let u = get_rel_univ(m, r.clone())?;
    let v = get_rel_univ(m, s.clone())?;
    let alpha = crate::meta::infer_type::exports::infer_type_imp(m, a.clone())?;
    let beta = crate::meta::infer_type::exports::infer_type_imp(m, b.clone())?;
    let gamma = crate::meta::infer_type::exports::infer_type_imp(m, c.clone())?;
    let u1 = crate::meta::infer_type::exports::get_level(m, alpha.clone())?;
    let u2 = crate::meta::infer_type::exports::get_level(m, beta.clone())?;
    let u3 = crate::meta::infer_type::exports::get_level(m, gamma.clone())?;
    let w = crate::meta::meta_basic::exports::mk_fresh_level_mvar(m)?;
    let sort_w = crate::data::vocab::expr::mk_sort(w.clone());
    let arr = crate::env::core_m_ops::mk_arrow(m.inner_mut(), gamma.clone(), sort_w)?;
    let arr = crate::env::core_m_ops::mk_arrow(m.inner_mut(), alpha.clone(), arr)?;
    let t = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        m,
        LOption::some(arr),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
        lean_types::init::prelude::Name::anonymous(),
    )?;
    let levels = List::from_vec(vec![u, v, w, u1, u2, u3]);
    let trans = crate::elab::options::name_of(&["Trans"]);
    let self_type = crate::data::vocab::expr::mk_app_n(
        crate::data::vocab::expr::mk_const(trans, levels.clone()),
        &LArray::from_vec(vec![
            alpha.clone(),
            beta.clone(),
            gamma.clone(),
            r.clone(),
            s.clone(),
            t.clone(),
        ]),
    );
    let inst = crate::meta::synth_instance::exports::try_synth_instance(
        m,
        self_type.clone(),
        LOption::none(),
    )?;
    match inst.view() {
        lean_types::lean::data::l_option::LOptionView::Some { a0: self_ } => {
            let result = crate::data::vocab::expr::mk_app_n(
                crate::data::vocab::expr::mk_const(
                    crate::elab::options::name_of(&["Trans", "trans"]),
                    levels,
                ),
                &LArray::from_vec(vec![
                    alpha,
                    beta,
                    gamma,
                    r,
                    s,
                    t,
                    self_.clone(),
                    a,
                    b,
                    c,
                    result,
                    step,
                ]),
            );
            let ty = crate::meta::infer_type::exports::infer_type_imp(m, result.clone())?;
            let ty = ::lean_obj::retype(crate::elab::app::instantiate_mvars_meta_spec(m, ty)?);
            let result_type = crate::data::vocab::expr2::head_beta(ty);
            if calc_relation(&result_type).is_none() {
                let msg = MessageData::compose(
                    text("invalid 'calc' step, step result is not a relation"),
                    crate::data::vocab::message_format::indent_expr_port(result_type),
                );
                crate::core::rt::monad_env::throw_error::<_, Obj>(m, msg)?;
                unreachable!("throwError returns no value");
            }
            Ok(Prod::new(result, result_type))
        }
        _ => {
            let msg = compose_all([
                text("invalid 'calc' step, failed to synthesize `Trans` instance"),
                crate::data::vocab::message_format::indent_expr_port(self_type),
                crate::lean_globals::lean::core_m::USE_DIAGNOSTIC_MSG
                    .get()
                    .clone(),
            ]);
            crate::core::rt::monad_env::throw_error::<_, Obj>(m, msg)?;
            unreachable!("throwError returns no value")
        }
    }
}

/// `m!"{e} : {← inferType e}"` under `indentD`.
fn typed_expr_msg(m: &mut MetaM<'_>, e: &Expr) -> Result<MessageData> {
    let ty = crate::meta::infer_type::exports::infer_type_imp(m, e.clone())?;
    Ok(crate::data::vocab::message::indent_d(compose_all([
        crate::data::vocab::message_format::of_expr_port(e.clone()),
        text(" : "),
        crate::data::vocab::message_format::of_expr_port(ty),
    ])))
}

/// `elabCalcSteps steps`: the steps elaborated and chained with `Trans.trans`.
#[lean_obj::lean_export("Lean.Elab.Term.elabCalcSteps", boxed)]
pub fn elab_calc_steps(
    m: &mut TermM<'_>,
    steps: &LArray<CalcStepView>,
) -> Result<Prod<Expr, Expr>> {
    let mut result_q: Option<(Expr, Expr)> = None;
    let mut prev_rhs_q: Option<Expr> = None;
    for step in steps.iter() {
        let term_stx: Syntax = step.term().raw().clone();
        let stx = match &prev_rhs_q {
            Some(prev_rhs) => {
                let ty = crate::meta::infer_type::exports::infer_type_imp(
                    m.inner_mut(),
                    prev_rhs.clone(),
                )?;
                annotate_first_hole_with_type(m, step.term().clone(), ty)?
                    .raw()
                    .clone()
            }
            None => term_stx.clone(),
        };
        let ty = crate::elab::term::term_elab_m::elab_type(m, stx)?;
        let Some((_, lhs, rhs)) = calc_relation(&ty) else {
            let msg = MessageData::compose(
                text("invalid 'calc' step, relation expected"),
                crate::data::vocab::message_format::indent_expr_port(ty),
            );
            crate::elab::log::throw_error_at::<_, lean_obj::Obj>(m, &term_stx, msg)?;
            unreachable!("throwErrorAt returns no value");
        };
        if let Some(prev_rhs) = &prev_rhs_q {
            if !crate::meta::meta_basic::exports::is_expr_def_eq_guarded(
                m.inner_mut(),
                lhs.clone(),
                prev_rhs.clone(),
            )? {
                let l = typed_expr_msg(m.inner_mut(), &lhs)?;
                let p = typed_expr_msg(m.inner_mut(), prev_rhs)?;
                let msg = compose_all([
                    text("invalid 'calc' step, left-hand side is"),
                    l,
                    text("\nbut previous right-hand side is"),
                    p,
                ]);
                crate::elab::log::throw_error_at::<_, lean_obj::Obj>(m, &term_stx, msg)?;
                unreachable!("throwErrorAt returns no value");
            }
        }
        let proof_stx = step.proof().raw().clone();
        let ty2 = ty.clone();
        let proof = crate::elab::term::term_elab_m::with_fresh_macro_scope_r(m, move |m| {
            crate::elab::term::term_elab_m::elab_term_ensuring_type(
                m,
                proof_stx,
                LOption::some(ty2),
                true,
                true,
                LOption::none(),
            )
        })?;
        result_q = Some(match result_q.take() {
            Some((result, result_type)) => {
                crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_using_default(m)?;
                let r = crate::elab::term::term_elab_m::with_ref(m, &term_stx, |m| {
                    mk_calc_trans(m.inner_mut(), result, &result_type, proof, ty)
                })?;
                (r.fst().clone(), r.snd().clone())
            }
            None => (proof, ty),
        });
        prev_rhs_q = Some(rhs);
    }
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_using_default(m)?;
    match result_q {
        Some((a, b)) => Ok(Prod::new(a, b)),
        None => Ok(
            // `panic!` at `Expr × Expr`: its default, `(default, default)`.
            lean_types::externs::init::prelude::panic_core::<lean_types::Prod<Expr, Expr>>(
                &lean_types::init::prelude::Inhabited::mk({
                    use lean_types::init::prelude::InhabitedApi as _;
                    let e = crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                        .get()
                        .default()
                        .clone();
                    lean_types::Prod::new(e.clone(), e)
                }),
                slean_init::system::init::util::mk_panic_message_with_decl(
                    &LString::new("Init.Data.Option.BasicAux"),
                    &LString::new("Option.get!"),
                    Nat::from_u64(22),
                    Nat::from_u64(14),
                    &LString::new("value is none"),
                ),
            ),
        ),
    }
}

/// `throwCalcFailure steps expectedType result`: errors at the mismatching ends of the chain
/// (then an abort), or a type mismatch.
#[lean_obj::lean_export("Lean.Elab.Term.throwCalcFailure", erased = [0], boxed, red_arg(x1 borrowed, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn throw_calc_failure(
    m: &mut MetaM<'_>,
    steps: &LArray<CalcStepView>,
    expected_type: Expr,
    result: Expr,
) -> Result<Obj> {
    let ty = crate::meta::infer_type::exports::infer_type_imp(m, result.clone())?;
    let ty = ::lean_obj::retype(crate::elab::app::instantiate_mvars_meta_spec(m, ty)?);
    let result_type = crate::data::vocab::expr2::head_beta(ty);
    let Some((r, lhs, rhs)) = calc_relation(&result_type) else {
        return crate::core::rt::monad_env::panic_throw_default(unreachable_msg(
            "Lean.Elab.Term.throwCalcFailure",
            133,
            57,
        ));
    };
    if let Some((er, elhs, erhs)) = calc_relation(&expected_type) {
        if crate::meta::meta_basic::exports::is_expr_def_eq_guarded(m, r, er)? {
            let mut failed = false;
            let ends = [(lhs, elhs, true), (rhs, erhs, false)];
            for (x, ex, is_left) in ends {
                if crate::meta::meta_basic::exports::is_expr_def_eq_guarded(
                    m,
                    x.clone(),
                    ex.clone(),
                )? {
                    continue;
                }
                let p = crate::meta::check::exports::add_pp_explicit_to_expose_diff(m, x, ex)?;
                let (x, ex) = (p.fst().clone(), p.snd().clone());
                let xt = crate::meta::infer_type::exports::infer_type_imp(m, x.clone())?;
                let ext = crate::meta::infer_type::exports::infer_type_imp(m, ex.clone())?;
                let p = crate::meta::check::exports::add_pp_explicit_to_expose_diff(m, xt, ext)?;
                let (xt, ext) = (p.fst().clone(), p.snd().clone());
                let side = if is_left {
                    "invalid 'calc' step, left-hand side is"
                } else {
                    "invalid 'calc' step, right-hand side is"
                };
                let mk = |e: Expr, t: Expr| {
                    crate::data::vocab::message::indent_d(compose_all([
                        crate::data::vocab::message_format::of_expr_port(e),
                        text(" : "),
                        crate::data::vocab::message_format::of_expr_port(t),
                    ]))
                };
                let msg = compose_all([
                    text(side),
                    mk(x, xt),
                    text("\nbut is expected to be"),
                    mk(ex, ext),
                ]);
                let step = if is_left {
                    steps.get(0).cloned()
                } else {
                    steps.iter().last().cloned()
                };
                let step = step.unwrap_or_else(|| {
                    crate::lean_globals::lean::elab::calc::INST_INHABITED_CALC_STEP_VIEW
                        .get()
                        .default()
                        .clone()
                });
                crate::core::rt::log::log_error_at(m, step.term().raw(), msg)?;
                failed = true;
            }
            if failed {
                return Err(crate::elab::exception::abort_term_exception());
            }
        }
    }
    crate::elab::term::term_elab_m::throw_type_mismatch_error(
        m,
        &LOption::some(text("'calc' expression")),
        expected_type,
        result_type,
        result,
        LOption::none(),
        &LOption::none(),
    )
}

static LEAN_CALC: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| crate::elab::options::name_of(&["Lean", "calc"]));
static CALC_STEPS: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| crate::elab::options::name_of(&["Lean", "calcSteps"]));

/// `Term.throwCalcFailure steps` as the `fun _ expectedType e => …` that `ensureHasTypeWithErrorMsgs` takes twice. A coercion that
/// waits for a type keeps it in the terms' state, and an error message keeps that.
pub(crate) fn failure_closure(steps: LArray<CalcStepView>) -> Obj {
    Closure::monadic_over::<MetaFamily, _>(steps, 3, |m, steps, args| {
        let [_, expected_type, e] = [0, 1, 2].map(|i: usize| args[i].clone());
        throw_calc_failure(m, &steps, Expr::from_obj(expected_type), Expr::from_obj(e))
            .map_err(|e| e.into_obj())
    })
    .into_obj()
}

/// Elaborator for the `calc` term mode variant.
#[lean_obj::builtin_term_elab(
    "Lean.calc",
    decl = "Lean.Elab.Term.elabCalc",
    lean_src = "Lean/Elab/Calc.lean:116",
    doc,
    doc_end = " ",
    range = "116:0-121:15",
    selection = "116:4-116:12"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabCalc", boxed)]
pub fn elab_calc(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> Result<Expr> {
    let n = |i: u64| Nat::from_u64(i);
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), LEAN_CALC.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let steps_stx = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &n(1));
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(steps_stx.clone(), CALC_STEPS.get())
    {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let tk = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &n(0));
    crate::elab::term::term_elab_m::with_ref(m, &tk, move |m| {
        let steps = crate::elab::calc::mk_calc_step_views(
            m,
            lean_types::init::prelude::TSyntax::from_obj(steps_stx.into_obj()),
        )?;
        let (immed, err) = (
            failure_closure(steps.clone()),
            failure_closure(steps.clone()),
        );
        let r = elab_calc_steps(m, &steps)?;
        crate::elab::term::term_elab_m::ensure_has_type_with_error_msgs(
            m,
            expected_type_q,
            r.fst().clone(),
            immed,
            err,
        )
    })
}

/// `mkCalcFirstStepView step0`: the first `calc` step's view; a bare `term` becomes
/// `term = _` proved by `rfl`.
#[lean_obj::lean_export("Lean.Elab.Term.mkCalcFirstStepView", boxed)]
pub fn mk_calc_first_step_view(
    m: &mut TermM<'_>,
    step0: lean_types::init::prelude::TSyntax,
) -> Result<CalcStepView> {
    use lean_types::init::prelude::SyntaxApi;
    use lean_types::lean::core_m::ContextApi as _;
    let stx = Syntax::from_obj(step0.into_obj());
    let tsyn = |s: Syntax| lean_types::init::prelude::TSyntax::from_obj(s.into_obj());
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &crate::elab::options::name_of(&["Lean", "calcFirstStep"]),
    ) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let term = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::from_u64(0));
    let rest = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::from_u64(1));
    if slean_init::core_data::init::prelude::syntax_matches_null(rest.clone(), &Nat::from_u64(0)) {
        // `withRef step0`: `$term = _` and ``(rfl)``.
        let old = m.inner().inner().ctx().r#ref().clone();
        let r#ref = slean_init::core_data::init::prelude::replace_ref(&stx, &old);
        let info = slean_init::core_data::init::prelude::source_info_from_ref(&r#ref, false);
        let hole = slean_init::core_data::init::prelude::syntax_node1(
            info.clone(),
            crate::elab::options::name_of(&["Lean", "Parser", "Term", "hole"]),
            Syntax::atom(info.clone(), LString::new("_")),
        );
        let eq = slean_init::core_data::init::prelude::syntax_node3(
            info.clone(),
            crate::elab::options::name_of(&["term_=_"]),
            term,
            Syntax::atom(info.clone(), LString::new("=")),
            hole,
        );
        let rfl = crate::elab::term::term_elab_m::quoted_ident(m, info, name!("rfl"), true);
        return Ok(CalcStepView::mk(stx, tsyn(eq), tsyn(rfl)));
    }
    if slean_init::core_data::init::prelude::syntax_matches_null(rest.clone(), &Nat::from_u64(2)) {
        let proof = slean_init::core_data::init::prelude::syntax_get_arg(&rest, &Nat::from_u64(1));
        return Ok(CalcStepView::mk(stx, tsyn(term), tsyn(proof)));
    }
    Err(crate::elab::exception::unsupported_syntax_exception())
}

/// `mkCalcStepViews steps`: the views of a `calc` block's steps.
#[lean_obj::lean_export("Lean.Elab.Term.mkCalcStepViews", boxed)]
pub fn mk_calc_step_views(
    m: &mut TermM<'_>,
    steps: lean_types::init::prelude::TSyntax,
) -> Result<LArray<CalcStepView>> {
    use slean_init::core_data::init::prelude::syntax_get_arg as get_arg;
    let stx = Syntax::from_obj(steps.into_obj());
    let tsyn = |s: Syntax| lean_types::init::prelude::TSyntax::from_obj(s.into_obj());
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &crate::elab::options::name_of(&["Lean", "calcSteps"]),
    ) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let step0 = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::from_u64(0));
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        step0.clone(),
        &crate::elab::options::name_of(&["Lean", "calcFirstStep"]),
    ) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let rest =
        slean_init::core_data::init::prelude::syntax_get_args(&get_arg(&stx, &Nat::from_u64(1)));
    let mut views = vec![mk_calc_first_step_view(m, tsyn(step0))?];
    for step in rest.iter() {
        if !slean_init::core_data::init::prelude::syntax_is_of_kind(
            step.clone(),
            &crate::elab::options::name_of(&["Lean", "calcStep"]),
        ) {
            return Err(crate::elab::exception::unsupported_syntax_exception());
        }
        let term = slean_init::core_data::init::prelude::syntax_get_arg(step, &Nat::from_u64(0));
        let proof = slean_init::core_data::init::prelude::syntax_get_arg(step, &Nat::from_u64(2));
        views.push(CalcStepView::mk(step.clone(), tsyn(term), tsyn(proof)));
    }
    Ok(LArray::from_vec(views))
}

/// `annotateFirstHoleWithType t type`: `t` with a hole at its very beginning annotated with
/// `type`, so coercions can trigger (lean4#2040).
#[lean_obj::lean_export("Lean.Elab.Term.annotateFirstHoleWithType", boxed)]
pub fn annotate_first_hole_with_type(
    m: &mut TermM<'_>,
    t: lean_types::init::prelude::TSyntax,
    ty: Expr,
) -> Result<lean_types::init::prelude::TSyntax> {
    let mut annotate = true;
    let r = annotate_first_hole_go(m, &ty, Syntax::from_obj(t.into_obj()), &mut annotate)?;
    Ok(lean_types::init::prelude::TSyntax::from_obj(r.into_obj()))
}

/// `annotateFirstHoleWithType.go t` (`StateT Bool TermElabM` entry): `t` and the final state.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Calc.0.Lean.Elab.Term.annotateFirstHoleWithType.go",
    boxed
)]
pub fn annotate_first_hole_with_type_go(
    m: &mut TermM<'_>,
    ty: Expr,
    t: Syntax,
    annotate: bool,
) -> Result<lean_types::Prod<Syntax, lean_types::Boxed<bool>>> {
    use lean_types::BoxedApi as _;
    use lean_types::ProdApi as _;
    let mut annotate = annotate;
    let r = annotate_first_hole_go(m, &ty, t, &mut annotate)?;
    Ok(lean_types::Prod::new(r, lean_types::Boxed::new(annotate)))
}

/// `annotateFirstHoleWithType.go`: the state is whether the next hole is still to be annotated.
fn annotate_first_hole_go(
    m: &mut TermM<'_>,
    ty: &Expr,
    t: Syntax,
    annotate: &mut bool,
) -> Result<Syntax> {
    use lean_types::init::prelude::{Preresolved, PreresolvedApi, SyntaxApi, SyntaxView};
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    if !*annotate {
        return Ok(t);
    }
    let name_of = crate::elab::options::name_of;
    let (info, kind, args) = match t.view() {
        SyntaxView::Node { info, kind, args } => (info.clone(), kind.clone(), args.clone()),
        _ => {
            *annotate = false;
            return Ok(t);
        }
    };
    let hole = name_of(&["Lean", "Parser", "Term", "hole"]);
    if slean_rt::containers::name::quick_cmp(&kind, &hole) != std::cmp::Ordering::Equal {
        let mut new_args = Vec::with_capacity(args.len());
        for a in args.iter() {
            new_args.push(annotate_first_hole_go(m, ty, a.clone(), annotate)?);
        }
        return Ok(Syntax::node(info, kind, LArray::from_vec(new_args)));
    }
    *annotate = false;
    // `(($t : $(← exprToSyntax type)))`
    let ty_stx = crate::elab::term::term_elab_m::expr_to_syntax(m, ty.clone())?;
    let r#ref = m.inner().inner().ctx().r#ref().clone();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&r#ref, false);
    let cold = m.inner().inner().ctx().to_cold().clone();
    let atom = |s: &str| Syntax::atom(info.clone(), LString::new(s));
    // The hygiene ident of `hygienicLParen`, with the quotation site's open namespaces.
    let hyg_name = slean_init::core_data::init::prelude::add_macro_scope(
        cold.quot_context().clone(),
        <lean_types::init::prelude::Name as lean_types::init::prelude::NameApi>::anonymous(),
        cold.curr_macro_scope().clone(),
    );
    let pre = List::from_vec(vec![
        Preresolved::namespace(name_of(&["Lean", "Elab", "Term"])),
        Preresolved::namespace(name_of(&["Lean", "Meta"])),
    ]);
    let hyg = Syntax::ident(
        info.clone(),
        slean_init::core_data::init::prelude::string_to_raw_substring(LString::new("")),
        hyg_name,
        pre,
    );
    let lparen = slean_init::core_data::init::prelude::syntax_node2(
        info.clone(),
        name_of(&["Lean", "Parser", "Term", "hygienicLParen"]),
        atom("("),
        slean_init::core_data::init::prelude::syntax_node1(
            info.clone(),
            name_of(&["hygieneInfo"]),
            hyg,
        ),
    );
    Ok(slean_init::core_data::init::prelude::syntax_node5(
        info.clone(),
        name_of(&["Lean", "Parser", "Term", "typeAscription"]),
        lparen,
        t,
        atom(":"),
        slean_init::core_data::init::prelude::syntax_node1(
            info.clone(),
            name_of(&["null"]),
            ty_stx,
        ),
        atom(")"),
    ))
}
