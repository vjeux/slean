//! `Lean.Elab.Tactic.Calc` (`Lean/Elab/Tactic/Calc.lean`): the tactic-mode `calc`, which closes
//! the goal with the chain of steps, extended with a last `_ ~ y` step goal when the chain proves
//! `x ~ z` for a goal `x ~ y`.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::elab::calc::CalcStepView;
use lean_types::lean::expr::Expr;
use lean_types::monad::{MetaFamily, MetaM, TacticFamily, TacticM, TermM};
use lean_types::prelude::*;
use slean_meta::basic::MetaOps;
use slean_tactic::runtime::{TacticCtxOps, TacticResult};
use slean_tactic::syntax;

slean_sym::name! {
    CALC_TACTIC = "Lean.calcTactic",
    CALC = "calc",
    CALC_STEP = "calc.step",
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `Term.throwCalcFailure steps` as the closure `fun _ expectedType e => ...` the error-message
/// arguments of `ensureHasTypeWithErrorMsgs` take.
fn throw_calc_failure_closure(steps: LArray<CalcStepView>) -> Closure {
    Closure::from_monadic_fn_local::<MetaFamily>(3, move |m, args| {
        let expected_type = Expr::from_obj(args[1].clone());
        let e = Expr::from_obj(args[2].clone());
        slean_elab::calc::throw_calc_failure(m, &steps, expected_type, e).map_err(|e| e.into_obj())
    })
}

/// The `TermElabM` body of `evalCalc`: the steps elaborated, then extended or coerced to `target`.
fn elab_calc_body(
    term: &mut TermM<'_>,
    steps: &LArray<CalcStepView>,
    target: &Expr,
    tag: &Name,
) -> TacticResult<Expr> {
    let r = slean_elab::calc::elab_calc_steps(term, steps)?;
    let (val, val_type) = (r.fst().clone(), r.snd().clone());
    let m = term.inner_mut();
    if m.is_def_eq(val_type.clone(), target.clone())? {
        // Immediately the right type, no need for further processing.
        return Ok(val);
    }
    let Some(rel) = slean_elab::calc::get_calc_relation_q(m, &val_type)?
        .get()
        .cloned()
    else {
        return slean_meta::imports::panic_meta(
            m,
            "Lean.Elab.Tactic.evalCalc",
            "Lean.Elab.Tactic.Calc",
            32,
            65,
            "unreachable code has been reached",
        );
    };
    let (lhs, rhs) = (rel.snd().fst().clone(), rel.snd().snd().clone());
    if let Some(trel) = slean_elab::calc::get_calc_relation_q(m, target)?
        .get()
        .cloned()
    {
        let (er, elhs, erhs) = (
            trel.fst().clone(),
            trel.snd().fst().clone(),
            trel.snd().snd().clone(),
        );
        // Feature: if the goal is `x ~ y`, try extending the `calc` with `_ ~ y` with a new "last
        // step" goal.
        // The `(← inferType ..)` arguments run first (lifted out of the `<&&>`).
        let a = m.infer_type(rhs.clone())?;
        let b = m.infer_type(elhs.clone())?;
        let extend = m.is_def_eq(lhs.clone(), elhs.clone())? && m.is_def_eq(a, b)?;
        if extend {
            let last_step = Expr::app(Expr::app(er, rhs), erhs);
            let step_tag = slean_init::core_data::init::prelude::name_append(
                tag.clone(),
                CALC_STEP.get().clone(),
            );
            let last_step_goal = slean_tactic::calls::mk_fresh_expr_synthetic_opaque_mvar(
                m,
                last_step.clone(),
                step_tag,
            )?;
            let r = lean_obj::except::try_catch(
                m,
                |m| {
                    let r = slean_elab::calc::mk_calc_trans(
                        m,
                        val.clone(),
                        &val_type,
                        last_step_goal.clone(),
                        last_step.clone(),
                    )?;
                    let (val2, val_type2) = (r.fst().clone(), r.snd().clone());
                    if m.is_def_eq(val_type2, target.clone())? {
                        return Ok(Some(val2));
                    }
                    Ok(None)
                },
                |_, _| Ok(None),
            )?;
            if let Some(v) = r {
                return Ok(v);
            }
        }
    }
    // Calc extension failed, so let's go back and mimic the `calc` expression.
    slean_elab::term::term_elab_m::ensure_has_type_with_error_msgs(
        term,
        lean_types::Option::some(target.clone()),
        val,
        throw_calc_failure_closure(steps.clone()).into_obj(),
        throw_calc_failure_closure(steps.clone()).into_obj(),
    )
}

/// `withTacticInfoContext stx x` with a Rust `x` returning an expression.
fn with_tactic_info_context_expr(
    t: &mut TacticM<'_>,
    stx: Syntax,
    x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<Expr> + 'static,
) -> TacticResult<Expr> {
    let x = std::cell::RefCell::new(Some(x));
    let act = Closure::from_monadic_fn_local::<TacticFamily>(0, move |t, _| {
        let x = x.borrow_mut().take().expect("run once");
        x(t).map(|e| e.into_obj()).map_err(|e| e.into_obj())
    });
    ::lean_obj::retype_result(
        slean_tactic::elab::tactic::basic::exports::with_tactic_info_context(
            t,
            stx,
            act.into_obj(),
        ),
    )
}

/// `evalCalc stx`: `calc%tk steps`.
pub fn eval_calc(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_of_kind(stx, CALC_TACTIC.get()) {
        return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let tk = syntax::arg(stx, 0);
    let steps = syntax::arg(stx, 1);
    t.with_ref_tactic(&tk, |t| {
        slean_tactic::elab::tactic::elab_term::close_main_goal_using(
            t,
            CALC.get(),
            move |t, target, tag| {
                let steps_stx = steps.clone();
                with_tactic_info_context_expr(t, steps.clone(), move |t| {
                    let steps = slean_elab::calc::mk_calc_step_views(
                        t.inner_mut(),
                        TSyntax::from_obj(steps_stx.into_obj()),
                    )?;
                    let target = meta(t).instantiate_mvars(target);
                    let target = slean_data::vocab::expr::consume_mdata(&target);
                    let tag2 = tag.clone();
                    let (val, mvar_ids) =
                        slean_tactic::elab::tactic::elab_term::with_collecting_new_goals_from(
                            t,
                            |t| {
                                slean_tactic::elab::tactic::elab_term::run_term_elab(
                                    t,
                                    |term| elab_calc_body(term, &steps, &target, &tag2),
                                    false,
                                )
                            },
                            &tag,
                            CALC.get(),
                            false,
                        )?;
                    slean_tactic::elab::tactic::basic::push_goals(t, &mvar_ids);
                    Ok(val)
                })
            },
            false,
        )
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    /// Elaborator for the `calc` tactic mode variant.
    #[lean_obj::builtin_tactic(
        "Lean.calcTactic",
        decl = "Lean.Elab.Tactic.evalCalc",
        lean_src = "Lean/Elab/Tactic/Calc.lean:15",
        doc,
        range = "15:0-34:25",
        selection = "15:4-15:12"
    )]
    pub fn eval_calc(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<Obj> {
        crate::init_ports();
        super::eval_calc(t, &stx).map(|()| Obj::boxed(0))
    }
}
