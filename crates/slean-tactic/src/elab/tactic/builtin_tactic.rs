//! `Lean.Elab.Tactic.BuiltinTactic` (`Lean/Elab/Tactic/BuiltinTactic.lean`): the built-in
//! tactics that need no tactic-script incrementality: `done`, `rotate_left`/`rotate_right`,
//! `any_goals`, `choice`, `skip`, `fail_if_success`, `assumption`, `contradiction`, `eq_refl`,
//! `intros`, `revert`, `clear`, `subst`, `subst_vars`, `left`/`right`, `first` and `fail`.
//!
//! Not ported yet (the compiled originals run): the sequence and focusing tactics, which carry
//! the incremental snapshots (`evalSepTactics`, `evalTacticSeq*`, `evalParen`, `evalFocus`,
//! `·`, `case`), `all_goals` (it logs), `open`, `set_option`, `intro` (quotation patterns),
//! `match` intro, `clear_value`, `rename_i`, `subst_eqs`, `trace_state`, `dbg_trace`, `sleep`,
//! `replace`, `run_tac` and `with_annotate_state`.

use crate::calls;
use crate::elab::tactic::basic::{
    done, eval_tactic, get_main_goal, get_name_of_ident_prime, get_unsolved_goals,
    lift_meta_tactic, lift_meta_tactic_aux, replace_main_goal, with_main_context,
};
use crate::elab::tactic::elab_term::{get_fvar_id, get_fvar_ids, throw_unsupported_syntax};
use crate::meta::tactic::util::throw_error;
use crate::names;
use crate::runtime::{TacticOps, TacticResult};
use crate::syntax;
use lean_calls::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID;
use lean_obj::LeanStatic;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::expr::{Expr, ExprApi, MVarId};
use lean_types::lean::local_context::LocalDeclView;
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;
use slean_core::m;
use slean_core::rt::message::{indent_d, of_syntax};
use slean_meta::basic::MetaOps;

static KIND_INTROS: LeanStatic<Name> = LeanStatic::new();
static KIND_REVERT: LeanStatic<Name> = LeanStatic::new();
static KIND_CLEAR: LeanStatic<Name> = LeanStatic::new();
static KIND_SUBST: LeanStatic<Name> = LeanStatic::new();
static KIND_FAIL: LeanStatic<Name> = LeanStatic::new();
static NAME_LEFT: LeanStatic<Name> = LeanStatic::new();
static NAME_RIGHT: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_INTROS.set(dotted(&["Lean", "Parser", "Tactic", "intros"]));
    KIND_REVERT.set(dotted(&["Lean", "Parser", "Tactic", "revert"]));
    KIND_CLEAR.set(dotted(&["Lean", "Parser", "Tactic", "clear"]));
    KIND_SUBST.set(dotted(&["Lean", "Parser", "Tactic", "subst"]));
    KIND_FAIL.set(dotted(&["Lean", "Parser", "Tactic", "fail"]));
    NAME_LEFT.set(names::simple("left"));
    NAME_RIGHT.set(names::simple("right"));
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `evalDone`.
pub fn eval_done(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    done(t)
}

/// `getOptRotation stx`: 1 when absent, else the numeral.
fn get_opt_rotation(stx: &Syntax) -> usize {
    if syntax::is_none(stx) {
        1
    } else {
        calls::syntax_to_nat(&syntax::arg(stx, 0))
    }
}

/// `List.rotateLeft xs n`.
fn rotate_left(xs: Vec<MVarId>, n: usize) -> Vec<MVarId> {
    let len = xs.len();
    if len <= 1 {
        return xs;
    }
    let n = n % len;
    let mut v = xs[n..].to_vec();
    v.extend_from_slice(&xs[..n]);
    v
}

/// `List.rotateRight xs n`.
fn rotate_right(xs: Vec<MVarId>, n: usize) -> Vec<MVarId> {
    let len = xs.len();
    if len <= 1 {
        return xs;
    }
    let n = len - n % len;
    let mut v = xs[n..].to_vec();
    v.extend_from_slice(&xs[..n]);
    v
}

/// `evalRotateLeft`: `rotate_left n`.
pub fn eval_rotate_left(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let n = get_opt_rotation(&syntax::arg(stx, 1));
    let goals = t.get_goals();
    let gs: Vec<MVarId> = goals.iter().cloned().collect();
    // `rotateLeft` returns the list itself when it has at most one element.
    let new = if gs.len() <= 1 {
        goals
    } else {
        List::from_vec(rotate_left(gs, n))
    };
    t.set_goals(new);
    Ok(())
}

/// `evalRotateRight`: `rotate_right n`.
pub fn eval_rotate_right(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let n = get_opt_rotation(&syntax::arg(stx, 1));
    let goals = t.get_goals();
    let gs: Vec<MVarId> = goals.iter().cloned().collect();
    // `rotateRight` returns the list itself when it has at most one element.
    let new = if gs.len() <= 1 {
        goals
    } else {
        List::from_vec(rotate_right(gs, n))
    };
    t.set_goals(new);
    Ok(())
}

/// `evalAnyGoals`: `any_goals tac`, failing only when `tac` fails on every goal.
pub fn eval_any_goals(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let goals: Vec<MVarId> = t.get_goals().iter().cloned().collect();
    let tac = syntax::arg(stx, 1);
    let mut new_goals: Vec<MVarId> = Vec::new();
    let mut succeeded = false;
    for g in goals {
        if meta(t).get_expr_mvar_assignment(&g).is_some() {
            continue;
        }
        t.set_goals(List::cons(g.clone(), List::nil()));
        let ok = t.try_catch_restore(
            |t| {
                eval_tactic(t, tac.clone())?;
                Ok(Some(get_unsolved_goals(t)))
            },
            |_, _| Ok(None),
        )?;
        match ok {
            Some(gs) => {
                new_goals.extend(gs.iter().cloned());
                succeeded = true;
            }
            None => new_goals.push(g),
        }
    }
    if !succeeded {
        let msg = m!("Tactic failed on all goals:", indent_d(of_syntax(&tac)));
        return throw_error(meta(t), msg);
    }
    t.set_goals(List::from_vec(new_goals));
    Ok(())
}

/// `evalChoiceAux choiceStx i`: the first alternative that does not decline the syntax.
pub fn eval_choice_aux(t: &mut TacticM<'_>, choice_stx: &Syntax, i: usize) -> TacticResult<()> {
    if i >= syntax::num_args(choice_stx) {
        return throw_unsupported_syntax();
    }
    let tactic = syntax::arg(choice_stx, i);
    lean_obj::except::catch_internal_id(
        t,
        {
            use lean_types::lean::internal_exception_id::InternalExceptionIdApi;
            UNSUPPORTED_SYNTAX_EXCEPTION_ID
                .get()
                .idx()
                .to_small()
                .expect("a small id")
        },
        |t| {
            eval_tactic(t, tactic.clone())?;
            calls::push_choice_resolution_info(meta(t), choice_stx, i);
            Ok(())
        },
        |t, _| eval_choice_aux(t, choice_stx, i + 1),
    )
}

/// `evalChoice`.
pub fn eval_choice(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    eval_choice_aux(t, stx, 0)
}

/// `evalSkip`.
pub fn eval_skip(_t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    Ok(())
}

/// `evalFailIfSuccess`: `fail_if_success tac`.
pub fn eval_fail_if_success(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use crate::runtime::TacticCtxOps;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as TermContextApi;
    let ctx = t.inner().ctx().clone().with_err_to_sorry(false);
    t.with_term_ctx_tactic(&ctx, |t| {
        t.without_recover(|t| {
            let tactic = syntax::arg(stx, 1);
            let succeeded = t.try_catch_restore(
                |t| {
                    eval_tactic(t, tactic.clone())?;
                    Ok(true)
                },
                |_, _| Ok(false),
            )?;
            if succeeded {
                let msg = m!(
                    "The tactic provided to `fail_if_success` succeeded but was expected to fail:",
                    indent_d(of_syntax(&tactic))
                );
                return throw_error(meta(t), msg);
            }
            Ok(())
        })
    })
}

/// `evalAssumption` (synthetic opaque metavariables assignable, as after `refine`).
pub fn eval_assumption(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    lift_meta_tactic(t, |m, g| {
        calls::with_assignable_synthetic_opaque(m, |m| {
            crate::meta::tactic::assumption::assumption(m, &g)
        })?;
        Ok(List::nil())
    })
}

/// `evalContradiction`.
pub fn eval_contradiction(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    lift_meta_tactic(t, |m, g| {
        calls::contradiction(m, g)?;
        Ok(List::nil())
    })
}

/// `evalRefl` (`eq_refl`; synthetic opaque metavariables assignable, as `exact rfl`).
pub fn eval_refl(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    lift_meta_tactic(t, |m, g| {
        calls::with_assignable_synthetic_opaque(m, |m| calls::refl(m, g))?;
        Ok(List::nil())
    })
}

/// `evalIntros`: `intros` or `intros x y ...`.
pub fn eval_intros(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_of_kind(stx, KIND_INTROS.get()) || syntax::num_args(stx) != 2 {
        return throw_unsupported_syntax();
    }
    let ids: Vec<Syntax> = syntax::args(&syntax::arg(stx, 1)).iter().cloned().collect();
    if ids.is_empty() {
        return lift_meta_tactic(t, |m, g| {
            let (_, g) = crate::meta::tactic::intro::intros(m, &g)?;
            Ok(List::cons(g, List::nil()))
        });
    }
    let names: List<Name> = List::from_vec(ids.iter().map(get_name_of_ident_prime).collect());
    let n = ids.len();
    let fvars = lift_meta_tactic_aux(t, |m, g| {
        let (fvars, g) = crate::meta::tactic::intro::intro_n(m, &g, n, names, false)?;
        Ok((fvars, List::cons(g, List::nil())))
    })?;
    with_main_context(t, |t| {
        for (stx, fvar) in ids.iter().zip(fvars.iter()) {
            calls::add_local_var_info(t.inner_mut(), stx.clone(), Expr::fvar(fvar.clone()))?;
        }
        Ok(())
    })
}

/// `evalRevert`: `revert h₁ ... hₙ`.
pub fn eval_revert(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_REVERT.get(), 2) {
        return throw_unsupported_syntax();
    }
    let hs: Vec<Syntax> = syntax::args(&syntax::arg(stx, 1)).iter().cloned().collect();
    let g = get_main_goal(t)?;
    let fvars = get_fvar_ids(t, &hs)?;
    let (_, g) = crate::meta::tactic::revert::revert(meta(t), &g, &fvars, false, false)?;
    replace_main_goal(t, &List::cons(g, List::nil()))
}

/// `evalClear`: `clear h₁ ... hₙ`, the latest declaration first.
pub fn eval_clear(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_CLEAR.get(), 2) {
        return throw_unsupported_syntax();
    }
    let hs: Vec<Syntax> = syntax::args(&syntax::arg(stx, 1)).iter().cloned().collect();
    let fvars = get_fvar_ids(t, &hs)?;
    let fvars = with_main_context(t, |t| calls::sort_fvar_ids(meta(t), &fvars))?;
    for f in fvars.iter().rev() {
        with_main_context(t, |t| {
            let g = get_main_goal(t)?;
            let g = crate::meta::tactic::clear::clear(meta(t), &g, f)?;
            replace_main_goal(t, &List::cons(g, List::nil()))
        })?;
    }
    Ok(())
}

/// `forEachVar hs tac`.
pub fn for_each_var(
    t: &mut TacticM<'_>,
    hs: &[Syntax],
    tac: impl Fn(&mut MetaM<'_>, MVarId, lean_types::lean::expr::FVarId) -> TacticResult<MVarId>,
) -> TacticResult<()> {
    for h in hs {
        with_main_context(t, |t| {
            let f = get_fvar_id(t, h)?;
            let g = get_main_goal(t)?;
            let g = tac(meta(t), g, f)?;
            replace_main_goal(t, &List::cons(g, List::nil()))
        })?;
    }
    Ok(())
}

/// `evalSubst`: `subst h₁ ... hₙ`; a `let` variable is zeta-delta-reduced away instead.
pub fn eval_subst(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_SUBST.get(), 2) {
        return throw_unsupported_syntax();
    }
    let hs: Vec<Syntax> = syntax::args(&syntax::arg(stx, 1)).iter().cloned().collect();
    for_each_var(t, &hs, |m, g, f| {
        let decl = m.get_fvar_decl(&f)?;
        // `decl.isLet`: a `let` (not a `have`).
        if !matches!(decl.view(), LocalDeclView::Ldecl { nondep: false, .. }) {
            return calls::subst(m, g, f);
        }
        let ((), g) = crate::meta::tactic::replace::with_reverted(
            m,
            &g,
            &[f],
            |m, g2, fvars| {
                m.with_mvar_context(&g2, |m| {
                    let tgt = crate::meta::tactic::util::get_type(m, &g2)?;
                    let lean_types::lean::expr::ExprView::LetE { value, body, .. } = tgt.view()
                    else {
                        unreachable!("a let target after reverting a let variable");
                    };
                    let new = calls::instantiate1(body, value);
                    let g3 = crate::meta::tactic::replace::replace_target_def_eq(m, &g2, new)?;
                    let aliasing = fvars.iter().skip(1).map(|f| Some(f.clone())).collect();
                    Ok(((), aliasing, g3))
                })
            },
            false,
        )?;
        Ok(g)
    })
}

/// `evalSubstVars`: `subst_vars`.
pub fn eval_subst_vars(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    lift_meta_tactic(t, |m, g| {
        Ok(List::cons(calls::subst_vars(m, g)?, List::nil()))
    })
}

/// `evalFirst`: `first | tac | ...`, each alternative without recovery but the last.
pub fn eval_first(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let tacs: Vec<Syntax> = syntax::args(&syntax::arg(stx, 1)).iter().cloned().collect();
    if tacs.is_empty() {
        return throw_unsupported_syntax();
    }
    first_loop(t, &tacs, 0)
}

fn first_loop(t: &mut TacticM<'_>, tacs: &[Syntax], i: usize) -> TacticResult<()> {
    let tac = syntax::arg(&tacs[i], 1);
    if i == tacs.len() - 1 {
        return eval_tactic(t, tac);
    }
    t.or_else(|t| eval_tactic(t, tac), |t| first_loop(t, tacs, i + 1))
}

/// `evalFail`: `fail` or `fail "msg"`, with the goals.
pub fn eval_fail(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let goals = t.get_goals();
    let goals_msg = lean_calls::lean::elab::tactic::basic::goals_to_message_data(goals);
    if !syntax::is_of_kind(stx, KIND_FAIL.get()) || syntax::num_args(stx) != 2 {
        return throw_unsupported_syntax();
    }
    let opt = syntax::arg(stx, 1);
    match syntax::get_optional(&opt) {
        None if syntax::is_none(&opt) => {
            let msg = m!("Failed: `fail` tactic was invoked\n", goals_msg);
            throw_error(meta(t), msg)
        }
        Some(s) if calls::is_str_lit_q(&s).is_some() => {
            let text = calls::is_str_lit_q(&s).expect("a string literal");
            let msg = m!(text, "\n", goals_msg);
            throw_error(meta(t), msg)
        }
        _ => throw_unsupported_syntax(),
    }
}

/// `evalLeft`: `left`.
pub fn eval_left(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    lift_meta_tactic(t, |m, g| {
        crate::meta::tactic::apply::nth_constructor(
            m,
            NAME_LEFT.get(),
            &lean_obj::Nat::small(0),
            Some(&lean_obj::Nat::small(2)),
            &g,
        )
    })
}

/// `evalRight`: `right`.
pub fn eval_right(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    lift_meta_tactic(t, |m, g| {
        crate::meta::tactic::apply::nth_constructor(
            m,
            NAME_RIGHT.get(),
            &lean_obj::Nat::small(1),
            Some(&lean_obj::Nat::small(2)),
            &g,
        )
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    macro_rules! tactic_exports {
        (borrowed: $($b:ident),* ; owned: $($o:ident),* $(,)?) => {
            $(
                pub fn $b(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
                    crate::init_ports();
                    super::$b(t, stx)
                }
            )*
            $(
                pub fn $o(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
                    crate::init_ports();
                    super::$o(t, &stx)
                }
            )*
        };
    }

    tactic_exports!(
        borrowed: eval_done,
        eval_rotate_left,
        eval_rotate_right,
        eval_any_goals,
        eval_skip,
        eval_fail_if_success,
        eval_assumption,
        eval_contradiction,
        eval_refl,
        eval_subst_vars,
        eval_first,
        eval_left,
        eval_right;
        owned: eval_choice,
        eval_intros,
        eval_revert,
        eval_clear,
        eval_subst,
        eval_fail,
    );

    pub fn eval_choice_aux(
        t: &mut TacticM<'_>,
        choice_stx: Syntax,
        i: lean_obj::Nat,
    ) -> TacticResult<()> {
        crate::init_ports();
        super::eval_choice_aux(t, &choice_stx, i.to_small().unwrap_or(usize::MAX))
    }
}
