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
/// `evalTactic` as a Lean closure (`Syntax → TacticM Unit`).
fn eval_tactic_closure() -> lean_obj::Obj {
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};
    Closure::from_monadic_fn::<lean_types::monad::TacticFamily>(1, |t, mut args| {
        let stx = Syntax::from_obj(args.pop().expect("one argument"));
        crate::elab::tactic::basic::eval_tactic(t, stx)
            .map(|()| Obj::boxed(0))
            .map_err(|e| e.into_obj())
    })
    .into_obj()
}

/// `evalSepTactics` (the compiled original) as a Lean closure.
fn eval_sep_tactics_closure() -> lean_obj::Obj {
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};
    Closure::from_monadic_fn::<lean_types::monad::TacticFamily>(1, |t, mut args| {
        let stx = Syntax::from_obj(args.pop().expect("one argument"));
        lean_calls::lean::elab::tactic::builtin_tactic::eval_sep_tactics(t, stx)
            .map(|_| Obj::boxed(0))
            .map_err(|e| e.into_obj())
    })
    .into_obj()
}

/// `Term.withNarrowedArgTacticReuse argIdx act stx` at `TacticM`.
fn with_narrowed_arg_tactic_reuse(
    t: &mut TacticM<'_>,
    arg_idx: usize,
    act: lean_obj::Obj,
    stx: &Syntax,
) -> TacticResult<()> {
    lean_calls::lean::elab::tactic::builtin_tactic::with_narrowed_arg_tactic_reuse_at_tactic(
        t,
        lean_obj::Nat::from_u64(arg_idx as u64),
        act,
        stx.clone(),
    )
    .map(drop)
}

/// `evalWithAnnotateState`: `with_annotate_state stx tac`.
pub fn eval_with_annotate_state(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};
    let stx2 = stx.clone();
    let x = Closure::from_monadic_fn::<lean_types::monad::TacticFamily>(0, move |t, _| {
        with_narrowed_arg_tactic_reuse(t, 2, eval_tactic_closure(), &stx2)
            .map(|()| Obj::boxed(0))
            .map_err(|e| e.into_obj())
    });
    lean_calls::lean::elab::tactic::basic::with_tactic_info_context::<Obj>(
        t,
        syntax::arg(stx, 1),
        x.into_obj(),
    )
    .map(drop)
}

/// `evalSeq1`: `evalSepTactics stx[0]`.
pub fn eval_seq1(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    lean_calls::lean::elab::tactic::builtin_tactic::eval_sep_tactics(t, syntax::arg(stx, 0))
        .map(drop)
}

/// `evalParen`: `(tac)`.
pub fn eval_paren(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    with_narrowed_arg_tactic_reuse(t, 1, eval_tactic_closure(), stx)
}

/// `evalTacticSeq1Indented`.
pub fn eval_tactic_seq1_indented(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    with_narrowed_arg_tactic_reuse(t, 0, eval_sep_tactics_closure(), stx)
}

/// `evalTacticSeq`.
pub fn eval_tactic_seq(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    with_narrowed_arg_tactic_reuse(t, 0, eval_tactic_closure(), stx)
}

static KIND_CASE: LeanStatic<Name> = LeanStatic::new();
static KIND_CASE_PRIME: LeanStatic<Name> = LeanStatic::new();
static KIND_RENAME_I: LeanStatic<Name> = LeanStatic::new();

/// The kinds of the `case` tactics (set by `init`).
pub fn init_case_kinds() {
    let tactic = |s: &str| {
        ["Lean", "Parser", "Tactic", s]
            .iter()
            .fold(names::anonymous(), |n, p| {
                lean_types::init::prelude::Name::str(n, lean_obj::LString::new(p))
            })
    };
    KIND_CASE.set(tactic("case"));
    KIND_CASE_PRIME.set(tactic("case'"));
    KIND_RENAME_I.set(tactic("renameI"));
}

/// `mkNullNode args`.
fn mk_null_node(args: Vec<Syntax>) -> Syntax {
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi, SyntaxApi};
    Syntax::node(
        SourceInfo::none(),
        syntax::null_kind().clone(),
        lean_obj::LArray::from_vec(args),
    )
}

/// `withTacticInfoContext stx x` with a Rust `x`.
fn with_tactic_info_context(
    t: &mut TacticM<'_>,
    stx: Syntax,
    x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<()> + 'static,
) -> TacticResult<()> {
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};
    let x = std::cell::RefCell::new(Some(x));
    let act = Closure::from_monadic_fn::<lean_types::monad::TacticFamily>(0, move |t, _| {
        let x = x.borrow_mut().take().expect("run once");
        x(t).map(|()| Obj::boxed(0)).map_err(|e| e.into_obj())
    });
    lean_calls::lean::elab::tactic::basic::with_tactic_info_context::<Obj>(t, stx, act.into_obj())
        .map(drop)
}

/// `closeUsingOrAdmit tac` with a Rust `tac`.
fn close_using_or_admit(
    t: &mut TacticM<'_>,
    tac: impl FnOnce(&mut TacticM<'_>) -> TacticResult<()> + 'static,
) -> TacticResult<()> {
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};
    let tac = std::cell::RefCell::new(Some(tac));
    let act = Closure::from_monadic_fn::<lean_types::monad::TacticFamily>(0, move |t, _| {
        let tac = tac.borrow_mut().take().expect("run once");
        tac(t).map(|()| Obj::boxed(0)).map_err(|e| e.into_obj())
    });
    lean_calls::lean::elab::tactic::basic::close_using_or_admit(t, act.into_obj()).map(drop)
}

/// The `tag hs*` alternatives of a `case` tactic.
fn case_args(stx: &Syntax) -> Vec<(lean_types::init::prelude::TSyntax, Syntax)> {
    syntax::sep_args(&syntax::arg(stx, 1))
        .into_iter()
        .map(|a| {
            let tag = lean_types::init::prelude::TSyntax::from_obj(syntax::arg(&a, 0).into_obj());
            (tag, syntax::arg(&a, 1))
        })
        .collect()
}

/// `getCaseGoals tag` then `renameInaccessibles g hs`.
fn case_goal(
    t: &mut TacticM<'_>,
    tag: &lean_types::init::prelude::TSyntax,
    hs: &Syntax,
) -> TacticResult<(MVarId, List<MVarId>)> {
    use lean_obj::Value;
    let r = lean_calls::lean::elab::tactic::builtin_tactic::get_case_goals(t, tag.clone())?;
    let (g, gs) = (r.fst().clone(), r.snd().clone());
    let hs_arr: lean_obj::LArray<Syntax> = syntax::args(hs);
    let g = lean_calls::lean::elab::tactic::rename_inaccessibles::rename_inaccessibles(
        t.inner_mut(),
        g,
        hs_arr.into_obj(),
    )?;
    Ok((g, gs))
}

/// `evalCase`: `case tag hs* | ... => tac`.
pub fn eval_case(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_CASE.get(), 4) {
        return throw_unsupported_syntax();
    }
    let case_tk = syntax::arg(stx, 0);
    let arr = syntax::arg(stx, 2);
    let tac = syntax::arg(stx, 3);
    let args = case_args(stx);
    crate::elab::tactic::elab_term::without_tactic_incrementality(t, args.len() > 1, |t| {
        for (tag, hs) in &args {
            let (g, gs) = case_goal(t, tag, hs)?;
            t.set_goals(List::cons(g.clone(), List::nil()));
            crate::meta::tactic::util::set_tag(t.inner_mut().inner_mut(), &g, names::anonymous());
            let case_ref = mk_null_node(vec![arr.clone(), tac.clone()]);
            let info_ref = mk_null_node(vec![case_tk.clone(), arr.clone()]);
            let stx2 = stx.clone();
            crate::runtime::TacticCtxOps::with_ref_tactic(t, &case_ref, |t| {
                close_using_or_admit(t, move |t| {
                    with_tactic_info_context(t, info_ref, move |t| {
                        with_narrowed_arg_tactic_reuse(t, 3, eval_tactic_closure(), &stx2)
                    })
                })
            })?;
            t.set_goals(gs);
        }
        Ok(())
    })
}

/// `evalCase'`: `case' tag hs* | ... => tac` (goals not required to be closed).
pub fn eval_case_prime(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_CASE_PRIME.get(), 4) {
        return throw_unsupported_syntax();
    }
    let case_tk = syntax::arg(stx, 0);
    let arr = syntax::arg(stx, 2);
    let tac = syntax::arg(stx, 3);
    let mut acc: Vec<MVarId> = Vec::new();
    for (tag, hs) in case_args(stx) {
        let (g, gs) = case_goal(t, &tag, &hs)?;
        let mvar_tag = crate::meta::tactic::util::get_tag(t.inner_mut().inner_mut(), &g)?;
        t.set_goals(List::cons(g, List::nil()));
        let case_ref = mk_null_node(vec![arr.clone(), tac.clone()]);
        let info_ref = mk_null_node(vec![case_tk.clone(), arr.clone()]);
        let tac2 = tac.clone();
        crate::runtime::TacticCtxOps::with_ref_tactic(t, &case_ref, |t| {
            with_tactic_info_context(t, info_ref, move |t| {
                crate::elab::tactic::basic::eval_tactic(t, tac2)
            })
        })?;
        let gs2 = crate::elab::tactic::basic::get_unsolved_goals(t);
        let gs2: Vec<MVarId> = gs2.iter().cloned().collect();
        if gs2.len() == 1 {
            crate::meta::tactic::util::set_tag(t.inner_mut().inner_mut(), &gs2[0], mvar_tag);
        }
        acc.extend(gs2);
        t.set_goals(gs);
    }
    let mut all = acc;
    all.extend(t.get_goals().iter().cloned());
    t.set_goals(List::from_vec(all));
    Ok(())
}

/// `evalRenameInaccessibles`: `rename_i hs*`.
pub fn eval_rename_inaccessibles(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use lean_obj::Value;
    if !syntax::is_node_of(stx, KIND_RENAME_I.get(), 2) {
        return throw_unsupported_syntax();
    }
    let g = crate::elab::tactic::basic::get_main_goal(t)?;
    let hs: lean_obj::LArray<Syntax> = syntax::args(&syntax::arg(stx, 1));
    let g = lean_calls::lean::elab::tactic::rename_inaccessibles::rename_inaccessibles(
        t.inner_mut(),
        g,
        hs.into_obj(),
    )?;
    crate::elab::tactic::basic::replace_main_goal(t, &List::cons(g, List::nil()))
}

/// `evalSubstEqs`: `subst_eqs`.
pub fn eval_subst_eqs(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    crate::elab::tactic::basic::lift_meta_tactic1(t, |m, g| {
        crate::meta::tactic::cases::subst_eqs(m, &g)
    })
}

pub mod exports {
    use super::*;

    pub fn eval_tactic_seq_bracketed(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_tactic_seq_bracketed(t, &stx)
    }

    pub fn eval_tactic_c_dot(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_tactic_c_dot(t, &stx)
    }

    pub fn eval_focus(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_focus(t, &stx)
    }

    pub fn eval_case(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_case(t, &stx)
    }

    pub fn eval_case_prime(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_case_prime(t, &stx)
    }

    pub fn eval_rename_inaccessibles(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_rename_inaccessibles(t, &stx)
    }

    pub fn eval_subst_eqs(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_subst_eqs(t, stx)
    }

    pub fn eval_with_annotate_state(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_with_annotate_state(t, &stx)
    }

    pub fn eval_seq1(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_seq1(t, stx)
    }

    pub fn eval_paren(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_paren(t, &stx)
    }

    pub fn eval_tactic_seq1_indented(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_tactic_seq1_indented(t, &stx)
    }

    pub fn eval_tactic_seq(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_tactic_seq(t, &stx)
    }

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

// ----- The rest of `Lean.Elab.Tactic.BuiltinTactic` -----

/// `withInfoContext (pure ()) initInfo`: an empty node with `initInfo`'s info, when the info
/// state is enabled.
fn push_initial_info(t: &mut TacticM<'_>, init_info: lean_obj::Obj) -> TacticResult<()> {
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    use lean_types::lean::core_m::StateApi;
    use lean_types::lean::elab::info_tree::types::InfoStateApi;
    let enabled = meta(t).inner().with_state(|s| s.info_state().enabled());
    if !enabled {
        return Ok(());
    }
    let info = Closure::from_obj(init_info)
        .call(t, vec![])
        .map_err(lean_types::lean::exception::Exception::from_obj)?;
    calls::push_info_leaf(
        meta(t),
        lean_types::lean::elab::info_tree::types::Info::from_obj(info),
    );
    Ok(())
}

/// `evalTacticSeqBracketed`: `{ tacs }`.
pub fn eval_tactic_seq_bracketed(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use crate::runtime::TacticCtxOps;
    let init_info =
        lean_calls::lean::elab::tactic::basic::mk_initial_tactic_info(t, syntax::arg(stx, 0))?;
    let stx2 = stx.clone();
    t.with_ref_tactic(&syntax::arg(stx, 2), |t| {
        close_using_or_admit(t, move |t| {
            push_initial_info(t, init_info)?;
            with_narrowed_arg_tactic_reuse(t, 1, eval_sep_tactics_closure(), &stx2)
        })
    })
}

/// `evalTacticCDot`: `· tacs`.
pub fn eval_tactic_c_dot(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use crate::runtime::TacticCtxOps;
    let init_info =
        lean_calls::lean::elab::tactic::basic::mk_initial_tactic_info(t, syntax::arg(stx, 0))?;
    let stx2 = stx.clone();
    // `withCaseRef stx[0] stx[1]`: `withRef (mkNullNode #[arrow, body])`.
    let r = mk_null_node(vec![syntax::arg(stx, 0), syntax::arg(stx, 1)]);
    t.with_ref_tactic(&r, |t| {
        close_using_or_admit(t, move |t| {
            push_initial_info(t, init_info)?;
            with_narrowed_arg_tactic_reuse(t, 1, eval_tactic_closure(), &stx2)
        })
    })
}

/// `evalFocus`: `focus tac`.
pub fn eval_focus(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use crate::runtime::TacticOps;
    let init_info =
        lean_calls::lean::elab::tactic::basic::mk_initial_tactic_info(t, syntax::arg(stx, 0))?;
    // `focus`: only the main goal, the others put back after it.
    let goals = crate::elab::tactic::basic::get_unsolved_goals(t);
    let gv: Vec<MVarId> = goals.iter().cloned().collect();
    let Some((g, rest)) = gv.split_first() else {
        return crate::elab::tactic::basic::throw_no_goals_to_be_solved(t);
    };
    t.set_goals(List::cons(g.clone(), List::nil()));
    push_initial_info(t, init_info)?;
    with_narrowed_arg_tactic_reuse(t, 1, eval_tactic_closure(), stx)?;
    let new_goals = crate::elab::tactic::basic::get_unsolved_goals(t);
    let mut all: Vec<MVarId> = new_goals.iter().cloned().collect();
    all.extend(rest.iter().cloned());
    t.set_goals(List::from_vec(all));
    Ok(())
}
