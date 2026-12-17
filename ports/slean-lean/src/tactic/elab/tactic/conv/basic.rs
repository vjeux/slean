//! `Lean.Elab.Tactic.Conv.Basic` (`Lean/Elab/Tactic/Conv/Basic.lean`): `conv` goals
//! `⊢ lhs = ?rhs` (marked with the `_lhsGoal` annotation), `convert`, the left-hand side
//! updates and the basic `conv` tactics.
//! The sequence tactics (`evalSepByIndentConv`, `convSeq1Indented`, `convSeqBracketed`,
//! `nestedConv`) and `conv` itself (`evalConv`, `convTarget`, `convLocalDecl`) build the syntax
//! their Lean quotations denote (crate::tactic::quote).

use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{
    eval_tactic, focus, get_main_goal, get_main_target, get_unsolved_goals, lift_meta_tactic1,
    prune_solved_goals, replace_main_goal, with_main_context,
};
use crate::tactic::elab::tactic::elab_term::get_fvar_ids;
use crate::tactic::meta::tactic::util::{
    get_tag, get_type, mk_fresh_expr_synthetic_opaque_mvar, throw_error,
};
use crate::tactic::names;
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic::syntax;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::lean::metavar_context::MetavarKind;
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `mkLHSGoal e`: `e` (its weak head normal form unless it is an equality) annotated as a `conv`
/// goal.
pub fn mk_lhs_goal(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    if calls::eq_q(&e).is_some() {
        Ok(crate::data::vocab::expr3::mk_lhs_goal_raw(e))
    } else {
        let e = m.whnf(e)?;
        Ok(crate::data::vocab::expr3::mk_lhs_goal_raw(e))
    }
}

/// `mkConvGoalFor lhs tag`: `(?rhs, ?newGoal)` with `?newGoal : lhs = ?rhs`.
pub fn mk_conv_goal_for(
    m: &mut MetaM<'_>,
    lhs: &Expr,
    tag: lean_types::init::prelude::Name,
) -> MetaResult<(Expr, Expr)> {
    let lhs_type = m.infer_type(lhs.clone())?;
    let rhs = calls::mk_fresh_expr_mvar(m, lhs_type, MetavarKind::Natural, names::anonymous())?;
    let eq = calls::mk_eq(m, lhs.clone(), rhs.clone())?;
    let target_new = crate::data::vocab::expr3::mk_lhs_goal_raw(eq);
    let new_goal = mk_fresh_expr_synthetic_opaque_mvar(m, target_new, tag)?;
    Ok((rhs, new_goal))
}

/// `markAsConvGoal mvarId`.
pub fn mark_as_conv_goal(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<MVarId> {
    let target = get_type(m, mvar_id)?;
    if crate::data::vocab::expr3::is_lhs_goal_q(&target)
        .get()
        .is_some()
    {
        return Ok(mvar_id.clone());
    }
    let ty = get_type(m, mvar_id)?;
    let t2 = mk_lhs_goal(m, ty)?;
    crate::tactic::meta::tactic::replace::replace_target_def_eq(m, mvar_id, t2)
}

/// `mvarId.refl <|> mvarId.inferInstance <|> pure ()` (MetaM's `<|>` backtracks).
fn close_by_refl_or_instance(m: &mut MetaM<'_>, g: &MVarId) -> MetaResult<()> {
    let s = m.save_state()?;
    let g1 = g.clone();
    lean_obj::except::try_catch(
        m,
        |m| crate::tactic::meta::tactic::refl::refl(m, &g1, true),
        |m, _| {
            m.restore(&s)?;
            let s2 = m.save_state()?;
            let g2 = g.clone();
            lean_obj::except::try_catch(
                m,
                |m| crate::tactic::meta::tactic::util::exports::infer_instance(m, g2).map(drop),
                |m, _| {
                    m.restore(&s2)?;
                    Ok(())
                },
            )
        },
    )
}

/// `convert lhs conv`: runs `conv` on `⊢ lhs = ?rhs`, closes what remains by `rfl` or instances,
/// and returns `(?rhs, ?p)` instantiated.
pub fn convert(
    t: &mut TacticM<'_>,
    lhs: &Expr,
    conv: impl FnOnce(&mut TacticM<'_>) -> TacticResult<()>,
) -> TacticResult<(Expr, Expr)> {
    let (rhs, new_goal) = mk_conv_goal_for(meta(t), lhs, names::anonymous())?;
    let saved = t.get_goals();
    let ExprView::Mvar { mvar_id } = new_goal.view() else {
        unreachable!("a metavariable");
    };
    let g = mvar_id.clone();
    let r = (|| {
        t.set_goals(List::cons(g, List::nil()));
        conv(t)?;
        for g in t.get_goals().iter() {
            close_by_refl_or_instance(meta(t), g)?;
        }
        prune_solved_goals(t);
        let goals = t.get_goals();
        if goals.iter().next().is_some() {
            let msg = m!(
                "Tactic `conv` failed: There are unsolved goals\n",
                crate::tactic::elab::tactic::basic::exports::goals_to_message_data(goals)
            );
            return throw_error(meta(t), msg);
        }
        Ok(())
    })();
    t.set_goals(saved);
    r?;
    let rhs = meta(t).instantiate_mvars(rhs);
    let new_goal = meta(t).instantiate_mvars(new_goal);
    Ok((rhs, new_goal))
}

/// `getLhsRhsCore mvarId`.
pub fn get_lhs_rhs_core(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<(Expr, Expr)> {
    m.with_mvar_context(mvar_id, |m| {
        let ty = get_type(m, mvar_id)?;
        let r = crate::meta::match_util::exports::match_eq_q(m, ty)?;
        let Some(p) = r.get() else {
            return throw_error(
                m,
                calls::string_to_message_data(
                    "Internal error: Conversion-mode tactic found an invalid `conv` goal",
                ),
            );
        };
        let (_, lr) = (p.fst().clone(), p.snd().clone());
        Ok((lr.fst().clone(), lr.snd().clone()))
    })
}

/// `getLhsRhs`.
pub fn get_lhs_rhs(t: &mut TacticM<'_>) -> TacticResult<(Expr, Expr)> {
    let g = get_main_goal(t)?;
    get_lhs_rhs_core(meta(t), &g)
}

/// `getLhs`.
pub fn get_lhs(t: &mut TacticM<'_>) -> TacticResult<Expr> {
    Ok(get_lhs_rhs(t)?.0)
}

/// `getRhs`.
pub fn get_rhs(t: &mut TacticM<'_>) -> TacticResult<Expr> {
    Ok(get_lhs_rhs(t)?.1)
}

/// `updateLhs lhs' h`: `⊢ lhs = rhs` becomes `⊢ lhs' = rhs` using `h : lhs = lhs'`.
pub fn update_lhs(t: &mut TacticM<'_>, lhs2: Expr, h: Expr) -> TacticResult<()> {
    let g = get_main_goal(t)?;
    let rhs = get_rhs(t)?;
    let eq = calls::mk_eq(meta(t), lhs2, rhs)?;
    let tag = get_tag(meta(t), &g)?;
    let new_goal = mk_fresh_expr_synthetic_opaque_mvar(
        meta(t),
        crate::data::vocab::expr3::mk_lhs_goal_raw(eq),
        tag,
    )?;
    let proof = crate::meta::app_builder::exports::mk_eq_trans(meta(t), h, new_goal.clone())?;
    calls::assign(meta(t), &g, proof);
    let ExprView::Mvar { mvar_id } = new_goal.view() else {
        unreachable!("a metavariable");
    };
    replace_main_goal(t, &List::cons(mvar_id.clone(), List::nil()))
}

/// `changeLhs lhs'`: the definitionally equal `lhs'` for `lhs`.
pub fn change_lhs(t: &mut TacticM<'_>, lhs2: Expr) -> TacticResult<()> {
    let rhs = get_rhs(t)?;
    lift_meta_tactic1(t, |m, g| {
        let eq = calls::mk_eq(m, lhs2, rhs)?;
        crate::tactic::meta::tactic::replace::replace_target_def_eq(
            m,
            &g,
            crate::data::vocab::expr3::mk_lhs_goal_raw(eq),
        )
        .map(Some)
    })
}

/// `evalWhnf`: `whnf`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.Conv.whnf",
    decl = "Lean.Elab.Tactic.Conv.evalWhnf",
    lean_src = "Lean/Elab/Tactic/Conv/Basic.lean:89",
    range = "89:47-91:34",
    selection = "89:51-89:59"
)]
pub fn eval_whnf(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    with_main_context(t, |t| {
        let lhs = get_lhs(t)?;
        let e = meta(t).whnf(lhs)?;
        change_lhs(t, e)
    })
}

/// `evalReduce`: `reduce`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.Conv.reduce",
    decl = "Lean.Elab.Tactic.Conv.evalReduce",
    lean_src = "Lean/Elab/Tactic/Conv/Basic.lean:93",
    range = "93:49-95:36",
    selection = "93:53-93:63"
)]
pub fn eval_reduce(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    with_main_context(t, |t| {
        let lhs = get_lhs(t)?;
        let e = crate::meta::reduce::exports::reduce(meta(t), lhs, true, true, true)?;
        change_lhs(t, e)
    })
}

/// `evalZeta`: `zeta`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.Conv.zeta",
    decl = "Lean.Elab.Tactic.Conv.evalZeta",
    lean_src = "Lean/Elab/Tactic/Conv/Basic.lean:97",
    range = "97:47-99:40",
    selection = "97:51-97:59"
)]
pub fn eval_zeta(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    with_main_context(t, |t| {
        let lhs = get_lhs(t)?;
        let e = crate::meta::transform::exports::zeta_reduce(meta(t), lhs, true, true, true)?;
        change_lhs(t, e)
    })
}

/// `convClear mvarId fvarId`: the hypothesis cleared from the `conv` goal and from its `?rhs`.
pub fn conv_clear(m: &mut MetaM<'_>, mvar_id: &MVarId, fvar_id: &FVarId) -> MetaResult<MVarId> {
    let (lhs, rhs) = get_lhs_rhs_core(m, mvar_id)?;
    let rhs = m.instantiate_mvars(rhs);
    let ExprView::Mvar { mvar_id: rhs_mvar } = rhs.view() else {
        return crate::tactic::meta::tactic::clear::clear(m, mvar_id, fvar_id);
    };
    let rhs_mvar = rhs_mvar.clone();
    let rhs_kind = calls::mvar_kind(m, &rhs_mvar)?;
    let rhs2 = crate::tactic::meta::tactic::clear::clear(m, &rhs_mvar, fvar_id)?;
    calls::set_mvar_kind(m, &rhs2, rhs_kind);
    let eq = calls::mk_eq(m, lhs, Expr::mvar(rhs2))?;
    let g2 = crate::tactic::meta::tactic::replace::replace_target_def_eq(
        m,
        mvar_id,
        crate::data::vocab::expr3::mk_lhs_goal_raw(eq),
    )?;
    crate::tactic::meta::tactic::clear::clear(m, &g2, fvar_id)
}

/// `evalClear`: `clear h₁ ... hₙ` in `conv` mode.
pub fn eval_clear(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let hs: Vec<Syntax> = syntax::args(&syntax::arg(stx, 1)).iter().cloned().collect();
    let fvar_ids = get_fvar_ids(t, &hs)?;
    let fvar_ids = with_main_context(t, |t| Ok(calls::sort_fvar_ids(meta(t), &fvar_ids)?))?;
    for f in fvar_ids.iter().rev() {
        with_main_context(t, |t| {
            let g = get_main_goal(t)?;
            let g2 = conv_clear(meta(t), &g, f)?;
            replace_main_goal(t, &List::cons(g2, List::nil()))
        })?;
    }
    Ok(())
}

/// `evalNestedConv`'s and `evalConvConvSeq`'s core: `conv => code` on the left-hand side.
pub fn eval_conv_conv_seq(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    with_main_context(t, |t| {
        let lhs = get_lhs(t)?;
        let code = syntax::arg(&syntax::arg(stx, 2), 0);
        let (lhs_new, proof) = convert(t, &lhs, |t| eval_tactic(t, code))?;
        update_lhs(t, lhs_new, proof)
    })
}

/// `evalParen`: `(convSeq)`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.Conv.paren",
    decl = "Lean.Elab.Tactic.Conv.evalParen",
    lean_src = "Lean/Elab/Tactic/Conv/Basic.lean:131",
    range = "131:48-132:19",
    selection = "131:52-131:61"
)]
pub fn eval_paren(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    eval_tactic(t, syntax::arg(stx, 1))
}

/// `evalConvSeq`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.Conv.convSeq",
    decl = "Lean.Elab.Tactic.Conv.evalConvSeq",
    lean_src = "Lean/Elab/Tactic/Conv/Basic.lean:123",
    range = "123:50-124:19",
    selection = "123:54-123:65"
)]
pub fn eval_conv_seq(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    eval_tactic(t, syntax::arg(stx, 0))
}

/// `evalConvTactic`: `tactic => tacticSeq`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.Conv.convTactic",
    decl = "Lean.Elab.Tactic.Conv.evalConvTactic",
    lean_src = "Lean/Elab/Tactic/Conv/Basic.lean:159",
    range = "159:53-160:19",
    selection = "159:57-159:71"
)]
pub fn eval_conv_tactic(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    eval_tactic(t, syntax::arg(stx, 2))
}

/// `remarkAsConvGoal`: goals `⊢ a = ?m ..` annotated as `conv` goals again.
pub fn remark_as_conv_goal(t: &mut TacticM<'_>) -> TacticResult<()> {
    let goals: Vec<MVarId> = get_unsolved_goals(t).iter().cloned().collect();
    let mut new_goals = Vec::new();
    for g in goals {
        let g2 = meta(t).with_mvar_context(&g, |m| {
            let target = get_type(m, &g)?;
            let r = crate::meta::match_util::exports::match_eq_q(m, target.clone())?;
            if let Some(p) = r.get() {
                let rhs = p.snd().snd().clone();
                if matches!(
                    crate::tactic::expr_util::app_fn_args(&rhs).0.view(),
                    ExprView::Mvar { .. }
                ) {
                    let t2 = mk_lhs_goal(m, target)?;
                    return crate::tactic::meta::tactic::replace::replace_target_def_eq(m, &g, t2);
                }
            }
            Ok(g.clone())
        })?;
        new_goals.push(g2);
    }
    t.set_goals(List::from_vec(new_goals));
    Ok(())
}

/// `evalNestedTacticCore`: `tactic' => tacticSeq`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.Conv.nestedTacticCore",
    decl = "Lean.Elab.Tactic.Conv.evalNestedTacticCore",
    lean_src = "Lean/Elab/Tactic/Conv/Basic.lean:147",
    range = "147:59-149:34",
    selection = "147:63-147:83"
)]
pub fn eval_nested_tactic_core(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    eval_tactic(t, syntax::arg(stx, 2))?;
    remark_as_conv_goal(t)
}

/// `evalNestedTactic`: `tactic => tacticSeq` with the `conv` annotation removed first.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.Conv.nestedTactic",
    decl = "Lean.Elab.Tactic.Conv.evalNestedTactic",
    lean_src = "Lean/Elab/Tactic/Conv/Basic.lean:151",
    range = "151:55-157:43",
    selection = "151:59-151:75"
)]
pub fn eval_nested_tactic(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let seq = syntax::arg(stx, 2);
    let target = get_main_target(t)?;
    if crate::data::vocab::expr3::is_lhs_goal_q(&target)
        .get()
        .is_some()
    {
        let inner = crate::data::vocab::expr::mdata_expr_bang(&target);
        lift_meta_tactic1(t, |m, g| {
            crate::tactic::meta::tactic::replace::replace_target_def_eq(m, &g, inner).map(Some)
        })?;
    }
    focus(t, |t| {
        eval_tactic(t, seq)?;
        remark_as_conv_goal(t)
    })
}

static K_ALL_GOALS: lean_obj::LeanStatic<lean_types::init::prelude::Name> =
    lean_obj::LeanStatic::new();
static K_TACTIC_SEQ: lean_obj::LeanStatic<lean_types::init::prelude::Name> =
    lean_obj::LeanStatic::new();
static K_TACTIC_SEQ1_INDENTED: lean_obj::LeanStatic<lean_types::init::prelude::Name> =
    lean_obj::LeanStatic::new();
static K_TACTIC_PAREN: lean_obj::LeanStatic<lean_types::init::prelude::Name> =
    lean_obj::LeanStatic::new();
static K_TACTIC_TRY: lean_obj::LeanStatic<lean_types::init::prelude::Name> =
    lean_obj::LeanStatic::new();
static K_WITH_REDUCIBLE: lean_obj::LeanStatic<lean_types::init::prelude::Name> =
    lean_obj::LeanStatic::new();
static K_TACTIC_RFL: lean_obj::LeanStatic<lean_types::init::prelude::Name> =
    lean_obj::LeanStatic::new();
static K_CONV: lean_obj::LeanStatic<lean_types::init::prelude::Name> = lean_obj::LeanStatic::new();
static K_CONV_SEQ: lean_obj::LeanStatic<lean_types::init::prelude::Name> =
    lean_obj::LeanStatic::new();
static K_CONV_SEQ1_INDENTED: lean_obj::LeanStatic<lean_types::init::prelude::Name> =
    lean_obj::LeanStatic::new();
static K_CONV_PATTERN: lean_obj::LeanStatic<lean_types::init::prelude::Name> =
    lean_obj::LeanStatic::new();
static K_CONV_PAREN: lean_obj::LeanStatic<lean_types::init::prelude::Name> =
    lean_obj::LeanStatic::new();

fn dotted(s: &str) -> lean_types::init::prelude::Name {
    s.split('.').fold(names::anonymous(), |n, c| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(c))
    })
}

/// The module's closed terms (the syntax kinds its quotations build), set once at initialization.
pub fn init() {
    K_ALL_GOALS.set(dotted("Lean.Parser.Tactic.allGoals"));
    K_TACTIC_SEQ.set(dotted("Lean.Parser.Tactic.tacticSeq"));
    K_TACTIC_SEQ1_INDENTED.set(dotted("Lean.Parser.Tactic.tacticSeq1Indented"));
    K_TACTIC_PAREN.set(dotted("Lean.Parser.Tactic.paren"));
    K_TACTIC_TRY.set(dotted("Lean.Parser.Tactic.tacticTry_"));
    K_WITH_REDUCIBLE.set(dotted("Lean.Parser.Tactic.withReducible"));
    K_TACTIC_RFL.set(dotted("Lean.Parser.Tactic.tacticRfl"));
    K_CONV.set(dotted("Lean.Parser.Tactic.Conv.conv"));
    K_CONV_SEQ.set(dotted("Lean.Parser.Tactic.Conv.convSeq"));
    K_CONV_SEQ1_INDENTED.set(dotted("Lean.Parser.Tactic.Conv.convSeq1Indented"));
    K_CONV_PATTERN.set(dotted("Lean.Parser.Tactic.Conv.pattern"));
    K_CONV_PAREN.set(dotted("Lean.Parser.Tactic.Conv.paren"));
}

/// The current ref (`getRef`).
fn get_ref(t: &mut TacticM<'_>) -> Syntax {
    use lean_types::lean::core_m::ContextApi as _;
    t.inner().inner().inner().ctx().r#ref().clone()
}

fn quote(t: &mut TacticM<'_>) -> crate::tactic::quote::Q {
    crate::tactic::quote::Q::new(t.inner().inner().inner().ctx())
}

/// `tacticSeq[tacticSeq1Indented[null[tac]]]`, as a quotation writes one tactic.
fn tactic_seq(q: &crate::tactic::quote::Q, tac: Syntax) -> Syntax {
    q.node(
        &K_TACTIC_SEQ,
        vec![q.node(&K_TACTIC_SEQ1_INDENTED, vec![q.null(vec![tac])])],
    )
}

/// `` `(tactic| try with_reducible rfl) ``.
fn try_with_reducible_rfl(q: &crate::tactic::quote::Q) -> Syntax {
    let rfl = q.node(&K_TACTIC_RFL, vec![q.atom("rfl")]);
    let with_reducible = q.node(
        &K_WITH_REDUCIBLE,
        vec![q.atom("with_reducible"), tactic_seq(q, rfl)],
    );
    q.node(
        &K_TACTIC_TRY,
        vec![q.atom("try"), tactic_seq(q, with_reducible)],
    )
}

/// `evalSepByIndentConv stx` (`sepByIndent conv "; "`): the conversions in order, the separators'
/// tactic info saved.
pub fn eval_sep_by_indent_conv(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    for (i, arg) in syntax::args(stx).iter().enumerate() {
        if i % 2 == 0 {
            eval_tactic(t, arg.clone())?;
        } else {
            crate::tactic::elab::tactic::basic::save_tactic_info_for_token(t, arg)?;
        }
    }
    Ok(())
}

/// `evalConvSeq1Indented`: `evalSepByIndentConv stx[0]`.
pub fn eval_conv_seq1_indented(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    eval_sep_by_indent_conv(t, &syntax::arg(stx, 0))
}

/// `evalConvSeqBracketed`: `{ convs }`, the state before `{` saved as tactic info, then every
/// goal left tried with `with_reducible rfl`, under `closeUsingOrAdmit` at `}`.
pub fn eval_conv_seq_bracketed(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let init_info =
        crate::tactic::elab::tactic::basic::mk_initial_tactic_info(t, &syntax::arg(stx, 0));
    let stx2 = stx.clone();
    crate::tactic::elab::tactic::basic::with_ref(t, &syntax::arg(stx, 2), move |t| {
        crate::tactic::elab::tactic::basic::close_using_or_admit(t, move |t| {
            // `withInfoContext (pure ()) initInfo`
            crate::tactic::elab::tactic::builtin_tactic::push_initial_info(t, init_info)?;
            eval_sep_by_indent_conv(t, &syntax::arg(&stx2, 1))?;
            let q = quote(t);
            // `` `(tactic| all_goals (try with_reducible rfl)) ``
            let paren = q.node(
                &K_TACTIC_PAREN,
                vec![
                    q.atom("("),
                    tactic_seq(&q, try_with_reducible_rfl(&q)),
                    q.atom(")"),
                ],
            );
            let all_goals = q.node(
                &K_ALL_GOALS,
                vec![q.atom("all_goals"), tactic_seq(&q, paren)],
            );
            eval_tactic(t, all_goals)
        })
    })
}

/// `evalNestedConv`: `evalConvSeqBracketed stx[0]`.
pub fn eval_nested_conv(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    eval_conv_seq_bracketed(t, &syntax::arg(stx, 0))
}

/// `Conv.evalFirst` (`first | conv | …`): `Tactic.evalFirst`.
pub fn eval_conv_first(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    crate::tactic::elab::tactic::builtin_tactic::eval_first(t, stx)
}

/// `convTarget conv` (private): `conv` run on the main target, which is replaced by the result,
/// then `try with_reducible rfl`.
fn conv_target(t: &mut TacticM<'_>, conv: &Syntax) -> TacticResult<()> {
    with_main_context(t, |t| {
        let target = get_main_target(t)?;
        let r = get_ref(t);
        let conv2 = conv.clone();
        let (target_new, proof) = convert(t, &target, move |t| {
            crate::tactic::elab::tactic::basic::with_tactic_info_context(t, &r, move |t| {
                eval_tactic(t, conv2)
            })
        })?;
        lift_meta_tactic1(t, move |m, g| {
            crate::tactic::meta::tactic::replace::replace_target_eq(m, &g, target_new, proof)
                .map(Some)
        })?;
        let q = quote(t);
        eval_tactic(t, try_with_reducible_rfl(&q))
    })
}

/// `convLocalDecl conv hUserName` (private): `conv` run on the type of the hypothesis named
/// `hUserName`, which is replaced by the result.
fn conv_local_decl(t: &mut TacticM<'_>, conv: &Syntax, h_user_name: &Name) -> TacticResult<()> {
    use crate::meta::basic::LocalDeclExt as _;
    with_main_context(t, |t| {
        let local_decl =
            crate::meta::basic_misc::get_local_decl_from_user_name(meta(t), h_user_name)?;
        let r = get_ref(t);
        let conv2 = conv.clone();
        let ty = local_decl.type_().clone();
        let (type_new, proof) = convert(t, &ty, move |t| {
            crate::tactic::elab::tactic::basic::with_tactic_info_context(t, &r, move |t| {
                eval_tactic(t, conv2)
            })
        })?;
        let fvar_id = local_decl.fvar_id().clone();
        lift_meta_tactic1(t, move |m, g| {
            let res = crate::tactic::meta::tactic::replace::replace_local_decl(
                m, &g, &fvar_id, type_new, proof,
            )?;
            Ok(Some(res.mvar_id))
        })
    })
}

/// `evalConv`: `conv (at h)? (in (occs)? p)? => code`. With `in`, it rewrites itself to
/// `conv (at h)? => pattern (occs)? p; (code)`; otherwise it runs `code` on the hypothesis or
/// the target, under the ref `[conv, =>]` (the conv goal shown between them).
pub fn eval_conv(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_of_kind(stx, K_CONV.get()) || syntax::num_args(stx) != 5 {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let tk = syntax::arg(stx, 0);
    let at_clause = syntax::arg(stx, 1);
    let in_clause = syntax::arg(stx, 2);
    let arr = syntax::arg(stx, 3);
    let code = syntax::arg(stx, 4);
    let loc = (syntax::num_args(&at_clause) == 2).then(|| syntax::arg(&at_clause, 1));
    if syntax::num_args(&in_clause) == 3 {
        let occs = syntax::arg(&in_clause, 1);
        let p = syntax::arg(&in_clause, 2);
        let q = quote(t);
        let at = match &loc {
            Some(loc) => q.null(vec![q.atom("at"), loc.clone()]),
            None => q.null(vec![]),
        };
        let occs = q.null(syntax::args(&occs).iter().cloned().collect());
        let pattern = q.node(&K_CONV_PATTERN, vec![q.atom("pattern"), occs, p]);
        let paren = q.node(&K_CONV_PAREN, vec![q.atom("("), code, q.atom(")")]);
        let seq = q.node(
            &K_CONV_SEQ,
            vec![q.node(
                &K_CONV_SEQ1_INDENTED,
                vec![q.null(vec![pattern, q.atom(";"), paren])],
            )],
        );
        // `conv%$tk … =>%$arr`: token antiquotations, the atoms carrying the tokens' positions.
        let new = q.node(
            &K_CONV,
            vec![
                q.token("conv", &tk),
                at,
                q.null(vec![]),
                q.token("=>", &arr),
                seq,
            ],
        );
        return eval_tactic(t, new);
    }
    if syntax::num_args(&in_clause) != 0 {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let r = crate::tactic::syntax::mk_null_node(vec![tk, arr]);
    crate::tactic::elab::tactic::basic::with_ref(t, &r, move |t| match &loc {
        Some(loc) => conv_local_decl(t, &code, &syntax::get_id(loc)),
        None => conv_target(t, &code),
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;
    use lean_types::Prod;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.convert", boxed)]
    pub fn convert(
        t: &mut TacticM<'_>,
        lhs: Expr,
        conv: lean_obj::Obj,
    ) -> TacticResult<Prod<Expr, Expr>> {
        crate::tactic::init_ports();
        let conv = <lean_obj::closure::Closure as lean_obj::Value>::from_obj(conv);
        let (rhs, proof) = super::convert(t, &lhs, move |t| {
            conv.call(t, vec![])
                .map(drop)
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })?;
        Ok(Prod::new(rhs, proof))
    }
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalSepByIndentConv", boxed)]
    pub fn eval_sep_by_indent_conv(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_sep_by_indent_conv(t, stx)
    }
    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.convSeq1Indented",
        decl = "Lean.Elab.Tactic.Conv.evalConvSeq1Indented",
        lean_src = "Lean/Elab/Tactic/Conv/Basic.lean:109",
        range = "109:59-110:28",
        selection = "109:63-109:83"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalConvSeq1Indented", boxed)]
    pub fn eval_conv_seq1_indented(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_conv_seq1_indented(t, stx)
    }
    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.convSeqBracketed",
        decl = "Lean.Elab.Tactic.Conv.evalConvSeqBracketed",
        lean_src = "Lean/Elab/Tactic/Conv/Basic.lean:112",
        range = "112:59-118:64",
        selection = "112:63-112:83"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalConvSeqBracketed", boxed)]
    pub fn eval_conv_seq_bracketed(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_conv_seq_bracketed(t, &stx)
    }
    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.nestedConv",
        decl = "Lean.Elab.Tactic.Conv.evalNestedConv",
        lean_src = "Lean/Elab/Tactic/Conv/Basic.lean:120",
        range = "120:53-121:29",
        selection = "120:57-120:71"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalNestedConv", boxed)]
    pub fn eval_nested_conv(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_nested_conv(t, stx)
    }
    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.first",
        decl = "Lean.Elab.Tactic.Conv.evalFirst",
        lean_src = "Lean/Elab/Tactic/Conv/Basic.lean:187",
        range = "187:56-188:18",
        selection = "187:60-187:69"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalFirst", boxed)]
    pub fn eval_conv_first(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_conv_first(t, stx)
    }
    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.conv",
        decl = "Lean.Elab.Tactic.Conv.evalConv",
        lean_src = "Lean/Elab/Tactic/Conv/Basic.lean:174",
        range = "174:47-185:31",
        selection = "174:51-174:59"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalConv", boxed)]
    pub fn eval_conv(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_conv(t, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.getLhsRhs", boxed, red_arg(x1 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn get_lhs_rhs(t: &mut TacticM<'_>) -> TacticResult<Prod<Expr, Expr>> {
        crate::tactic::init_ports();
        let (l, r) = super::get_lhs_rhs(t)?;
        Ok(Prod::new(l, r))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.getLhs", boxed, red_arg(x1 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn get_lhs(t: &mut TacticM<'_>) -> TacticResult<Expr> {
        crate::tactic::init_ports();
        super::get_lhs(t)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.getRhs", boxed, red_arg(x1 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn get_rhs(t: &mut TacticM<'_>) -> TacticResult<Expr> {
        crate::tactic::init_ports();
        super::get_rhs(t)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.mkLHSGoal", boxed)]
    pub fn mk_lhs_goal(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::mk_lhs_goal(m, e)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.mkConvGoalFor", boxed)]
    pub fn mk_conv_goal_for(
        m: &mut MetaM<'_>,
        lhs: Expr,
        tag: lean_types::init::prelude::Name,
    ) -> MetaResult<Prod<Expr, Expr>> {
        crate::tactic::init_ports();
        let (a, b) = super::mk_conv_goal_for(m, &lhs, tag)?;
        Ok(Prod::new(a, b))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.markAsConvGoal", boxed)]
    pub fn mark_as_conv_goal(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<MVarId> {
        crate::tactic::init_ports();
        super::mark_as_conv_goal(m, &g)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.getLhsRhsCore", boxed)]
    pub fn get_lhs_rhs_core(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<Prod<Expr, Expr>> {
        crate::tactic::init_ports();
        let (a, b) = super::get_lhs_rhs_core(m, &g)?;
        Ok(Prod::new(a, b))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.updateLhs", boxed)]
    pub fn update_lhs(t: &mut TacticM<'_>, lhs2: Expr, h: Expr) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::update_lhs(t, lhs2, h)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.changeLhs", boxed)]
    pub fn change_lhs(t: &mut TacticM<'_>, lhs2: Expr) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::change_lhs(t, lhs2)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.convClear", boxed)]
    pub fn conv_clear(m: &mut MetaM<'_>, g: MVarId, f: FVarId) -> MetaResult<MVarId> {
        crate::tactic::init_ports();
        super::conv_clear(m, &g, &f)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.remarkAsConvGoal", boxed)]
    pub fn remark_as_conv_goal(t: &mut TacticM<'_>) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::remark_as_conv_goal(t)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.clear",
        decl = "Lean.Elab.Tactic.Conv.evalClear",
        lean_src = "Lean/Elab/Tactic/Conv/Basic.lean:122"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalClear", boxed)]
    pub fn eval_clear(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_clear(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.convConvSeq",
        decl = "Lean.Elab.Tactic.Conv.evalConvConvSeq",
        lean_src = "Lean/Elab/Tactic/Conv/Basic.lean:126",
        range = "126:54-129:26",
        selection = "126:58-126:73"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalConvConvSeq", boxed)]
    pub fn eval_conv_conv_seq(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_conv_conv_seq(t, &stx)
    }

    macro_rules! tactic_exports {
        ($($(#[$b_lean:meta])* $b:ident),* $(,)?) => {
            $(
                $(#[$b_lean])* pub fn $b(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
                    crate::tactic::init_ports();
                    super::$b(t, stx)
                }
            )*
        };
    }

    tactic_exports!(
        #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalWhnf", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
        eval_whnf,
        #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalReduce", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
        eval_reduce,
        #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalZeta", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
        eval_zeta,
        #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalParen", boxed)]
        eval_paren,
        #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalConvSeq", boxed)]
        eval_conv_seq,
        #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalConvTactic", boxed)]
        eval_conv_tactic,
        #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalNestedTacticCore", boxed)]
        eval_nested_tactic_core,
        #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalNestedTactic", boxed)]
        eval_nested_tactic,
    );
}
