//! `Lean.Elab.Tactic.Do.ProofMode.MGoal` (`Lean/Elab/Tactic/Do/ProofMode/MGoal.lean`): the
//! representation of `SPred` proof-mode goals (`MGoal`), its named hypotheses (`Hyp`, as
//! `mdata`-annotated conjuncts), the smart constructors of conjunctions and type lists, and the
//! helpers the proof-mode tactics share (`findHyp?`, `pushForallContextIntoHyps`,
//! `renameInaccessibleHyps`, `addHypInfo`).
//!
//! Stays compiled: the derived `Inhabited` instances.

use crate::core::rt::message::{indent_expr, of_list, of_syntax};
use crate::elab::info_tree::main::{InfoOrHole, with_info_context_};
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::get_main_goal;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic_do::util::{
    app3_q, beta_rev, binder_ident_ident, const_levels, consume_mdata, first_level, get_app_fn,
    has_macro_scopes, instantiate1, is_app_of_arity, meta, mk_const1, name_eq, panic_at, succ,
};
use crate::{cexpr, tactic_do_name};
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::{Name, NameApi, Syntax};
use lean_types::lean::data::kv_map::{DataValue, DataValueApi, DataValueView, KVMap, KVMapApi};
use lean_types::lean::elab::info_tree::types::{
    ElabInfo, ElabInfoApi, Info, InfoApi, PartialTermInfo, PartialTermInfoApi, TermInfo,
    TermInfoApi,
};
use lean_types::lean::elab::tactic::r#do::proof_mode::m_goal::{Hyp, HypApi, MGoal, MGoalApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, FVarId, FVarIdApi, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::local_context::LocalContext;
use lean_types::monad::{CoreM, MetaM, TacticM};
use lean_types::prelude::*;
use lean_types::{List, Prod};

tactic_do_name! {
    NAME_ANNOTATION = "name",
    UNIQ_ANNOTATION = "uniq",
    EMPTY_HYP_NAME = "emptyHyp",
    SPRED = "Std.Do.SPred",
    SPRED_PURE = "Std.Do.SPred.pure",
    SPRED_AND = "Std.Do.SPred.and",
    SPRED_TRUE_AND = "Std.Do.SPred.true_and",
    SPRED_AND_TRUE = "Std.Do.SPred.and_true",
    SPRED_BIENTAILS_REFL = "Std.Do.SPred.bientails.refl",
    SPRED_ENTAILS = "Std.Do.SPred.entails",
    TRUE = "True",
    LIST = "List",
    LIST_NIL = "List.nil",
    LIST_CONS = "List.cons",
    MGOAL_ENTAILS = "Std.Tactic.Do.MGoalEntails",
    MGOAL_HYP_MARKER = "Std.Tactic.Do.MGoalHypMarker",
    H = "h",
}

cexpr! { TRUE_EXPR = "True" }

const MODULE: &str = "Lean.Elab.Tactic.Do.ProofMode.MGoal";

/// `parseHyp? e`: the hypothesis an annotated conjunct carries.
pub fn parse_hyp_q(e: &Expr) -> Option<Hyp> {
    // `.mdata ⟨[(nameAnnotation, .ofName name), (uniqAnnotation, .ofName uniq)]⟩ p`
    let ExprView::Mdata { data_0, expr } = e.view() else {
        return None;
    };
    let mut it = data_0.entries().iter();
    let (a, b) = (it.next()?, it.next()?);
    if it.next().is_some() {
        return None;
    }
    let (k1, v1) = a.view();
    let (k2, v2) = b.view();
    if !name_eq(k1, NAME_ANNOTATION.get()) {
        return None;
    }
    let DataValueView::OfName { v: name } = v1.view() else {
        return None;
    };
    if !name_eq(k2, UNIQ_ANNOTATION.get()) {
        return None;
    }
    let DataValueView::OfName { v: uniq } = v2.view() else {
        return None;
    };
    Some(Hyp::mk(name.clone(), uniq.clone(), expr.clone()))
}

/// `Hyp.toExpr hyp`.
pub fn hyp_to_expr(hyp: &Hyp) -> Expr {
    let kv = KVMap::mk(List::cons(
        Prod::new(
            NAME_ANNOTATION.get().clone(),
            DataValue::of_name(hyp.name().clone()),
        ),
        List::cons(
            Prod::new(
                UNIQ_ANNOTATION.get().clone(),
                DataValue::of_name(hyp.uniq().clone()),
            ),
            List::nil(),
        ),
    ));
    Expr::mdata(kv, hyp.p().clone())
}

/// `SPred.mkType u σs`.
pub fn spred_mk_type(u: &Level, σs: &Expr) -> Expr {
    Expr::app(mk_const1(SPRED.get(), u), σs.clone())
}

/// `SPred.mkPure u σs p`.
pub fn spred_mk_pure(u: &Level, σs: &Expr, p: &Expr) -> Expr {
    Expr::app(
        Expr::app(mk_const1(SPRED_PURE.get(), u), σs.clone()),
        p.clone(),
    )
}

/// `SPred.isPure? e`: `mkApp2 (.const ``SPred.pure [u]) σs p`.
pub fn spred_is_pure_q(e: &Expr) -> Option<(Level, Expr, Expr)> {
    let ExprView::App { r#fn, arg: p } = e.view() else {
        return None;
    };
    let ExprView::App { r#fn: c, arg: σs } = r#fn.view() else {
        return None;
    };
    let ExprView::Const { decl_name, us } = c.view() else {
        return None;
    };
    if !name_eq(decl_name, SPRED_PURE.get()) {
        return None;
    }
    let mut it = us.iter();
    let u = it.next()?;
    if it.next().is_some() {
        return None;
    }
    Some((u.clone(), σs.clone(), p.clone()))
}

/// `emptyHyp u σs`: `⌜True⌝`, standing in for an empty conjunction of hypotheses.
pub fn empty_hyp(u: &Level, σs: &Expr) -> Expr {
    hyp_to_expr(&Hyp::mk(
        EMPTY_HYP_NAME.get().clone(),
        EMPTY_HYP_NAME.get().clone(),
        spred_mk_pure(u, σs, TRUE_EXPR.get()),
    ))
}

/// `parseEmptyHyp? e`.
pub fn parse_empty_hyp_q(e: &Expr) -> Option<(Level, Expr)> {
    let h = parse_hyp_q(e)?;
    if !(name_eq(h.name(), EMPTY_HYP_NAME.get()) || has_macro_scopes(h.name())) {
        // Interpret empty hyps when they are not named `emptyHyp` or have macro scopes
        // (= introduced inaccessibly). Otherwise we want to treat it as a regular hypothesis.
        return None;
    }
    let (u, σs, p) = spred_is_pure_q(h.p())?;
    match p.view() {
        ExprView::Const { decl_name, .. } if name_eq(decl_name, TRUE.get()) => Some((u, σs)),
        _ => None,
    }
}

/// `pushLeftConjunct pos`.
pub fn push_left_conjunct(pos: &Nat) -> Nat {
    crate::data::vocab::sub_expr::push_nary_arg(&Nat::small(3), &Nat::small(1), pos)
}

/// `pushRightConjunct pos`.
pub fn push_right_conjunct(pos: &Nat) -> Nat {
    crate::data::vocab::sub_expr::push_nary_arg(&Nat::small(3), &Nat::small(2), pos)
}

/// `SPred.mkAnd! u σs lhs rhs`: the conjunction of two non-empty hypotheses.
pub fn spred_mk_and_bang(u: &Level, σs: &Expr, lhs: &Expr, rhs: &Expr) -> Expr {
    Expr::app(
        Expr::app(
            Expr::app(mk_const1(SPRED_AND.get(), u), σs.clone()),
            lhs.clone(),
        ),
        rhs.clone(),
    )
}

/// `SPred.mkAnd u σs lhs rhs`: the conjunction, empty hypotheses cancelled, with a proof of
/// `lhs ∧ rhs ⊣⊢ₛ result`.
pub fn spred_mk_and(u: &Level, σs: &Expr, lhs: &Expr, rhs: &Expr) -> (Expr, Expr) {
    let app2 = |c: &Name, x: &Expr| Expr::app(Expr::app(mk_const1(c, u), σs.clone()), x.clone());
    if parse_empty_hyp_q(lhs).is_some() {
        (rhs.clone(), app2(SPRED_TRUE_AND.get(), rhs))
    } else if parse_empty_hyp_q(rhs).is_some() {
        (lhs.clone(), app2(SPRED_AND_TRUE.get(), lhs))
    } else {
        let result = spred_mk_and_bang(u, σs, lhs, rhs);
        let prf = app2(SPRED_BIENTAILS_REFL.get(), &result);
        (result, prf)
    }
}

/// `TypeList.mkType u`: `List (Type u)`.
pub fn type_list_mk_type(u: &Level) -> Expr {
    Expr::app(mk_const1(LIST.get(), &succ(u)), Expr::sort(succ(u)))
}

/// `TypeList.mkNil u`.
pub fn type_list_mk_nil(u: &Level) -> Expr {
    Expr::app(mk_const1(LIST_NIL.get(), &succ(u)), Expr::sort(succ(u)))
}

/// `TypeList.mkCons u hd tl`.
pub fn type_list_mk_cons(u: &Level, hd: &Expr, tl: &Expr) -> Expr {
    Expr::app(
        Expr::app(
            Expr::app(mk_const1(LIST_CONS.get(), &succ(u)), Expr::sort(succ(u))),
            hd.clone(),
        ),
        tl.clone(),
    )
}

/// `TypeList.length σs`: the number of `List.cons` cells, up to reducible unfolding.
pub fn type_list_length(m: &mut MetaM<'_>, σs: &Expr) -> MetaResult<usize> {
    let mut σs = m.whnf_r(σs.clone())?;
    let mut n = 0;
    while is_app_of_arity(&σs, LIST_CONS.get(), 3) {
        n += 1;
        let tl = crate::tactic_do::util::get_app_args(&σs)[2].clone();
        σs = m.whnf_r(tl)?;
    }
    Ok(n)
}

/// `parseAnd? e`: `SPred.and σs lhs rhs` with its universe.
pub fn parse_and_q(e: &Expr) -> Option<(Level, Expr, Expr, Expr)> {
    let (σs, lhs, rhs) = app3_q(e, SPRED_AND.get())?;
    let u = first_level(&const_levels(get_app_fn(e)));
    Some((u, σs, lhs, rhs))
}

/// `parseMGoal? expr`.
pub fn parse_mgoal_q(expr: &Expr) -> Option<MGoal> {
    let (σs, hyps, target) = app3_q(&consume_mdata(expr), MGOAL_ENTAILS.get())?;
    let u = first_level(&const_levels(&get_app_fn_prime(expr)));
    Some(MGoal::mk(u, σs, hyps, target))
}

/// `e.getAppFn'`: the head, looking through `mdata` at every step.
fn get_app_fn_prime(e: &Expr) -> Expr {
    let mut e = e;
    loop {
        match e.view() {
            ExprView::App { r#fn, .. } => e = r#fn,
            ExprView::Mdata { expr, .. } => e = expr,
            _ => return e.clone(),
        }
    }
}

/// `ensureMGoal`: the main goal, which must be in proof mode.
pub fn ensure_mgoal(t: &mut TacticM<'_>) -> MetaResult<(MVarId, MGoal)> {
    let mvar = get_main_goal(t)?;
    let ty = crate::tactic::meta::tactic::util::get_type(meta(t), &mvar)?;
    let goal = meta(t).instantiate_mvars(ty);
    match parse_mgoal_q(&goal) {
        Some(goal) => Ok((mvar, goal)),
        None => throw_error(meta(t), m!("Not in proof mode")),
    }
}

/// `MGoal.strip goal`: the goal without the `MGoalEntails` marker.
pub fn mgoal_strip(goal: &MGoal) -> Expr {
    crate::tactic_do::util::app_c1(
        SPRED_ENTAILS.get(),
        goal.u(),
        &[
            goal.u3c3s().clone(),
            goal.hyps().clone(),
            goal.target().clone(),
        ],
    )
}

/// `MGoal.toExpr goal`; round-trips with `parseMGoal?`.
pub fn mgoal_to_expr(goal: &MGoal) -> Expr {
    crate::tactic_do::util::app_c1(
        MGOAL_ENTAILS.get(),
        goal.u(),
        &[
            goal.u3c3s().clone(),
            goal.hyps().clone(),
            goal.target().clone(),
        ],
    )
}

/// `{ goal with hyps := hyps }`.
pub fn with_hyps(goal: &MGoal, hyps: Expr) -> MGoal {
    goal.clone().with_hyps(hyps)
}

/// `{ goal with target := target }`.
pub fn with_target(goal: &MGoal, target: Expr) -> MGoal {
    goal.clone().with_target(target)
}

/// `MGoal.findHyp? goal name`: the position and hypothesis named `name`, the most recent
/// (rightmost) first.
pub fn mgoal_find_hyp_q(goal: &MGoal, name: &Name) -> Option<(Nat, Hyp)> {
    find_hyp_go(name, goal.hyps(), &crate::data::vocab::sub_expr::root())
}

/// `MGoal.findHyp?.go`.
fn find_hyp_go(name: &Name, e: &Expr, p: &Nat) -> Option<(Nat, Hyp)> {
    if let Some(hyp) = parse_hyp_q(e) {
        if name_eq(hyp.name(), name) {
            Some((p.clone(), hyp))
        } else {
            None
        }
    } else if let Some((_, _, lhs, rhs)) = parse_and_q(e) {
        // NB: Need to prefer rhs over lhs, like the goal view (Lean.Elab.Tactic.Do.ProofMode.Delab).
        find_hyp_go(name, &rhs, &push_left_conjunct(p))
            .or_else(|| find_hyp_go(name, &lhs, &push_right_conjunct(p)))
    } else if parse_empty_hyp_q(e).is_some() {
        None
    } else {
        panic_at(
            MODULE,
            "_private.Lean.Elab.Tactic.Do.ProofMode.MGoal.0.Lean.Elab.Tactic.Do.ProofMode.MGoal.findHyp?.go",
            141,
            8,
            &format!(
                "MGoal.findHyp?: hypothesis without proper metadata: {}",
                crate::tactic_do::util::expr_to_string(e)
            ),
        );
        None
    }
}

/// `checkHasType expr expectedType suppressWarning`.
pub fn check_has_type(
    m: &mut MetaM<'_>,
    expr: &Expr,
    expected_type: &Expr,
    suppress_warning: bool,
) -> MetaResult<()> {
    use lean_types::init::meta_types::TransparencyMode;
    crate::meta::check::check(m, expr, TransparencyMode::All)?;
    crate::meta::check::check(m, expected_type, TransparencyMode::All)?;
    let expr_type = m.infer_type(expr.clone())?;
    if !calls::is_def_eq_guarded(m, expr_type.clone(), expected_type.clone())? {
        return throw_error(
            m,
            m!(
                "checkHasType: the expression's inferred type and its expected type did not match.\n\n      expr: ",
                indent_expr(expr),
                "\n\n      has inferred type: ",
                indent_expr(&expr_type),
                "\n\n      but the expected type was: ",
                indent_expr(expected_type)
            ),
        );
    }
    if !suppress_warning {
        crate::core::rt::log::log_warning(
            m,
            m!("stray checkHasType ", expr, " : ", expected_type),
        )?;
    }
    Ok(())
}

/// `MGoal.checkProof goal prf suppressWarning`.
pub fn mgoal_check_proof(
    m: &mut MetaM<'_>,
    goal: &MGoal,
    prf: &Expr,
    suppress_warning: bool,
) -> MetaResult<()> {
    check_has_type(m, prf, &mgoal_to_expr(goal), suppress_warning)
}

/// `getFreshHypName name`: the name of `name`, or a fresh inaccessible `h`.
pub fn get_fresh_hyp_name(c: &mut CoreM<'_>, stx: &Syntax) -> MetaResult<(Name, Syntax)> {
    match binder_ident_ident(stx) {
        Some(name) => Ok((crate::tactic::syntax::get_id(&name), name)),
        None => {
            let n = crate::env::core_m_ops::mk_fresh_user_name(c, H.get().clone())?;
            Ok((n, stx.clone()))
        }
    }
}

/// `pushForallContextIntoHyps σs hyps`: pushes leading lambdas and applications into each
/// hypothesis.
pub fn push_forall_context_into_hyps(σs: &Expr, hyps: &Expr) -> Expr {
    push_go(σs, &mut Vec::new(), &mut Vec::new(), hyps)
}

/// `pushForallContextIntoHyps.wrap revLams revAppArgs body`.
fn push_wrap(rev_lams: &[(Name, Expr, BinderInfo)], rev_app_args: &[Expr], body: &Expr) -> Expr {
    rev_lams
        .iter()
        .rev()
        .fold(beta_rev(body.clone(), rev_app_args), |e, (x, ty, info)| {
            Expr::lam(x.clone(), ty.clone(), e, *info)
        })
}

/// `pushForallContextIntoHyps.go revLams revAppArgs e`.
fn push_go(
    σs: &Expr,
    rev_lams: &mut Vec<(Name, Expr, BinderInfo)>,
    rev_app_args: &mut Vec<Expr>,
    e: &Expr,
) -> Expr {
    if let Some((u, _)) = parse_empty_hyp_q(e) {
        empty_hyp(&u, σs)
    } else if let Some(hyp) = parse_hyp_q(e) {
        let p = push_wrap(rev_lams, rev_app_args, hyp.p());
        hyp_to_expr(&hyp.with_p(p))
    } else if let Some((u, _, lhs, rhs)) = parse_and_q(e) {
        let l = push_go(σs, &mut rev_lams.clone(), &mut rev_app_args.clone(), &lhs);
        let r = push_go(σs, &mut rev_lams.clone(), &mut rev_app_args.clone(), &rhs);
        spred_mk_and_bang(&u, σs, &l, &r)
    } else if let ExprView::Lam {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = e.view()
    {
        if let Some(a) = rev_app_args.pop() {
            push_go(σs, rev_lams, rev_app_args, &instantiate1(body, &a))
        } else {
            rev_lams.push((binder_name.clone(), binder_type.clone(), binder_info));
            push_go(σs, rev_lams, rev_app_args, body)
        }
    } else if let ExprView::App { r#fn, arg } = e.view() {
        rev_app_args.push(arg.clone());
        push_go(σs, rev_lams, rev_app_args, r#fn)
    } else {
        push_wrap(rev_lams, rev_app_args, e)
    }
}

/// `betaPreservingHypNames σs' e args`.
pub fn beta_preserving_hyp_names(σs_prime: &Expr, e: &Expr, args: &[Expr]) -> Expr {
    push_forall_context_into_hyps(σs_prime, &crate::tactic_do::util::mk_app_n(e.clone(), args))
}

/// `dropStateList σs n`: the state list without its first `n` types.
pub fn drop_state_list(m: &mut MetaM<'_>, σs: &Expr, n: usize) -> MetaResult<Expr> {
    let mut σs = σs.clone();
    for _ in 0..n {
        let w = m.whnf_r(σs.clone())?;
        let Some((_, _, rest)) = app3_q(&w, LIST_CONS.get()) else {
            return throw_error(m, m!("Ambient state list not a cons ", &σs));
        };
        σs = rest;
    }
    Ok(σs)
}

/// `MGoal.renameInaccessibleHyps goal idents`: the inaccessible (or shadowed) hypotheses, most
/// recent first, renamed after `idents` (read from the back).
pub fn mgoal_rename_inaccessible_hyps(
    m: &mut MetaM<'_>,
    goal: &MGoal,
    idents: &LArray<Syntax>,
) -> MetaResult<MGoal> {
    let mut shadowed: Vec<Name> = Vec::new();
    let mut idents: Vec<Syntax> = idents.iter().cloned().collect();
    let hyps = rename_go(&mut shadowed, &mut idents, goal.hyps());
    if !idents.is_empty() {
        let idents_msg = of_list(List::from_vec(idents.iter().map(of_syntax).collect()));
        return throw_error(
            m,
            m!(
                "mrename_i: Could not find inaccessible hypotheses for ",
                idents_msg,
                " in ",
                mgoal_to_expr(goal)
            ),
        );
    }
    Ok(with_hyps(goal, hyps))
}

/// `MGoal.renameInaccessibleHyps.go H` (the state: the names seen so far and the identifiers
/// left).
fn rename_go(shadowed: &mut Vec<Name>, idents: &mut Vec<Syntax>, h: &Expr) -> Expr {
    if idents.is_empty() {
        return h.clone();
    }
    if parse_empty_hyp_q(h).is_some() {
        return h.clone();
    }
    if let Some(hyp) = parse_hyp_q(h) {
        if has_macro_scopes(hyp.name()) || shadowed.iter().any(|n| name_eq(n, hyp.name())) {
            let last = idents.last().cloned().unwrap_or_else(Syntax::missing);
            if let Some(name) = binder_ident_ident(&last) {
                let hyp = hyp.with_name(crate::tactic::syntax::get_id(&name));
                idents.pop();
                return hyp_to_expr(&hyp);
            }
            idents.pop();
        }
        let n = hyp.name().clone();
        if !shadowed.iter().any(|x| name_eq(x, &n)) {
            shadowed.push(n);
        }
        return h.clone();
    }
    if let Some((u, σs, lhs, rhs)) = parse_and_q(h) {
        // NB: First go right because those are the "most recent" hypotheses
        let rhs = rename_go(shadowed, idents, &rhs);
        let lhs = rename_go(shadowed, idents, &lhs);
        return spred_mk_and_bang(&u, &σs, &lhs, &rhs);
    }
    h.clone()
}

/// `addLocalVarInfo stx lctx expr expectedType? isBinder`: a term info node for `expr` at `stx`.
pub fn add_local_var_info(
    m: &mut MetaM<'_>,
    stx: &Syntax,
    lctx: &LocalContext,
    expr: &Expr,
    expected_type_q: Option<&Expr>,
    is_binder: bool,
) -> MetaResult<()> {
    let expected = lean_types::Option::from_option(expected_type_q.cloned());
    let elab_info = || ElabInfo::mk(Name::anonymous(), stx.clone());
    with_info_context_(
        m,
        |_| Ok::<(), Exception>(()),
        |_, _| {
            Ok(InfoOrHole::Info(Info::of_term_info(TermInfo::mk(
                elab_info(),
                lctx.clone(),
                expected.clone(),
                expr.clone(),
                is_binder,
                false,
            ))))
        },
        |_| {
            Ok(Info::of_partial_term_info(PartialTermInfo::mk(
                elab_info(),
                lctx.clone(),
                expected.clone(),
            )))
        },
    )
}

/// `addHypInfo stx σs hyp isBinder`: hover information for a proof-mode hypothesis, as a local
/// declaration of type `MGoalHypMarker σs hyp.p`.
pub fn add_hyp_info(
    m: &mut MetaM<'_>,
    stx: &Syntax,
    σs: &Expr,
    hyp: &Hyp,
    is_binder: bool,
) -> MetaResult<()> {
    let lctx = m.lctx().clone();
    let marker = calls::mk_const_with_fresh_mvar_levels(m, MGOAL_HYP_MARKER.get().clone())?;
    let ty = Expr::app(Expr::app(marker, σs.clone()), hyp.p().clone());
    let fvar_id = FVarId::mk(hyp.uniq().clone());
    let lctx = calls::lctx_mk_local_decl(
        lctx,
        fvar_id.clone(),
        hyp.name().clone(),
        ty.clone(),
        BinderInfo::Default,
    );
    add_local_var_info(m, stx, &lctx, &Expr::fvar(fvar_id), Some(&ty), is_binder)
}

/// `emptyHypName`: `` `emptyHyp `` (a closed term, spec 002 FR16).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Do.ProofMode.emptyHypName",
    module = "Lean.Elab.Tactic.Do.ProofMode.MGoal"
)]
pub fn empty_hyp_name() -> Name {
    EMPTY_HYP_NAME.get().clone()
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;
    use lean_types::Option as LOption;
    use lean_types::init::prelude::{TSyntax, TSyntaxApi};

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.parseHyp?")]
    pub fn parse_hyp_q(e: Expr) -> LOption<Hyp> {
        LOption::from_option(super::parse_hyp_q(&e))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.Hyp.toExpr")]
    pub fn hyp_to_expr(hyp: Hyp) -> Expr {
        super::hyp_to_expr(&hyp)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.SPred.mkType")]
    pub fn spred_mk_type(u: Level, σs: Expr) -> Expr {
        super::spred_mk_type(&u, &σs)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.SPred.mkPure")]
    pub fn spred_mk_pure(u: Level, σs: Expr, p: Expr) -> Expr {
        super::spred_mk_pure(&u, &σs, &p)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.SPred.isPure?")]
    pub fn spred_is_pure_q(e: Expr) -> LOption<Prod<Level, Prod<Expr, Expr>>> {
        LOption::from_option(
            super::spred_is_pure_q(&e).map(|(u, s, p)| Prod::new(u, Prod::new(s, p))),
        )
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.emptyHyp")]
    pub fn empty_hyp(u: Level, σs: Expr) -> Expr {
        super::empty_hyp(&u, &σs)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.parseEmptyHyp?")]
    pub fn parse_empty_hyp_q(e: Expr) -> LOption<Prod<Level, Expr>> {
        LOption::from_option(super::parse_empty_hyp_q(&e).map(|(u, s)| Prod::new(u, s)))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.pushLeftConjunct", boxed)]
    pub fn push_left_conjunct(pos: &Nat) -> Nat {
        super::push_left_conjunct(pos)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.pushRightConjunct", boxed)]
    pub fn push_right_conjunct(pos: &Nat) -> Nat {
        super::push_right_conjunct(pos)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.SPred.mkAnd!")]
    pub fn spred_mk_and_bang(u: Level, σs: Expr, lhs: Expr, rhs: Expr) -> Expr {
        super::spred_mk_and_bang(&u, &σs, &lhs, &rhs)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.SPred.mkAnd")]
    pub fn spred_mk_and(u: Level, σs: Expr, lhs: Expr, rhs: Expr) -> Prod<Expr, Expr> {
        let (a, b) = super::spred_mk_and(&u, &σs, &lhs, &rhs);
        Prod::new(a, b)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.TypeList.mkType")]
    pub fn type_list_mk_type(u: Level) -> Expr {
        super::type_list_mk_type(&u)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.TypeList.mkNil")]
    pub fn type_list_mk_nil(u: Level) -> Expr {
        super::type_list_mk_nil(&u)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.TypeList.mkCons")]
    pub fn type_list_mk_cons(u: Level, hd: Expr, tl: Expr) -> Expr {
        super::type_list_mk_cons(&u, &hd, &tl)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.TypeList.length", boxed)]
    pub fn type_list_length(m: &mut MetaM<'_>, σs: Expr) -> MetaResult<Nat> {
        Ok(Nat::small(super::type_list_length(m, &σs)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.parseAnd?", boxed)]
    pub fn parse_and_q(e: &Expr) -> LOption<Prod<Level, Prod<Expr, Prod<Expr, Expr>>>> {
        LOption::from_option(
            super::parse_and_q(e).map(|(u, s, l, r)| Prod::new(u, Prod::new(s, Prod::new(l, r)))),
        )
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.parseMGoal?", boxed)]
    pub fn parse_mgoal_q(e: &Expr) -> LOption<MGoal> {
        LOption::from_option(super::parse_mgoal_q(e))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.ensureMGoal", boxed)]
    pub fn ensure_mgoal(t: &mut TacticM<'_>) -> MetaResult<Prod<MVarId, MGoal>> {
        crate::tactic_do::util::init();
        let (a, b) = super::ensure_mgoal(t)?;
        Ok(Prod::new(a, b))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.MGoal.strip")]
    pub fn mgoal_strip(goal: MGoal) -> Expr {
        super::mgoal_strip(&goal)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.MGoal.toExpr")]
    pub fn mgoal_to_expr(goal: MGoal) -> Expr {
        super::mgoal_to_expr(&goal)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.MGoal.findHyp?", boxed)]
    pub fn mgoal_find_hyp_q(goal: MGoal, name: &Name) -> LOption<Prod<Nat, Hyp>> {
        LOption::from_option(super::mgoal_find_hyp_q(&goal, name).map(|(p, h)| Prod::new(p, h)))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.checkHasType", boxed)]
    pub fn check_has_type(
        m: &mut MetaM<'_>,
        expr: Expr,
        expected_type: Expr,
        suppress_warning: bool,
    ) -> MetaResult<()> {
        super::check_has_type(m, &expr, &expected_type, suppress_warning)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.MGoal.checkProof", boxed)]
    pub fn mgoal_check_proof(
        m: &mut MetaM<'_>,
        goal: MGoal,
        prf: Expr,
        suppress_warning: bool,
    ) -> MetaResult<()> {
        super::mgoal_check_proof(m, &goal, &prf, suppress_warning)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.getFreshHypName", boxed)]
    pub fn get_fresh_hyp_name(c: &mut CoreM<'_>, stx: TSyntax) -> MetaResult<Prod<Name, Syntax>> {
        let (n, s) = super::get_fresh_hyp_name(c, stx.raw())?;
        Ok(Prod::new(n, s))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.pushForallContextIntoHyps")]
    pub fn push_forall_context_into_hyps(σs: Expr, hyps: Expr) -> Expr {
        super::push_forall_context_into_hyps(&σs, &hyps)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.betaPreservingHypNames", boxed)]
    pub fn beta_preserving_hyp_names(σs_prime: Expr, e: Expr, args: &LArray<Expr>) -> Expr {
        let args: Vec<Expr> = args.iter().cloned().collect();
        super::beta_preserving_hyp_names(&σs_prime, &e, &args)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.dropStateList", boxed)]
    pub fn drop_state_list(m: &mut MetaM<'_>, σs: Expr, n: &Nat) -> MetaResult<Expr> {
        super::drop_state_list(m, &σs, n.to_small().unwrap_or(usize::MAX))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.MGoal.renameInaccessibleHyps", boxed)]
    pub fn mgoal_rename_inaccessible_hyps(
        m: &mut MetaM<'_>,
        goal: MGoal,
        idents: LArray<TSyntax>,
    ) -> MetaResult<MGoal> {
        let idents: LArray<Syntax> =
            LArray::from_vec(idents.iter().map(|s| s.raw().clone()).collect());
        super::mgoal_rename_inaccessible_hyps(m, &goal, &idents)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.addLocalVarInfo", boxed)]
    pub fn add_local_var_info(
        m: &mut MetaM<'_>,
        stx: Syntax,
        lctx: LocalContext,
        expr: Expr,
        expected_type_q: LOption<Expr>,
        is_binder: bool,
    ) -> MetaResult<()> {
        super::add_local_var_info(m, &stx, &lctx, &expr, expected_type_q.get(), is_binder)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.addHypInfo", boxed)]
    pub fn add_hyp_info(
        m: &mut MetaM<'_>,
        stx: Syntax,
        σs: Expr,
        hyp: Hyp,
        is_binder: bool,
    ) -> MetaResult<()> {
        super::add_hyp_info(m, &stx, &σs, &hyp, is_binder)
    }
}
