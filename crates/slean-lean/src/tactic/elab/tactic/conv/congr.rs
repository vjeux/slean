//! `Lean.Elab.Tactic.Conv.Congr` (`Lean/Elab/Tactic/Conv/Congr.lean`): `congr`, `arg`, `lhs`,
//! `rhs`, `fun` and `ext` in `conv` mode.
//! `skip`, and `enter`, which evaluates the `arg`/`ext` tactics its quotations build inside
//! tactic info contexts.

use crate::core::rt::message::indent_expr;
use crate::m;
use crate::meta::basic::{MetaOps, TransparencyMode};
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{get_main_goal, replace_main_goal};
use crate::tactic::elab::tactic::conv::basic::{
    get_lhs_rhs_core, mark_as_conv_goal, mk_conv_goal_for,
};
use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::expr_util::app_fn_args;
use crate::tactic::meta::tactic::util::{
    get_tag, mk_fresh_expr_synthetic_opaque_mvar, throw_error,
};
use crate::tactic::names;
use crate::tactic::runtime::{TacticCtxOps, TacticResult};
use crate::tactic::syntax;
use lean_obj::{LArray, LeanStatic, Nat};
use lean_types::List;
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, MVarId};
use lean_types::lean::meta::basic::{FunInfo, FunInfoApi, ParamInfoApi};
use lean_types::lean::meta::congr_theorems::{CongrArgKind, CongrTheoremApi};
use lean_types::lean::metavar_context::MetavarKind;
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

static NAME_IMPLIES_CONGR: LeanStatic<Name> = LeanStatic::new();
static NAME_FORALL_PROP_CONGR_DOM: LeanStatic<Name> = LeanStatic::new();
static NAME_PI_CONGR: LeanStatic<Name> = LeanStatic::new();
static NAME_LET_BODY_CONGR: LeanStatic<Name> = LeanStatic::new();
static NAME_FORALL_CONGR: LeanStatic<Name> = LeanStatic::new();
static NAME_FUNEXT: LeanStatic<Name> = LeanStatic::new();
static KIND_ARG: LeanStatic<Name> = LeanStatic::new();
static KIND_ARG_ARG: LeanStatic<Name> = LeanStatic::new();
static KIND_BINDER_IDENT: LeanStatic<Name> = LeanStatic::new();
static KIND_EXT: LeanStatic<Name> = LeanStatic::new();
static KIND_ENTER_ARG: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_IMPLIES_CONGR.set(names::simple("implies_congr"));
    NAME_FORALL_PROP_CONGR_DOM.set(names::simple("forall_prop_congr_dom"));
    NAME_PI_CONGR.set(names::simple("pi_congr"));
    NAME_LET_BODY_CONGR.set(names::simple("let_body_congr"));
    NAME_FORALL_CONGR.set(names::simple("forall_congr"));
    NAME_FUNEXT.set(names::simple("funext"));
    let dotted = |parts: &[&str]| {
        parts.iter().fold(names::anonymous(), |n, s| {
            lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
        })
    };
    KIND_ARG.set(dotted(&["Lean", "Parser", "Tactic", "Conv", "arg"]));
    KIND_ARG_ARG.set(dotted(&["Lean", "Parser", "Tactic", "Conv", "argArg"]));
    KIND_BINDER_IDENT.set(dotted(&["Lean", "binderIdent"]));
    KIND_EXT.set(dotted(&["Lean", "Parser", "Tactic", "Conv", "ext"]));
    KIND_ENTER_ARG.set(dotted(&["Lean", "Parser", "Tactic", "Conv", "enterArg"]));
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => unreachable!("a metavariable"),
    }
}

fn mk_app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

fn binding_domain(e: &Expr) -> Expr {
    match e.view() {
        ExprView::ForallE { binder_type, .. } | ExprView::Lam { binder_type, .. } => {
            binder_type.clone()
        }
        _ => calls::default_expr(),
    }
}

fn binding_name(e: &Expr) -> Name {
    match e.view() {
        ExprView::ForallE { binder_name, .. } | ExprView::Lam { binder_name, .. } => {
            binder_name.clone()
        }
        _ => names::anonymous(),
    }
}

fn param_is_explicit(info: &FunInfo, i: usize) -> bool {
    info.param_info()
        .get(i)
        .map(|p| p.binder_info() == BinderInfo::Default)
        .unwrap_or(true)
}

fn arity(info: &FunInfo) -> usize {
    info.param_info().len()
}

/// `congrImplies mvarId`.
fn congr_implies(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<Vec<MVarId>> {
    let c = calls::mk_const_with_fresh_mvar_levels(m, NAME_IMPLIES_CONGR.get().clone())?;
    let gs: Vec<MVarId> = crate::tactic::meta::tactic::apply::apply(
        m,
        mvar_id,
        c,
        &crate::tactic::meta::tactic::apply::default_config(),
        None,
    )?
    .iter()
    .cloned()
    .collect();
    if gs.len() != 4 {
        return throw_error(
            m,
            calls::string_to_message_data("'apply implies_congr' unexpected result"),
        );
    }
    let g1 = mark_as_conv_goal(m, &gs[0])?;
    let g2 = mark_as_conv_goal(m, &gs[1])?;
    Ok(vec![g1, g2])
}

/// `isImplies e`.
fn is_implies(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    match e.view() {
        ExprView::ForallE {
            binder_type, body, ..
        } if body.loose_bvar_range() == 0 => {
            Ok(calls::is_prop(m, binder_type.clone())? && calls::is_prop(m, body.clone())?)
        }
        _ => Ok(false),
    }
}

type CongrThmResult = (Expr, Vec<Option<MVarId>>, Vec<Option<MVarId>>);

/// `mkCongrThm origTag f args addImplicitArgs nameSubgoals`.
fn mk_congr_thm(
    m: &mut MetaM<'_>,
    orig_tag: &Name,
    f: Expr,
    args: &[Expr],
    add_implicit_args: bool,
    name_subgoals: bool,
) -> MetaResult<CongrThmResult> {
    let fun_info = crate::meta::fun_info::exports::get_fun_info_n_args_ported(
        m,
        f.clone(),
        Nat::small(args.len()),
    )?;
    let kinds =
        crate::meta::congr_theorems::exports::get_congr_simp_kinds(m, f.clone(), &fun_info)?;
    let thm = crate::meta::congr_theorems::exports::mk_congr_simp_core_q(
        m,
        f.clone(),
        fun_info.clone(),
        kinds,
        false,
    )?;
    let Some(thm) = thm.get().cloned() else {
        return throw_error(
            m,
            calls::string_to_message_data(
                "`congr` conv tactic failed to create congruence theorem",
            ),
        );
    };
    let arg_kinds: Vec<CongrArgKind> = thm
        .arg_kinds()
        .iter()
        .map(|k| {
            use lean_types::BoxedApi;
            k.get()
        })
        .collect();
    let mut e_new = f;
    let mut proof = thm.proof().clone();
    let mut new_goals: Vec<Option<MVarId>> = Vec::new();
    let mut new_insts: Vec<Option<MVarId>> = Vec::new();
    for (i, kind) in arg_kinds.iter().enumerate() {
        let arg = args.get(i).cloned().unwrap_or_else(calls::default_expr);
        let explicit = param_is_explicit(&fun_info, i);
        match kind {
            CongrArgKind::Fixed | CongrArgKind::Cast => {
                e_new = Expr::app(e_new, arg.clone());
                proof = Expr::app(proof, arg);
                if add_implicit_args || explicit {
                    new_goals.push(None);
                }
            }
            CongrArgKind::Eq => {
                if add_implicit_args || explicit {
                    let tag = if name_subgoals {
                        let pt = m.infer_type(proof.clone())?;
                        let pt = m.whnf(pt)?;
                        crate::tactic::meta::tactic::util::exports::append_tag(
                            orig_tag.clone(),
                            &binding_name(&pt),
                        )
                    } else {
                        orig_tag.clone()
                    };
                    let (rhs, mvar_new) = mk_conv_goal_for(m, &arg, tag)?;
                    e_new = Expr::app(e_new, rhs.clone());
                    proof = mk_app_n(proof, &[arg, rhs, mvar_new.clone()]);
                    new_goals.push(Some(mvar_id_of(&mvar_new)));
                } else {
                    e_new = Expr::app(e_new, arg.clone());
                    let refl = crate::meta::app_builder::exports::mk_eq_refl(m, arg.clone())?;
                    proof = mk_app_n(proof, &[arg.clone(), arg, refl]);
                }
            }
            CongrArgKind::SubsingletonInst => {
                proof = Expr::app(proof, arg);
                let pt = m.infer_type(proof.clone())?;
                let pt = m.whnf(pt)?;
                let rhs = calls::mk_fresh_expr_mvar(
                    m,
                    binding_domain(&pt),
                    MetavarKind::Natural,
                    names::anonymous(),
                )?;
                e_new = Expr::app(e_new, rhs.clone());
                proof = Expr::app(proof, rhs.clone());
                new_insts.push(Some(mvar_id_of(&rhs)));
            }
            CongrArgKind::Heq | CongrArgKind::FixedNoParam => unreachable!(),
        }
    }
    if arg_kinds.len() < args.len() {
        if arg_kinds.is_empty() {
            return throw_error(
                m,
                calls::string_to_message_data(
                    "`congr` conv tactic failed to create congruence theorem",
                ),
            );
        }
        let rest = &args[arity(&fun_info).min(args.len())..];
        let (proof2, goals2, insts2) =
            mk_congr_thm(m, orig_tag, e_new, rest, add_implicit_args, name_subgoals)?;
        for a in rest {
            proof = crate::meta::app_builder::exports::mk_congr_fun(m, proof, a.clone())?;
        }
        proof = crate::meta::app_builder::exports::mk_eq_trans(m, proof, proof2)?;
        new_goals.extend(goals2);
        new_insts.extend(insts2);
    }
    Ok((proof, new_goals, new_insts))
}

/// `resolveRhs tacticName rhs rhs'`.
fn resolve_rhs(m: &mut MetaM<'_>, tactic_name: &str, rhs: &Expr, rhs2: &Expr) -> MetaResult<()> {
    if !calls::is_def_eq_guarded(m, rhs.clone(), rhs2.clone())? {
        let msg = m!(
            "invalid `",
            tactic_name,
            "` conv tactic, failed to resolve",
            indent_expr(rhs),
            "\n=?=",
            indent_expr(rhs2)
        );
        return throw_error(m, msg);
    }
    Ok(())
}

/// `resolveRhsFromProof tacticName rhs proof`.
fn resolve_rhs_from_proof(
    m: &mut MetaM<'_>,
    tactic_name: &str,
    rhs: &Expr,
    proof: &Expr,
) -> MetaResult<()> {
    let pt = m.infer_type(proof.clone())?;
    let pt = m.whnf(pt)?;
    let Some((_, _, rhs2)) = calls::eq_q(&pt) else {
        let msg = m!("`", tactic_name, "` conv tactic failed, equality expected");
        return throw_error(m, msg);
    };
    resolve_rhs(m, tactic_name, rhs, &rhs2)
}

/// `congr mvarId addImplicitArgs nameSubgoals`.
pub fn congr(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    add_implicit_args: bool,
    name_subgoals: bool,
) -> MetaResult<Vec<Option<MVarId>>> {
    m.with_mvar_context(mvar_id, |m| {
        let orig_tag = get_tag(m, mvar_id)?;
        let (lhs, rhs) = get_lhs_rhs_core(m, mvar_id)?;
        let lhs = m.instantiate_mvars(lhs);
        let lhs = crate::data::vocab::expr2::cleanup_annotations(lhs);
        if is_implies(m, &lhs)? {
            return Ok(congr_implies(m, mvar_id)?.into_iter().map(Some).collect());
        }
        if matches!(lhs.view(), ExprView::App { .. }) {
            let (f, args) = app_fn_args(&lhs);
            let (proof, goals, insts) =
                mk_congr_thm(m, &orig_tag, f, &args, add_implicit_args, name_subgoals)?;
            resolve_rhs_from_proof(m, "congr", &rhs, &proof)?;
            calls::assign(m, mvar_id, proof);
            let mut out = goals;
            out.extend(insts);
            return Ok(out);
        }
        let msg = m!(
            "invalid `congr` conv tactic, application or implication expected",
            indent_expr(&lhs)
        );
        throw_error(m, msg)
    })
}

/// `evalCongr`: `congr`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.Conv.congr",
    decl = "Lean.Elab.Tactic.Conv.evalCongr",
    lean_src = "Lean/Elab/Tactic/Conv/Congr.lean:75",
    range = "75:48-76:64",
    selection = "75:52-75:61"
)]
pub fn eval_congr(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    let g = get_main_goal(t)?;
    let gs = congr(meta(t), &g, false, true)?;
    replace_main_goal(t, &List::from_vec(gs.into_iter().flatten().collect()))
}

/// `congrFunN mvarId`: `arg 0`.
pub fn congr_fun_n(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        let (lhs, rhs) = get_lhs_rhs_core(m, mvar_id)?;
        let lhs = m.instantiate_mvars(lhs);
        let lhs = crate::data::vocab::expr2::cleanup_annotations(lhs);
        if !matches!(lhs.view(), ExprView::App { .. }) {
            let msg = m!(
                "invalid `arg 0` conv tactic, application expected",
                indent_expr(&lhs)
            );
            return throw_error(m, msg);
        }
        let (f, xs) = app_fn_args(&lhs);
        let (g, mvar_new) = mk_conv_goal_for(m, &f, names::anonymous())?;
        let mut p = mvar_new.clone();
        for x in &xs {
            p = crate::meta::app_builder::exports::mk_congr_fun(m, p, x.clone())?;
        }
        calls::assign(m, mvar_id, p);
        resolve_rhs(m, "arg 0", &rhs, &mk_app_n(g, &xs))?;
        Ok(mvar_id_of(&mvar_new))
    })
}

/// `mkCongrArgZeroThm tacticName origTag f args`.
fn mk_congr_arg_zero_thm(
    m: &mut MetaM<'_>,
    tactic_name: &str,
    orig_tag: &Name,
    f: Expr,
    args: &[Expr],
) -> MetaResult<(Expr, MVarId, Vec<MVarId>)> {
    let fun_info = crate::meta::fun_info::exports::get_fun_info_n_args_ported(
        m,
        f.clone(),
        Nat::small(args.len()),
    )?;
    let kinds =
        crate::meta::congr_theorems::exports::get_congr_simp_kinds_for_arg_zero(m, &fun_info)?;
    let thm = crate::meta::congr_theorems::exports::mk_congr_simp_core_q(
        m,
        f.clone(),
        fun_info.clone(),
        kinds,
        false,
    )?;
    let Some(thm) = thm.get().cloned() else {
        let msg = m!(
            "`",
            tactic_name,
            "` conv tactic failed to create congruence theorem"
        );
        return throw_error(m, msg);
    };
    let arg_kinds: Vec<CongrArgKind> = thm
        .arg_kinds()
        .iter()
        .map(|k| {
            use lean_types::BoxedApi;
            k.get()
        })
        .collect();
    if !matches!(arg_kinds.first(), Some(CongrArgKind::Eq)) {
        let msg = m!(
            "`",
            tactic_name,
            "` conv tactic failed, cannot select argument"
        );
        return throw_error(m, msg);
    }
    let mut e_new = f;
    let mut proof = thm.proof().clone();
    let mut new_goal: Option<MVarId> = None;
    let mut new_insts = Vec::new();
    for (i, kind) in arg_kinds.iter().enumerate() {
        let arg = args.get(i).cloned().unwrap_or_else(calls::default_expr);
        match kind {
            CongrArgKind::Fixed | CongrArgKind::Cast => {
                e_new = Expr::app(e_new, arg.clone());
                proof = Expr::app(proof, arg);
            }
            CongrArgKind::Eq => {
                let (rhs, mvar_new) = mk_conv_goal_for(m, &arg, orig_tag.clone())?;
                e_new = Expr::app(e_new, rhs.clone());
                proof = mk_app_n(proof, &[arg, rhs, mvar_new.clone()]);
                if new_goal.is_some() {
                    let msg = m!(
                        "`",
                        tactic_name,
                        "` conv tactic failed, cannot select argument"
                    );
                    return throw_error(m, msg);
                }
                new_goal = Some(mvar_id_of(&mvar_new));
            }
            CongrArgKind::SubsingletonInst => {
                proof = Expr::app(proof, arg);
                let pt = m.infer_type(proof.clone())?;
                let pt = m.whnf(pt)?;
                let rhs = calls::mk_fresh_expr_mvar(
                    m,
                    binding_domain(&pt),
                    MetavarKind::Natural,
                    names::anonymous(),
                )?;
                e_new = Expr::app(e_new, rhs.clone());
                proof = Expr::app(proof, rhs.clone());
                new_insts.push(mvar_id_of(&rhs));
            }
            CongrArgKind::Heq | CongrArgKind::FixedNoParam => unreachable!(),
        }
    }
    let _ = e_new;
    for a in args.iter().skip(arg_kinds.len()) {
        proof = crate::meta::app_builder::exports::mk_congr_fun(m, proof, a.clone())?;
    }
    Ok((proof, new_goal.expect("an `eq` argument"), new_insts))
}

/// `congrArgForall tacticName domain mvarId lhs rhs`: `arg` on a `∀`, its domain or its body.
pub fn congr_arg_forall(
    m: &mut MetaM<'_>,
    tactic_name: &str,
    domain: bool,
    mvar_id: &MVarId,
    lhs: &Expr,
    rhs: &Expr,
) -> MetaResult<Vec<MVarId>> {
    let ExprView::ForallE {
        binder_name: n,
        binder_type: t,
        body: b,
        binder_info: bi,
    } = lhs.view()
    else {
        unreachable!("a forall");
    };
    let (n, t, b) = (n.clone(), t.clone(), b.clone());
    if domain {
        if b.loose_bvar_range() == 0 {
            let tag = get_tag(m, mvar_id)?;
            let (t2, g) = mk_conv_goal_for(m, &t, tag)?;
            let refl = crate::meta::app_builder::exports::mk_eq_refl(m, b.clone())?;
            let p = calls::mk_app_m(m, NAME_IMPLIES_CONGR.get(), &[g.clone(), refl])?;
            calls::assign(m, mvar_id, p);
            resolve_rhs(m, tactic_name, rhs, &Expr::forall_e(n, t2, b, bi))?;
            Ok(vec![mvar_id_of(&g)])
        } else if calls::is_prop(m, b.clone())? && calls::is_prop(m, lhs.clone())? {
            let tag = get_tag(m, mvar_id)?;
            let (_rhs, g) = mk_conv_goal_for(m, &t, tag)?;
            let lam = Expr::lam(n, t, b, BinderInfo::Default);
            let proof = calls::mk_app_m(m, NAME_FORALL_PROP_CONGR_DOM.get(), &[g.clone(), lam])?;
            resolve_rhs_from_proof(m, tactic_name, rhs, &proof)?;
            calls::assign(m, mvar_id, proof);
            Ok(vec![mvar_id_of(&g)])
        } else {
            let msg = m!(
                "`",
                tactic_name,
                "` conv tactic failed, cannot select domain"
            );
            throw_error(m, msg)
        }
    } else {
        let fresh = calls::mk_fresh_user_name(m, n.clone())?;
        m.with_local_decl(fresh, BinderInfo::Default, t.clone(), |m, arg| {
            let u = calls::get_level(m, t.clone())?;
            let q = calls::instantiate1(&b, &arg);
            let tag = get_tag(m, mvar_id)?;
            let (q2, g) = mk_conv_goal_for(m, &q, tag)?;
            let v = calls::get_level(m, q.clone())?;
            let l1 = calls::mk_lambda_fvars(m, std::slice::from_ref(&arg), q2)?;
            let l2 = calls::mk_lambda_fvars(m, std::slice::from_ref(&arg), g.clone())?;
            let c = Expr::r#const(NAME_PI_CONGR.get().clone(), List::from_vec(vec![u, v]));
            let proof = mk_app_n(
                c,
                &[
                    t.clone(),
                    Expr::lam(n.clone(), t.clone(), b.clone(), BinderInfo::Default),
                    l1,
                    l2,
                ],
            );
            resolve_rhs_from_proof(m, tactic_name, rhs, &proof)?;
            calls::assign(m, mvar_id, proof);
            Ok(vec![mvar_id_of(&g)])
        })
    }
}

/// `congrArgN.applyArgs`: the application split before the selected argument.
fn apply_args(
    m: &mut MetaM<'_>,
    tactic_name: &str,
    explicit: bool,
    f: &Expr,
    xs: &[Expr],
    i: i64,
) -> MetaResult<(Expr, Vec<Expr>)> {
    if explicit {
        let i = if i > 0 { i - 1 } else { i + xs.len() as i64 };
        if i < 0 || i >= xs.len() as i64 {
            let msg = m!(
                "invalid `",
                tactic_name,
                "` tactic, application has ",
                xs.len(),
                " argument(s) but the index is out of bounds"
            );
            return throw_error(m, msg);
        }
        let idx = i as usize;
        return Ok((mk_app_n(f.clone(), &xs[..idx]), xs[idx..].to_vec()));
    }
    let mut f_type = m.infer_type(f.clone())?;
    let mut j = 0;
    let mut explicit_idxs = Vec::new();
    for k in 0..xs.len() {
        if !matches!(f_type.view(), ExprView::ForallE { .. }) {
            let inst = slean_leanobj::instantiate::instantiate_rev_range(
                &f_type,
                &Nat::small(j),
                &Nat::small(k),
                &LArray::from_vec(xs.to_vec()),
            );
            f_type = m.with_transparency(TransparencyMode::All, |m| m.whnf(inst))?;
            j = k;
        }
        let ExprView::ForallE {
            body, binder_info, ..
        } = f_type.view()
        else {
            // `failure` in MetaM.
            return throw_error(m, calls::string_to_message_data("failed"));
        };
        let (body, bi) = (body.clone(), binder_info);
        f_type = body;
        if bi == BinderInfo::Default {
            explicit_idxs.push(k);
        }
    }
    let i = if i > 0 {
        i - 1
    } else {
        i + explicit_idxs.len() as i64
    };
    if i < 0 || i >= explicit_idxs.len() as i64 {
        let msg = m!(
            "invalid `",
            tactic_name,
            "` tactic, application has ",
            explicit_idxs.len(),
            " explicit argument(s) but the index is out of bounds"
        );
        return throw_error(m, msg);
    }
    let idx = explicit_idxs[i as usize];
    Ok((mk_app_n(f.clone(), &xs[..idx]), xs[idx..].to_vec()))
}

/// `congrArgN tacticName mvarId i explicit`: `arg i`.
pub fn congr_arg_n(
    m: &mut MetaM<'_>,
    tactic_name: &str,
    mvar_id: &MVarId,
    i: i64,
    explicit: bool,
) -> MetaResult<Vec<MVarId>> {
    m.with_mvar_context(mvar_id, |m| {
        let (lhs, rhs) = get_lhs_rhs_core(m, mvar_id)?;
        let lhs = m.instantiate_mvars(lhs);
        let lhs = crate::data::vocab::expr2::cleanup_annotations(lhs);
        if matches!(lhs.view(), ExprView::ForallE { .. }) {
            if i < -2 || i == 0 || i > 2 {
                let msg = m!(
                    "invalid `",
                    tactic_name,
                    "` conv tactic, index is out of bounds for pi type"
                );
                return throw_error(m, msg);
            }
            let domain = i == 1 || i == -2;
            return congr_arg_forall(m, tactic_name, domain, mvar_id, &lhs, &rhs);
        }
        if matches!(lhs.view(), ExprView::App { .. }) {
            let (f, xs) = app_fn_args(&lhs);
            let (f, xs) = apply_args(m, tactic_name, explicit, &f, &xs, i)?;
            let tag = get_tag(m, mvar_id)?;
            let (proof, g, insts) = mk_congr_arg_zero_thm(m, tactic_name, &tag, f, &xs)?;
            resolve_rhs_from_proof(m, tactic_name, &rhs, &proof)?;
            calls::assign(m, mvar_id, proof);
            let mut out = vec![g];
            out.extend(insts);
            return Ok(out);
        }
        let msg = m!(
            "invalid `",
            tactic_name,
            "` conv tactic, application or implication expected",
            indent_expr(&lhs)
        );
        throw_error(m, msg)
    })
}

/// `evalArg tacticName i explicit`.
pub fn eval_arg(
    t: &mut TacticM<'_>,
    tactic_name: &str,
    i: i64,
    explicit: bool,
) -> TacticResult<()> {
    let g = get_main_goal(t)?;
    if i == 0 {
        let g2 = congr_fun_n(meta(t), &g)?;
        replace_main_goal(t, &List::cons(g2, List::nil()))
    } else {
        let gs = congr_arg_n(meta(t), tactic_name, &g, i, explicit)?;
        replace_main_goal(t, &List::from_vec(gs))
    }
}

/// `elabArg`: `arg @? -? i`.
pub fn elab_arg(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    // `arg argArg`, `argArg := "@"? "-"? num`.
    let a = syntax::arg(stx, 1);
    if !syntax::is_node_of(stx, KIND_ARG.get(), 2) || !syntax::is_node_of(&a, KIND_ARG_ARG.get(), 3)
    {
        return throw_unsupported_syntax();
    }
    let tk = syntax::get_optional(&syntax::arg(&a, 0));
    let neg = syntax::get_optional(&syntax::arg(&a, 1));
    let n = calls::syntax_to_nat(&syntax::arg(&a, 2)) as i64;
    let i = if neg.is_some() { -n } else { n };
    eval_arg(t, "arg", i, tk.is_some())
}

/// `evalLhs`: `lhs`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.Conv.lhs",
    decl = "Lean.Elab.Tactic.Conv.evalLhs",
    lean_src = "Lean/Elab/Tactic/Conv/Congr.lean:97",
    range = "97:46-99:54",
    selection = "97:50-97:57"
)]
pub fn eval_lhs(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    eval_arg(t, "lhs", -2, false)
}

/// `evalRhs`: `rhs`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.Conv.rhs",
    decl = "Lean.Elab.Tactic.Conv.evalRhs",
    lean_src = "Lean/Elab/Tactic/Conv/Congr.lean:101",
    range = "101:46-103:54",
    selection = "101:50-101:57"
)]
pub fn eval_rhs(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    eval_arg(t, "rhs", -1, false)
}

/// `evalFun`: `fun`, the function of an application.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.Conv.fun",
    decl = "Lean.Elab.Tactic.Conv.evalFun",
    lean_src = "Lean/Elab/Tactic/Conv/Congr.lean:131",
    range = "131:48-143:37",
    selection = "131:52-131:59"
)]
pub fn eval_fun(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    let g = get_main_goal(t)?;
    let new_goal = meta(t).with_mvar_context(&g, |m| {
        let (lhs, rhs) = get_lhs_rhs_core(m, &g)?;
        let lhs = m.instantiate_mvars(lhs);
        let lhs = crate::data::vocab::expr2::cleanup_annotations(lhs);
        let ExprView::App { r#fn, arg } = lhs.view() else {
            let msg = m!(
                "invalid `fun` conv tactic, application expected",
                indent_expr(&lhs)
            );
            return throw_error(m, msg);
        };
        let (f, a) = (r#fn.clone(), arg.clone());
        let (g2, mvar_new) = mk_conv_goal_for(m, &f, names::anonymous())?;
        let p = crate::meta::app_builder::exports::mk_congr_fun(m, mvar_new.clone(), a.clone())?;
        calls::assign(m, &g, p);
        resolve_rhs(m, "fun", &rhs, &Expr::app(g2, a))?;
        Ok(mvar_id_of(&mvar_new))
    })?;
    replace_main_goal(t, &List::cons(new_goal, List::nil()))
}

/// `extLetBodyCongr? mvarId lhs rhs`: `ext` into the body of a `let`.
pub fn ext_let_body_congr_q(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    lhs: &Expr,
    rhs: &Expr,
) -> MetaResult<Option<MVarId>> {
    let ExprView::LetE {
        decl_name: n,
        r#type: t,
        value: v,
        body: b,
        ..
    } = lhs.view()
    else {
        return Ok(None);
    };
    let (n, t, v, b) = (n.clone(), t.clone(), v.clone(), b.clone());
    let u1 = calls::get_level(m, t.clone())?;
    let f = Expr::lam(n.clone(), t.clone(), b, BinderInfo::Default);
    if !calls::is_type_correct(m, f.clone())? {
        return throw_error(
            m,
            calls::string_to_message_data(
                "failed to abstract let-expression, result is not type correct",
            ),
        );
    }
    let (beta, u2, f2) = m.with_local_decl(n.clone(), BinderInfo::Default, t.clone(), |m, a| {
        let ty = m.infer_type(Expr::app(f.clone(), a.clone()))?;
        let beta = calls::mk_lambda_fvars(m, std::slice::from_ref(&a), ty.clone())?;
        let u2 = calls::get_level(m, ty.clone())?;
        let rhs_body = calls::mk_fresh_expr_mvar(m, ty, MetavarKind::Natural, names::anonymous())?;
        let f2 = calls::mk_lambda_fvars(m, std::slice::from_ref(&a), rhs_body)?;
        let body = match f2.view() {
            ExprView::Lam { body, .. } | ExprView::ForallE { body, .. } => body.clone(),
            _ => calls::default_expr(),
        };
        let rhs2 = Expr::let_e(n.clone(), t.clone(), v.clone(), body, false);
        if !m.is_def_eq(rhs.clone(), rhs2)? {
            return throw_error(
                m,
                calls::string_to_message_data("failed to go inside let-declaration, type error"),
            );
        }
        Ok((beta, u2, f2))
    })?;
    let (arg, g2) = m.with_local_decl(n, BinderInfo::Default, t.clone(), |m, x| {
        let eq_lhs = crate::data::vocab::expr2::beta(f.clone(), LArray::from_vec(vec![x.clone()]));
        let eq_rhs = crate::data::vocab::expr2::beta(f2.clone(), LArray::from_vec(vec![x.clone()]));
        let eq = calls::mk_eq(m, eq_lhs, eq_rhs)?;
        let mvar_new = mk_fresh_expr_synthetic_opaque_mvar(m, eq, names::anonymous())?;
        let arg = calls::mk_lambda_fvars(m, std::slice::from_ref(&x), mvar_new.clone())?;
        Ok((arg, mvar_id_of(&mvar_new)))
    })?;
    let c = Expr::r#const(
        NAME_LET_BODY_CONGR.get().clone(),
        List::from_vec(vec![u1, u2]),
    );
    let val = mk_app_n(c, &[t, beta, f, f2, v, arg]);
    calls::assign(m, mvar_id, val);
    Ok(Some(mark_as_conv_goal(m, &g2)?))
}

/// `extCore mvarId userName?`.
fn ext_core(m: &mut MetaM<'_>, mvar_id: &MVarId, user_name: Option<Name>) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        let (lhs, rhs) = get_lhs_rhs_core(m, mvar_id)?;
        let lhs = m.instantiate_mvars(lhs);
        let lhs = crate::data::vocab::expr2::cleanup_annotations(lhs);
        if let ExprView::ForallE {
            binder_name: n,
            binder_type: d,
            body: b,
            binder_info: bi,
        } = lhs.view()
        {
            let (n, d, b) = (n.clone(), d.clone(), b.clone());
            let u = calls::get_level(m, d.clone())?;
            let p = Expr::lam(n.clone(), d.clone(), b.clone(), bi);
            let un = match user_name {
                Some(un) => un,
                None => crate::tactic::meta::tactic::intro::mk_fresh_binder_name_for_tactic(m, n)?,
            };
            let (q, h, mvar_new) = m.with_local_decl(un, bi, d.clone(), |m, a| {
                let pa = calls::instantiate1(&b, &a);
                let (qa, mvar_new) = mk_conv_goal_for(m, &pa, names::anonymous())?;
                let q = calls::mk_lambda_fvars(m, std::slice::from_ref(&a), qa.clone())?;
                let h = calls::mk_lambda_fvars(m, std::slice::from_ref(&a), mvar_new.clone())?;
                let fa = calls::mk_forall_fvars(m, std::slice::from_ref(&a), qa)?;
                resolve_rhs(m, "ext", &rhs, &fa)?;
                Ok((q, h, mvar_new))
            })?;
            let c = Expr::r#const(NAME_FORALL_CONGR.get().clone(), List::cons(u, List::nil()));
            let proof = mk_app_n(c, &[d, p, q, h]);
            calls::assign(m, mvar_id, proof);
            return Ok(mvar_id_of(&mvar_new));
        }
        if let Some(g) = ext_let_body_congr_q(m, mvar_id, &lhs, &rhs)? {
            return Ok(g);
        }
        let lt = m.infer_type(lhs.clone())?;
        let lhs_type = m.with_transparency(TransparencyMode::Default, |m| m.whnf(lt))?;
        if !matches!(lhs_type.view(), ExprView::ForallE { .. }) {
            let msg = m!(
                "invalid `ext` conv tactic, function or arrow expected",
                crate::core::rt::message::indent_d(m!(lhs.clone(), " : ", lhs_type.clone()))
            );
            return throw_error(m, msg);
        }
        let c = calls::mk_const_with_fresh_mvar_levels(m, NAME_FUNEXT.get().clone())?;
        let gs: Vec<MVarId> = crate::tactic::meta::tactic::apply::apply(
            m,
            mvar_id,
            c,
            &crate::tactic::meta::tactic::apply::default_config(),
            None,
        )?
        .iter()
        .cloned()
        .collect();
        if gs.len() != 1 {
            return throw_error(
                m,
                calls::string_to_message_data("`apply funext` unexpected result"),
            );
        }
        let user_names = match user_name {
            Some(un) => List::cons(un, List::nil()),
            None => List::nil(),
        };
        let (_, g) = crate::tactic::meta::tactic::intro::intro_n(m, &gs[0], 1, user_names, false)?;
        mark_as_conv_goal(m, &g)
    })
}

/// `ext userName?`.
fn ext(t: &mut TacticM<'_>, user_name: Option<Name>) -> TacticResult<()> {
    let g = get_main_goal(t)?;
    let g2 = ext_core(meta(t), &g, user_name)?;
    replace_main_goal(t, &List::cons(g2, List::nil()))
}

/// `evalExt`: `ext x₁ ... xₙ`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.Conv.ext",
    decl = "Lean.Elab.Tactic.Conv.evalExt",
    lean_src = "Lean/Elab/Tactic/Conv/Congr.lean:207",
    range = "207:46-213:32",
    selection = "207:50-207:57"
)]
pub fn eval_ext(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let ids: Vec<Syntax> = syntax::args(&syntax::arg(stx, 1)).iter().cloned().collect();
    if ids.is_empty() {
        return ext(t, None);
    }
    for id in &ids {
        // `binderIdent` is `ident <|> hole`.
        let a0 = syntax::arg(id, 0);
        let user_name = if syntax::is_of_kind(id, KIND_BINDER_IDENT.get()) && syntax::is_ident(&a0)
        {
            Some(syntax::get_id(&a0))
        } else {
            None
        };
        t.with_ref_tactic(id, |t| ext(t, user_name))?;
    }
    Ok(())
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
/// `Conv.evalSkip`: nothing.
pub fn eval_skip(_t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    Ok(())
}

/// `Conv.evalEnter`: `enter [arg, …]`, each argument run as `arg i` or `ext x` under its own
/// tactic info context (the state shown up to its separator), after the state up to `[`.
pub fn eval_enter(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use crate::tactic::elab::tactic::basic::{eval_tactic, with_ref, with_tactic_info_context};
    let token = syntax::arg(stx, 0);
    let lbrak = syntax::arg(stx, 1);
    let args_and_seps: Vec<Syntax> = syntax::args(&syntax::arg(stx, 2)).iter().cloned().collect();
    with_tactic_info_context(t, &syntax::mk_null_node(vec![token, lbrak]), |_| Ok(()))?;
    let n = args_and_seps.len().div_ceil(2);
    for i in 0..n {
        let enter_arg = args_and_seps[2 * i].clone();
        let sep = args_and_seps
            .get(2 * i + 1)
            .cloned()
            .unwrap_or_else(Syntax::missing);
        let info_stx = syntax::mk_null_node(vec![enter_arg.clone(), sep]);
        let ea = enter_arg.clone();
        with_tactic_info_context(t, &info_stx, move |t| {
            with_ref(t, &ea.clone(), move |t| {
                if !syntax::is_of_kind(&ea, KIND_ENTER_ARG.get()) || syntax::num_args(&ea) != 1 {
                    return Ok(());
                }
                let a = syntax::arg(&ea, 0);
                let q = crate::tactic::quote::Q::new(t.inner().inner().inner().ctx());
                if syntax::is_of_kind(&a, KIND_ARG_ARG.get()) {
                    // `` `(conv| arg $arg) ``
                    eval_tactic(t, q.node(&KIND_ARG, vec![q.atom("arg"), a]))
                } else if syntax::is_of_kind(&a, KIND_BINDER_IDENT.get()) {
                    // `` `(conv| ext $id) ``
                    eval_tactic(t, q.node(&KIND_EXT, vec![q.atom("ext"), q.null(vec![a])]))
                } else {
                    Ok(())
                }
            })
        })?;
    }
    Ok(())
}

pub mod exports {
    use super::*;

    /// `evalArg tacticName i explicit` (user code that inlines `evalLhs`/`evalRhs` calls it).
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalArg", boxed, red_arg(x0, x1, x2, x4 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn eval_arg(
        t: &mut TacticM<'_>,
        tactic_name: lean_obj::LString,
        i: lean_obj::Int,
        explicit: bool,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        let i = i.to_i64().unwrap_or(if i < lean_obj::Int::from_i64(0) {
            i64::MIN
        } else {
            i64::MAX
        });
        super::eval_arg(t, tactic_name.as_str(), i, explicit)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.skip",
        decl = "Lean.Elab.Tactic.Conv.evalSkip",
        lean_src = "Lean/Elab/Tactic/Conv/Congr.lean:95",
        range = "95:47-95:88",
        selection = "95:51-95:59"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalSkip", boxed, red_arg(void), red_arg_boxed)]
    pub fn eval_skip(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_skip(t, stx)
    }
    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.enter",
        decl = "Lean.Elab.Tactic.Conv.evalEnter",
        lean_src = "Lean/Elab/Tactic/Conv/Congr.lean:332"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalEnter", boxed)]
    pub fn eval_enter(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_enter(t, stx)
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
        #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalCongr", boxed, red_arg(x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
        eval_congr,
        #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalLhs", boxed, red_arg(x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
        eval_lhs,
        #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalRhs", boxed, red_arg(x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
        eval_rhs,
        #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalFun", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
        eval_fun,
        #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalExt", boxed)]
        eval_ext
    );

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.arg",
        decl = "Lean.Elab.Tactic.Conv.elabArg",
        lean_src = "Lean/Elab/Tactic/Conv/Congr.lean:234"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.elabArg", boxed)]
    pub fn elab_arg(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::elab_arg(t, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.congrFunN", boxed)]
    pub fn congr_fun_n(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<MVarId> {
        crate::tactic::init_ports();
        super::congr_fun_n(m, &g)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.extLetBodyCongr?", boxed)]
    pub fn ext_let_body_congr_q(
        m: &mut MetaM<'_>,
        g: MVarId,
        lhs: Expr,
        rhs: Expr,
    ) -> MetaResult<lean_types::Option<MVarId>> {
        crate::tactic::init_ports();
        Ok(match super::ext_let_body_congr_q(m, &g, &lhs, &rhs)? {
            Some(g) => lean_types::Option::some(g),
            None => lean_types::Option::none(),
        })
    }
}
