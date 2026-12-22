//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/EMatch.lean`, the instantiation of a
//! theorem from a complete match: instance arguments (`synthesizeInsts`), generalized
//! patterns' delayed proofs (`mkGeneralizedPatternEqProof`, `assignGeneralizedPatternProof`,
//! `findOriginalGeneralizedPatternLhs`, `processDelayed`), the assignment's values
//! (`processUnassigned`, `applyAssignment`), `grind_pattern` constraints (`getLHS`,
//! `checkDefEq`, `checkSize`, `isValue`, `checkConstraints`), guards (`collectGuards`) and
//! `instantiateTheorem` (under `withFreshNGen`). `addNewInstance` stays Lean's.
//!
//! The `OptionT (StateT Choice M)` functions take the choice by `&mut` and return `false` (or
//! `None`) for `failure`. Safe code over lean-types handles; entries from export!.

use crate::core::rt::message::indent_expr;
use crate::grind::goal_types::{already_internalized, get_generation, is_eqv};
use crate::grind::handles::{Res, grind, meta, panic_m, sym, trace_goal};
use crate::grind::meta_calls::{infer_type, is_def_eq_d};
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::expr_match::safe::{app_of, spine};
use crate::name;
use lean_obj::{LArray, Nat, Obj};
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::meta::tactic::grind::e_match::{Choice, ChoiceApi, ContextApi};
use lean_types::lean::meta::tactic::grind::extension::{
    CnstrRHS, CnstrRHSApi, EMatchTheorem, EMatchTheoremApi, EMatchTheoremConstraintView,
};
use lean_types::lean::meta::tactic::grind::theorems::Origin;
use lean_types::lean::meta::tactic::grind::types::{TheoremGuard, TheoremGuardApi};
use lean_types::monad::{EMatchM, GoalM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

name! {
    EQ = "Eq",
    HEQ = "HEq",
    NEG_NEG = "Neg.neg",
    OF_NAT_OF_NAT = "OfNat.ofNat",
    HDIV_HDIV = "HDiv.hDiv",
    NESTED_PROOF = "Lean.Grind.nestedProof",
    CAST = "cast",
    UNIQ_GRIND_EMATCH = "_uniq.grind.ematch",
    CLS_INSTANCE_ASSIGNMENT = "grind.ematch.instance.assignment",
}

fn goal<'b, 'a>(m: &'b mut EMatchM<'a>) -> &'b mut GoalM<'a> {
    m.inner_mut().inner_mut()
}

fn meta_m<'b, 'a>(m: &'b mut EMatchM<'a>) -> &'b mut MetaM<'a> {
    meta(goal(m))
}

fn thm_of(m: &EMatchM<'_>) -> EMatchTheorem {
    m.ctx().thm().clone()
}

fn origin_pp(o: &Origin) -> lean_types::lean::message::MessageData {
    crate::grind::theorems::pp(o.clone())
}

/// `reportEMatchIssue! msg` (`Sym.reportDbgIssue`).
fn report(g: &mut GoalM<'_>, msg: lean_types::lean::message::MessageData) -> Res<()> {
    crate::sym::sym_m::report_dbg_issue(sym(g), msg)?;
    Ok(())
}

fn mvar_id_of(e: &Expr) -> MVarId {
    crate::data::vocab::expr::mvar_id_bang(e)
}

fn is_assigned(m: &MetaM<'_>, id: &MVarId) -> bool {
    m.get_expr_mvar_assignment(id).is_some()
}

/// `synthesizeInsts mvars bis` (private): the instance-implicit arguments synthesized.
fn synthesize_insts(m: &mut EMatchM<'_>, mvars: &[Expr], bis: &[BinderInfo]) -> Res<bool> {
    let thm = thm_of(m);
    for (mvar, bi) in mvars.iter().zip(bis.iter()) {
        if matches!(bi, BinderInfo::InstImplicit) && !is_assigned(meta_m(m), &mvar_id_of(mvar)) {
            let ty = infer_type(meta_m(m), mvar.clone())?;
            if !crate::sym::synth_instance::synth_instance_and_assign(
                sym(goal(m)),
                mvar.clone(),
                ty.clone(),
            )? {
                let o = origin_pp(thm.origin());
                report(
                    goal(m),
                    m!(
                        "failed to synthesize instance when instantiating ",
                        o,
                        indent_expr(&ty)
                    ),
                )?;
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// `withoutModifyingState x` (GoalM): the goal put back after `x` (whose to-do queue starts
/// empty).
fn without_modifying_state<R>(
    g: &mut GoalM<'_>,
    x: impl FnOnce(&mut GoalM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::meta::tactic::grind::types::GoalStateApi;
    let saved = crate::grind::handles::get_goal(g);
    crate::grind::goal_types::modify_goal_state(g, |gsm| {
        gsm.update(|gs| gs.with_to_process(LArray::new()))
    });
    let r = x(g);
    g.state().set(saved);
    r
}

/// `mkGeneralizedPatternEqProof lhs rhs origin expectedType heq` (private).
fn mk_generalized_pattern_eq_proof(
    m: &mut EMatchM<'_>,
    lhs: &Expr,
    rhs: Expr,
    origin: &Origin,
    expected_type: &Expr,
    heq: bool,
) -> Res<Option<Expr>> {
    if !already_internalized(goal(m), lhs)? {
        let none = lean_types::init::prelude::Inhabited::mk(Obj::boxed(0));
        let _ = slean_init::core_data::init::prelude::panic(
            &none,
            lean_obj::LString::new(
                "PANIC at _private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.mkGeneralizedPatternEqProof Lean.Meta.Tactic.Grind.EMatch:569:2: assertion violation: ( __do_lift._@.Lean.Meta.Tactic.Grind.EMatch.2767552800._hygCtx._hyg.124.0 )\n  -- We use `dsimp` here to ensure terms such as `Nat.succ x` are normalized as `x+1`.\n  ",
            ),
        );
    }
    let rhs = crate::grind::simp::dsimp_core(grind(goal(m)), rhs)?;
    let rhs = crate::grind::simp::preprocess_light(goal(m), rhs)?;
    let lhs_c = lhs.clone();
    let rhs_c = rhs.clone();
    let proof = without_modifying_state(goal(m), |g| {
        let generation = get_generation(g, &lhs_c)?;
        crate::grind::internalize::internalize_impl(g, rhs_c.clone(), generation, LOption::none())?;
        crate::grind::core::process_to_do(g)?;
        if is_eqv(g, &lhs_c, &rhs_c)? {
            if heq {
                Ok(Some(crate::grind::proof::mk_heq_proof(
                    g,
                    lhs_c.clone(),
                    rhs_c.clone(),
                )?))
            } else {
                Ok(Some(crate::grind::proof::mk_eq_proof(
                    g,
                    lhs_c.clone(),
                    rhs_c.clone(),
                )?))
            }
        } else {
            Ok(None)
        }
    })?;
    match proof {
        Some(p) => Ok(Some(p)),
        None => {
            let o = origin_pp(origin);
            report(
                goal(m),
                m!(
                    "invalid generalized pattern at `",
                    o,
                    "`\nwhen processing argument with type",
                    indent_expr(expected_type),
                    "\nfailed to prove",
                    indent_expr(lhs),
                    "\nis equal to",
                    indent_expr(&rhs)
                ),
            )?;
            Ok(None)
        }
    }
}

/// `assignGeneralizedPatternProof mvarId eqProof origin` (private).
fn assign_generalized_pattern_proof(
    m: &mut EMatchM<'_>,
    mvar_id: MVarId,
    eq_proof: Expr,
    origin: &Origin,
) -> Res<bool> {
    if crate::meta::arena::checked_assign(meta_m(m), mvar_id.clone(), eq_proof.clone())? {
        return Ok(true);
    }
    let o = origin_pp(origin);
    let mv = Expr::mvar(mvar_id);
    report(
        goal(m),
        m!(
            "invalid generalized pattern at `",
            o,
            "`\nfailed to assign ",
            mv,
            "\nwith",
            indent_expr(&eq_proof)
        ),
    )?;
    Ok(false)
}

/// `findOriginalGeneralizedPatternLhs lhs` (private).
fn find_original_generalized_pattern_lhs(
    m: &mut EMatchM<'_>,
    c: &Choice,
    lhs: Expr,
) -> Res<Option<Expr>> {
    if already_internalized(goal(m), &lhs)? {
        return Ok(Some(lhs));
    }
    for v in c.assignment().iter() {
        if lean_glue::instances::lean_expr_eqv(v.obj(), lhs.obj()) {
            return Ok(Some(v.clone()));
        }
    }
    let o = origin_pp(thm_of(m).origin());
    report(
        goal(m),
        m!(
            "invalid generalized pattern at `",
            o,
            "`\nwhen processing argument",
            indent_expr(&lhs)
        ),
    )?;
    Ok(None)
}

/// `processDelayed mvars i h` (private): a generalized pattern's equality proof.
fn process_delayed(m: &mut EMatchM<'_>, c: &Choice, mvars: &[Expr], i: usize) -> Res<bool> {
    let thm = thm_of(m);
    let mvar_id = mvar_id_of(&mvars[i]);
    let ty = crate::meta::tactic_util::exports::get_type(meta_m(m), mvar_id.clone())?;
    let ty = meta_m(m).instantiate_mvars(ty);
    let (h, a) = spine(&ty);
    let (lhs, rhs, heq) = if let Some([_, lhs, rhs]) = app_of(&h, &a, EQ.get(), 3) {
        (lhs.clone(), rhs.clone(), false)
    } else if let Some([_, lhs, _, rhs]) = app_of(&h, &a, HEQ.get(), 4) {
        (lhs.clone(), rhs.clone(), true)
    } else {
        let o = origin_pp(thm.origin());
        report(
            goal(m),
            m!(
                "invalid generalized pattern at `",
                o,
                "`\nequality type expected",
                indent_expr(&ty)
            ),
        )?;
        return Ok(false);
    };
    let Some(lhs) = find_original_generalized_pattern_lhs(m, c, lhs)? else {
        return Ok(false);
    };
    let Some(h) = mk_generalized_pattern_eq_proof(m, &lhs, rhs, thm.origin(), &ty, heq)? else {
        return Ok(false);
    };
    assign_generalized_pattern_proof(m, mvar_id, h, thm.origin())
}

/// `withoutReportingMVarIssues x` from `GoalM`: `reportMVarIssue := false` in the grind context.
fn without_reporting_mvar_issues<R>(g: &mut GoalM<'_>, x: impl FnOnce(&mut GoalM<'_>) -> R) -> R {
    use lean_types::lean::meta::tactic::grind::types::ContextApi as GrindContextApi;
    let ctx = crate::grind::handles::grind_ctx(g)
        .clone()
        .with_report_m_var_issue(false);
    let mut g2 = g.map_inner(|grind| grind.map_inner(|gctx| gctx.rebind(&ctx)));
    x(&mut g2)
}

/// `processUnassigned mvars i v h` (private): `v` for the theorem's `i`-th argument (cast along
/// a proof that the types agree when they differ; left unassigned when it is a proof).
fn process_unassigned(
    m: &mut EMatchM<'_>,
    c: &mut Choice,
    mvars: &[Expr],
    i: usize,
    v: Expr,
) -> Res<bool> {
    let thm = thm_of(m);
    let num_params = thm.num_params().to_u64().unwrap_or(0) as usize;
    let bidx = Nat::from_u64(num_params.saturating_sub(i).saturating_sub(1) as u64);
    let mvar_id = mvar_id_of(&mvars[i]);
    let mvar_type = crate::meta::tactic_util::exports::get_type(meta_m(m), mvar_id.clone())?;
    let v_type = infer_type(meta_m(m), v.clone())?;
    let unassign_or_fail = |m: &mut EMatchM<'_>, c: &mut Choice| -> Res<bool> {
        if crate::grind::meta_calls::is_prop(meta_m(m), v_type.clone())? {
            *c = crate::grind::e_match::unassign(c.clone(), &bidx);
            Ok(true)
        } else {
            let msg2 = crate::meta::check::exports::mk_has_type_but_is_expected_msg(
                meta_m(m),
                v_type.clone(),
                mvar_type.clone(),
                LOption::none(),
                &LArray::new(),
            )?;
            let o = origin_pp(thm.origin());
            let mv = mvars[i].clone();
            report(
                goal(m),
                m!(
                    "type error constructing proof for ",
                    o,
                    "\nwhen assigning metavariable ",
                    mv,
                    " with ",
                    indent_expr(&v),
                    "\n",
                    msg2
                ),
            )?;
            Ok(false)
        }
    };
    if is_def_eq_d(meta_m(m), mvar_type.clone(), v_type.clone())? {
        if !crate::meta::arena::checked_assign(meta_m(m), mvar_id.clone(), v.clone())? {
            return unassign_or_fail(m, c);
        }
        return Ok(true);
    }
    let (vt, mt) = (v_type.clone(), mvar_type.clone());
    let heq = without_reporting_mvar_issues(goal(m), |g| {
        crate::grind::prove_eq::prove_eq_q(g, vt, mt, true)
    })?;
    if let Some(heq) = heq.get().cloned() {
        let eq = crate::grind::meta_calls::mk_eq(meta_m(m), v_type.clone(), mvar_type.clone())?;
        let heq = Expr::app(
            Expr::app(Expr::r#const(NESTED_PROOF.get().clone(), List::nil()), eq),
            heq,
        );
        let v2 = crate::meta::app_builder::exports::mk_app_m(
            meta_m(m),
            CAST.get().clone(),
            LArray::from_vec(vec![heq, v.clone()]),
        )?;
        if !crate::meta::arena::checked_assign(meta_m(m), mvar_id, v2)? {
            return unassign_or_fail(m, c);
        }
        Ok(true)
    } else {
        unassign_or_fail(m, c)
    }
}

/// `applyAssignment mvars` (private): the match's assignment applied to the theorem's
/// arguments.
fn apply_assignment(m: &mut EMatchM<'_>, c: &mut Choice, mvars: &[Expr]) -> Res<bool> {
    let num_params = thm_of(m).num_params().to_u64().unwrap_or(0) as usize;
    for i in 0..mvars.len() {
        let bidx = num_params.wrapping_sub(i).wrapping_sub(1);
        let v = match c.assignment().get(bidx) {
            Some(v) => v.clone(),
            None => {
                let none = lean_types::init::prelude::Inhabited::mk(Obj::boxed(0));
                let _ = slean_init::core_data::init::prelude::panic(
                    &none,
                    lean_obj::LString::new("Error: index out of bounds"),
                );
                crate::data::vocab::expr_consts::inst_inhabited_expr()
            }
        };
        if v.ptr_eq(&crate::grind::e_match::delayed_eq_proof()) {
            if !process_delayed(m, c, mvars, i)? {
                return Ok(false);
            }
        } else if !v.ptr_eq(&crate::grind::e_match::unassigned()) {
            if !process_unassigned(m, c, mvars, i, v)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// `getLHS args lhs` (private).
fn get_lhs(m: &mut MetaM<'_>, args: &[Expr], lhs: &Nat) -> Res<Expr> {
    let n = args.len();
    let k = lhs.to_u64().map_or(usize::MAX, |v| v as usize);
    if k >= n {
        return crate::meta::synth_instance::throw_error(
            m,
            m!("`grind` internal error, invalid variable in `grind_pattern` constraint"),
        );
    }
    Ok(m.instantiate_mvars(args[n - k - 1].clone()))
}

/// `checkDefEq expectedResult levelParams us args lhs rhs` (private).
fn check_def_eq(
    g: &mut GoalM<'_>,
    expected: bool,
    level_params: &List<Name>,
    us: &List<Level>,
    args: &[Expr],
    lhs: &Nat,
    rhs: &CnstrRHS,
) -> Res<bool> {
    let lhs = get_lhs(meta(g), args, lhs)?;
    let rhs_expr =
        slean_leanobj::instantiate::instantiate_rev(rhs.expr(), &LArray::from_vec(args.to_vec()));
    let rhs_expr = crate::meta::level_params::exports::instantiate_level_params(
        &rhs_expr,
        level_params.clone(),
        us.clone(),
    );
    crate::grind::handles::with_new_mctx_depth(g, false, |g| {
        let mut lv = Vec::new();
        for _ in rhs.level_names().iter() {
            lv.push(crate::meta::meta_basic::exports::mk_fresh_level_mvar(
                meta(g),
            )?);
        }
        let rhs_expr = crate::meta::level_params::exports::instantiate_level_params_array(
            &rhs_expr,
            rhs.level_names().clone(),
            LArray::from_vec(lv),
        );
        let r = crate::meta::meta_telescope::exports::lambda_meta_telescope(
            meta(g),
            &rhs_expr,
            &LOption::some(rhs.num_m_vars().clone()),
        )?;
        let body = r.snd().snd().clone();
        let d = crate::meta::basic_misc::exports::is_def_eq_guarded(meta(g), lhs.clone(), body)?;
        Ok(d == expected)
    })
}

/// `checkSize e threshold`: whether `e` has fewer than `threshold` nodes (explicit non-proof
/// arguments only).
pub fn check_size(m: &mut MetaM<'_>, e: &Expr, threshold: &Nat) -> Res<bool> {
    let t = threshold.to_u64().unwrap_or(u64::MAX);
    fn go(m: &mut MetaM<'_>, e: &Expr, t: u64, n: &mut u64) -> Res<bool> {
        if *n >= t {
            return Ok(false);
        }
        *n += 1;
        match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } => Ok(go(m, binder_type, t, n)? && go(m, body, t, n)?),
            ExprView::Lam { body, .. } => go(m, body, t, n),
            ExprView::LetE { value, body, .. } => Ok(go(m, value, t, n)? && go(m, body, t, n)?),
            ExprView::Mdata { expr, .. } => go(m, expr, t, n),
            ExprView::Proj { r#struct, .. } => go(m, r#struct, t, n),
            ExprView::App { .. } => {
                let mut f = e;
                let mut args = Vec::new();
                while let ExprView::App { r#fn, arg } = f.view() {
                    args.push(arg.clone());
                    f = r#fn;
                }
                args.reverse();
                let f = f.clone();
                if f.loose_bvar_range() > 0 {
                    if !go(m, &f, t, n)? {
                        return Ok(false);
                    }
                    for a in args.iter() {
                        if !go(m, a, t, n)? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                let info =
                    crate::meta::fun_info::exports::get_fun_info_ported(m, f, LOption::none())?;
                let pinfos: Vec<_> = info.param_info().iter().cloned().collect();
                for (i, a) in args.iter().enumerate() {
                    if let Some(p) = pinfos.get(i) {
                        if matches!(p.binder_info(), BinderInfo::Default) && !p.is_prop() {
                            if !go(m, a, t, n)? {
                                return Ok(false);
                            }
                        }
                    } else if !go(m, a, t, n)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(true),
        }
    }
    let mut n = 0u64;
    go(m, e, t, &mut n)
}

/// `isValue e strict` (private).
pub fn is_value(m: &mut MetaM<'_>, e: &Expr, strict: bool) -> Res<bool> {
    let (h, a) = spine(e);
    if let Some([_, _, x]) = app_of(&h, &a, NEG_NEG.get(), 3) {
        let x = x.clone();
        return is_value(m, &x, strict);
    }
    if let Some([_, n, _]) = app_of(&h, &a, OF_NAT_OF_NAT.get(), 3) {
        let n = n.clone();
        return crate::meta::lit_values::is_nat_value(m, &n);
    }
    if let Some([_, _, _, _, x, y]) = app_of(&h, &a, HDIV_HDIV.get(), 6) {
        let (x, y) = (x.clone(), y.clone());
        return Ok(is_value(m, &x, strict)? && is_value(m, &y, strict)?);
    }
    if matches!(e.view(), ExprView::Lam { .. }) && !strict {
        return Ok(true);
    }
    if crate::meta::lit_values::exports::is_lit_value(m, e.clone())? {
        return Ok(true);
    }
    let Some(r) = crate::meta::dec_level::exports::constructor_app_prime_q(m, e.clone())?
        .get()
        .cloned()
    else {
        return Ok(false);
    };
    let (ctor, args) = (r.fst().clone(), r.snd().clone());
    let np = ctor.num_params().to_u64().unwrap_or(0) as usize;
    for i in np..args.len() {
        let x = args.get(i).cloned().unwrap();
        if !is_value(m, &x, strict)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `checkConstraints thm generation proof args` (private): the theorem's `grind_pattern` constraints.
pub fn check_constraints(
    g: &mut GoalM<'_>,
    thm: &EMatchTheorem,
    generation: &Nat,
    proof: &Expr,
    args: &[Expr],
) -> Res<bool> {
    if thm.cnstrs().is_nil() {
        return Ok(true);
    }
    let ExprView::Const { decl_name, us } = proof.view() else {
        return Ok(true);
    };
    let (decl_name, us) = (decl_name.clone(), us.clone());
    let info = crate::core::rt::monad_env::get_const_info(
        crate::grind::handles::meta(g),
        decl_name.clone(),
    )?;
    let lps = crate::data::vocab::declaration::level_params(&info);
    for cnstr in thm.cnstrs().iter() {
        let ok = match cnstr.view() {
            EMatchTheoremConstraintView::NotDefEq { lhs, rhs } => {
                check_def_eq(g, false, &lps, &us, args, lhs, rhs)?
            }
            EMatchTheoremConstraintView::DefEq { lhs, rhs } => {
                check_def_eq(g, true, &lps, &us, args, lhs, rhs)?
            }
            EMatchTheoremConstraintView::DepthLt { lhs, n } => {
                let l = get_lhs(meta(g), args, lhs)?;
                Nat::from_u64(l.approx_depth() as u64) < *n
            }
            EMatchTheoremConstraintView::IsGround { bvar_idx } => {
                let l = get_lhs(meta(g), args, bvar_idx)?;
                !l.has_fvar() && !(l.has_expr_mvar() || l.has_level_mvar())
            }
            EMatchTheoremConstraintView::IsValue { bvar_idx, strict } => {
                let l = get_lhs(meta(g), args, bvar_idx)?;
                is_value(meta(g), &l, strict)?
            }
            EMatchTheoremConstraintView::NotValue { bvar_idx, strict } => {
                let l = get_lhs(meta(g), args, bvar_idx)?;
                !is_value(meta(g), &l, strict)?
            }
            EMatchTheoremConstraintView::SizeLt { lhs, n } => {
                let l = get_lhs(meta(g), args, lhs)?;
                check_size(meta(g), &l, n)?
            }
            EMatchTheoremConstraintView::GenLt { n } => generation < n,
            EMatchTheoremConstraintView::MaxInsts { n } => {
                let k = crate::grind::types_misc2::entry_get_ematch_theorem_num_instances(
                    grind(g),
                    thm,
                )?;
                k.add(&Nat::small(1)) < *n
            }
            _ => true,
        };
        if !ok {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `collectGuards thm proof args` (private): the theorem's `check`/`guard` constraints
/// instantiated.
pub fn collect_guards(
    g: &mut GoalM<'_>,
    thm: &EMatchTheorem,
    proof: &Expr,
    args: &[Expr],
) -> Res<List<TheoremGuard>> {
    if thm.cnstrs().is_nil() {
        return Ok(List::nil());
    }
    let ExprView::Const { decl_name, us } = proof.view() else {
        return Ok(List::nil());
    };
    let (decl_name, us) = (decl_name.clone(), us.clone());
    let any = thm.cnstrs().iter().any(|c| {
        matches!(
            c.view(),
            EMatchTheoremConstraintView::Check { .. } | EMatchTheoremConstraintView::Guard { .. }
        )
    });
    if !any {
        return Ok(List::nil());
    }
    let info = crate::core::rt::monad_env::get_const_info(
        crate::grind::handles::meta(g),
        decl_name.clone(),
    )?;
    let lps = crate::data::vocab::declaration::level_params(&info);
    let subst = LArray::from_vec(args.to_vec());
    let mut result = Vec::new();
    for cnstr in thm.cnstrs().iter() {
        let (e, check) = match cnstr.view() {
            EMatchTheoremConstraintView::Check { e } => (e.clone(), true),
            EMatchTheoremConstraintView::Guard { e } => (e.clone(), false),
            _ => continue,
        };
        let e = slean_leanobj::instantiate::instantiate_rev(&e, &subst);
        let e = crate::meta::level_params::exports::instantiate_level_params(
            &e,
            lps.clone(),
            us.clone(),
        );
        let e = meta(g).instantiate_mvars(e);
        if e.has_expr_mvar() || e.has_level_mvar() {
            let o = origin_pp(thm.origin());
            crate::grind::handles::report_issue(
                g,
                m!(
                    "guard for `",
                    o,
                    "` was skipped because it contains metavariables after theorem instantiation",
                    indent_expr(&e)
                ),
            )?;
            continue;
        }
        result.push(TheoremGuard::mk(e, check));
    }
    Ok(List::from_vec(result))
}

/// `withFreshNGen x` (private): the name generator `_uniq.grind.ematch` from 1 while `x` runs.
fn with_fresh_ngen<R>(m: &mut EMatchM<'_>, x: impl FnOnce(&mut EMatchM<'_>) -> Res<R>) -> Res<R> {
    use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi};
    use lean_types::lean::core_m::StateApi;
    let saved = crate::grind::handles::core(goal(m)).with_state(|s| s.ngen().clone());
    let fresh = NameGenerator::mk(UNIQ_GRIND_EMATCH.get().clone(), Nat::small(1));
    crate::grind::handles::core(goal(m))
        .state()
        .update(|s| s.with_ngen(fresh));
    let r = x(m);
    crate::grind::handles::core(goal(m))
        .state()
        .update(|s| s.with_ngen(saved));
    r
}

/// `instantiateTheorem c` (private): the theorem's instance for a complete match.
pub fn instantiate_theorem(m: &mut EMatchM<'_>, c: Choice) -> Res<()> {
    // `withDefault do withNewMCtxDepth do withFreshNGen do …`
    let ctx2 = meta_m(m).with_transparency(
        lean_types::init::meta_types::TransparencyMode::Default,
        |mm| Ok(mm.ctx().clone()),
    )?;
    let mut m2 = m.map_inner(|st| {
        st.map_inner(|g| {
            g.map_inner(|grind| {
                grind.map_inner(|gc| gc.map_inner(|s| s.map_inner(|mm| mm.rebind(&ctx2))))
            })
        })
    });
    let m = &mut m2;
    let (saved_mctx, saved_postponed) =
        meta_m(m).with_state(|s| (s.mctx().clone(), s.postponed().clone()));
    meta_m(m).state().update(|s| {
        let mc = s.mctx().clone();
        s.with_mctx(crate::data::vocab::metavar_context::inc_depth(mc, false))
            .with_postponed(crate::core::rt::imports::persistent_array_empty())
    });
    let r = with_fresh_ngen(m, |m| instantiate_theorem_core(m, c));
    meta_m(m)
        .state()
        .update(|s| s.with_mctx(saved_mctx).with_postponed(saved_postponed));
    r
}

fn instantiate_theorem_core(m: &mut EMatchM<'_>, c: Choice) -> Res<()> {
    let thm = thm_of(m);
    if !crate::grind::types_ematch::mark_theorem_instance(
        goal(m),
        thm.proof().clone(),
        c.assignment().clone(),
    )? {
        return Ok(());
    }
    {
        let (o, a) = (origin_pp(thm.origin()), c.assignment().clone());
        trace_goal(goal(m), CLS_INSTANCE_ASSIGNMENT.get(), |_| {
            let msgs = crate::grind::e_match::assignment_to_message_data(&a);
            Ok(m!(
                o.clone(),
                ": ",
                crate::core::rt::message::of_list(List::from_vec(msgs))
            ))
        })?;
    }
    let proof =
        crate::grind::emt_misc::ematch_theorem_get_proof_with_fresh_mvar_levels(meta_m(m), &thm)?;
    let num_params = thm.num_params().clone();
    if Nat::from_u64(c.assignment().len() as u64) != num_params {
        return panic_m(
            "PANIC at _private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.instantiateTheorem Lean.Meta.Tactic.Grind.EMatch:846:2: assertion violation: c.assignment.size == numParams\n  ",
        );
    }
    let ty = infer_type(meta_m(m), proof.clone())?;
    let r = crate::meta::meta_telescope::exports::forall_meta_bounded_telescope(
        meta_m(m),
        ty,
        num_params.clone(),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
    )?;
    let mvars: Vec<Expr> = r.fst().iter().cloned().collect();
    let bis: Vec<BinderInfo> = r.snd().fst().iter().map(|b| b.get()).collect();
    if Nat::from_u64(mvars.len() as u64) != num_params {
        let o = origin_pp(thm.origin());
        report(goal(m), m!("unexpected number of parameters at ", o))?;
        return Ok(());
    }
    let mut c = c;
    if !apply_assignment(m, &mut c, &mvars)? {
        return Ok(());
    }
    if !synthesize_insts(m, &mvars, &bis)? {
        return Ok(());
    }
    if !check_constraints(goal(m), &thm, c.r#gen(), &proof, &mvars)? {
        return Ok(());
    }
    let guards = collect_guards(goal(m), &thm, &proof, &mvars)?;
    let proof_app = mvars
        .iter()
        .fold(proof.clone(), |acc, x| Expr::app(acc, x.clone()));
    let all_assigned = mvars.iter().all(|x| is_assigned(meta_m(m), &mvar_id_of(x)));
    let sources = c.sources().clone();
    if all_assigned {
        crate::grind::e_match_add::add_new_instance(
            m,
            thm,
            proof_app,
            c.r#gen(),
            guards,
            &sources,
        )?;
        return Ok(());
    }
    let pending: Vec<Expr> = mvars
        .iter()
        .filter(|x| !is_assigned(meta_m(m), &mvar_id_of(x)))
        .cloned()
        .collect();
    for x in pending.iter() {
        if !crate::grind::meta_calls::is_proof(meta_m(m), x.clone())? {
            let t = infer_type(meta_m(m), x.clone())?;
            let o = origin_pp(thm.origin());
            report(
                goal(m),
                m!(
                    "failed to instantiate ",
                    o,
                    ", failed to instantiate non propositional argument with type",
                    indent_expr(&t)
                ),
            )?;
            break;
        }
    }
    let body = meta_m(m).instantiate_mvars(proof_app);
    let proof = crate::meta::binding::exports::mk_lambda_fvars(
        meta_m(m),
        &LArray::from_vec(pending),
        body,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::from_repr(0),
    )?;
    crate::grind::e_match_add::add_new_instance(m, thm, proof, c.r#gen(), guards, &sources)?;
    Ok(())
}

// C entry signatures (owned arguments where the compiled code passes them owned).

<<<<<<< branch
/// `checkSize`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.EMatch.checkSize", boxed)]
pub fn entry_check_size(m: &mut MetaM<'_>, e: Expr, threshold: &Nat) -> Res<bool> {
    check_size(m, &e, threshold)
}

/// `isValue`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.isValue",
    boxed
)]
pub fn entry_is_value(m: &mut MetaM<'_>, e: Expr, strict: bool) -> Res<bool> {
    is_value(m, &e, strict)
}

/// `checkConstraints`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.checkConstraints",
    boxed
)]
pub fn entry_check_constraints(
    g: &mut GoalM<'_>,
    thm: EMatchTheorem,
    generation: &Nat,
    proof: Expr,
    args: &LArray<Expr>,
) -> Res<bool> {
    let args: Vec<Expr> = args.iter().cloned().collect();
    check_constraints(g, &thm, generation, &proof, &args)
}

/// `collectGuards`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.collectGuards",
    boxed
)]
pub fn entry_collect_guards(
    g: &mut GoalM<'_>,
    thm: EMatchTheorem,
    proof: Expr,
    args: &LArray<Expr>,
) -> Res<List<TheoremGuard>> {
    let args: Vec<Expr> = args.iter().cloned().collect();
    collect_guards(g, &thm, &proof, &args)
}

#[allow(dead_code)]
fn _unused(_: Context, _: EMatchTheoremConstraint) {}

||||||| base
/// `checkSize`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.EMatch.checkSize", boxed)]
pub fn entry_check_size(m: &mut MetaM<'_>, e: Expr, threshold: &Nat) -> Res<bool> {
    check_size(m, &e, threshold)
}

/// `isValue`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.isValue",
    boxed
)]
pub fn entry_is_value(m: &mut MetaM<'_>, e: Expr, strict: bool) -> Res<bool> {
    // v4.37's change is gated in `is_value` (`if_else_ge_4_37!`).
    is_value(m, &e, strict)
}

/// `checkConstraints`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.checkConstraints",
    boxed
)]
pub fn entry_check_constraints(
    g: &mut GoalM<'_>,
    thm: EMatchTheorem,
    generation: &Nat,
    proof: Expr,
    args: &LArray<Expr>,
) -> Res<bool> {
    let args: Vec<Expr> = args.iter().cloned().collect();
    check_constraints(g, &thm, generation, &proof, &args)
}

/// `collectGuards`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.collectGuards",
    boxed
)]
pub fn entry_collect_guards(
    g: &mut GoalM<'_>,
    thm: EMatchTheorem,
    proof: Expr,
    args: &LArray<Expr>,
) -> Res<List<TheoremGuard>> {
    let args: Vec<Expr> = args.iter().cloned().collect();
    collect_guards(g, &thm, &proof, &args)
}

#[allow(dead_code)]
fn _unused(_: Context, _: EMatchTheoremConstraint) {}

=======
>>>>>>> main
/// `collectConstsWithLevelMVars e` (private): the constants of `e` with universe metavariables,
/// as `Expr.forEach` meets them (pre-order, function before argument, binder type before body)
/// collected in a `Std.HashSet`, then its array. Subterms met again are skipped (Lean's cache is
/// structural; skipping by address only revisits subterms whose constants are already in).
pub fn collect_consts_with_level_mvars(
    _m: &mut lean_types::monad::CoreM<'_>,
    e: Expr,
) -> Res<LArray<Expr>> {
    use lean_types::lean::expr::ExprView;
    use slean_rt::containers::hash_set::HashSetExt;
    if !e.has_level_mvar() {
        return Ok(LArray::new());
    }
    let mut set =
        <lean_types::lean_std::data::hash_set::basic::HashSet<Expr> as HashSetExt<Expr>>::empty();
    let mut seen: rustc_hash::FxHashSet<usize> = rustc_hash::FxHashSet::default();
    let mut stack: Vec<Expr> = vec![e];
    while let Some(e) = stack.pop() {
        if !e.has_level_mvar() || !seen.insert(e.obj().addr()) {
            continue;
        }
        let is_const = matches!(e.view(), ExprView::Const { .. });
        if is_const && e.has_level_mvar() {
            set = set.insert(e.clone());
        }
        // Children pushed in reverse so they pop in Lean's order.
        match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                stack.push(body.clone());
                stack.push(binder_type.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                stack.push(body.clone());
                stack.push(value.clone());
                stack.push(r#type.clone());
            }
            ExprView::App { r#fn, arg } => {
                stack.push(arg.clone());
                stack.push(r#fn.clone());
            }
            ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
                stack.push(expr.clone());
            }
            _ => {}
        }
    }
    let out: Vec<Expr> = set.fold(Vec::new(), |mut v, k| {
        v.push(k.clone());
        v
    });
    Ok(LArray::from_vec(out))
}
