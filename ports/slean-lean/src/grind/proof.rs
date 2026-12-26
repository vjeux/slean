//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Proof.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): the proof of `a = b` (or `a ≍ b`) for two terms of one equivalence
//! class, read off the E-graph's proof forest, with the congruence proofs its placeholder edges
//! stand for.
//!
//! Safe code over lean-types handles and slean-meta's `MetaOps`;
//! entries from export!.

use crate::core::rt::message::indent_expr;
use crate::grind::handles::{
    Res, core, get_enode, grind, meta, panic_goal, throw_error, with_inc_rec_depth,
};
use crate::grind::meta_calls::infer_type;
use crate::grind::types_misc::mk_hcongr_with_arity;
use crate::m;
use crate::meta::app_builder as build;
use crate::meta::basic::{MetaOps, TransparencyMode};
use crate::meta::fun_info::get_fun_info;
use crate::meta::infer_type::get_level;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::congr_theorems::{CongrArgKind, CongrTheorem};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{BoxedApi, List, Option as LOption};
use slean_meta_arena::grind::NodeId;
use slean_meta_arena::grind::egraph::node_flag;

names! {
    EQ = "Eq";
    NESTED_PROOF = "Lean.Grind.nestedProof";
    NESTED_DECIDABLE = "Lean.Grind.nestedDecidable";
    NESTED_PROOF_CONGR = "Lean.Grind.nestedProof_congr";
    NESTED_DECIDABLE_CONGR = "Lean.Grind.nestedDecidable_congr";
    HEQ_CONGR = "Lean.Grind.heq_congr";
    EQ_CONGR = "Lean.Grind.eq_congr";
    HEQ_CONGR_SYMM = "Lean.Grind.heq_congr'";
    EQ_CONGR_SYMM = "Lean.Grind.eq_congr'";
    IMPLIES_CONGR = "implies_congr";
    X = "x";
}

const MODULE: &str = "Lean.Meta.Tactic.Grind.Proof";

fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

fn app_parts(e: &Expr) -> Option<(&Expr, &Expr)> {
    match e.view() {
        ExprView::App { r#fn, arg } => Some((r#fn, arg)),
        _ => None,
    }
}

fn app_fn_arg(e: &Expr) -> (Expr, Expr) {
    let (f, a) = app_parts(e).expect("an application");
    (f.clone(), a.clone())
}

/// `e.getAppFn` and `e.getAppNumArgs`.
fn app_fn_num_args(e: &Expr) -> (Expr, usize) {
    let mut n = 0;
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        n += 1;
        f = r#fn;
    }
    (f.clone(), n)
}

fn is_const_of(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// v4.37's Proof.lean has one more line from line 241 on (`mkCongrProofFunCC.go`'s comment): the
/// panic positions after it, one further down.
const DL: u32 = 0;

fn unreachable_at<T>(g: &mut GoalM<'_>, decl: &str, line: u32, col: u32) -> Res<T> {
    let report =
        format!("PANIC at {decl} {MODULE}:{line}:{col}: unreachable code has been reached");
    panic_goal(g, &report)
}

/// `isEqProof h` (private).
fn is_eq_proof(g: &mut GoalM<'_>, h: &Expr) -> Res<bool> {
    let t = infer_type(meta(g), h.clone())?;
    let t = meta(g).whnf_d(t)?;
    Ok(is_const_of(&app_fn_num_args(&t).0, EQ.get()))
}

/// `findCommonPrefix a b` (private).
fn find_common_prefix(a: &Expr, b: &Expr) -> Option<(Expr, usize)> {
    if a.ptr_eq(b) {
        return Some((a.clone(), 0));
    }
    match (app_parts(a), app_parts(b)) {
        (Some((fa, _)), Some((fb, _))) => find_common_prefix(fa, fb).map(|(f, n)| (f, n + 1)),
        _ => None,
    }
}

/// `flipProof h flipped heq` (private).
fn flip_proof(g: &mut GoalM<'_>, mut h: Expr, flipped: bool, heq: bool) -> Res<Expr> {
    if heq && is_eq_proof(g, &h)? {
        h = build::mk_heq_of_eq(meta(g), h)?;
    }
    match (flipped, heq) {
        (false, _) => Ok(h),
        (true, true) => build::mk_heq_symm(meta(g), h),
        (true, false) => build::mk_eq_symm(meta(g), h),
    }
}

/// `mkRefl a heq` (private).
fn mk_refl(g: &mut GoalM<'_>, a: &Expr, heq: bool) -> Res<Expr> {
    match heq {
        true => build::mk_heq_refl(meta(g), a.clone()),
        false => build::mk_eq_refl(meta(g), a.clone()),
    }
}

/// `mkTrans' h₁ h₂ heq` (private).
fn mk_trans_opt(g: &mut GoalM<'_>, h1: Option<Expr>, h2: Expr, heq: bool) -> Res<Expr> {
    match (h1, heq) {
        (None, _) => Ok(h2),
        (Some(h1), true) => build::mk_heq_trans(meta(g), h1, h2),
        (Some(h1), false) => build::mk_eq_trans(meta(g), h1, h2),
    }
}

/// `mkEqOfHEqIfNeeded h heq` (private).
fn mk_eq_of_heq_if_needed(g: &mut GoalM<'_>, h: Expr, heq: bool) -> Res<Expr> {
    match heq {
        true => Ok(h),
        false => build::mk_eq_of_heq(meta(g), h, false),
    }
}

/// `if heq then mkHEqOfEq h else return h`
fn mk_heq_of_eq_if(g: &mut GoalM<'_>, h: Expr, heq: bool) -> Res<Expr> {
    match heq {
        true => build::mk_heq_of_eq(meta(g), h),
        false => Ok(h),
    }
}

/// `getENode e`, which throws for a term that has no node.
fn no_enode<T>(g: &mut GoalM<'_>, terms: [&Expr; 2]) -> Res<T> {
    for e in terms {
        get_enode(g, e.clone())?;
    }
    unreachable!("one of them has no node")
}

/// `isCongrDefaultProofTarget lhs rhs f g numArgs` (private).
fn is_congr_default_proof_target(
    g: &mut GoalM<'_>,
    lhs: &Expr,
    rhs: &Expr,
    (f, gf): (&Expr, &Expr),
    num_args: usize,
) -> Res<bool> {
    if !f.ptr_eq(gf) {
        return Ok(false);
    }
    let info = get_fun_info(meta(g), f, None)?;
    let params = info.param_info();
    let (mut l, mut r, mut i) = (lhs, rhs, num_args);
    while let Some((lf, la)) = app_parts(l) {
        let (rf, ra) = app_parts(r).expect("as many arguments");
        i = i.saturating_sub(1);
        // (A parameter that others depend on can't be changed by `congrArg`, nor one that nothing is known of.)
        if !la.ptr_eq(ra) && params.get(i).is_none_or(|p| p.has_fwd_deps()) {
            return Ok(false);
        }
        (l, r) = (lf, rf);
    }
    Ok(true)
}

/// `mkNestedProofCongr`/`mkNestedDecidableCongr` (private), of `nestedProof p hp` and `nestedProof q hq`.
fn mk_nested_congr(g: &mut GoalM<'_>, lhs: &Expr, rhs: &Expr, heq: bool, thm: &Name) -> Res<Expr> {
    let parts = |e: &Expr| {
        let (f, h) = app_fn_arg(e);
        (app_fn_arg(&f).1, h)
    };
    let ((p, hp), (q, hq)) = (parts(lhs), parts(rhs));
    let hpq = mk_eq_proof_core(g, &p, &q, false)?;
    let h = apps(Expr::r#const(thm.clone(), List::nil()), [p, q, hpq, hp, hq]);
    mk_eq_of_heq_if_needed(g, h, heq)
}

/// The parts of `f@Eq α a b`.
fn eq_parts(e: &Expr) -> Option<(List<Level>, Expr, Expr, Expr)> {
    let (head, args) = spine(e);
    let [alpha, a, b] = app_of(&head, &args, EQ.get(), 3)? else {
        return None;
    };
    let ExprView::Const { us, .. } = head.view() else {
        return None;
    };
    Some((us.clone(), alpha.clone(), a.clone(), b.clone()))
}

/// `mkEqCongrProof lhs rhs`: `(a₁ = b₁) = (a₂ = b₂)` from `a₁ = a₂` and `b₁ = b₂`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkEqCongrProof", boxed)]
pub fn mk_eq_congr_proof(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr) -> Res<Expr> {
    mk_eq_congr_proof_core(g, &lhs, &rhs, false)
}

/// `mkEqCongrSymmProof lhs rhs`: `(a₁ = b₁) = (a₂ = b₂)` from `a₁ = b₂` and `b₁ = a₂`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkEqCongrSymmProof", boxed)]
pub fn mk_eq_congr_symm_proof(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr) -> Res<Expr> {
    mk_eq_congr_proof_core(g, &lhs, &rhs, true)
}

fn mk_eq_congr_proof_core(g: &mut GoalM<'_>, lhs: &Expr, rhs: &Expr, symm: bool) -> Res<Expr> {
    with_inc_rec_depth(g, |g| {
        let (decl, line1, line2) = match symm {
            true => ("Lean.Meta.Grind.mkEqCongrSymmProof", 153, 154),
            false => ("Lean.Meta.Grind.mkEqCongrProof", 143, 144),
        };
        let Some((us, a1t, a1, b1)) = eq_parts(lhs) else {
            return unreachable_at(g, decl, line1, 36);
        };
        let Some((_, a2t, a2, b2)) = eq_parts(rhs) else {
            return unreachable_at(g, decl, line2, 34);
        };
        let (x, y) = if symm { (&b2, &a2) } else { (&a2, &b2) };
        let ok = crate::grind::goal_types::is_eqv(g, &a1, x)?
            && crate::grind::goal_types::is_eqv(g, &b1, y)?;
        if !ok {
            let msg = if symm {
                "( __do_lift._@.Lean.Meta.Tactic.Grind.Proof.1529172837._hygCtx._hyg.980.0 ).hasSameRoot a₁ b₂ && ( __do_lift._@.Lean.Meta.Tactic.Grind.Proof.1529172837._hygCtx._hyg.980.1 ).hasSameRoot b₁ a₂\n    "
            } else {
                "( __do_lift._@.Lean.Meta.Tactic.Grind.Proof.1529172837._hygCtx._hyg.502.0 ).hasSameRoot a₁ a₂ && ( __do_lift._@.Lean.Meta.Tactic.Grind.Proof.1529172837._hygCtx._hyg.502.1 ).hasSameRoot b₁ b₂\n    "
            };
            let line = line2 + 1;
            let report = format!("PANIC at {decl} {MODULE}:{line}:4: assertion violation: {msg}");
            return panic_goal(g, &report);
        }
        let heq = !a1t.ptr_eq(&a2t);
        let h1 = mk_eq_proof_core(g, &a1, x, heq)?;
        let h2 = mk_eq_proof_core(g, &b1, y, heq)?;
        let thm = match (heq, symm) {
            (true, true) => HEQ_CONGR_SYMM.get(),
            (true, false) => HEQ_CONGR.get(),
            (false, true) => EQ_CONGR_SYMM.get(),
            (false, false) => EQ_CONGR.get(),
        };
        let types = [a1t, a2t].into_iter().take(1 + usize::from(heq));
        let args = types.chain([a1, b1, a2, b2, h1, h2]);
        Ok(apps(Expr::r#const(thm.clone(), us), args))
    })
}

/// `mkCongrDefaultProof lhs rhs heq` (private): `congr`, `congrFun` and `congrArg`.
fn mk_congr_default_proof(g: &mut GoalM<'_>, lhs: &Expr, rhs: &Expr, heq: bool) -> Res<Expr> {
    fn go(g: &mut GoalM<'_>, lhs: &Expr, rhs: &Expr) -> Res<Option<Expr>> {
        let Some((lf, a1)) = app_parts(lhs) else {
            return Ok(None);
        };
        let (rf, a2) = app_parts(rhs).expect("as many arguments");
        let of_f = go(g, lf, rf)?;
        let r = match (of_f, a1.ptr_eq(a2)) {
            (None, true) => return Ok(None),
            (Some(proof), true) => build::mk_congr_fun(meta(g), proof, a1.clone()),
            (Some(proof), false) => {
                let h = mk_eq_proof_core(g, a1, a2, false)?;
                build::mk_congr(meta(g), proof, h)
            }
            (None, false) => {
                let h = mk_eq_proof_core(g, a1, a2, false)?;
                build::mk_congr_arg(meta(g), lf.clone(), h)
            }
        };
        r.map(Some)
    }
    let r = go(g, lhs, rhs)?;
    let r = r.unwrap_or_else(|| crate::data::panic::option_expr(&LOption::none()));
    mk_heq_of_eq_if(g, r, heq)
}

/// `mkHCongrProofHelper thm lhs rhs i` (private).
fn mk_hcongr_proof_helper(
    g: &mut GoalM<'_>,
    thm: &CongrTheorem,
    lhs: &Expr,
    rhs: &Expr,
    i: usize,
) -> Res<Expr> {
    if i == 0 {
        return Ok(thm.proof().clone());
    }
    let i = i - 1;
    let (lf, a1) = app_fn_arg(lhs);
    let (rf, a2) = app_fn_arg(rhs);
    let proof = mk_hcongr_proof_helper(g, thm, &lf, &rf, i)?;
    let kind = thm.arg_kinds().get(i).map(|k| k.get());
    let h = mk_eq_proof_core(g, &a1, &a2, kind == Some(CongrArgKind::Heq))?;
    Ok(apps(proof, [a1, a2, h]))
}

/// `mkHCongrProof' f g numArgs lhs rhs heq` (private).
fn mk_hcongr_proof_prime(
    g: &mut GoalM<'_>,
    (f, gf): (&Expr, &Expr),
    num_args: usize,
    lhs: &Expr,
    rhs: &Expr,
    heq: bool,
) -> Res<Expr> {
    let thm = mk_hcongr_with_arity(grind(g), f.clone(), Nat::small(num_args))?;
    if thm.arg_kinds().len() != num_args {
        let report = format!(
            "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.mkHCongrProof' {MODULE}:198:4: assertion violation: thm.argKinds.size == numArgs\n    "
        );
        return panic_goal(g, &report);
    }
    let proof = mk_hcongr_proof_helper(g, &thm, lhs, rhs, num_args)?;
    if f.ptr_eq(gf) {
        return mk_eq_of_heq_if_needed(g, proof, heq);
    }
    let x_name = crate::env::core_m_ops::mk_fresh_user_name(core(g), X.get().clone())?;
    let f_ty = infer_type(meta(g), f.clone())?;
    let rhs_args =
        crate::data::vocab::expr_odb::entries::get_app_args_n(rhs.clone(), Nat::small(num_args));
    let motive = meta(g).with_local_decl(x_name, BinderInfo::Default, f_ty, |m, x| {
        let gx = apps(x.clone(), rhs_args.iter().cloned());
        let body = build::mk_heq(m, lhs.clone(), gx)?;
        crate::meta::binding::exports::mk_lambda_fvars(
            m,
            &LArray::from_vec(vec![x]),
            body,
            false,
            true,
            false,
            true,
            BinderInfo::Implicit,
        )
    })?;
    let f_eq = mk_eq_proof_core(g, f, gf, false)?;
    let proof = build::mk_eq_nd_rec(meta(g), motive, proof, f_eq)?;
    mk_eq_of_heq_if_needed(g, proof, heq)
}

/// `mkHCongrProof lhs rhs heq` (private).
fn mk_hcongr_proof(g: &mut GoalM<'_>, lhs: &Expr, rhs: &Expr, heq: bool) -> Res<Expr> {
    let (f, num_args) = app_fn_num_args(lhs);
    let (gf, rhs_args) = app_fn_num_args(rhs);
    if rhs_args != num_args {
        let report = format!(
            "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.mkHCongrProof {MODULE}:219:4: assertion violation: rhs.getAppNumArgs == numArgs\n    "
        );
        return panic_goal(g, &report);
    }
    let info = get_fun_info(meta(g), &f, None)?;
    if info.param_info().len() < num_args {
        let unsupported = |g: &mut GoalM<'_>| {
            throw_error(
                g,
                m!(
                    "`grind` currently cannot build congruence proofs for over-applied terms such as",
                    indent_expr(lhs),
                    "\nand",
                    indent_expr(rhs)
                ),
            )
        };
        let Some((f2, n2)) = find_common_prefix(lhs, rhs) else {
            return unsupported(g);
        };
        let thm = match mk_hcongr_with_arity(grind(g), f2, Nat::small(n2)) {
            Ok(thm) => thm,
            Err(ex)
                if crate::env::exception::is_interrupt(&ex)
                    || crate::env::core_m::is_runtime(ex.clone()) =>
            {
                return Err(ex);
            }
            Err(_) => return unsupported(g),
        };
        let proof = mk_hcongr_proof_helper(g, &thm, lhs, rhs, n2)?;
        return mk_eq_of_heq_if_needed(g, proof, heq);
    }
    mk_hcongr_proof_prime(g, (&f, &gf), num_args, lhs, rhs, heq)
}

/// `mkCongrProofFunCC lhs rhs heq` (private).
fn mk_congr_proof_fun_cc(g: &mut GoalM<'_>, lhs: &Expr, rhs: &Expr, heq: bool) -> Res<Expr> {
    const DECL: &str =
        "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkCongrProofFunCC.go";
    let (mut e1, mut e2, mut num_args) = (lhs, rhs, 0usize);
    loop {
        let Some((f, _)) = app_parts(e1) else {
            return unreachable_at(g, DECL, 236, 27);
        };
        let Some((gf, _)) = app_parts(e2) else {
            return unreachable_at(g, DECL, 237, 27);
        };
        num_args += 1;
        // From v4.37 `hasSameTypeI`: the same choices as `isCongruentCheck.go`, which accepted this
        // congruence.
        let same = f.ptr_eq(gf)
            || crate::grind::goal_types::has_same_type(meta(g), f.clone(), gf.clone())?;
        if same {
            return mk_hcongr_proof_prime(g, (f, gf), num_args, lhs, rhs, heq);
        }
        (e1, e2) = (f, gf);
    }
}

/// `mkCongrProof lhs rhs heq` (private).
fn mk_congr_proof(g: &mut GoalM<'_>, lhs: &Expr, rhs: &Expr, heq: bool) -> Res<Expr> {
    if let ExprView::ForallE {
        binder_type: p1,
        body: q1,
        ..
    } = lhs.view()
    {
        let ExprView::ForallE {
            binder_type: p2,
            body: q2,
            ..
        } = rhs.view()
        else {
            return unreachable_at(
                g,
                "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkCongrProof",
                250 + DL,
                38,
            );
        };
        let mut level =
            |ty| meta(g).with_transparency(TransparencyMode::Default, |m| get_level(m, ty));
        let us = List::from_vec(vec![level(p1)?, level(q1)?]);
        let hp = mk_eq_proof_core(g, p1, p2, false)?;
        let hq = mk_eq_proof_core(g, q1, q2, false)?;
        let [p1, p2, q1, q2] = [p1, p2, q1, q2].map(Expr::clone);
        let c = Expr::r#const(IMPLIES_CONGR.get().clone(), us);
        return Ok(apps(c, [p1, p2, q1, q2, hp, hq]));
    }
    if crate::grind::goal_types::use_fun_cc(g, lhs)? {
        return mk_congr_proof_fun_cc(g, lhs, rhs, heq);
    }
    let (f, num_args) = app_fn_num_args(lhs);
    let (gf, rhs_args) = app_fn_num_args(rhs);
    if rhs_args != num_args {
        let line = 260 + DL;
        let report = format!(
            "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.mkCongrProof {MODULE}:{line}:6: assertion violation: rhs.getAppNumArgs == numArgs\n      "
        );
        return panic_goal(g, &report);
    }
    let both = |n, c: &Name| num_args == n && is_const_of(&f, c) && is_const_of(&gf, c);
    if both(2, NESTED_PROOF.get()) {
        mk_nested_congr(g, lhs, rhs, heq, NESTED_PROOF_CONGR.get())
    } else if both(2, NESTED_DECIDABLE.get()) {
        mk_nested_congr(g, lhs, rhs, heq, NESTED_DECIDABLE_CONGR.get())
    } else if both(3, EQ.get()) {
        let r = mk_eq_congr_proof_core(g, lhs, rhs, false)?;
        mk_heq_of_eq_if(g, r, heq)
    } else if is_congr_default_proof_target(g, lhs, rhs, (&f, &gf), num_args)? {
        mk_congr_default_proof(g, lhs, rhs, heq)
    } else {
        mk_hcongr_proof(g, lhs, rhs, heq)
    }
}

/// `realizeEqProof lhs rhs h flipped heq` (private): a placeholder edge's congruence proof, or
/// the stored proof oriented.
fn realize_eq_proof(
    g: &mut GoalM<'_>,
    lhs: &Expr,
    rhs: &Expr,
    h: Expr,
    flipped: bool,
    heq: bool,
) -> Res<Expr> {
    use crate::grind::types_misc::{congr_placeholder_proof, eq_congr_symm_placeholder_proof};
    let eqv = |a: &Expr, b: &Expr| lean_glue::instances::lean_expr_eqv(a.obj(), b.obj());
    if eqv(&h, &congr_placeholder_proof()) {
        mk_congr_proof(g, lhs, rhs, heq)
    } else if eqv(&h, &eq_congr_symm_placeholder_proof()) {
        let r = mk_eq_congr_proof_core(g, lhs, rhs, true)?;
        mk_heq_of_eq_if(g, r, heq)
    } else {
        flip_proof(g, h, flipped, heq)
    }
}

/// The next term on `e`'s path to the root, the proof of the edge to it, and whether that is flipped. `decl` and `lines`: who asks
/// and where it expects the two (private).
fn proof_edge(g: &mut GoalM<'_>, e: &Expr, decl: &str, lines: [u32; 2]) -> Res<(Expr, Expr, bool)> {
    let Some((target, proof, flipped)) = crate::grind::egraph_store::proof_step(g, e) else {
        return no_enode(g, [e, e]);
    };
    let Some(target) = target else {
        return unreachable_at(g, decl, lines[0] + DL, 35);
    };
    let Some(proof) = proof else {
        return unreachable_at(g, decl, lines[1] + DL, 29);
    };
    Ok((target, proof, flipped))
}

/// `mkProofTo lhs common acc heq` (private): `acc : lhs₀ = lhs` extended to `lhs₀ = common`.
fn mk_proof_to(g: &mut GoalM<'_>, lhs: &Expr, common: &Expr, heq: bool) -> Res<Option<Expr>> {
    const DECL: &str = "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkProofTo";
    let (mut lhs, mut acc) = (lhs.clone(), None);
    while !lhs.ptr_eq(common) {
        let (target, h, flipped) = proof_edge(g, &lhs, DECL, [287, 288])?;
        let h = realize_eq_proof(g, &lhs, &target, h, flipped, heq)?;
        acc = Some(mk_trans_opt(g, acc, h, heq)?);
        lhs = target;
    }
    Ok(acc)
}

/// `mkProofFrom rhs common lhsEqCommon? heq` (private): `lhs = common` extended to `lhs = rhs`.
fn mk_proof_from(
    g: &mut GoalM<'_>,
    rhs: &Expr,
    common: &Expr,
    lhs_eq_common: Option<Expr>,
    heq: bool,
) -> Res<Option<Expr>> {
    const DECL: &str = "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkProofFrom";
    // (Lean's calls itself for the rest of the path before it adds an edge: the edges' proofs come first.)
    let (mut rhs, mut edges) = (rhs.clone(), Vec::new());
    while !rhs.ptr_eq(common) {
        let (target, h, flipped) = proof_edge(g, &rhs, DECL, [299, 300])?;
        edges.push(realize_eq_proof(g, &target, &rhs, h, !flipped, heq)?);
        rhs = target;
    }
    let mut acc = lhs_eq_common;
    for h in edges.into_iter().rev() {
        acc = Some(mk_trans_opt(g, acc, h, heq)?);
    }
    Ok(acc)
}

/// `mkEqProofCore lhs rhs heq` (private): `lhs = rhs` (`lhs ≍ rhs` when `heq`).
fn mk_eq_proof_core(g: &mut GoalM<'_>, lhs: &Expr, rhs: &Expr, heq: bool) -> Res<Expr> {
    if lhs.ptr_eq(rhs) {
        return mk_refl(g, lhs, heq);
    }
    let info = crate::grind::egraph_store::with_goal_egraph_ref(g, |eg| {
        let l = eg.core.find(lhs.as_obj().addr())?;
        let r = eg.core.find(rhs.as_obj().addr())?;
        let root = eg.core.root_of(l);
        let common = (root == eg.core.root_of(r)).then(|| eg.core.common(l, r));
        let term = |id: NodeId| eg.exprs[id.0 as usize].clone();
        let heq_proofs = eg.core.node(root).has_flag(node_flag::HEQ_PROOFS);
        Some((heq_proofs, common.map(|c| c.map(term))))
    });
    let Some((heq_proofs, common)) = info else {
        return no_enode(g, [lhs, rhs]);
    };
    let Some(common) = common else {
        let line = 318 + DL;
        let report = format!(
            "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.mkEqProofCore {MODULE}:{line}:4: assertion violation: isSameExpr n₁.root n₂.root\n    "
        );
        return panic_goal(g, &report);
    };
    let Some(common) = common else {
        const DECL: &str = "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.findCommon";
        return unreachable_at(g, DECL, 87, 35);
    };
    let lhs_eq_common = mk_proof_to(g, lhs, &common, heq_proofs)?;
    let Some(lhs_eq_rhs) = mk_proof_from(g, rhs, &common, lhs_eq_common, heq_proofs)? else {
        return unreachable_at(
            g,
            "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkEqProofCore",
            321 + DL,
            72,
        );
    };
    match (heq, heq_proofs) {
        (true, false) => build::mk_heq_of_eq(meta(g), lhs_eq_rhs),
        (false, true) => build::mk_eq_of_heq(meta(g), lhs_eq_rhs, false),
        _ => Ok(lhs_eq_rhs),
    }
}

/// `mkEqProof a b` (`mkEqProofImpl`, exported as `lean_grind_mk_eq_proof`).
#[lean_obj::lean_export("Lean.Meta.Grind.mkEqProofImpl", symbol = "lean_grind_mk_eq_proof", owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], boxed)]
pub fn mk_eq_proof(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<Expr> {
    if !crate::grind::goal_types::has_same_type(meta(g), a.clone(), b.clone())? {
        let ta = infer_type(meta(g), a.clone())?;
        let tb = infer_type(meta(g), b.clone())?;
        return throw_error(
            g,
            m!(
                "internal `grind` error, `mkEqProof` invoked with terms of different types",
                indent_expr(&a),
                "\nhas type",
                indent_expr(&ta),
                "\nbut",
                indent_expr(&b),
                "\nhas type",
                indent_expr(&tb)
            ),
        );
    }
    mk_eq_proof_core(g, &a, &b, false)
}

/// `mkHEqProof a b` (`mkHEqProofImpl`, exported as `lean_grind_mk_heq_proof`).
#[lean_obj::lean_export("Lean.Meta.Grind.mkHEqProofImpl", symbol = "lean_grind_mk_heq_proof", owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], boxed)]
pub fn mk_heq_proof(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<Expr> {
    mk_eq_proof_core(g, &a, &b, true)
}
