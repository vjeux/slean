//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Proof.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): the proof of `a = b` (or `a ≍ b`) for two terms of one equivalence
//! class, read off the E-graph's proof forest, with the congruence proofs its placeholder edges
//! stand for.
//!
//! Safe code over lean-types handles and slean-meta's `MetaOps`;
//! entries from export!.

use crate::core::rt::message::indent_expr;
use crate::grind::handles::{
    Res, get_enode, get_goal, grind, meta, panic_m, throw_error, with_inc_rec_depth,
};
use crate::grind::meta_calls::get_level;
use crate::grind::meta_calls::infer_type;
use crate::grind::meta_calls::mk_eq_refl;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{LArray, Nat, Value};
use lean_types::init::meta_types::TransparencyMode;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::congr_theorems::{CongrArgKind, CongrTheorem};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{BoxedApi, List, Option as LOption};
use std::collections::BTreeMap;

name! {
    EQ = "Eq",
    NESTED_PROOF = "Lean.Grind.nestedProof",
    NESTED_DECIDABLE = "Lean.Grind.nestedDecidable",
    NESTED_PROOF_CONGR = "Lean.Grind.nestedProof_congr",
    NESTED_DECIDABLE_CONGR = "Lean.Grind.nestedDecidable_congr",
    HEQ_CONGR = "Lean.Grind.heq_congr",
    EQ_CONGR = "Lean.Grind.eq_congr",
    HEQ_CONGR_SYMM = "Lean.Grind.heq_congr'",
    EQ_CONGR_SYMM = "Lean.Grind.eq_congr'",
    IMPLIES_CONGR = "implies_congr",
    X = "x",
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

fn unreachable_at<T>(decl: &str, line: u32, col: u32) -> Res<T> {
    panic_m(&format!(
        "PANIC at {decl} {MODULE}:{line}:{col}: unreachable code has been reached"
    ))
}

/// `isEqProof h` (private).
fn is_eq_proof(g: &mut GoalM<'_>, h: &Expr) -> Res<bool> {
    let t = infer_type(meta(g), h.clone())?;
    let t = crate::meta::meta_basic::exports::whnf_d(meta(g), t)?;
    let (f, _) = app_fn_num_args(&t);
    Ok(is_const_of(&f, EQ.get()))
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
fn flip_proof(g: &mut GoalM<'_>, h: Expr, flipped: bool, heq: bool) -> Res<Expr> {
    let mut h2 = h;
    if heq && is_eq_proof(g, &h2)? {
        h2 = crate::meta::app_builder::exports::mk_heq_of_eq(meta(g), h2)?;
    }
    if flipped {
        if heq {
            crate::meta::app_builder::exports::mk_heq_symm(meta(g), h2)
        } else {
            crate::meta::app_builder::exports::mk_eq_symm(meta(g), h2)
        }
    } else {
        Ok(h2)
    }
}

fn mk_refl(g: &mut GoalM<'_>, a: Expr, heq: bool) -> Res<Expr> {
    if heq {
        crate::meta::app_builder::exports::mk_heq_refl(meta(g), a)
    } else {
        mk_eq_refl(meta(g), a)
    }
}

fn mk_trans(g: &mut GoalM<'_>, h1: Expr, h2: Expr, heq: bool) -> Res<Expr> {
    if heq {
        crate::meta::app_builder::exports::mk_heq_trans(meta(g), h1, h2)
    } else {
        crate::meta::app_builder::exports::mk_eq_trans(meta(g), h1, h2)
    }
}

fn mk_trans_opt(g: &mut GoalM<'_>, h1: Option<Expr>, h2: Expr, heq: bool) -> Res<Expr> {
    match h1 {
        None => Ok(h2),
        Some(h1) => mk_trans(g, h1, h2, heq),
    }
}

/// `mkEqOfHEqIfNeeded h heq` (private).
fn mk_eq_of_heq_if_needed(g: &mut GoalM<'_>, h: Expr, heq: bool) -> Res<Expr> {
    if heq {
        Ok(h)
    } else {
        crate::meta::app_builder::exports::mk_eq_of_heq(meta(g), h, false)
    }
}

/// `findCommon lhs rhs` (private): the first term on `rhs`'s path to the root that is on `lhs`'s.
fn find_common(g: &mut GoalM<'_>, lhs: &Expr, rhs: &Expr) -> Res<Expr> {
    const DECL: &str = "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.findCommon";
    if let Some(res) = crate::grind::egraph_store::with_goal_egraph_ref(g, |eg| {
        let lid = eg.core.find(lhs.as_obj().addr())?;
        let rid = eg.core.find(rhs.as_obj().addr())?;
        let mut visited: smallvec::SmallVec<[u32; 16]> = smallvec::SmallVec::new();
        let mut cur = lid;
        loop {
            visited.push(cur.0);
            let next = eg.core.node(cur).target;
            if !next.is_some() {
                break;
            }
            cur = next;
        }
        let mut cur = rid;
        loop {
            if visited.contains(&cur.0) {
                return Some(Ok(eg.exprs[cur.0 as usize].clone()));
            }
            let next = eg.core.node(cur).target;
            if !next.is_some() {
                return Some(Err(()));
            }
            cur = next;
        }
    }) {
        match res {
            Some(Ok(common)) => return Ok(common),
            Some(Err(())) => return unreachable_at(DECL, 87, 35),
            None => {}
        }
    }
    let mut visited: BTreeMap<Nat, Expr> = BTreeMap::new();
    let mut it = lhs.clone();
    loop {
        let n = get_enode(g, it)?;
        visited.insert(n.idx().clone(), n.self_().clone());
        let Some(target) = n.target_q().get().cloned() else {
            break;
        };
        it = target;
    }
    let mut it = rhs.clone();
    loop {
        let n = get_enode(g, it)?;
        if let Some(common) = visited.get(n.idx()) {
            return Ok(common.clone());
        }
        let Some(target) = n.target_q().get().cloned() else {
            return unreachable_at(DECL, 87, 35);
        };
        it = target;
    }
}

/// `isCongrDefaultProofTarget lhs rhs f g numArgs` (private).
fn is_congr_default_proof_target(
    g: &mut GoalM<'_>,
    lhs: &Expr,
    rhs: &Expr,
    f: &Expr,
    gf: &Expr,
    num_args: usize,
) -> Res<bool> {
    if !f.ptr_eq(gf) {
        return Ok(false);
    }
    let info =
        crate::meta::fun_info::exports::get_fun_info_ported(meta(g), f.clone(), LOption::none())?;
    let params = info.param_info().clone();
    let (mut l, mut r, mut i) = (lhs.clone(), rhs.clone(), num_args);
    while let Some((lf, la)) = app_parts(&l) {
        let (rf, ra) = app_fn_arg(&r);
        let la = la.clone();
        let lf = lf.clone();
        i = i.saturating_sub(1);
        if !la.ptr_eq(&ra) {
            match params.get(i) {
                Some(p) if p.has_fwd_deps() => return Ok(false),
                Some(_) => {}
                None => return Ok(false),
            }
        }
        l = lf;
        r = rf;
    }
    Ok(true)
}

/// The `p`, `hp`, `q` and `hq` of `nestedProof p hp` and `nestedProof q hq`.
fn nested_parts(lhs: &Expr, rhs: &Expr) -> (Expr, Expr, Expr, Expr) {
    let (lf, hp) = app_fn_arg(lhs);
    let (_, p) = app_fn_arg(&lf);
    let (rf, hq) = app_fn_arg(rhs);
    let (_, q) = app_fn_arg(&rf);
    (p, hp, q, hq)
}

/// `mkNestedProofCongr`/`mkNestedDecidableCongr` (private).
fn mk_nested_congr(g: &mut GoalM<'_>, lhs: &Expr, rhs: &Expr, heq: bool, thm: &Name) -> Res<Expr> {
    let (p, hp, q, hq) = nested_parts(lhs, rhs);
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
    with_inc_rec_depth(g, |g| mk_eq_congr_proof_core(g, &lhs, &rhs, false))
}

/// `mkEqCongrSymmProof lhs rhs`: `(a₁ = b₁) = (a₂ = b₂)` from `a₁ = b₂` and `b₁ = a₂`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkEqCongrSymmProof", boxed)]
pub fn mk_eq_congr_symm_proof(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr) -> Res<Expr> {
    with_inc_rec_depth(g, |g| mk_eq_congr_proof_core(g, &lhs, &rhs, true))
}

fn mk_eq_congr_proof_core(g: &mut GoalM<'_>, lhs: &Expr, rhs: &Expr, symm: bool) -> Res<Expr> {
    let decl = if symm {
        "Lean.Meta.Grind.mkEqCongrSymmProof"
    } else {
        "Lean.Meta.Grind.mkEqCongrProof"
    };
    let (line1, line2) = if symm { (153, 154) } else { (143, 144) };
    let Some((us, a1t, a1, b1)) = eq_parts(lhs) else {
        return unreachable_at(decl, line1, 36);
    };
    let Some((_, a2t, a2, b2)) = eq_parts(rhs) else {
        return unreachable_at(decl, line2, 34);
    };
    let goal = get_goal(g);
    let ok = if symm {
        crate::grind::goal_types::goal_has_same_root(&goal, &a1, &b2)
            && crate::grind::goal_types::goal_has_same_root(&goal, &b1, &a2)
    } else {
        crate::grind::goal_types::goal_has_same_root(&goal, &a1, &a2)
            && crate::grind::goal_types::goal_has_same_root(&goal, &b1, &b2)
    };
    if !ok {
        let msg = if symm {
            "( __do_lift._@.Lean.Meta.Tactic.Grind.Proof.1529172837._hygCtx._hyg.980.0 ).hasSameRoot a₁ b₂ && ( __do_lift._@.Lean.Meta.Tactic.Grind.Proof.1529172837._hygCtx._hyg.980.1 ).hasSameRoot b₁ a₂\n    "
        } else {
            "( __do_lift._@.Lean.Meta.Tactic.Grind.Proof.1529172837._hygCtx._hyg.502.0 ).hasSameRoot a₁ a₂ && ( __do_lift._@.Lean.Meta.Tactic.Grind.Proof.1529172837._hygCtx._hyg.502.1 ).hasSameRoot b₁ b₂\n    "
        };
        panic_m::<()>(&format!(
            "PANIC at {decl} {MODULE}:{}:4: assertion violation: {msg}",
            line2 + 1
        ))?;
    }
    let (x1, x2) = if symm {
        (b2.clone(), a2.clone())
    } else {
        (a2.clone(), b2.clone())
    };
    if !a1t.ptr_eq(&a2t) {
        let h1 = mk_eq_proof_core(g, &a1, &x1, true)?;
        let h2 = mk_eq_proof_core(g, &b1, &x2, true)?;
        let thm = if symm {
            HEQ_CONGR_SYMM.get()
        } else {
            HEQ_CONGR.get()
        };
        Ok(apps(
            Expr::r#const(thm.clone(), us),
            [a1t, a2t, a1, b1, a2, b2, h1, h2],
        ))
    } else {
        let h1 = mk_eq_proof_core(g, &a1, &x1, false)?;
        let h2 = mk_eq_proof_core(g, &b1, &x2, false)?;
        let thm = if symm {
            EQ_CONGR_SYMM.get()
        } else {
            EQ_CONGR.get()
        };
        Ok(apps(
            Expr::r#const(thm.clone(), us),
            [a1t, a1, b1, a2, b2, h1, h2],
        ))
    }
}

/// `mkCongrDefaultProof lhs rhs heq` (private): `congr`, `congrFun` and `congrArg`.
fn mk_congr_default_proof(g: &mut GoalM<'_>, lhs: &Expr, rhs: &Expr, heq: bool) -> Res<Expr> {
    fn go(g: &mut GoalM<'_>, lhs: &Expr, rhs: &Expr) -> Res<Option<Expr>> {
        let Some((lf, a1)) = app_parts(lhs) else {
            return Ok(None);
        };
        let (rf, a2) = app_fn_arg(rhs);
        let (lf, a1) = (lf.clone(), a1.clone());
        if let Some(proof) = go(g, &lf, &rf)? {
            if a1.ptr_eq(&a2) {
                return Ok(Some(crate::meta::app_builder::exports::mk_congr_fun(
                    meta(g),
                    proof,
                    a1,
                )?));
            }
            let h = mk_eq_proof_core(g, &a1, &a2, false)?;
            return Ok(Some(crate::meta::app_builder::exports::mk_congr(
                meta(g),
                proof,
                h,
            )?));
        }
        if a1.ptr_eq(&a2) {
            return Ok(None);
        }
        let h = mk_eq_proof_core(g, &a1, &a2, false)?;
        Ok(Some(crate::meta::app_builder::exports::mk_congr_arg(
            meta(g),
            lf,
            h,
        )?))
    }
    let Some(r) = go(g, lhs, rhs)? else {
        // `(← loop lhs rhs).get!` on `none`.
        return panic_m("PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none");
    };
    if heq {
        crate::meta::app_builder::exports::mk_heq_of_eq(meta(g), r)
    } else {
        Ok(r)
    }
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
    let heq = thm
        .arg_kinds()
        .get(i)
        .map(|k| k.get() == CongrArgKind::Heq)
        .unwrap_or(false);
    let h = mk_eq_proof_core(g, &a1, &a2, heq)?;
    Ok(apps(proof, [a1, a2, h]))
}

/// `mkHCongrProof' f g numArgs lhs rhs heq` (private).
fn mk_hcongr_proof_prime(
    g: &mut GoalM<'_>,
    f: &Expr,
    gf: &Expr,
    num_args: usize,
    lhs: &Expr,
    rhs: &Expr,
    heq: bool,
) -> Res<Expr> {
    let thm =
        crate::grind::types_misc::mk_hcongr_with_arity(grind(g), f.clone(), Nat::small(num_args))?;
    if thm.arg_kinds().len() != num_args {
        panic_m::<()>(&format!(
            "PANIC at _private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkHCongrProof' {MODULE}:198:4: assertion violation: thm.argKinds.size == numArgs\n    "
        ))?;
    }
    let proof = mk_hcongr_proof_helper(g, &thm, lhs, rhs, num_args)?;
    if f.ptr_eq(gf) {
        return mk_eq_of_heq_if_needed(g, proof, heq);
    }
    let x_name = crate::env::core_m_ops::mk_fresh_user_name(
        crate::grind::handles::core(g),
        X.get().clone(),
    )?;
    let f_ty = infer_type(meta(g), f.clone())?;
    let rhs_args =
        crate::data::vocab::expr_odb::entries::get_app_args_n(rhs.clone(), Nat::small(num_args));
    let lhs2 = lhs.clone();
    let motive = meta(g).with_local_decl(x_name, BinderInfo::Default, f_ty, |m, x| {
        let body = crate::meta::app_builder::exports::mk_heq(
            m,
            lhs2,
            rhs_args.iter().cloned().fold(x.clone(), Expr::app),
        )?;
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
    let proof = crate::meta::app_builder::exports::mk_eq_nd_rec(meta(g), motive, proof, f_eq)?;
    mk_eq_of_heq_if_needed(g, proof, heq)
}

/// `mkHCongrProof lhs rhs heq` (private).
fn mk_hcongr_proof(g: &mut GoalM<'_>, lhs: &Expr, rhs: &Expr, heq: bool) -> Res<Expr> {
    let (f, num_args) = app_fn_num_args(lhs);
    let (gf, rhs_args) = app_fn_num_args(rhs);
    if rhs_args != num_args {
        panic_m::<()>(&format!(
            "PANIC at _private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkHCongrProof {MODULE}:219:4: assertion violation: rhs.getAppNumArgs == numArgs\n    "
        ))?;
    }
    let info =
        crate::meta::fun_info::exports::get_fun_info_ported(meta(g), f.clone(), LOption::none())?;
    if crate::meta::fun_info::exports::get_arity(&info) < Nat::small(num_args) {
        let unsupported = |g: &mut GoalM<'_>| -> Res<Expr> {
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
        let thm = match crate::grind::types_misc::mk_hcongr_with_arity(grind(g), f2, Nat::small(n2))
        {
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
    mk_hcongr_proof_prime(g, &f, &gf, num_args, lhs, rhs, heq)
}

/// `mkCongrProofFunCC lhs rhs heq` (private).
fn mk_congr_proof_fun_cc(g: &mut GoalM<'_>, lhs: &Expr, rhs: &Expr, heq: bool) -> Res<Expr> {
    const DECL: &str =
        "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkCongrProofFunCC.go";
    let (mut e1, mut e2, mut num_args) = (lhs.clone(), rhs.clone(), 0usize);
    loop {
        let Some((f, _)) = app_parts(&e1) else {
            return unreachable_at(DECL, 236, 27);
        };
        let Some((gf, _)) = app_parts(&e2) else {
            return unreachable_at(DECL, 237, 27);
        };
        let (f, gf) = (f.clone(), gf.clone());
        num_args += 1;
        // From v4.37 `hasSameTypeI`: the same choices as `isCongruentCheck.go`, which accepted this
        // congruence.
        if f.ptr_eq(&gf) || crate::grind::goal_types::has_same_type(meta(g), f.clone(), gf.clone())?
        {
            return mk_hcongr_proof_prime(g, &f, &gf, num_args, lhs, rhs, heq);
        }
        e1 = f;
        e2 = gf;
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
                "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkCongrProof",
                250 + DL,
                38,
            );
        };
        let (p1, q1, p2, q2) = (p1.clone(), q1.clone(), p2.clone(), q2.clone());
        let u =
            meta(g).with_transparency(TransparencyMode::Default, |m| get_level(m, p1.clone()))?;
        let v =
            meta(g).with_transparency(TransparencyMode::Default, |m| get_level(m, q1.clone()))?;
        let hp = mk_eq_proof_core(g, &p1, &p2, false)?;
        let hq = mk_eq_proof_core(g, &q1, &q2, false)?;
        let c = Expr::r#const(IMPLIES_CONGR.get().clone(), List::from_vec(vec![u, v]));
        return Ok(apps(c, [p1, p2, q1, q2, hp, hq]));
    }
    if crate::grind::goal_types::entry_use_fun_cc(g, lhs.clone())? {
        return mk_congr_proof_fun_cc(g, lhs, rhs, heq);
    }
    let (f, num_args) = app_fn_num_args(lhs);
    let (gf, rhs_args) = app_fn_num_args(rhs);
    if rhs_args != num_args {
        panic_m::<()>(&format!(
            "PANIC at _private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkCongrProof {MODULE}:{}:6: assertion violation: rhs.getAppNumArgs == numArgs\n      ",
            260 + DL
        ))?;
    }
    if num_args == 2 && is_const_of(&f, NESTED_PROOF.get()) && is_const_of(&gf, NESTED_PROOF.get())
    {
        mk_nested_congr(g, lhs, rhs, heq, NESTED_PROOF_CONGR.get())
    } else if num_args == 2
        && is_const_of(&f, NESTED_DECIDABLE.get())
        && is_const_of(&gf, NESTED_DECIDABLE.get())
    {
        mk_nested_congr(g, lhs, rhs, heq, NESTED_DECIDABLE_CONGR.get())
    } else if num_args == 3 && is_const_of(&f, EQ.get()) && is_const_of(&gf, EQ.get()) {
        let r = mk_eq_congr_proof(g, lhs.clone(), rhs.clone())?;
        if heq {
            crate::meta::app_builder::exports::mk_heq_of_eq(meta(g), r)
        } else {
            Ok(r)
        }
    } else if is_congr_default_proof_target(g, lhs, rhs, &f, &gf, num_args)? {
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
    let eqv = |a: &Expr, b: &Expr| lean_glue::instances::lean_expr_eqv(a.obj(), b.obj());
    if eqv(&h, &crate::grind::types_misc::congr_placeholder_proof()) {
        mk_congr_proof(g, lhs, rhs, heq)
    } else if eqv(
        &h,
        &crate::grind::types_misc::eq_congr_symm_placeholder_proof(),
    ) {
        let r = mk_eq_congr_symm_proof(g, lhs.clone(), rhs.clone())?;
        if heq {
            crate::meta::app_builder::exports::mk_heq_of_eq(meta(g), r)
        } else {
            Ok(r)
        }
    } else {
        flip_proof(g, h, flipped, heq)
    }
}

/// `mkProofTo lhs common acc heq` (private): `acc : lhs₀ = lhs` extended to `lhs₀ = common`.
fn proof_edge(g: &mut GoalM<'_>, e: &Expr) -> Res<(Option<Expr>, Option<Expr>, bool)> {
    if let Some(Some(step)) = crate::grind::egraph_store::proof_step(g, e) {
        return Ok(step);
    }
    let n = get_enode(g, e.clone())?;
    Ok((
        n.target_q().get().cloned(),
        n.proof_q().get().cloned(),
        n.flipped(),
    ))
}

fn mk_proof_to(
    g: &mut GoalM<'_>,
    lhs: &Expr,
    common: &Expr,
    acc: Option<Expr>,
    heq: bool,
) -> Res<Option<Expr>> {
    const DECL: &str = "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkProofTo";
    let (mut lhs, mut acc) = (lhs.clone(), acc);
    loop {
        if lhs.ptr_eq(common) {
            return Ok(acc);
        }
        let (target_opt, proof_opt, flipped) = proof_edge(g, &lhs)?;
        let Some(target) = target_opt else {
            return unreachable_at(DECL, 287 + DL, 35);
        };
        let Some(h) = proof_opt else {
            return unreachable_at(DECL, 288 + DL, 29);
        };
        let h = realize_eq_proof(g, &lhs, &target, h, flipped, heq)?;
        acc = Some(mk_trans_opt(g, acc, h, heq)?);
        lhs = target;
    }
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
    if rhs.ptr_eq(common) {
        return Ok(lhs_eq_common);
    }
    let (target_opt, proof_opt, flipped) = proof_edge(g, rhs)?;
    let Some(target) = target_opt else {
        return unreachable_at(DECL, 299 + DL, 35);
    };
    let Some(h) = proof_opt else {
        return unreachable_at(DECL, 300 + DL, 29);
    };
    let h = realize_eq_proof(g, &target, rhs, h, !flipped, heq)?;
    let h2 = mk_proof_from(g, &target, common, lhs_eq_common, heq)?;
    Ok(Some(mk_trans_opt(g, h2, h, heq)?))
}

/// `mkEqProofCore lhs rhs heq` (private): `lhs = rhs` (`lhs ≍ rhs` when `heq`).
fn mk_eq_proof_core(g: &mut GoalM<'_>, lhs: &Expr, rhs: &Expr, heq: bool) -> Res<Expr> {
    if lhs.ptr_eq(rhs) {
        return mk_refl(g, lhs.clone(), heq);
    }
    let (heq_proofs, same_root) = if let Some(Some(info)) =
        crate::grind::egraph_store::with_goal_egraph_ref(g, |eg| {
            let lid = eg.core.find(lhs.as_obj().addr())?;
            let rid = eg.core.find(rhs.as_obj().addr())?;
            let lr = eg.core.root_of(lid);
            let rr = eg.core.root_of(rid);
            let heq_p = eg
                .core
                .node(lr)
                .has_flag(slean_meta_arena::grind::egraph::node_flag::HEQ_PROOFS);
            Some((heq_p, lr == rr))
        }) {
        info
    } else {
        let heq_p = crate::grind::goal_types::entry_get_root_enode(g, lhs.clone())?.heq_proofs();
        let n1 = get_enode(g, lhs.clone())?;
        let n2 = get_enode(g, rhs.clone())?;
        (heq_p, n1.root().ptr_eq(n2.root()))
    };
    if !same_root {
        panic_m::<()>(&format!(
            "PANIC at _private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkEqProofCore {MODULE}:{}:4: assertion violation: isSameExpr n₁.root n₂.root\n    ",
            318 + DL
        ))?;
    }
    let common = find_common(g, lhs, rhs)?;
    let lhs_eq_common = mk_proof_to(g, lhs, &common, None, heq_proofs)?;
    let Some(lhs_eq_rhs) = mk_proof_from(g, rhs, &common, lhs_eq_common, heq_proofs)? else {
        return unreachable_at(
            "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkEqProofCore",
            321 + DL,
            72,
        );
    };
    if heq == heq_proofs {
        Ok(lhs_eq_rhs)
    } else if heq {
        crate::meta::app_builder::exports::mk_heq_of_eq(meta(g), lhs_eq_rhs)
    } else {
        crate::meta::app_builder::exports::mk_eq_of_heq(meta(g), lhs_eq_rhs, false)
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
