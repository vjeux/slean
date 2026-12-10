//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Simp/Arith.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0), its `Nat` relation simproc (`simpNatRel`: `a + (k+1) = 0`,
//! `0 = a + (k+1)`, `0 ≤ a`, `a + (k+1) ≤ 0` decided)
//!
//! and `simpArith`, whose `Arith.normalize?` (generic over the caller's monad) is still the
//! compiled specialization at `SimpM`. Safe code over lean-types handles; its C entries are
//! generated (`ports.txt`, `gen/exports.rs`).

use crate::expr_match::safe::{app_of, spine};
use crate::lit_values::get_nat_value;
use crate::name;
use crate::simp::simp_m::{Res, mk_app_n, mk_const, sym};
use crate::sym_m::{get_false_expr, get_true_expr};
use lean_calls::lean::expr::mk_raw_nat_lit;
use lean_obj::Nat;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::simp::simp_m::Result as SResult;
use lean_types::monad::SimpM;
use lean_types::prelude::*;

name! {
    EQ = "Eq",
    LE = "LE.le",
    HADD = "HAdd.hAdd",
    NAT = "Nat",
    ADD_SUCC_EQ_ZERO_EQ_FALSE = "Lean.Grind.Nat.add_succ_eq_zero_eq_false",
    ZERO_EQ_ADD_SUCC_EQ_FALSE = "Lean.Grind.Nat.zero_eq_add_succ_eq_false",
    ZERO_LE_EQ_TRUE = "Lean.Grind.Nat.zero_le_eq_true",
    ADD_SUCC_LE_ZERO_EQ_FALSE = "Lean.Grind.Nat.add_succ_le_zero_eq_false",
}

/// `isNatAddSucc? e` (private): `(a, k - 1)` for `e = a + k` with a numeral `k > 0`.
fn is_nat_add_succ_q(e: &Expr) -> Option<(Expr, Nat)> {
    let (f, args) = spine(e);
    let [_, _, _, _, a, k] = app_of(&f, &args, HADD.get(), 6)? else {
        return None;
    };
    let k = get_nat_value(k)?;
    if k.is_zero() {
        None
    } else {
        Some((a.clone(), k.sub(&Nat::small(1))))
    }
}

/// `isNatZero e` (private).
fn is_nat_zero(e: &Expr) -> bool {
    get_nat_value(e).is_some_and(|n| n.is_zero())
}

/// `e` is the constant `Nat` (`let .const ``Nat _ := α`).
fn is_nat_const(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == NAT.get())
}

/// `simpNatRel e`.
pub fn simp_nat_rel(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    let (f, args) = spine(&e);
    if let Some([alpha, lhs, rhs]) = app_of(&f, &args, EQ.get(), 3) {
        if !is_nat_const(alpha) {
            return Ok(SResult::rfl(false, false));
        }
        if is_nat_zero(rhs) {
            if let Some((a, k)) = is_nat_add_succ_q(lhs) {
                let fl = get_false_expr(sym(d))?;
                let h = mk_app_n(
                    mk_const(ADD_SUCC_EQ_ZERO_EQ_FALSE.get(), vec![]),
                    vec![a, mk_raw_nat_lit(k)],
                );
                return Ok(SResult::step(fl, h, true, false));
            }
        } else if is_nat_zero(lhs)
            && let Some((a, k)) = is_nat_add_succ_q(rhs)
        {
            let fl = get_false_expr(sym(d))?;
            let h = mk_app_n(
                mk_const(ZERO_EQ_ADD_SUCC_EQ_FALSE.get(), vec![]),
                vec![a, mk_raw_nat_lit(k)],
            );
            return Ok(SResult::step(fl, h, true, false));
        }
        return Ok(SResult::rfl(false, false));
    }
    if let Some([alpha, _, lhs, rhs]) = app_of(&f, &args, LE.get(), 4) {
        if !is_nat_const(alpha) {
            return Ok(SResult::rfl(false, false));
        }
        if is_nat_zero(lhs) {
            let t = get_true_expr(sym(d))?;
            let h = Expr::app(mk_const(ZERO_LE_EQ_TRUE.get(), vec![]), rhs.clone());
            return Ok(SResult::step(t, h, true, false));
        } else if is_nat_zero(rhs)
            && let Some((a, k)) = is_nat_add_succ_q(lhs)
        {
            let fl = get_false_expr(sym(d))?;
            let h = mk_app_n(
                mk_const(ADD_SUCC_LE_ZERO_EQ_FALSE.get(), vec![]),
                vec![a, mk_raw_nat_lit(k)],
            );
            return Ok(SResult::step(fl, h, true, false));
        }
        return Ok(SResult::rfl(false, false));
    }
    Ok(SResult::rfl(false, false))
}

// ---------------------------------------------------------------------------------------------
// `simpArith`

use crate::simp::result::mk_eq_trans_result;
use crate::simp::simp_m::{
    cache_result, mk_rfl_result, post, result_is_context_dependent, result_with_context_dependent,
};
use lean_obj::Value as _;
use lean_types::lean::meta::sym::simp::simp_m::ResultView;

name! {
    LT = "LT.lt",
    DVD = "Dvd.dvd",
}

mod arith_imports {
    lean_obj::import! {
        /// `simp` as a `Simproc` value (`simpArith`'s `simpAtom`).
        pub pap fn simp_simproc() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_simp___boxed" / 11;
        /// `simpArith`'s side-condition prover over the discharger `d` (its `_lam_0`).
        pub pap fn simp_arith_discharge(d: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Meta_Sym_Simp_simpArith___lam__0___boxed" / 12;
    }
}

/// `e.appArg!` of a relation application.
fn app_arg(e: &Expr) -> Expr {
    match e.view() {
        ExprView::App { arg, .. } => arg.clone(),
        _ => unreachable!("a relation is an application"),
    }
}

/// `e.appFn!` of a relation application.
fn app_fn(e: &Expr) -> Expr {
    match e.view() {
        ExprView::App { r#fn, .. } => r#fn.clone(),
        _ => unreachable!("a relation is an application"),
    }
}

/// `isRelation e` (private): `=`, `≤`, `<` or `∣`.
pub fn is_relation(e: &Expr) -> bool {
    let (f, args) = spine(e);
    app_of(&f, &args, EQ.get(), 3).is_some()
        || app_of(&f, &args, LE.get(), 4).is_some()
        || app_of(&f, &args, LT.get(), 4).is_some()
        || app_of(&f, &args, DVD.get(), 4).is_some()
}

/// `cacheNormal e cd` (private): `e` cached as a final result, a normal form.
pub fn cache_normal(d: &mut SimpM<'_>, e: &Expr, cd: bool) {
    let _ = cache_result(d, e, mk_rfl_result(true, cd));
}

/// `postRelation e e' h? cd` (private): the sides of the normalized relation `e'` (`h? : e = e'`,
/// `none` when `e'` is `e`) cached as normal forms, `post` applied to `e'`, the results chained.
pub fn post_relation(
    d: &mut SimpM<'_>,
    e: &Expr,
    e_prime: &Expr,
    h: Option<Expr>,
    cd: bool,
) -> Res<SResult> {
    cache_normal(d, &app_arg(&app_fn(e_prime)), cd);
    cache_normal(d, &app_arg(e_prime), cd);
    let r2 = post(d, e_prime.clone())?;
    match (r2.view(), h) {
        (
            ResultView::Rfl {
                context_dependent: cd2,
                ..
            },
            None,
        ) => Ok(mk_rfl_result(true, cd || cd2)),
        (
            ResultView::Rfl {
                context_dependent: cd2,
                ..
            },
            Some(h),
        ) => Ok(SResult::step(e_prime.clone(), h, true, cd || cd2)),
        (_, None) => Ok(if cd && !result_is_context_dependent(&r2) {
            result_with_context_dependent(r2)
        } else {
            r2
        }),
        (_, Some(h)) => mk_eq_trans_result(sym(d), e, e_prime.clone(), h, &r2, cd),
    }
}

/// `simpArith d lhsOnly distrib e`: `e` normalized by `Arith.normalize?` (its atoms simplified
/// with `simp`, side conditions proved with `d`); a normalized relation handed to `post` once
/// (`postRelation`), a normalized term cached as a normal form.
pub fn simp_arith(
    d: &mut SimpM<'_>,
    disch: lean_obj::Obj,
    lhs_only: bool,
    distrib: bool,
    e: Expr,
) -> Res<SResult> {
    let simp_atom = arith_imports::simp_simproc().into_obj();
    let discharge = arith_imports::simp_arith_discharge(disch).into_obj();
    let r = lean_calls::lean::meta::sym::simp::arith::normalize_q_simp_arith(
        d,
        e.clone(),
        simp_atom,
        discharge,
        lhs_only,
        distrib,
    )?;
    match r.view() {
        ResultView::Rfl {
            done: true,
            context_dependent: cd,
        } => {
            if is_relation(&e) {
                post_relation(d, &e, &e, None, cd)
            } else {
                Ok(r)
            }
        }
        ResultView::Step {
            e_prime,
            proof,
            done: true,
            context_dependent: cd,
        } => {
            // A relation may normalize to `False` (e.g. `3 * i + 1 = 0` over `Int`).
            if is_relation(&e) && is_relation(e_prime) {
                post_relation(d, &e, e_prime, Some(proof.clone()), cd)
            } else {
                cache_normal(d, e_prime, cd);
                Ok(r)
            }
        }
        _ => Ok(r),
    }
}

pub mod lams {
    use super::*;

    /// `simpArith._lam_0 d p`: `d p`'s proof, if it solved `p`.
    pub fn simp_arith_discharge(
        m: &mut SimpM<'_>,
        disch: lean_obj::Obj,
        p: lean_obj::Obj,
    ) -> Result<lean_obj::Obj, lean_obj::Obj> {
        use lean_types::lean::meta::sym::simp::discharger::{DischargeResult, DischargeResultView};
        let r = lean_obj::closure::Closure::from_obj(disch).call(m, vec![p])?;
        Ok(match DischargeResult::from_obj(r).view() {
            DischargeResultView::Solved { proof, .. } => lean_types::Option::some(proof.clone()),
            _ => lean_types::Option::none(),
        }
        .into_obj())
    }
}

/// `simpArith d lhsOnly distrib e`.
pub fn entry_simp_arith(
    d: &mut SimpM<'_>,
    disch: lean_obj::Obj,
    lhs_only: bool,
    distrib: bool,
    e: Expr,
) -> Res<SResult> {
    simp_arith(d, disch, lhs_only, distrib, e)
}

/// `isRelation e` (private).
pub fn entry_is_relation(e: Expr) -> bool {
    is_relation(&e)
}

/// `cacheNormal e cd` (private).
pub fn entry_cache_normal(d: &mut SimpM<'_>, e: Expr, cd: bool) -> Res<()> {
    cache_normal(d, &e, cd);
    Ok(())
}

/// `postRelation e e' h? cd` (private).
pub fn entry_post_relation(
    d: &mut SimpM<'_>,
    e: Expr,
    e_prime: Expr,
    h: lean_types::Option<Expr>,
    cd: bool,
) -> Res<SResult> {
    post_relation(d, &e, &e_prime, h.get().cloned(), cd)
}

/// `isNatAddSucc? e` (private).
pub fn entry_is_nat_add_succ_q(e: Expr) -> lean_types::Option<lean_types::Prod<Expr, Nat>> {
    match is_nat_add_succ_q(&e) {
        Some((a, k)) => lean_types::Option::some(lean_types::Prod::new(a, k)),
        None => lean_types::Option::none(),
    }
}

/// `isNatZero e` (private).
pub fn entry_is_nat_zero(e: Expr) -> bool {
    is_nat_zero(&e)
}
