//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/Internalize.lean`
//! (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0): the ring solver's internalization
//! hook — the terms of a (semi)ring reified and recorded, the facts about numeral and atom
//! inverses in fields, and the `PowIdentity` equations of new variables.
//!
//! Safe code over lean-types handles; entries from export!.

use super::arith_insts::{RingArith, mark_ring_term};
use super::non_comm::{
    nc_modify_ring, nc_modify_semiring, set_term_non_comm_ring_id, set_term_non_comm_semiring_id,
};
use super::reify::{
    is_int_cast_inst, is_nat_cast_inst, is_neg_inst, ncreify_q, ncsreify_q, reify_q, sreify_q,
};
use super::ring_id::{
    get_comm_ring_id_q, get_comm_semiring_id_q, get_non_comm_ring_id_q, get_non_comm_semiring_id_q,
};
use super::ring_m::{get_char_inst, get_comm_ring, has_char, modify_comm_ring, set_term_ring_id};
use super::semiring_m::{modify_comm_semiring, set_term_semiring_id};
use super::types::{non_comm_ring_m_run, non_comm_semiring_m_run, ring_m_run, semiring_m_run};
use crate::core::rt::message::of_text;
use crate::grind::arith::util::is_int_module_virtual_parent;
use crate::grind::handles::{Res, config, meta, trace_goal};
use crate::grind::meta_calls::{mk_eq, mk_expected_prop_hint};
use crate::m;
use crate::name;
use crate::sym::expr_match::safe::app_args;
use lean_obj::{Int, Nat, Value};
use lean_types::init::grind::ring::comm_solver::Expr as RingExpr;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    CommRingApi as _, CommSemiringApi as _, RingApi as _, SemiringApi as _,
};
use lean_types::monad::{GoalM, RingM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt, PersistentHashSetExt};

name! {
    HADD = "HAdd.hAdd",
    HSUB = "HSub.hSub",
    HMUL = "HMul.hMul",
    HSMUL = "HSMul.hSMul",
    HPOW = "HPow.hPow",
    HDIV = "HDiv.hDiv",
    HMOD = "HMod.hMod",
    NEG = "Neg.neg",
    OF_NAT = "OfNat.ofNat",
    NAT_CAST = "NatCast.natCast",
    INT_CAST = "IntCast.intCast",
    INV = "Inv.inv",
    LE = "LE.le",
    LT = "LT.lt",
    NAT = "Nat",
    INT = "Int",
    INV_ZERO = "Lean.Grind.Field.inv_zero",
    INV_INT_EQ = "Lean.Grind.CommRing.inv_int_eq",
    INV_ZERO_EQ_C = "Lean.Grind.CommRing.inv_zero_eqC",
    INV_INT_EQ_C = "Lean.Grind.CommRing.inv_int_eqC",
    INV_SPLIT = "Lean.Grind.CommRing.inv_split",
    POW_EQ = "Lean.Grind.PowIdentity.pow_eq",
    CLS_RING = "grind.ring",
    CLS_INTERNALIZE = "grind.ring.internalize",
}

fn goal<'b, 'a>(m: &'b mut RingM<'a>) -> &'b mut GoalM<'a> {
    m.inner_mut()
}

fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

fn cnst(n: &lean_types::init::prelude::Name, u: &lean_types::lean::level::Level) -> Expr {
    Expr::r#const(n.clone(), List::from_vec(vec![u.clone()]))
}

/// The arguments of `e` when it is `f a₁ … aₙ` with `f` the constant `n` (`match_expr`).
fn match_app(e: &Expr, n: &lean_types::init::prelude::Name, arity: usize) -> Option<Vec<Expr>> {
    // `e.cleanupAnnotations` first is what `app_args` does (the cleanup is idempotent); it stops
    // at the `arity + 1`-th argument.
    app_args(e, n, arity)
}

/// Whether `e` is the constant `n` (a `match_expr` pattern without arguments).
fn is_const(e: &Expr, n: &lean_types::init::prelude::Name) -> bool {
    match_app(e, n, 0).is_some()
}

/// `getType? e` (private): the type of a `CommRing` operation. One walk of `e`'s spine serves
/// every alternative of the `match_expr` (each `match_app` walked it again: the internalizer asks
/// this of every term).
pub fn get_type_q(e: &Expr) -> LOption<Expr> {
    let s = crate::meta::expr_match::safe::SpineRef::of(e);
    for op in [HADD.get(), HSUB.get(), HMUL.get()] {
        if let Some(a) = s.app_of(op, 6) {
            return LOption::some(a[0].clone());
        }
    }
    if let Some(a) = s.app_of(HSMUL.get(), 6) {
        if is_const(a[0], NAT.get()) || is_const(a[0], INT.get()) {
            return LOption::some(a[1].clone());
        }
        return LOption::none();
    }
    if let Some(a) = s.app_of(HPOW.get(), 6) {
        if !is_const(a[1], NAT.get()) {
            return LOption::none();
        }
        return LOption::some(a[0].clone());
    }
    for (op, n) in [
        (NEG.get(), 3),
        (OF_NAT.get(), 3),
        (NAT_CAST.get(), 3),
        (INT_CAST.get(), 3),
    ] {
        if let Some(a) = s.app_of(op, n) {
            return LOption::some(a[0].clone());
        }
    }
    LOption::none()
}

/// The export of `getType?` (the term owned).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Internalize.0.Lean.Meta.Grind.Arith.CommRing.getType?"
)]
pub fn entry_get_type_q(e: Expr) -> LOption<Expr> {
    get_type_q(&e)
}

/// `isForbiddenParent parent?` (private): a parent that is itself an operation the solver
/// handles, an order relation, or a division or modulus.
pub fn is_forbidden_parent(parent: &LOption<Expr>) -> bool {
    let Some(parent) = parent.get() else {
        return false;
    };
    if get_type_q(parent).get().is_some() {
        return true;
    }
    match_app(parent, LT.get(), 4).is_some()
        || match_app(parent, LE.get(), 4).is_some()
        || match_app(parent, HDIV.get(), 6).is_some()
        || match_app(parent, HMOD.get(), 6).is_some()
}

/// The export of `isForbiddenParent`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Internalize.0.Lean.Meta.Grind.Arith.CommRing.isForbiddenParent",
    boxed
)]
pub fn entry_is_forbidden_parent(parent: LOption<Expr>) -> bool {
    is_forbidden_parent(&parent)
}

/// `toInt? e` (private): the integer a numeral denotes, through negations and casts at the
/// ring's own instances.
fn to_int(m: &mut RingM<'_>, e: &Expr) -> Res<Option<Int>> {
    let e = crate::meta::offset::instantiate_mvars_if_mvar_app(meta(goal(m)), e);
    if let Some(a) = match_app(&e, NEG.get(), 3) {
        let (i, a) = (a[1].clone(), a[2].clone());
        if is_neg_inst(&mut RingArith(m), &i)? {
            return Ok(to_int(m, &a)?.map(|v| v.neg()));
        }
        return Ok(None);
    }
    if let Some(a) = match_app(&e, INT_CAST.get(), 3) {
        let (i, a) = (a[1].clone(), a[2].clone());
        if is_int_cast_inst(&mut RingArith(m), &i)? {
            return crate::meta::lit_values::get_int_value_q(meta(goal(m)), &a);
        }
        return Ok(None);
    }
    if let Some(a) = match_app(&e, NAT_CAST.get(), 3) {
        let (i, a) = (a[1].clone(), a[2].clone());
        if is_nat_cast_inst(&mut RingArith(m), &i)? {
            let Some(v) = crate::meta::lit_values::get_nat_value_q(meta(goal(m)), &a)? else {
                return Ok(None);
            };
            return Ok(Some(Int::of_nat(&v)));
        }
        return Ok(None);
    }
    if let Some(a) = match_app(&e, OF_NAT.get(), 3) {
        let Some(v) = crate::meta::lit_values::get_nat_value_q(meta(goal(m)), &a[1])? else {
            return Ok(None);
        };
        return Ok(Some(Int::of_nat(&v)));
    }
    Ok(None)
}

/// `toInt?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Internalize.0.Lean.Meta.Grind.Arith.CommRing.toInt?",
    boxed
)]
pub fn to_int_q(m: &mut RingM<'_>, e: Expr) -> Res<LOption<Int>> {
    Ok(LOption::from_option(to_int(m, &e)?))
}

/// `isInvInst inst` (private): `inst` is the field's `Inv` instance.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Internalize.0.Lean.Meta.Grind.Arith.CommRing.isInvInst",
    boxed
)]
pub fn is_inv_inst(m: &mut RingM<'_>, inst: &Expr) -> Res<bool> {
    if get_comm_ring(m)?.field_inst_q().get().is_none() {
        return Ok(false);
    }
    let inv_fn = super::functions::get_inv_fn(&mut RingArith(m))?;
    Ok(crate::data::vocab::expr::app_arg_bang(&inv_fn).ptr_eq(inst))
}

/// `pushNewFact <| mkExpectedPropHint proof expected`.
fn push_hinted_fact(m: &mut RingM<'_>, proof: Expr, expected: Expr) -> Res<()> {
    let h = mk_expected_prop_hint(proof, expected);
    crate::grind::simp::push_new_fact(goal(m), h, Nat::small(0))
}

/// `processInv e inst a` (private): for `e = a⁻¹`, `a * a⁻¹ = 1` when `a` is a numeral, otherwise
/// `if a = 0 then a⁻¹ = 0 else a * a⁻¹ = 1`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Internalize.0.Lean.Meta.Grind.Arith.CommRing.processInv",
    boxed
)]
pub fn process_inv(m: &mut RingM<'_>, e: Expr, inst: &Expr, a: Expr) -> Res<()> {
    if !is_inv_inst(m, inst)? {
        return Ok(());
    }
    let ring = get_comm_ring(m)?;
    let Some(field_inst) = ring.field_inst_q().get().cloned() else {
        return Ok(());
    };
    if PersistentHashSet::<Expr>::cast_ref(get_comm_ring(m)?.inv_set()).contains(&a) {
        return Ok(());
    }
    let a2 = a.clone();
    modify_comm_ring(m, move |s| {
        let set = PersistentHashSet::<Expr>::cast_ref(s.inv_set())
            .clone()
            .insert(a2);
        s.with_inv_set(set.into_obj())
    });
    let r = ring.to_ring();
    let (u, ty) = (r.u().clone(), r.r#type().clone());
    if let Some(k) = to_int(m, &a)? {
        if k == Int::from_i64(0) {
            let h = apps(cnst(INV_ZERO.get(), &u), [ty, field_inst]);
            return crate::grind::goal_types::push_eq(goal(m), e, a, h);
        }
        if has_char(m)? {
            let ci = get_char_inst(m)?;
            let (char_inst, c) = (ci.fst().clone(), ci.snd().clone());
            let refl = crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
                .get()
                .clone();
            if c.is_zero() {
                let mul_fn = super::functions::get_mul_fn(&mut RingArith(m))?;
                let one = super::denote_expr::denote_num(&mut RingArith(m), &Int::from_i64(1))?;
                let expected = mk_eq(meta(goal(m)), apps(mul_fn, [a, e]), one)?;
                let h = apps(
                    cnst(INV_INT_EQ.get(), &u),
                    [
                        ty,
                        field_inst,
                        char_inst,
                        crate::data::vocab::expr3::mk_int_lit(&k),
                        refl,
                    ],
                );
                push_hinted_fact(m, h, expected)?;
            } else if k.emod(&Int::of_nat(&c)) == Int::from_i64(0) {
                let zero = super::denote_expr::denote_num(&mut RingArith(m), &Int::from_i64(0))?;
                let expected = mk_eq(meta(goal(m)), e, zero)?;
                let h = apps(
                    cnst(INV_ZERO_EQ_C.get(), &u),
                    [
                        ty,
                        crate::data::vocab::expr::mk_nat_lit(c),
                        field_inst,
                        char_inst,
                        crate::data::vocab::expr3::mk_int_lit(&k),
                        refl,
                    ],
                );
                push_hinted_fact(m, h, expected)?;
            } else {
                let mul_fn = super::functions::get_mul_fn(&mut RingArith(m))?;
                let one = super::denote_expr::denote_num(&mut RingArith(m), &Int::from_i64(1))?;
                let expected = mk_eq(meta(goal(m)), apps(mul_fn, [a, e]), one)?;
                let h = apps(
                    cnst(INV_INT_EQ_C.get(), &u),
                    [
                        ty,
                        crate::data::vocab::expr::mk_nat_lit(c),
                        field_inst,
                        char_inst,
                        crate::data::vocab::expr3::mk_int_lit(&k),
                        refl,
                    ],
                );
                push_hinted_fact(m, h, expected)?;
            }
            return Ok(());
        }
    }
    let h = apps(cnst(INV_SPLIT.get(), &u), [ty, field_inst, a]);
    crate::grind::simp::push_new_fact(goal(m), h, Nat::small(0))
}

/// `processPowIdentityVars` (private): `x ^ p = x` for each new variable of a ring with
/// `PowIdentity α p`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Internalize.0.Lean.Meta.Grind.Arith.CommRing.processPowIdentityVars",
    boxed
)]
pub fn process_pow_identity_vars(m: &mut RingM<'_>) -> Res<()> {
    let ring = get_comm_ring(m)?;
    let Some(pi) = ring.pow_identity_inst_q().get().cloned() else {
        return Ok(());
    };
    let (pow_identity_inst, cs_inst, p) = (
        pi.fst().clone(),
        pi.snd().fst().clone(),
        pi.snd().snd().clone(),
    );
    let start = ring.pow_identity_var_count().clone();
    let r = ring.to_ring();
    let vars = PersistentArray::<Expr>::cast_ref(r.vars()).clone();
    let size = PersistentArrayExt::size(&vars);
    if start >= Nat::small(size) {
        return Ok(());
    }
    let ps = p.to_string();
    for i in start.to_small().unwrap_or(size)..size {
        let x = super::arith_insts::vars_get_bang(&vars, &Nat::small(i));
        let x2 = x.clone();
        let ps2 = ps.clone();
        trace_goal(goal(m), CLS_RING.get(), move |_| {
            Ok(m!(
                "PowIdentity: pushing x^",
                of_text(&ps2),
                " = x for ",
                x2
            ))
        })?;
        let proof = apps(
            cnst(POW_EQ.get(), r.u()),
            [
                r.r#type().clone(),
                cs_inst.clone(),
                crate::data::vocab::expr::mk_nat_lit(p.clone()),
                pow_identity_inst.clone(),
                x,
            ],
        );
        crate::grind::simp::push_new_fact(goal(m), proof, Nat::small(0))?;
    }
    modify_comm_ring(m, move |s| s.with_pow_identity_var_count(Nat::small(size)));
    Ok(())
}

/// `internalizeInv e` (private): `true` when `e` is a term `a⁻¹`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Internalize.0.Lean.Meta.Grind.Arith.CommRing.internalizeInv",
    boxed
)]
pub fn internalize_inv(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    let e2 = crate::meta::offset::instantiate_mvars_if_mvar_app(meta(g), &e);
    let Some(a) = match_app(&e2, INV.get(), 3) else {
        return Ok(false);
    };
    let (alpha, inst, a) = (a[0].clone(), a[1].clone(), a[2].clone());
    let Some(ring_id) = get_comm_ring_id_q(g, &alpha)? else {
        return Ok(true);
    };
    ring_m_run(g, ring_id, |m| process_inv(m, e, &inst, a))?;
    Ok(true)
}

/// `denote.insert { expr := e } re` on a `PHashMap ExprPtr RingExpr` field.
fn denote_insert(denote: &lean_obj::Obj, e: Expr, re: RingExpr) -> lean_obj::Obj {
    PersistentHashMap::<ExprPtr, RingExpr>::cast_ref(denote)
        .clone()
        .insert(ExprPtr::mk(e), re)
        .into_obj()
}

/// `internalize e parent?`: the ring solver's internalization hook.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.internalize", boxed)]
pub fn internalize(g: &mut GoalM<'_>, e: Expr, parent: LOption<Expr>) -> Res<()> {
    if !config(g).ring() {
        return Ok(());
    }
    if is_int_module_virtual_parent(&parent) {
        return Ok(());
    }
    if internalize_inv(g, e.clone())? {
        return Ok(());
    }
    let Some(ty) = get_type_q(&e).get().cloned() else {
        return Ok(());
    };
    if is_forbidden_parent(&parent) {
        return Ok(());
    }
    if let Some(ring_id) = get_comm_ring_id_q(g, &ty)? {
        ring_m_run(g, ring_id.clone(), |m| {
            let Some(re) = reify_q(m, e.clone(), true, Nat::small(0))?.get().cloned() else {
                return Ok(());
            };
            let ids = ring_id.to_string();
            let e2 = e.clone();
            trace_goal(goal(m), CLS_INTERNALIZE.get(), move |_| {
                Ok(m!("[", of_text(&ids), "]: ", e2))
            })?;
            set_term_ring_id(m, e.clone())?;
            mark_ring_term(goal(m), &e)?;
            modify_comm_ring(m, move |s| {
                let rs = s.to_ring().clone();
                let denote = denote_insert(rs.denote(), e.clone(), re.clone());
                let entries = PersistentArray::<Prod<Expr, RingExpr>>::cast_ref(s.denote_entries())
                    .clone()
                    .push(Prod::new(e, re));
                s.with_to_ring(rs.with_denote(denote))
                    .with_denote_entries(entries.into_obj())
            });
            process_pow_identity_vars(m)
        })
    } else if let Some(id) = get_comm_semiring_id_q(g, &ty)? {
        semiring_m_run(g, id.clone(), |s| {
            let Some(re) = sreify_q(s, e.clone())?.get().cloned() else {
                return Ok(());
            };
            let ids = id.to_string();
            let e2 = e.clone();
            trace_goal(s.inner_mut(), CLS_INTERNALIZE.get(), move |_| {
                Ok(m!("semiring [", of_text(&ids), "]: ", e2))
            })?;
            set_term_semiring_id(s, e.clone())?;
            mark_ring_term(s.inner_mut(), &e)?;
            modify_comm_semiring(s, move |cs| {
                let sr = cs.to_semiring().clone();
                let denote = denote_insert(sr.denote(), e, re);
                cs.with_to_semiring(sr.with_denote(denote))
            })
        })
    } else if let Some(id) = get_non_comm_ring_id_q(g, &ty)? {
        non_comm_ring_m_run(g, id.clone(), |n| {
            let Some(re) = ncreify_q(n, e.clone(), true, Nat::small(0))?.get().cloned() else {
                return Ok(());
            };
            let ids = id.to_string();
            let e2 = e.clone();
            trace_goal(n.inner_mut(), CLS_INTERNALIZE.get(), move |_| {
                Ok(m!("(non-comm) ring [", of_text(&ids), "]: ", e2))
            })?;
            set_term_non_comm_ring_id(n, e.clone())?;
            mark_ring_term(n.inner_mut(), &e)?;
            nc_modify_ring(n, move |st| {
                let denote = denote_insert(st.denote(), e, re);
                st.with_denote(denote)
            });
            Ok(())
        })
    } else if let Some(id) = get_non_comm_semiring_id_q(g, &ty)? {
        non_comm_semiring_m_run(g, id.clone(), |n| {
            let Some(re) = ncsreify_q(n, e.clone())?.get().cloned() else {
                return Ok(());
            };
            let ids = id.to_string();
            let e2 = e.clone();
            trace_goal(n.inner_mut(), CLS_INTERNALIZE.get(), move |_| {
                Ok(m!("(non-comm) semiring [", of_text(&ids), "]: ", e2))
            })?;
            set_term_non_comm_semiring_id(n, e.clone())?;
            mark_ring_term(n.inner_mut(), &e)?;
            nc_modify_semiring(n, move |st| {
                let denote = denote_insert(st.denote(), e, re);
                st.with_denote(denote)
            });
            Ok(())
        })
    } else {
        Ok(())
    }
}
