//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/Internalize.lean`
//! (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0): the ring solver's internalization
//! hook — the terms of a (semi)ring reified and recorded, the facts about numeral and atom
//! inverses in fields, the `PowIdentity` equations of new variables, and the facts relating a
//! ring's casts from `Nat` and `Int`.
//!
//! `Sym.Arith`'s generic `isNegInst`, `denoteNum`, `getInvFn` and `getMulFn` stay Lean's: the
//! ports call the compiled specializations at `RingM` (calls-aux.txt).
//!
//! Safe code over lean-types handles; entries from
//! export!.

use super::arith_insts::{NcRingArith, RingArith};
use super::eq_cnstr::pre;
use super::non_comm::{
    nc_get_ring_state, set_term_non_comm_ring_id, set_term_non_comm_semiring_id,
};
use super::reify::{ncreify_q, ncsreify_q, reify_q, sreify_q};
use super::ring_id::{
    get_comm_ring_id, get_comm_semiring_id, get_non_comm_ring_id, get_non_comm_semiring_id,
};
use super::ring_m::{
    get_char_inst, get_comm_ring, get_comm_ring_state, has_char, set_term_ring_id,
};
use super::semiring_m::set_term_semiring_id;
use super::types::{
    CompatRingState as RingState, comm_ring_state_to_ring, comm_ring_state_with_to_ring,
    modify_comm_ring_state, modify_nc_ring_state, modify_nc_semiring_state, modify_semiring_state,
    non_comm_ring_m_run, non_comm_semiring_m_run, ring_m_run, semiring_m_run,
};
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
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::arith::types::Ring;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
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
    INST_NAT_CAST_INT = "instNatCastInt",
    INT_CAST_NAT_CAST = "Lean.Grind.Ring.intCast_natCast",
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

/// `getType? e` (private): the type of a `CommRing` operation, a binary one only when it is
/// homogeneous (`homoType?`). One walk of `e`'s spine serves every alternative of the
/// `match_expr` (each `match_app` walked it again: the internalizer asks this of every term).
pub fn get_type_q(e: &Expr) -> LOption<Expr> {
    let homo = |a: &Expr, b: &Expr, c: &Expr| {
        LOption::from_option(crate::sym::arith::classify::homo_type_q(a, b, c))
    };
    let s = crate::meta::expr_match::safe::SpineRef::of(e);
    for op in [HADD.get(), HSUB.get(), HMUL.get()] {
        if let Some(a) = s.app_of(op, 6) {
            return homo(a[0], a[1], a[2]);
        }
    }
    if let Some(a) = s.app_of(HSMUL.get(), 6) {
        if is_const(a[0], NAT.get()) || is_const(a[0], INT.get()) {
            return homo(a[1], a[1], a[2]);
        }
        return LOption::none();
    }
    if let Some(a) = s.app_of(HPOW.get(), 6) {
        if !is_const(a[1], NAT.get()) {
            return LOption::none();
        }
        return homo(a[0], a[0], a[2]);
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

/// The export of `getType?`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Internalize.0.Lean.Meta.Grind.Arith.CommRing.getType?"
)]
pub fn entry_get_type_q(e: &Expr) -> LOption<Expr> {
    get_type_q(e)
}

/// `isForbiddenParent parent?` (private): a parent that is itself an operation the solver
/// handles, or a division or modulus.
pub fn is_forbidden_parent(parent: &LOption<Expr>) -> bool {
    let Some(parent) = parent.get() else {
        return false;
    };
    if get_type_q(parent).get().is_some() {
        return true;
    }
    match_app(parent, HDIV.get(), 6).is_some() || match_app(parent, HMOD.get(), 6).is_some()
}

/// The export of `isForbiddenParent`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Internalize.0.Lean.Meta.Grind.Arith.CommRing.isForbiddenParent",
    boxed
)]
pub fn entry_is_forbidden_parent(parent: LOption<Expr>) -> bool {
    is_forbidden_parent(&parent)
}

/// `isIneqParent parent?` (private): `a ≤ b` or `a < b`.
pub fn is_ineq_parent(parent: &LOption<Expr>) -> bool {
    let Some(parent) = parent.get() else {
        return false;
    };
    match_app(parent, LE.get(), 4).is_some() || match_app(parent, LT.get(), 4).is_some()
}

/// The export of `isIneqParent`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Internalize.0.Lean.Meta.Grind.Arith.CommRing.isIneqParent",
    boxed
)]
pub fn entry_is_ineq_parent(parent: LOption<Expr>) -> bool {
    is_ineq_parent(&parent)
}

/// `toInt? e` (private): `k` when `e` is the numeral `denoteInt k` (`OfNat.ofNat _ n _`, or
/// `-OfNat.ofNat _ n _` with `n ≠ 0` and the ring's `Neg` instance).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Internalize.0.Lean.Meta.Grind.Arith.CommRing.toInt?",
    boxed
)]
pub fn to_int_q(m: &mut RingM<'_>, e: Expr) -> Res<LOption<Int>> {
    let e = crate::meta::scoped::exports::instantiate_mvars_if_mvar_app(meta(goal(m)), e)?;
    if let Some(a) = match_app(&e, NEG.get(), 3) {
        let (i, a) = (a[1].clone(), a[2].clone());
        if !crate::sym::arith::reify::is_neg_inst(&mut super::arith_insts::RingArith(m), &i)? {
            return Ok(LOption::none());
        }
        let Some(b) = match_app(&a, OF_NAT.get(), 3) else {
            return Ok(LOption::none());
        };
        let Some(v) = crate::meta::lit_values::exports::get_nat_value_q(meta(goal(m)), &b[1])?
            .get()
            .cloned()
        else {
            return Ok(LOption::none());
        };
        if v.is_zero() {
            return Ok(LOption::none());
        }
        return Ok(LOption::some(Int::of_nat(&v).neg()));
    }
    if let Some(a) = match_app(&e, OF_NAT.get(), 3) {
        let Some(v) = crate::meta::lit_values::exports::get_nat_value_q(meta(goal(m)), &a[1])?
            .get()
            .cloned()
        else {
            return Ok(LOption::none());
        };
        return Ok(LOption::some(Int::of_nat(&v)));
    }
    Ok(LOption::none())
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
    let inv_fn = crate::sym::arith::functions::get_inv_fn(&mut super::arith_insts::RingArith(m))?;
    Ok(crate::data::vocab::expr::app_arg_bang(&inv_fn).ptr_eq(inst))
}

/// `pushInvFact expected proof` (private): a fact about a numeral inverse asserted without
/// preprocessing (the normalizer would rewrite `k * k⁻¹ = 1` to `True`).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Internalize.0.Lean.Meta.Grind.Arith.CommRing.pushInvFact", boxed, red_arg(x0, x1, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn push_inv_fact(m: &mut RingM<'_>, expected: Expr, proof: Expr) -> Res<()> {
    let expected = pre(goal(m), expected)?;
    let h = mk_expected_prop_hint(proof, expected.clone());
    crate::grind::goal_types::push_new_fact_core(goal(m), expected, h, Nat::small(0)).map(|_| ())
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
    if PersistentHashSet::<Expr>::cast_ref(get_comm_ring_state(m)?.inv_set()).contains(&a) {
        return Ok(());
    }
    let a2 = a.clone();
    modify_comm_ring_state(m, move |s| {
        let set = PersistentHashSet::<Expr>::cast_ref(s.inv_set())
            .clone()
            .insert(a2);
        s.with_inv_set(set.into_obj())
    });
    let r = ring.to_ring();
    let (u, ty) = (r.u().clone(), r.r#type().clone());
    if let Some(k) = to_int_q(m, a.clone())?.get().cloned() {
        if k == Int::from_i64(0) {
            let h = apps(cnst(INV_ZERO.get(), &u), [ty, field_inst]);
            return crate::grind::goal_types::push_eq(goal(m), e, a, h).map(|_| ());
        }
        if has_char(m)? {
            let ci = get_char_inst(m)?;
            let (char_inst, c) = (ci.fst().clone(), ci.snd().clone());
            let refl = crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
                .get()
                .clone();
            if c.is_zero() {
                let mul_fn = crate::sym::arith::functions::get_mul_fn(
                    &mut super::arith_insts::RingArith(m),
                )?;
                let one = crate::sym::arith::denote_expr::denote_num(
                    &mut super::arith_insts::RingArith(m),
                    &Int::from_i64(1),
                )?;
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
                push_inv_fact(m, expected, h)?;
            } else if k.emod(&Int::of_nat(&c)) == Int::from_i64(0) {
                let zero = crate::sym::arith::denote_expr::denote_num(
                    &mut super::arith_insts::RingArith(m),
                    &Int::from_i64(0),
                )?;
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
                push_inv_fact(m, expected, h)?;
            } else {
                let mul_fn = crate::sym::arith::functions::get_mul_fn(
                    &mut super::arith_insts::RingArith(m),
                )?;
                let one = crate::sym::arith::denote_expr::denote_num(
                    &mut super::arith_insts::RingArith(m),
                    &Int::from_i64(1),
                )?;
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
                push_inv_fact(m, expected, h)?;
            }
            return Ok(());
        }
    }
    let h = apps(cnst(INV_SPLIT.get(), &u), [ty, field_inst, a]);
    crate::grind::simp::push_new_fact(goal(m), h, Nat::small(0)).map(|_| ())
}

/// `processPowIdentityVars` (private): `x ^ p = x` for each new variable of a ring with
/// `PowIdentity α p`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Internalize.0.Lean.Meta.Grind.Arith.CommRing.processPowIdentityVars",
    boxed
)]
pub fn process_pow_identity_vars(m: &mut RingM<'_>) -> Res<()> {
    let pi_opt = get_comm_ring(m)?.pow_identity_inst_q().get().cloned();
    let Some(pi) = pi_opt else {
        return Ok(());
    };
    let (pow_identity_inst, cs_inst, p) = (
        pi.fst().clone(),
        pi.snd().fst().clone(),
        pi.snd().snd().clone(),
    );
    let st = get_comm_ring_state(m)?;
    let start = st.pow_identity_var_count().clone();
    let vars = PersistentArray::<Expr>::cast_ref(
        crate::grind::arith::comm_ring::types::comm_ring_state_vars(&st),
    )
    .clone();
    let size = PersistentArrayExt::size(&vars);
    if start >= Nat::small(size) {
        return Ok(());
    }
    let ring = get_comm_ring(m)?;
    let r = ring.to_ring();
    let ps = p.to_string();
    for i in start.to_small().unwrap_or(size)..size {
        let x = vars.get(i).cloned().unwrap_or_else(|| {
            // not a Lean exception: `panic_m`'s default, after its message.
            let _ = crate::grind::handles::panic_m::<()>(
                "PANIC at Lean.PersistentArray.get! Lean.Data.PersistentArray:178:41: index out of bounds",
            );
            Expr::bvar(Nat::small(0))
        });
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
    modify_comm_ring_state(m, move |s| s.with_pow_identity_var_count(Nat::small(size)));
    Ok(())
}

/// The `GoalM` lift and `MonadRingState` of the monads `processCast` runs at: `RingM` (its ring
/// state is its commutative ring state's) and `NonCommRingM`.
trait CastM<'a>: crate::sym::arith::monad::ArithM<'a> {
    fn goal_m(&mut self) -> &mut GoalM<'a>;
    fn get_ring_state(&mut self) -> Res<RingState>;
    fn modify_ring_state(&mut self, f: impl FnOnce(RingState) -> RingState);
}

impl<'b, 'a> CastM<'a> for RingArith<'b, 'a> {
    fn goal_m(&mut self) -> &mut GoalM<'a> {
        self.0.inner_mut()
    }
    fn get_ring_state(&mut self) -> Res<RingState> {
        Ok(comm_ring_state_to_ring(&get_comm_ring_state(self.0)?).clone())
    }
    fn modify_ring_state(&mut self, f: impl FnOnce(RingState) -> RingState) {
        modify_comm_ring_state(self.0, |s| {
            let rs = comm_ring_state_to_ring(&s).clone();
            comm_ring_state_with_to_ring(s, f(rs))
        });
    }
}

impl<'b, 'a> CastM<'a> for NcRingArith<'b, 'a> {
    fn goal_m(&mut self) -> &mut GoalM<'a> {
        self.0.inner_mut()
    }
    fn get_ring_state(&mut self) -> Res<RingState> {
        nc_get_ring_state(self.0)
    }
    fn modify_ring_state(&mut self, f: impl FnOnce(RingState) -> RingState) {
        modify_nc_ring_state(self.0, f);
    }
}

/// `pushNatCastFact ring intCastFn e` (private): `((a : Int) : α) = ↑a` for `e := ↑a`, asserted
/// without preprocessing (the normalizer rewrites `((a : Int) : α)` to `↑a`).
fn push_nat_cast_fact(g: &mut GoalM<'_>, ring: &Ring, int_cast_fn: &Expr, e: &Expr) -> Res<()> {
    let Some(a) = match_app(e, NAT_CAST.get(), 3) else {
        return Ok(());
    };
    let a = a[2].clone();
    let nat_cast_int = apps(
        Expr::r#const(NAT_CAST.get().clone(), List::from_vec(vec![Level::zero()])),
        [
            Expr::r#const(INT.get().clone(), List::nil()),
            Expr::r#const(INST_NAT_CAST_INT.get().clone(), List::nil()),
            a.clone(),
        ],
    );
    let eq = mk_eq(
        meta(g),
        Expr::app(int_cast_fn.clone(), nat_cast_int),
        e.clone(),
    )?;
    let expected = pre(g, eq)?;
    let proof = apps(
        cnst(INT_CAST_NAT_CAST.get(), ring.u()),
        [ring.r#type().clone(), ring.ring_inst().clone(), a],
    );
    let h = mk_expected_prop_hint(proof, expected.clone());
    let generation = crate::grind::goal_types::get_generation(g, e)?;
    crate::grind::goal_types::push_new_fact_core(g, expected, h, generation).map(|_| ())
}

/// `processCast e` (private): a ring has two casts, and congruence relates only applications of
/// the same function, so `((a : Int) : α) = ↑a` is asserted for each cast `↑a` of a non-numeral
/// from `Nat`, once the ring also has a cast `↑m` of a non-numeral from `Int` (it relates nothing
/// else before). The casts from `Nat` seen before that are kept in `natCasts`.
fn process_cast<'a>(d: &mut impl CastM<'a>, e: &Expr) -> Res<()> {
    if let Some(args) = match_app(e, NAT_CAST.get(), 3) {
        let (inst, a) = (&args[1], &args[2]);
        if crate::sym::lit_values::is_nat_value(a) {
            return Ok(());
        }
        let key = ExprPtr::mk(e.clone());
        if PersistentHashSet::<ExprPtr>::cast_ref(d.get_ring_state()?.nat_cast_set()).contains(&key)
        {
            return Ok(());
        }
        let nat_cast_fn = crate::sym::arith::functions::get_nat_cast_fn(d)?;
        if !crate::data::vocab::expr::app_arg_bang(&nat_cast_fn).ptr_eq(inst) {
            return Ok(());
        }
        d.modify_ring_state(|s| {
            let set = PersistentHashSet::<ExprPtr>::cast_ref(s.nat_cast_set())
                .clone()
                .insert(key);
            s.with_nat_cast_set(set.into_obj())
        });
        if d.get_ring_state()?.has_int_cast() {
            let ring = d.get_ring()?;
            let int_cast_fn = crate::sym::arith::functions::get_int_cast_fn(d)?;
            push_nat_cast_fact(d.goal_m(), &ring, &int_cast_fn, e)
        } else {
            let e = e.clone();
            d.modify_ring_state(|s| {
                let casts = PersistentArray::<Expr>::cast_ref(s.nat_casts())
                    .clone()
                    .push(e);
                s.with_nat_casts(casts.into_obj())
            });
            Ok(())
        }
    } else if let Some(args) = match_app(e, INT_CAST.get(), 3) {
        let (inst, m) = (&args[1], &args[2]);
        if d.get_ring_state()?.has_int_cast() {
            return Ok(());
        }
        if crate::sym::lit_values::get_int_value(m).is_some() {
            return Ok(());
        }
        let int_cast_fn = crate::sym::arith::functions::get_int_cast_fn(d)?;
        if !crate::data::vocab::expr::app_arg_bang(&int_cast_fn).ptr_eq(inst) {
            return Ok(());
        }
        let nat_casts = PersistentArray::<Expr>::cast_ref(d.get_ring_state()?.nat_casts()).clone();
        d.modify_ring_state(|s| {
            s.with_has_int_cast(true)
                .with_nat_casts(PersistentArray::<Expr>::empty().into_obj())
        });
        let ring = d.get_ring()?;
        let int_cast_fn = crate::sym::arith::functions::get_int_cast_fn(d)?;
        for i in 0..PersistentArrayExt::size(&nat_casts) {
            let Some(e) = nat_casts.get(i).cloned() else {
                break;
            };
            push_nat_cast_fact(d.goal_m(), &ring, &int_cast_fn, &e)?;
        }
        Ok(())
    } else {
        Ok(())
    }
}

/// `internalizeCast e` (private): `processCast e` when `e` is a cast into a ring other than `Int`.
fn internalize_cast(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    let alpha = if let Some(args) = match_app(e, NAT_CAST.get(), 3) {
        args[0].clone()
    } else if let Some(args) = match_app(e, INT_CAST.get(), 3) {
        args[0].clone()
    } else {
        return Ok(());
    };
    if crate::data::vocab::expr::is_const_of(&alpha, INT.get()) {
        return Ok(());
    }
    if let Some(ring_id) = get_comm_ring_id(g, alpha.clone())?.get().cloned() {
        ring_m_run(g, ring_id, |m| process_cast(&mut RingArith(m), e))
    } else if let Some(ring_id) = get_non_comm_ring_id(g, alpha)?.get().cloned() {
        non_comm_ring_m_run(g, ring_id, |n| process_cast(&mut NcRingArith(n), e))
    } else {
        Ok(())
    }
}

/// `internalizeInv e` (private): `true` when `e` is a term `a⁻¹`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Internalize.0.Lean.Meta.Grind.Arith.CommRing.internalizeInv",
    boxed
)]
pub fn internalize_inv(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    let e2 = crate::meta::scoped::exports::instantiate_mvars_if_mvar_app(meta(g), e.clone())?;
    let Some(a) = match_app(&e2, INV.get(), 3) else {
        return Ok(false);
    };
    let (alpha, inst, a) = (a[0].clone(), a[1].clone(), a[2].clone());
    let Some(ring_id) = get_comm_ring_id(g, alpha)?.get().cloned() else {
        return Ok(true);
    };
    ring_m_run(g, ring_id, |m| process_inv(m, e, &inst, a))?;
    Ok(true)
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
    internalize_cast(g, &e)?;
    let Some(ty) = get_type_q(&e).get().cloned() else {
        return Ok(());
    };
    if is_forbidden_parent(&parent) {
        return Ok(());
    }
    if is_ineq_parent(&parent) && crate::grind::arith::cutsat::util::is_cutsat_type(g, ty.clone())?
    {
        return Ok(());
    }
    if let Some(ring_id) = get_comm_ring_id(g, ty.clone())?.get().cloned() {
        ring_m_run(g, ring_id.clone(), |m| {
            let Some(re) = reify_q(m, e.clone(), true)?.get().cloned() else {
                return Ok(());
            };
            let ids = ring_id.to_string();
            let e2 = e.clone();
            trace_goal(goal(m), CLS_INTERNALIZE.get(), move |_| {
                Ok(m!("[", of_text(&ids), "]: ", e2))
            })?;
            set_term_ring_id(m, e.clone())?;
            crate::grind::solver_ext::entry_mark_term(
                goal(m),
                ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(crate::lean_globals::lean::meta::tactic::grind::arith::comm_ring::types::RING_EXT.get().clone())),
                e.clone(),
            )?;
            modify_comm_ring_state(m, move |s| {
                let rs = crate::grind::arith::comm_ring::types::comm_ring_state_to_ring(&s).clone();
                let denote = PersistentHashMap::<ExprPtr, RingExpr>::cast_ref(rs.denote())
                    .clone()
                    .insert(ExprPtr::mk(e.clone()), re.clone());
                let entries = PersistentArray::<Prod<Expr, RingExpr>>::cast_ref(s.denote_entries())
                    .clone()
                    .push(Prod::new(e, re));
                crate::grind::arith::comm_ring::types::comm_ring_state_with_to_ring(
                    s,
                    rs.with_denote(denote.into_obj()),
                )
                .with_denote_entries(entries.into_obj())
            });
            process_pow_identity_vars(m)
        })
    } else if let Some(id) = get_comm_semiring_id(g, ty.clone())?.get().cloned() {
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
            crate::grind::solver_ext::entry_mark_term(
                s.inner_mut(),
                ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(crate::lean_globals::lean::meta::tactic::grind::arith::comm_ring::types::RING_EXT.get().clone())),
                e.clone(),
            )?;
            modify_semiring_state(s, move |st| {
                let denote = PersistentHashMap::<ExprPtr, RingExpr>::cast_ref(
                    crate::grind::arith::comm_ring::types::comm_semiring_state_denote(&st),
                )
                .clone()
                .insert(ExprPtr::mk(e), re);
                crate::grind::arith::comm_ring::types::comm_semiring_state_with_denote(
                    st,
                    denote.into_obj(),
                )
            });
            Ok(())
        })
    } else if let Some(id) = get_non_comm_ring_id(g, ty.clone())?.get().cloned() {
        non_comm_ring_m_run(g, id.clone(), |n| {
            let Some(re) = ncreify_q(n, e.clone(), true)?.get().cloned() else {
                return Ok(());
            };
            let ids = id.to_string();
            let e2 = e.clone();
            trace_goal(n.inner_mut(), CLS_INTERNALIZE.get(), move |_| {
                Ok(m!("(non-comm) ring [", of_text(&ids), "]: ", e2))
            })?;
            set_term_non_comm_ring_id(n, e.clone())?;
            crate::grind::solver_ext::entry_mark_term(
                n.inner_mut(),
                ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(crate::lean_globals::lean::meta::tactic::grind::arith::comm_ring::types::RING_EXT.get().clone())),
                e.clone(),
            )?;
            modify_nc_ring_state(n, move |st| {
                let denote = PersistentHashMap::<ExprPtr, RingExpr>::cast_ref(st.denote())
                    .clone()
                    .insert(ExprPtr::mk(e), re);
                st.with_denote(denote.into_obj())
            });
            Ok(())
        })
    } else if let Some(id) = get_non_comm_semiring_id(g, ty)?.get().cloned() {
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
            crate::grind::solver_ext::entry_mark_term(
                n.inner_mut(),
                ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(crate::lean_globals::lean::meta::tactic::grind::arith::comm_ring::types::RING_EXT.get().clone())),
                e.clone(),
            )?;
            modify_nc_semiring_state(n, move |st| {
                let denote = PersistentHashMap::<ExprPtr, RingExpr>::cast_ref(st.denote())
                    .clone()
                    .insert(ExprPtr::mk(e), re);
                st.with_denote(denote.into_obj())
            });
            Ok(())
        })
    } else {
        Ok(())
    }
}
