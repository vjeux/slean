//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/Grind/Order/Internalize.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the order solver's internalization of
//! inequalities (as normalized constraints `u ≤ v + k`) and offset terms (`e = a + k`), with
//! `Nat` terms adapted to `Int` (and the nodes of adapted terms mapped back to their `Nat` terms:
//! `toNatTerm?`, `mkNode.getNatTerm?`). The ring normalizations (`mkCommRingCnstr?`,
//! `mkNonCommRingCnstr?`, `toOffsetTermCommRing?`, `toOffsetTermNonCommRing?`) run in
//! `RingM.run`/`NonCommRingM.run`.
//!
//! Safe code over lean-types handles; entries from
//! export!.

use super::assert::{
    add_edge, propagate_eq_false, propagate_eq_true, propagate_self_eq_false,
    propagate_self_eq_true,
};
use super::order_m::CompatOrder as Order;
use super::order_m::{
    cnstr_get_weight, get_dist_q, get_order, get_prime, get_struct, get_struct_id, has_lt,
    modify_struct_with, modify_with, node_map, nodes, run, weight_add, weight_is_neg, weight_le,
};
use crate::grind::handles::{Res, grind, grind_ctx, meta, sym, trace};
use crate::grind::meta_calls::mk_eq_refl;
use crate::m;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::monad::MonadHandle;
use lean_obj::{Int, Nat, Value};
use lean_types::init::grind::ring::comm_solver::{Poly, PolyView};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::non_comm_ring_m::Context as NcContext;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::ring_m::Context as RingContext;
use lean_types::lean::meta::tactic::grind::order::internalize::OffsetTermResult;
use lean_types::lean::meta::tactic::grind::order::types::{
    Cnstr, CnstrKind, Struct, TermMapEntry, Weight,
};
use lean_types::monad::{GoalM, NonCommRingM, OrderM, RingM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt};

name! {
    EQ = "Eq",
    LE = "LE.le",
    LT = "LT.lt",
    HADD = "HAdd.hAdd",
    HSUB = "HSub.hSub",
    HMUL_NT = "HMul.hMul",
    HDIV_NT = "HDiv.hDiv",
    HMOD_NT = "HMod.hMod",
    HPOW_NT = "HPow.hPow",
    OF_NAT = "OfNat.ofNat",
    HSMUL = "HSMul.hSMul",
    NAT_CAST_FN = "Nat.cast",
    NAT_CAST = "NatCast.natCast",
    TO_Q = "Lean.Grind.IntModule.OfNatModule.toQ",
    LE_NORM0 = "Lean.Grind.CommRing.le_norm0",
    LT_NORM0 = "Lean.Grind.CommRing.lt_norm0",
    EQ_NORM0 = "Lean.Grind.CommRing.eq_norm0",
    LE_OF_OFFSET_EQ_1_K = "Lean.Grind.Order.le_of_offset_eq_1_k",
    LE_OF_OFFSET_EQ_2_K = "Lean.Grind.Order.le_of_offset_eq_2_k",
    TOINT_LT_EQ = "Nat.ToInt.lt_eq",
    TOINT_LE_EQ = "Nat.ToInt.le_eq",
    NAT = "Nat",
    CLS_TERM = "grind.order.internalize.term",
    CLS_INTERNALIZE = "grind.order.internalize",
}

fn app_n(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

fn konst(n: &Name, us: Vec<lean_types::lean::level::Level>) -> Expr {
    Expr::r#const(n.clone(), List::from_vec(us))
}

/// `Option.get!` of an instance the order's classification guarantees (unreachable `none`).
fn get_bang(o: &LOption<Expr>) -> Res<Expr> {
    match o.get() {
        Some(e) => Ok(e.clone()),
        None => crate::grind::handles::panic_m(
            "PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none",
        ),
    }
}

/// `getType? e`: the carrier type of an order atom or constraint (equalities only between
/// arithmetic terms, sums and differences only when homogeneous: `homoType?`).
pub fn get_type_q(e: &Expr) -> Option<Expr> {
    let (head, args) = spine(e);
    if let Some([alpha, lhs, rhs]) = app_of(&head, &args, EQ.get(), 3) {
        return if crate::grind::arith::util::is_arith_term(lhs)
            || crate::grind::arith::util::is_arith_term(rhs)
        {
            Some(alpha.clone())
        } else {
            None
        };
    }
    for f in [HADD.get(), HSUB.get()] {
        if let Some(a) = app_of(&head, &args, f, 6) {
            return crate::sym::arith::classify::homo_type_q(&a[0], &a[1], &a[2]);
        }
    }
    for (f, n) in [(LE.get(), 4), (LT.get(), 4), (OF_NAT.get(), 3)] {
        if let Some(a) = app_of(&head, &args, f, n) {
            return Some(a[0].clone());
        }
    }
    None
}

/// `getType?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.getType?",
    boxed
)]
pub fn entry_get_type_q(e: &Expr) -> LOption<Expr> {
    LOption::from_option(get_type_q(e))
}

/// `isForbiddenParent parent?`: linarith's virtual parent, an arithmetic parent other than an
/// equality, or `•`/casts/`OfNatModule.toQ`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.isForbiddenParent",
    boxed
)]
pub fn is_forbidden_parent(parent: &LOption<Expr>) -> bool {
    if crate::grind::arith::util::is_int_module_virtual_parent(parent) {
        return true;
    }
    let Some(p) = parent.get() else {
        return false;
    };
    let (head, args) = spine(p);
    if app_of(&head, &args, EQ.get(), 3).is_some() {
        return false;
    }
    get_type_q(p).is_some()
        || app_of(&head, &args, HSMUL.get(), 6).is_some()
        || app_of(&head, &args, NAT_CAST_FN.get(), 3).is_some()
        || app_of(&head, &args, NAT_CAST.get(), 3).is_some()
        || app_of(&head, &args, TO_Q.get(), 3).is_some()
}

/// `split p`: `p ≤ 0` as `lhs ≤ rhs + c` with the positive monomials on the left.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.split"
)]
pub fn split(p: Poly) -> Prod<Poly, Prod<Poly, Int>> {
    let (l, r, c) = split_rec(&p);
    Prod::new(l, Prod::new(r, c))
}

fn split_rec(p: &Poly) -> (Poly, Poly, Int) {
    match p.view() {
        PolyView::Add { k, v, p } => {
            let (lhs, rhs, c) = split_rec(p);
            if *k < Int::from_i64(0) {
                (lhs, Poly::add(k.neg(), v.clone(), rhs), c)
            } else {
                (Poly::add(k.clone(), v.clone(), lhs), rhs, c)
            }
        }
        PolyView::Num { k } => (
            Poly::num(Int::from_i64(0)),
            Poly::num(Int::from_i64(0)),
            k.neg(),
        ),
        PolyView::_Phantom(..) => (
            Poly::num(Int::from_i64(0)),
            Poly::num(Int::from_i64(0)),
            Int::from_i64(0),
        ),
    }
}

/// `mkRel s kind lhs rhs`.
pub fn mk_rel(s: &Order, kind: CnstrKind, lhs: Expr, rhs: Expr) -> Res<Expr> {
    let rel = match kind {
        CnstrKind::Le => s.le_fn().clone(),
        CnstrKind::Lt => get_bang(s.lt_fn_q())?,
    };
    Ok(app_n(rel, [lhs, rhs]))
}

/// `mkLeNorm0 s ringInst lhs rhs`.
pub fn mk_le_norm0(s: &Order, ring_inst: Expr, lhs: Expr, rhs: Expr) -> Expr {
    app_n(
        konst(LE_NORM0.get(), vec![s.u().clone()]),
        [s.r#type().clone(), ring_inst, s.le_inst().clone(), lhs, rhs],
    )
}

/// `mkLtNorm0 s ringInst lhs rhs`.
pub fn mk_lt_norm0(s: &Order, ring_inst: Expr, lhs: Expr, rhs: Expr) -> Res<Expr> {
    let lt = get_bang(s.lt_inst_q())?;
    Ok(app_n(
        konst(LT_NORM0.get(), vec![s.u().clone()]),
        [s.r#type().clone(), ring_inst, lt, lhs, rhs],
    ))
}

/// `mkEqNorm0 s ringInst lhs rhs`.
pub fn mk_eq_norm0(s: Order, ring_inst: Expr, lhs: Expr, rhs: Expr) -> Expr {
    app_n(
        konst(EQ_NORM0.get(), vec![s.u().clone()]),
        [s.r#type().clone(), ring_inst, lhs, rhs],
    )
}

/// `mkCnstr? e kind lhs rhs`: the normalized constraint (through the order's ring, if any).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.mkCnstr?", boxed, repr(x1 = u8))]
pub fn mk_cnstr_q(
    m: &mut OrderM<'_>,
    e: Expr,
    kind: CnstrKind,
    lhs: Expr,
    rhs: Expr,
) -> Res<LOption<Cnstr<Expr>>> {
    let s = get_order(m)?;
    if let Some(ring_id) = s.ring_id_q().get().cloned() {
        let g = m.inner_mut();
        if s.is_comm_ring() {
            let ctx = RingContext::mk(ring_id, false);
            let mut r = RingM::new(&ctx, g.reborrow());
            return mk_comm_ring_cnstr_q(&mut r, s, kind, lhs, rhs);
        }
        let ctx = NcContext::mk(ring_id);
        let mut r = NonCommRingM::new(&ctx, g.reborrow());
        return mk_non_comm_ring_cnstr_q(&mut r, s, kind, lhs, rhs);
    }
    Ok(LOption::some(Cnstr::mk(
        kind,
        lhs,
        rhs,
        Int::from_i64(0),
        e,
        LOption::none(),
    )))
}

/// `setStructId e`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.setStructId", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn set_struct_id(m: &mut OrderM<'_>, e: Expr) -> Res<()> {
    let id = get_struct_id(m)?;
    modify_with(m.inner_mut(), |s| {
        let map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.expr_to_struct_id())
            .clone()
            .insert(ExprPtr::mk(e), id);
        s.with_expr_to_struct_id(map.into_obj())
    });
    Ok(())
}

/// `updateTermMap e eNew h α`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.updateTermMap", boxed, red_arg(x0, x1, x2, x3, x4 borrowed, void), red_arg_boxed)]
pub fn update_term_map(g: &mut GoalM<'_>, e: Expr, e_new: Expr, h: Expr, alpha: Expr) -> Res<()> {
    modify_with(g, |s| {
        let tm = PersistentHashMap::<ExprPtr, TermMapEntry>::cast_ref(s.term_map())
            .clone()
            .insert(
                ExprPtr::mk(e.clone()),
                TermMapEntry::mk(e_new.clone(), h.clone(), alpha),
            );
        let tmi = PersistentHashMap::<ExprPtr, Prod<Expr, Expr>>::cast_ref(s.term_map_inv())
            .clone()
            .insert(ExprPtr::mk(e_new), Prod::new(e, h));
        s.with_term_map(tm.into_obj())
            .with_term_map_inv(tmi.into_obj())
    });
    Ok(())
}

/// `toNatTerm? e`: the `Nat` term `a` whose translation by `Arith.Cutsat.natToInt` may be the
/// `Int` term `e`. Each case undoes a case of `natToInt'`; types and instances are not checked, so
/// `a` is only a candidate: the caller checks that `natToInt a` is `e`.
pub fn to_nat_term_q(e: &Expr) -> Option<Expr> {
    use crate::data::vocab::expr3::{mk_nat_add, mk_nat_div, mk_nat_mod, mk_nat_mul, mk_nat_pow};
    let (head, args) = spine(e);
    if let Some([_, _, _, _, a, b]) = app_of(&head, &args, HADD.get(), 6) {
        return Some(mk_nat_add(to_nat_term_q(a)?, to_nat_term_q(b)?));
    }
    if let Some([_, _, _, _, a, b]) = app_of(&head, &args, HMUL_NT.get(), 6) {
        return Some(mk_nat_mul(to_nat_term_q(a)?, to_nat_term_q(b)?));
    }
    if let Some([_, _, _, _, a, b]) = app_of(&head, &args, HDIV_NT.get(), 6) {
        return Some(mk_nat_div(to_nat_term_q(a)?, to_nat_term_q(b)?));
    }
    if let Some([_, _, _, _, a, b]) = app_of(&head, &args, HMOD_NT.get(), 6) {
        return Some(mk_nat_mod(to_nat_term_q(a)?, to_nat_term_q(b)?));
    }
    if let Some([_, _, _, _, a, k]) = app_of(&head, &args, HPOW_NT.get(), 6) {
        return Some(mk_nat_pow(to_nat_term_q(a)?, k.clone()));
    }
    if let Some([_, _, a]) = app_of(&head, &args, NAT_CAST.get(), 3) {
        return Some(a.clone());
    }
    let n = crate::data::vocab::expr2::int_q(e).get().cloned()?;
    if n < lean_obj::Int::from_i64(0) {
        return None;
    }
    Some(crate::data::vocab::expr::mk_nat_lit(n.to_nat()))
}

/// `toNatTerm?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.toNatTerm?",
    boxed
)]
pub fn entry_to_nat_term_q(e: &Expr) -> LOption<Expr> {
    LOption::from_option(to_nat_term_q(e))
}

/// `mkNode.getOriginal? e`: the original of an auxiliary term, recording a natural cast of an
/// internalized term on the way, else the `Nat` term `natToInt` translated to `e`
/// (`getNatTerm?`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.mkNode.getOriginal?",
    boxed
)]
pub fn get_original_q(m: &mut OrderM<'_>, e: Expr) -> Res<LOption<Expr>> {
    let s = get_prime(m.inner_mut())?;
    if let Some(p) = PersistentHashMap::<ExprPtr, Prod<Expr, Expr>>::cast_ref(s.term_map_inv())
        .find(&ExprPtr::mk(e.clone()))
    {
        return Ok(LOption::some(p.fst().clone()));
    }
    let (head, args) = spine(&e);
    let Some([alpha, _, a]) = app_of(&head, &args, NAT_CAST.get(), 3) else {
        return get_nat_term_q(m, e);
    };
    let (alpha, a) = (alpha.clone(), a.clone());
    if crate::grind::goal_types::already_internalized(m.inner_mut(), &a)? {
        let h = mk_eq_refl(meta(m.inner_mut()), e.clone())?;
        update_term_map(m.inner_mut(), a.clone(), e, h, alpha)?;
        return Ok(LOption::some(a));
    }
    Ok(LOption::none())
}

/// `mkNode.getNatTerm? e`: the internalized `Nat` term `a` with `natToInt a` the node `e`,
/// recorded as `a ↦ e` in the term map (the node `↑a + ↑b` of `a + b ≤ c`, whose `adapt` recorded
/// only the inequality).
fn get_nat_term_q(m: &mut OrderM<'_>, e: Expr) -> Res<LOption<Expr>> {
    if !super::order_m::is_int(m)? {
        return Ok(LOption::none());
    }
    let Some(a) = to_nat_term_q(&e) else {
        return Ok(LOption::none());
    };
    let a = crate::sym::sym_m::share_common(sym(m.inner_mut()), a)?;
    if !crate::grind::goal_types::already_internalized(m.inner_mut(), &a)? {
        return Ok(LOption::none());
    }
    let r = crate::grind::arith::cutsat::nat::nat_to_int(m.inner_mut(), a.clone())?;
    let (e2, h) = (r.fst().clone(), r.snd().clone());
    if !e.ptr_eq(&e2) {
        return Ok(LOption::none());
    }
    let int = crate::sym::sym_m::get_int_expr(sym(m.inner_mut()))?;
    update_term_map(m.inner_mut(), a.clone(), e, h, int)?;
    Ok(LOption::some(a))
}

/// `mkNode.isZeroNumeral e` (private): `e` is the numeral `0` (`OfNat.ofNat _ 0 _`, the raw
/// literal).
fn is_zero_numeral(e: &Expr) -> bool {
    let (head, args) = crate::sym::expr_match::safe::spine(e);
    crate::sym::expr_match::safe::app_of(&head, &args, OF_NAT.get(), 3).is_some_and(|a| {
        matches!(a[1].view(), lean_types::lean::expr::ExprView::Lit { a0 }
            if matches!(a0.view(), lean_types::lean::expr::LiteralView::NatVal { val } if val.is_zero()))
    })
}

/// `mkNode e`: `e`'s node, created (with empty tables) on first use; in a ring, the first numeral
/// `0` becomes `zero?`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.mkNode",
    boxed
)]
pub fn mk_node(m: &mut OrderM<'_>, e: Expr) -> Res<Nat> {
    let s = get_struct(m)?;
    if let Some(id) = node_map(&s).find(&ExprPtr::mk(e.clone())) {
        return Ok(id.clone());
    }
    let node_id = Nat::small(PersistentArrayExt::size(nodes(&s)));
    let (e2, id2) = (e.clone(), node_id.clone());
    trace(m.inner_mut(), CLS_TERM.get(), |_| {
        Ok(m!(
            e2.clone(),
            " ↦ #",
            crate::core::rt::message::of_text(&id2.to_string())
        ))
    })?;
    let is_zero = is_zero_numeral(&e) && super::order_m::is_ring(m)?;
    let (e3, id3) = (e.clone(), node_id.clone());
    modify_struct_with(m, move |s: Struct| {
        let ns = nodes(&s).clone().push(e3.clone());
        let nm = node_map(&s).clone().insert(ExprPtr::mk(e3), id3);
        let peers = super::order_m::cnstr_peers(&s).clone().push(List::nil());
        let src = super::order_m::sources(&s)
            .clone()
            .push(PersistentHashMap::empty());
        let tgt = super::order_m::targets(&s)
            .clone()
            .push(PersistentHashMap::empty());
        let prf = super::order_m::proofs(&s)
            .clone()
            .push(PersistentHashMap::empty());
        s.with_nodes(ns.into_obj())
            .with_node_map(nm.into_obj())
            .with_cnstr_peers(peers.into_obj())
            .with_sources(src.into_obj())
            .with_targets(tgt.into_obj())
            .with_proofs(prf.into_obj())
    });
    if is_zero && get_struct(m)?.zero_q().get().is_none() {
        let id = node_id.clone();
        modify_struct_with(m, move |s: Struct| {
            let fixed = super::order_m::fixed(&s)
                .clone()
                .insert(lean_obj::Int::from_i64(0), List::from_vec(vec![id.clone()]));
            s.with_zero_q(LOption::some(id))
                .with_fixed(fixed.into_obj())
        });
    }
    set_struct_id(m, e.clone())?;
    if crate::grind::goal_types::already_internalized(m.inner_mut(), &e)? {
        crate::grind::solver_ext::entry_mark_term(
            m.inner_mut(),
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
                crate::lean_globals::lean::meta::tactic::grind::order::types::ORDER_EXT
                    .get()
                    .clone(),
            )),
            e.clone(),
        )?;
    }
    let original = get_original_q(m, e)?;
    if let Some(e2) = original.get().cloned() {
        crate::grind::solver_ext::entry_mark_term(
            m.inner_mut(),
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
                crate::lean_globals::lean::meta::tactic::grind::order::types::ORDER_EXT
                    .get()
                    .clone(),
            )),
            e2,
        )?;
    }
    Ok(node_id)
}

/// `ps.modify i (x :: ·)`: unchanged when `i` is out of range.
fn parr_modify_list(
    ps: &PersistentArray<List<Nat>>,
    i: &Nat,
    x: Nat,
) -> PersistentArray<List<Nat>> {
    match i.to_small().and_then(|j| ps.get(j).cloned()) {
        Some(l) => crate::data::data::persistent_array::set(ps.clone(), i, List::cons(x, l)),
        None => ps.clone(),
    }
}

/// `internalizeCnstr e kind lhs rhs`: the constraint's nodes, then its truth value when the
/// graph already decides it, else its registration for propagation.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.internalizeCnstr", boxed, repr(x1 = u8))]
pub fn internalize_cnstr(
    m: &mut OrderM<'_>,
    e: Expr,
    kind: CnstrKind,
    lhs: Expr,
    rhs: Expr,
) -> Res<()> {
    let Some(c) = mk_cnstr_q(m, e.clone(), kind, lhs, rhs)?.get().cloned() else {
        return Ok(());
    };
    let c2 = c.clone();
    trace(m.inner_mut(), CLS_INTERNALIZE.get(), |_| {
        Ok(m!(
            c2.u().clone(),
            ", ",
            c2.v().clone(),
            ", ",
            crate::core::rt::message::of_text(&c2.k().to_string())
        ))
    })?;
    if crate::grind::types_misc::is_debug_enabled(grind(m.inner_mut()))?
        && let Some(h) = c.h_q().get()
    {
        // `check h` (`transparency := .all`, `TransparencyMode.all` = 0).
        crate::meta::check::exports::check(
            meta(m.inner_mut()),
            h.clone(),
            lean_types::init::meta_types::TransparencyMode::from_repr(0),
        )?;
    }
    let u = mk_node(m, c.u().clone())?;
    let v = mk_node(m, c.v().clone())?;
    let c: Cnstr<Nat> = Cnstr::mk(
        c.kind(),
        u.clone(),
        v.clone(),
        c.k().clone(),
        c.e().clone(),
        c.h_q().clone(),
    );
    let k2 = cnstr_get_weight(&c);
    if u == v {
        return if weight_is_neg(&k2) {
            propagate_self_eq_false(m, c, e)
        } else {
            propagate_self_eq_true(m, c, e)
        };
    }
    if let Some(k) = get_dist_q(m, &u, &v)?.get().cloned()
        && weight_le(&k, &k2)
    {
        return propagate_eq_true(m, c, e, &u, &v, &k2);
    }
    if let Some(k) = get_dist_q(m, &v, &u)?.get().cloned()
        && weight_is_neg(&weight_add(&k, &k2))
    {
        return propagate_eq_false(m, c, e, &v, &u, &k2);
    }
    set_struct_id(m, e.clone())?;
    modify_struct_with(m, move |s: Struct| {
        let cs = super::order_m::cnstrs(&s)
            .clone()
            .insert(ExprPtr::mk(e.clone()), c.clone());
        let of = PersistentHashMap::<Prod<Nat, Nat>, List<Prod<Cnstr<Nat>, Expr>>>::cast_ref(
            s.cnstrs_of(),
        )
        .clone();
        let key = Prod::new(u.clone(), v.clone());
        let cs_q = of.find(&key).cloned();
        let peers = if cs_q.is_some() || of.contains(&Prod::new(v.clone(), u.clone())) {
            super::order_m::cnstr_peers(&s).clone()
        } else {
            let peers = super::order_m::cnstr_peers(&s);
            let peers = parr_modify_list(peers, &u, v.clone());
            parr_modify_list(&peers, &v, u.clone())
        };
        let entry = Prod::new(c, e);
        let l = List::cons(entry, cs_q.unwrap_or_else(List::nil));
        let of = of.insert(key, l);
        s.with_cnstrs(cs.into_obj())
            .with_cnstrs_of(of.into_obj())
            .with_cnstr_peers(peers.into_obj())
    });
    Ok(())
}

/// `toOffsetTerm? e`: `e = a + k` through the order's ring (partial orders only).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.toOffsetTerm?",
    boxed
)]
pub fn to_offset_term_q(m: &mut OrderM<'_>, e: Expr) -> Res<LOption<OffsetTermResult>> {
    let s = get_order(m)?;
    if s.is_partial_inst_q().get().is_none() {
        return Ok(LOption::none());
    }
    let Some(ring_id) = s.ring_id_q().get().cloned() else {
        return Ok(LOption::none());
    };
    let g = m.inner_mut();
    if s.is_comm_ring() {
        let ctx = RingContext::mk(ring_id, false);
        let mut r = RingM::new(&ctx, g.reborrow());
        return to_offset_term_comm_ring_q(&mut r, e);
    }
    let ctx = NcContext::mk(ring_id);
    let mut r = NonCommRingM::new(&ctx, g.reborrow());
    to_offset_term_non_comm_ring_q(&mut r, e)
}

/// `internalizeTerm e`: the offset term `e = a + k` as the edges `e -(k)-> a` and `a -(-k)-> e`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.internalizeTerm",
    boxed
)]
pub fn internalize_term(m: &mut OrderM<'_>, e: Expr) -> Res<()> {
    let Some(r) = to_offset_term_q(m, e.clone())?.get().cloned() else {
        return Ok(());
    };
    if lean_glue::instances::lean_expr_eqv(e.obj(), r.a().obj()) && *r.k() == Int::from_i64(0) {
        return Ok(());
    }
    let x = mk_node(m, e.clone())?;
    let y = mk_node(m, r.a().clone())?;
    let k = crate::sym::arith::to_expr::int_to_expr(r.k());
    let p1 = crate::grind::order::proof::mk_ord_ring_prefix(m, LE_OF_OFFSET_EQ_1_K.get().clone())?;
    let h1 = app_n(p1, [e.clone(), r.a().clone(), k.clone(), r.h().clone()]);
    add_edge(
        m,
        x.clone(),
        y.clone(),
        Weight::mk(r.k().clone(), false),
        h1,
    )?;
    let p2 = crate::grind::order::proof::mk_ord_ring_prefix(m, LE_OF_OFFSET_EQ_2_K.get().clone())?;
    let h2 = app_n(p2, [e, r.a().clone(), k, r.h().clone()]);
    add_edge(m, y, x, Weight::mk(r.k().neg(), false), h2)
}

/// `adaptNat.adaptCnstr lhs rhs isLT`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.adaptNat.adaptCnstr",
    boxed
)]
pub fn adapt_cnstr(g: &mut GoalM<'_>, e: Expr, lhs: Expr, rhs: Expr, is_lt: bool) -> Res<Expr> {
    let r1 = crate::grind::arith::cutsat::nat::nat_to_int(g, lhs.clone())?;
    let (lhs2, h1) = (r1.fst().clone(), r1.snd().clone());
    let r2 = crate::grind::arith::cutsat::nat::nat_to_int(g, rhs.clone())?;
    let (rhs2, h2) = (r2.fst().clone(), r2.snd().clone());
    let e_new = if is_lt {
        crate::data::vocab::expr3::mk_int_lt(lhs2.clone(), rhs2.clone())
    } else {
        crate::data::vocab::expr3::mk_int_le(lhs2.clone(), rhs2.clone())
    };
    let thm = if is_lt {
        TOINT_LT_EQ.get()
    } else {
        TOINT_LE_EQ.get()
    };
    let h = app_n(konst(thm, vec![]), [lhs, rhs, lhs2, rhs2, h1, h2]);
    let int = crate::sym::sym_m::get_int_expr(sym(g))?;
    update_term_map(g, e, e_new.clone(), h, int)?;
    Ok(e_new)
}

/// `adaptNat.adaptTerm`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.adaptNat.adaptTerm",
    boxed
)]
pub fn adapt_term(g: &mut GoalM<'_>, e: Expr) -> Res<Expr> {
    let r = crate::grind::arith::cutsat::nat::nat_to_int(g, e.clone())?;
    let (e_new, h) = (r.fst().clone(), r.snd().clone());
    let int = crate::sym::sym_m::get_int_expr(sym(g))?;
    update_term_map(g, e, e_new.clone(), h, int)?;
    Ok(e_new)
}

/// `adaptNat e`: the `Int` version of a `Nat` atom or constraint (cached in the term map).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.adaptNat",
    boxed
)]
pub fn adapt_nat(g: &mut GoalM<'_>, e: Expr) -> Res<Expr> {
    let s = get_prime(g)?;
    if let Some(entry) = PersistentHashMap::<ExprPtr, TermMapEntry>::cast_ref(s.term_map())
        .find(&ExprPtr::mk(e.clone()))
    {
        return Ok(entry.e().clone());
    }
    let (head, args) = spine(&e);
    if let Some([_, _, lhs, rhs]) = app_of(&head, &args, LE.get(), 4) {
        let (lhs, rhs) = (lhs.clone(), rhs.clone());
        return adapt_cnstr(g, e, lhs, rhs, false);
    }
    if let Some([_, _, lhs, rhs]) = app_of(&head, &args, LT.get(), 4) {
        let (lhs, rhs) = (lhs.clone(), rhs.clone());
        return adapt_cnstr(g, e, lhs, rhs, true);
    }
    if app_of(&head, &args, HADD.get(), 6).is_some()
        || app_of(&head, &args, HSUB.get(), 6).is_some()
        || app_of(&head, &args, OF_NAT.get(), 3).is_some()
    {
        return adapt_term(g, e);
    }
    Ok(e)
}

/// `adapt α e`: `Nat` atoms and constraints moved to `Int`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.adapt",
    boxed
)]
pub fn adapt(g: &mut GoalM<'_>, alpha: Expr, e: Expr) -> Res<Prod<Expr, Expr>> {
    if lean_glue::instances::lean_expr_eqv(alpha.obj(), konst(NAT.get(), vec![]).obj()) {
        let e_new = adapt_nat(g, e)?;
        let int = crate::sym::sym_m::get_int_expr(sym(g))?;
        return Ok(Prod::new(int, e_new));
    }
    Ok(Prod::new(alpha, e))
}

/// `alreadyInternalizedHere e`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.alreadyInternalizedHere", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn already_internalized_here(m: &mut OrderM<'_>, e: &Expr) -> Res<bool> {
    let s = get_struct(m)?;
    let k = ExprPtr::mk(e.clone());
    Ok(super::order_m::cnstrs(&s).contains(&k) || node_map(&s).contains(&k))
}

/// `internalize e parent?`: the order solver's internalization hook. The parent is checked before
/// `adapt`, which records the `Nat` translations in the term map.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.internalize", boxed)]
pub fn internalize(g: &mut GoalM<'_>, e: Expr, parent: &LOption<Expr>) -> Res<()> {
    if !grind_ctx(g).config().order() {
        return Ok(());
    }
    let Some(alpha) = get_type_q(&e) else {
        return Ok(());
    };
    if is_forbidden_parent(parent) {
        return Ok(());
    }
    let r = adapt(g, alpha, e)?;
    let (alpha, e) = (r.fst().clone(), r.snd().clone());
    let Some(struct_id) = super::struct_id::get_struct_id(g, alpha)?.get().cloned() else {
        return Ok(());
    };
    run(g, struct_id, |m| {
        if already_internalized_here(m, &e)? {
            return Ok(());
        }
        let (head, args) = spine(&e);
        if let Some([_, _, lhs, rhs]) = app_of(&head, &args, LE.get(), 4) {
            let (lhs, rhs) = (lhs.clone(), rhs.clone());
            return internalize_cnstr(m, e.clone(), CnstrKind::Le, lhs, rhs);
        }
        if let Some([_, _, lhs, rhs]) = app_of(&head, &args, LT.get(), 4) {
            let (lhs, rhs) = (lhs.clone(), rhs.clone());
            if has_lt(m)? {
                return internalize_cnstr(m, e.clone(), CnstrKind::Lt, lhs, rhs);
            }
            return Ok(());
        }
        if app_of(&head, &args, HADD.get(), 6).is_some()
            || app_of(&head, &args, HSUB.get(), 6).is_some()
            || app_of(&head, &args, OF_NAT.get(), 3).is_some()
        {
            return internalize_term(m, e.clone());
        }
        Ok(())
    })
}

/// `mkCnstrNorm0 s ringInst kind lhs rhs` (pure): the `≤` or `<` normalization proof. A missing
/// `<` instance is `Option.get!`'s panic and `default`, as in Lean.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.mkCnstrNorm0", boxed, repr(x2 = u8))]
pub fn mk_cnstr_norm0(
    s: Order,
    ring_inst: Expr,
    kind: lean_types::lean::meta::tactic::grind::order::types::CnstrKind,
    lhs: Expr,
    rhs: Expr,
) -> Expr {
    use lean_types::lean::meta::tactic::grind::order::types::CnstrKind;
    match kind {
        CnstrKind::Le => mk_le_norm0(&s, ring_inst, lhs, rhs),
        CnstrKind::Lt => {
            let lt = match s.lt_inst_q().get() {
                Some(e) => e.clone(),
                None => ::lean_obj::retype(slean_init::core_data::init::prelude::panic(
                    ::lean_obj::retype_ref(
                        crate::lean_globals::lean::expr::INST_INHABITED_EXPR.get(),
                    ),
                    lean_obj::LString::new(
                        "PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none",
                    ),
                )),
            };
            app_n(
                konst(LT_NORM0.get(), vec![s.u().clone()]),
                [s.r#type().clone(), ring_inst, lt, lhs, rhs],
            )
        }
    }
}

/// `mkDenote0 s kind lhs rhs` at a ring monad: `rel lhs (rhs + 0)` (`getAddFn`, then
/// `getIntCastFn`).
fn mk_denote0<'a, A: crate::sym::arith::monad::ArithM<'a>>(
    d: &mut A,
    s: &Order,
    kind: CnstrKind,
    lhs: Expr,
    rhs: Expr,
) -> Res<Expr> {
    let add = crate::sym::arith::functions::get_add_fn(d)?;
    let int_cast = crate::sym::arith::functions::get_int_cast_fn(d)?;
    let zero = Expr::app(
        int_cast,
        crate::data::vocab::expr3::mk_int_lit(&Int::from_i64(0)),
    );
    mk_rel(s, kind, lhs, app_n(add, [rhs, zero]))
}

/// The ring's `ringInst` (`(← getRing).ringInst`).
fn ring_inst_of<'a, A: crate::sym::arith::monad::ArithM<'a>>(d: &mut A) -> Res<Expr> {
    use lean_types::lean::meta::sym::arith::types::RingApi as _;
    Ok(d.get_ring()?.ring_inst().clone())
}

/// The constraint of two terms that are not arithmetic: `lhs ≤ rhs + 0` (or `<`), proved by
/// `mkCnstrNorm0`.
fn non_arith_cnstr<'a, A: crate::sym::arith::monad::ArithM<'a>>(
    d: &mut A,
    s: &Order,
    kind: CnstrKind,
    lhs: Expr,
    rhs: Expr,
) -> Res<LOption<Cnstr<Expr>>> {
    let e = mk_denote0(d, s, kind, lhs.clone(), rhs.clone())?;
    let ring_inst = ring_inst_of(d)?;
    let h = mk_cnstr_norm0(s.clone(), ring_inst, kind, lhs.clone(), rhs.clone());
    Ok(LOption::some(Cnstr::mk(
        kind,
        lhs,
        rhs,
        Int::from_i64(0),
        e,
        LOption::some(h),
    )))
}

/// `mkCommRingCnstr? s kind lhs rhs` (in `RingM`): `lhs - rhs` as a polynomial, split into
/// `lhs' ≤ rhs' + k` with the positive monomials on the left, denoted and shared, with the
/// `le_iff`/`lt_iff` proof.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.mkCommRingCnstr?", boxed, repr(x1 = u8))]
pub fn mk_comm_ring_cnstr_q(
    m: &mut RingM<'_>,
    s: Order,
    kind: CnstrKind,
    lhs: Expr,
    rhs: Expr,
) -> Res<LOption<Cnstr<Expr>>> {
    use crate::grind::arith::comm_ring::arith_insts::RingArith;
    use lean_types::init::grind::ring::comm_solver::Expr as RingExpr;
    if !crate::grind::arith::util::is_arith_term(&lhs)
        && !crate::grind::arith::util::is_arith_term(&rhs)
    {
        return non_arith_cnstr(&mut RingArith(m), &s, kind, lhs, rhs);
    }
    let Some(lhs) = crate::grind::arith::comm_ring::reify::reify_q(m, lhs, false)?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let Some(rhs) = crate::grind::arith::comm_ring::reify::reify_q(m, rhs, false)?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let Some(p) = crate::grind::arith::comm_ring::safe_poly::expr_to_poly_m_q(
        m,
        RingExpr::sub(lhs.clone(), rhs.clone()),
    )?
    .get()
    .cloned() else {
        return Ok(LOption::none());
    };
    let (lhs2, rhs2, k) = {
        let r = split(p);
        (
            r.fst().clone(),
            r.snd().fst().clone(),
            r.snd().snd().clone(),
        )
    };
    let lhs2 = crate::sym::arith::poly::poly_to_expr(&lhs2);
    let rhs2 = crate::sym::arith::poly::poly_to_expr(&rhs2);
    let u = crate::sym::arith::denote_expr::denote_ring_expr(&mut RingArith(m), &lhs2)?;
    let u = crate::sym::sym_m::share_common(sym(m.inner_mut()), u)?;
    let v = crate::sym::arith::denote_expr::denote_ring_expr(&mut RingArith(m), &rhs2)?;
    let v = crate::sym::sym_m::share_common(sym(m.inner_mut()), v)?;
    let rhs2 = RingExpr::add(rhs2, RingExpr::int_cast(k.clone()));

    use lean_types::lean::meta::sym::arith::types::OrderApi as _;

    let h = match kind {
        CnstrKind::Le => crate::grind::arith::comm_ring::proof::mk_le_iff_proof(
            m,
            s.le_inst().clone(),
            get_bang(s.lt_inst_q())?,
            s.is_preorder_inst().clone(),
            get_bang(s.ordered_ring_inst_q())?,
            lhs,
            rhs,
            lhs2,
            rhs2.clone(),
        )?,
        CnstrKind::Lt => crate::grind::arith::comm_ring::proof::mk_lt_iff_proof(
            m,
            s.le_inst().clone(),
            get_bang(s.lt_inst_q())?,
            get_bang(s.lawful_order_lt_inst_q())?,
            s.is_preorder_inst().clone(),
            get_bang(s.ordered_ring_inst_q())?,
            lhs,
            rhs,
            lhs2,
            rhs2.clone(),
        )?,
    };
    let rhs_e = crate::sym::arith::denote_expr::denote_ring_expr(&mut RingArith(m), &rhs2)?;
    let e = mk_rel(&s, kind, u.clone(), rhs_e)?;
    Ok(LOption::some(Cnstr::mk(kind, u, v, k, e, LOption::some(h))))
}

/// `mkNonCommRingCnstr? s kind lhs rhs` (in `NonCommRingM`): as [`mk_comm_ring_cnstr_q`] over
/// the non-commutative reification and `toPoly_nc`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.mkNonCommRingCnstr?", boxed, repr(x1 = u8))]
pub fn mk_non_comm_ring_cnstr_q(
    m: &mut NonCommRingM<'_>,
    s: Order,
    kind: CnstrKind,
    lhs: Expr,
    rhs: Expr,
) -> Res<LOption<Cnstr<Expr>>> {
    use crate::grind::arith::comm_ring::arith_insts::NcRingArith;
    use lean_types::init::grind::ring::comm_solver::Expr as RingExpr;
    if !crate::grind::arith::util::is_arith_term(&lhs)
        && !crate::grind::arith::util::is_arith_term(&rhs)
    {
        return non_arith_cnstr(&mut NcRingArith(m), &s, kind, lhs, rhs);
    }
    let Some(lhs) = crate::grind::arith::comm_ring::reify::ncreify_q(m, lhs, false)?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let Some(rhs) = crate::grind::arith::comm_ring::reify::ncreify_q(m, rhs, false)?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let p = slean_init::tactics::init::grind::ring::comm_solver::to_poly_nc(RingExpr::sub(
        lhs.clone(),
        rhs.clone(),
    ));
    let (lhs2, rhs2, k) = {
        let r = split(p);
        (
            r.fst().clone(),
            r.snd().fst().clone(),
            r.snd().snd().clone(),
        )
    };
    let lhs2 = crate::sym::arith::poly::poly_to_expr(&lhs2);
    let rhs2 = crate::sym::arith::poly::poly_to_expr(&rhs2);
    let u = crate::sym::arith::denote_expr::denote_ring_expr(&mut NcRingArith(m), &lhs2)?;
    let u = crate::sym::sym_m::share_common(sym(m.inner_mut()), u)?;
    let v = crate::sym::arith::denote_expr::denote_ring_expr(&mut NcRingArith(m), &rhs2)?;
    let v = crate::sym::sym_m::share_common(sym(m.inner_mut()), v)?;
    let rhs2 = RingExpr::add(rhs2, RingExpr::int_cast(k.clone()));

    use lean_types::lean::meta::sym::arith::types::OrderApi as _;

    let h = match kind {
        CnstrKind::Le => crate::grind::arith::comm_ring::proof::mk_non_comm_le_iff_proof(
            m,
            s.le_inst().clone(),
            get_bang(s.lt_inst_q())?,
            s.is_preorder_inst().clone(),
            get_bang(s.ordered_ring_inst_q())?,
            lhs,
            rhs,
            lhs2,
            rhs2.clone(),
        )?,
        CnstrKind::Lt => crate::grind::arith::comm_ring::proof::mk_non_comm_lt_iff_proof(
            m,
            s.le_inst().clone(),
            get_bang(s.lt_inst_q())?,
            get_bang(s.lawful_order_lt_inst_q())?,
            s.is_preorder_inst().clone(),
            get_bang(s.ordered_ring_inst_q())?,
            lhs,
            rhs,
            lhs2,
            rhs2.clone(),
        )?,
    };
    let rhs_e = crate::sym::arith::denote_expr::denote_ring_expr(&mut NcRingArith(m), &rhs2)?;
    let e = mk_rel(&s, kind, u.clone(), rhs_e)?;
    Ok(LOption::some(Cnstr::mk(kind, u, v, k, e, LOption::some(h))))
}

/// `toOffsetTermCommRing? e` (in `RingM`): `e` as `a + k`, `a` the polynomial without its
/// constant (denoted and shared), with `e = a + k`'s proof.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.toOffsetTermCommRing?",
    boxed
)]
pub fn to_offset_term_comm_ring_q(m: &mut RingM<'_>, e: Expr) -> Res<LOption<OffsetTermResult>> {
    use crate::grind::arith::comm_ring::arith_insts::RingArith;
    use lean_types::init::grind::ring::comm_solver::Expr as RingExpr;
    use lean_types::lean::meta::tactic::grind::order::internalize::OffsetTermResultApi as _;
    let Some(e) = crate::grind::arith::comm_ring::reify::reify_q(m, e, false)?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let Some(p) = crate::grind::arith::comm_ring::safe_poly::expr_to_poly_m_q(m, e.clone())?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let k = crate::sym::arith::poly::poly_get_const(&p);
    let p = slean_init::tactics::init::grind::ring::comm_solver::add_const(p, &k.neg());
    let a = crate::sym::arith::denote_expr::denote_poly(&mut RingArith(m), &p)?;
    let a = crate::sym::sym_m::share_common(sym(m.inner_mut()), a)?;
    let h = crate::grind::arith::comm_ring::proof::mk_term_eq_proof(
        m,
        e,
        RingExpr::add(
            crate::sym::arith::poly::poly_to_expr(&p),
            RingExpr::int_cast(k.clone()),
        ),
    )?;
    Ok(LOption::some(OffsetTermResult::mk(a, k, h)))
}

/// `toOffsetTermNonCommRing? e` (in `NonCommRingM`): as [`to_offset_term_comm_ring_q`] over
/// the non-commutative reification and `toPoly_nc`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Internalize.0.Lean.Meta.Grind.Order.toOffsetTermNonCommRing?",
    boxed
)]
pub fn to_offset_term_non_comm_ring_q(
    m: &mut NonCommRingM<'_>,
    e: Expr,
) -> Res<LOption<OffsetTermResult>> {
    use crate::grind::arith::comm_ring::arith_insts::NcRingArith;
    use lean_types::init::grind::ring::comm_solver::Expr as RingExpr;
    use lean_types::lean::meta::tactic::grind::order::internalize::OffsetTermResultApi as _;
    let Some(e) = crate::grind::arith::comm_ring::reify::ncreify_q(m, e, false)?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let p = slean_init::tactics::init::grind::ring::comm_solver::to_poly_nc(e.clone());
    let k = crate::sym::arith::poly::poly_get_const(&p);
    let p = slean_init::tactics::init::grind::ring::comm_solver::add_const(p, &k.neg());
    let a = crate::sym::arith::denote_expr::denote_poly(&mut NcRingArith(m), &p)?;
    let a = crate::sym::sym_m::share_common(sym(m.inner_mut()), a)?;
    let h = crate::grind::arith::comm_ring::proof::mk_non_comm_term_eq_proof(
        m,
        e,
        RingExpr::add(
            crate::sym::arith::poly::poly_to_expr(&p),
            RingExpr::int_cast(k.clone()),
        ),
    )?;
    Ok(LOption::some(OffsetTermResult::mk(a, k, h)))
}
