//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Order/OrderM.lean`, with `get'`/`modify'`
//! from `src/Lean/Meta/Tactic/Grind/Order/Types.lean` and the `Weight` operations of `src/Lean/Meta/Tactic/Grind/Order/Util.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the order solver's state, its per-structure graphs, and
//! the `OrderM` reader (the structure id).
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from
//! export!.

use crate::handles::{Res, panic_m, sym, throw_error};
use lean_containers::{PersistentArrayExt, PersistentHashMapExt};
use lean_obj::closure::Closure;
use lean_obj::monad::MonadHandle;
use lean_obj::{Int, LArray, Nat, Obj, Value};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
slean_version::if_ge_4_36! {
    pub use lean_types::lean::meta::sym::arith::types::Order as CompatOrder;
}
slean_version::if_lt_4_36! {
    pub use lean_types::lean::meta::tactic::grind::order::types::Struct as CompatOrder;
}
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::order::order_m::Context;
use lean_types::lean::meta::tactic::grind::order::types::{
    Cnstr, ProofInfo, State, Struct, Weight,
};
use lean_types::monad::{GoalM, OrderM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_core::m;
use slean_core::rt::message::indent_expr;

/// `PersistentArray.get!`'s out-of-range panic (`outOfBounds`, Init.GetElem:18:2). Node ids are
/// dense, so it is unreachable; Lean would continue with the default element.
const OUT_OF_BOUNDS: &str = "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds";

fn ext_id() -> usize {
    crate::lean_globals::lean::meta::tactic::grind::order::types::ORDER_EXT
        .get()
        .id()
        .to_small()
        .unwrap_or(usize::MAX)
}

/// `get'`: the order solver's state in the goal (`orderExt.getState`).
pub fn get_prime(g: &mut GoalM<'_>) -> Res<State> {
    let id = ext_id();
    let s = g.with_state(|goal| goal.to_goal_state().sstates().get(id).cloned());
    match s {
        Some(s) => Ok(State::from_obj(s)),
        None => panic_m(OUT_OF_BOUNDS),
    }
}

/// `modify' f` (`orderExt.modifyState f`): the state taken out of the goal's solver states,
/// updated, and put back.
pub fn modify_with(g: &mut GoalM<'_>, f: impl FnOnce(State) -> State) {
    let id = ext_id();
    crate::goal_types::modify_solver_state(g, id, |s| f(State::from_obj(s)).into_obj());
}

/// `modify' f` with a Lean closure `f`.
pub fn modify_prime(g: &mut GoalM<'_>, f: Obj) -> Res<()> {
    let f = Closure::from_obj(f);
    modify_with(g, |s| State::from_obj(f.apply1(s.into_obj())));
    Ok(())
}

/// `OrderM.run structId x`.
pub fn run<R>(
    g: &mut GoalM<'_>,
    struct_id: Nat,
    x: impl FnOnce(&mut OrderM<'_>) -> Res<R>,
) -> Res<R> {
    let ctx = Context::mk(struct_id);
    let mut m = OrderM::new(&ctx, g.reborrow());
    x(&mut m)
}

/// `getStructId`.
pub fn get_struct_id(m: &mut OrderM<'_>) -> Res<Nat> {
    Ok(m.ctx().struct_id().clone())
}

fn struct_idx(m: &OrderM<'_>) -> usize {
    m.ctx().struct_id().to_small().unwrap_or(usize::MAX)
}

/// `getOrder`: the order structure's description (from `Sym.Arith` in >= v4.36, inline in `Order.Struct` in <= v4.35).
pub fn get_order(m: &mut OrderM<'_>) -> Res<CompatOrder> {
    slean_version::if_else_ge_4_36!({
        {
            let s = slean_sym::arith::types::get_arith_state(sym(m.inner_mut()))?;
            let i = struct_idx(m);
            match s.orders().get(i) {
                Some(o) => Ok(o.clone()),
                None => throw_error(
                    m.inner_mut(),
                    m!("`grind` internal error, invalid order structure id"),
                ),
            }
        }
    } else {
        get_struct(m)
    })
}

/// `{ id := structId }`: an empty structure.
fn empty_struct(id: Nat) -> Struct {
    struct_template().with_id(id)
}

static STRUCT_TEMPLATE: lean_obj::LeanLazy<Struct> = lean_obj::LeanLazy::new(|| {
    use lean_types::lean::meta::tactic::grind::order::types::StructApi;
    let parray = || {
        lean_types::lean::data::persistent_array::PersistentArray::<lean_obj::Obj>::empty()
            .into_obj()
    };
    let phashmap = || {
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
            lean_types::lean::meta::sym::expr_ptr::ExprPtr,
            Nat,
        >::empty()
        .into_obj()
    };
    // Every field but `id` has a default (`Order/Types.lean`).
    slean_version::if_else_ge_4_36!({
        Struct::mk(
            Nat::small(0),
            parray(),
            phashmap(),
            phashmap(),
            phashmap(),
            parray(),
            parray(),
            parray(),
            lean_types::List::nil(),
        )
    } else {
        {
            let e = slean_data::lean_globals::lean::expr::INST_INHABITED_EXPR
                .get()
                .default()
                .clone();
            let u = lean_types::lean::level::Level::zero();
            Struct::mk(
                Nat::small(0),
                e.clone(),
                u,
                e.clone(),
                e.clone(),
                lean_types::Option::none(),
                lean_types::Option::none(),
                lean_types::Option::none(),
                lean_types::Option::none(),
                lean_types::Option::none(),
                false,
                lean_types::Option::none(),
                lean_types::Option::none(),
                e,
                lean_types::Option::none(),
                parray(),
                phashmap(),
                phashmap(),
                phashmap(),
                parray(),
                parray(),
                parray(),
                lean_types::List::nil(),
            )
        }
    })
});

/// `{ id := 0 }`, the base of `{ id := structId }`, built once.
fn struct_template() -> Struct {
    STRUCT_TEMPLATE.get().clone()
}

/// `getStruct`: the current structure (`structs.getD structId { id := structId }`).
pub fn get_struct(m: &mut OrderM<'_>) -> Res<Struct> {
    slean_version::if_4_35! { if true { return held_4_35_get_struct(m); } } // port-drift --route: held on v4.35 (ports-compat.txt)
    let i = struct_idx(m);
    let id = m.ctx().struct_id().clone();
    let s = get_prime(m.inner_mut())?;
    Ok(s.structs()
        .get(i)
        .cloned()
        .unwrap_or_else(|| empty_struct(id)))
}

/// `modifyStruct f`: `structs` padded with empty structures up to `structId`, then `f` applied.
pub fn modify_struct_with(m: &mut OrderM<'_>, f: impl FnOnce(Struct) -> Struct) {
    let i = struct_idx(m);
    let id = m.ctx().struct_id().clone();
    modify_with(m.inner_mut(), move |s| {
        let mut structs: Vec<Struct> = s.structs().iter().cloned().collect();
        let s = s.with_structs(LArray::new());
        while structs.len() < i + 1 {
            structs.push(empty_struct(id.clone()));
        }
        let cur = std::mem::replace(&mut structs[i], empty_struct(id));
        structs[i] = f(cur);
        s.with_structs(LArray::from_vec(structs))
    });
}

/// `modifyStruct f` with a Lean closure `f`.
pub fn modify_struct(m: &mut OrderM<'_>, f: Obj) -> Res<()> {
    slean_version::if_4_35! { if true { return held_4_35_modify_struct(m, f).map(drop); } } // port-drift --route: held on v4.35 (ports-compat.txt)
    let f = Closure::from_obj(f);
    modify_struct_with(m, |s| Struct::from_obj(f.apply1(s.into_obj())));
    Ok(())
}

// ----- the structure's typed containers (generic objects in lean-types)

pub fn nodes(s: &Struct) -> &PersistentArray<Expr> {
    PersistentArray::cast_ref(s.nodes())
}

pub fn node_map(s: &Struct) -> &PersistentHashMap<ExprPtr, Nat> {
    PersistentHashMap::cast_ref(s.node_map())
}

pub fn cnstrs(s: &Struct) -> &PersistentHashMap<ExprPtr, Cnstr<Nat>> {
    PersistentHashMap::cast_ref(s.cnstrs())
}

/// `s.targets`: per node, an [`super::omap`] of `NodeId → Weight` (declared as `AssocList`).
pub fn targets(s: &Struct) -> &PersistentArray<Obj> {
    PersistentArray::cast_ref(s.targets())
}

/// `s.sources`: per node, an [`super::omap`] of `NodeId → Weight` (declared as `AssocList`).
pub fn sources(s: &Struct) -> &PersistentArray<Obj> {
    PersistentArray::cast_ref(s.sources())
}

/// `s.proofs`: per node, an [`super::omap`] of `NodeId → ProofInfo` (declared as `AssocList`).
pub fn proofs(s: &Struct) -> &PersistentArray<Obj> {
    PersistentArray::cast_ref(s.proofs())
}

fn idx(n: &Nat) -> usize {
    n.to_small().unwrap_or(usize::MAX)
}

/// `getExpr u`: the term of node `u`.
pub fn get_expr(m: &mut OrderM<'_>, u: &Nat) -> Res<Expr> {
    let s = get_struct(m)?;
    match nodes(&s).get(idx(u)) {
        Some(e) => Ok(e.clone()),
        None => panic_m(OUT_OF_BOUNDS),
    }
}

/// `getDist? u v`: the weight of the shortest known path from `u` to `v`.
pub fn get_dist_q(m: &mut OrderM<'_>, u: &Nat, v: &Nat) -> Res<LOption<Weight>> {
    let s = get_struct(m)?;
    match targets(&s).get(idx(u)) {
        Some(es) => Ok(LOption::from_option(super::omap::find::<Weight>(es, v))),
        None => panic_m(OUT_OF_BOUNDS),
    }
}

/// `getProof? u v`.
pub fn get_proof_q(m: &mut OrderM<'_>, u: &Nat, v: &Nat) -> Res<LOption<ProofInfo>> {
    let s = get_struct(m)?;
    match proofs(&s).get(idx(u)) {
        Some(es) => Ok(LOption::from_option(super::omap::find::<ProofInfo>(es, v))),
        None => panic_m(OUT_OF_BOUNDS),
    }
}

/// `getNodeId e`.
pub fn get_node_id(m: &mut OrderM<'_>, e: Expr) -> Res<Nat> {
    let s = get_struct(m)?;
    if let Some(n) = node_map(&s).find(&ExprPtr::mk(e.clone())) {
        return Ok(n.clone());
    }
    throw_error(
        m.inner_mut(),
        m!(
            "internal `grind` error, term has not been internalized by order module",
            indent_expr(&e)
        ),
    )
}

/// `getProof u v`.
pub fn get_proof(m: &mut OrderM<'_>, u: &Nat, v: &Nat) -> Res<ProofInfo> {
    if let Some(p) = get_proof_q(m, u, v)?.get().cloned() {
        return Ok(p);
    }
    let eu = get_expr(m, u)?;
    let ev = get_expr(m, v)?;
    throw_error(
        m.inner_mut(),
        m!(
            "internal `grind` error, failed to construct proof for",
            indent_expr(&eu),
            "\nand",
            indent_expr(&ev)
        ),
    )
}

/// `getCnstr? e`.
pub fn get_cnstr_q(m: &mut OrderM<'_>, e: &Expr) -> Res<LOption<Cnstr<Nat>>> {
    let s = get_struct(m)?;
    Ok(LOption::from_option(
        cnstrs(&s).find(&ExprPtr::mk(e.clone())).cloned(),
    ))
}

/// `isRing`.
pub fn is_ring(m: &mut OrderM<'_>) -> Res<bool> {
    slean_version::if_4_35! { if true { return held_4_35_is_ring(m); } } // port-drift --route: held on v4.35 (ports-compat.txt)
    Ok(get_order(m)?.ring_id_q().get().is_some())
}

/// `isPartialOrder`.
pub fn is_partial_order(m: &mut OrderM<'_>) -> Res<bool> {
    slean_version::if_4_35! { if true { return held_4_35_is_partial_order(m); } } // port-drift --route: held on v4.35 (ports-compat.txt)
    Ok(get_order(m)?.is_partial_inst_q().get().is_some())
}

/// `isLinearPreorder`.
pub fn is_linear_preorder(m: &mut OrderM<'_>) -> Res<bool> {
    slean_version::if_4_35! { if true { return held_4_35_is_linear_preorder(m); } } // port-drift --route: held on v4.35 (ports-compat.txt)
    Ok(get_order(m)?.is_linear_pre_inst_q().get().is_some())
}

/// `hasLt`.
pub fn has_lt(m: &mut OrderM<'_>) -> Res<bool> {
    slean_version::if_4_35! { if true { return held_4_35_has_lt(m); } } // port-drift --route: held on v4.35 (ports-compat.txt)
    Ok(get_order(m)?.lawful_order_lt_inst_q().get().is_some())
}

/// `isInt`: the structure's type is (pointer-equal to) `Int`.
pub fn is_int(m: &mut OrderM<'_>) -> Res<bool> {
    slean_version::if_4_35! { if true { return held_4_35_is_int(m); } } // port-drift --route: held on v4.35 (ports-compat.txt)
    let o = get_order(m)?;
    let int = slean_sym::sym_m::get_int_expr(sym(m.inner_mut()))?;
    Ok(o.r#type().ptr_eq(&int))
}

// ----- `Weight` (Order/Util.lean)

/// `Weight.compare a b`: by `k`, then a strict weight (`k - ε`) below a non-strict one.
/// An integer's value when its magnitude fits one limb: a boxed small integer, or a one-limb
/// big one (bounds such as `x < 2^32` are beyond Lean's small integers, `[-2^31, 2^31)`), read
/// without the runtime's big-integer arithmetic.
fn int_i128(k: &Int) -> Option<i128> {
    if let Some(v) = k.to_small() {
        return Some(v as i128);
    }
    match k.parts() {
        Some((neg, [l])) => Some(if neg { -(*l as i128) } else { *l as i128 }),
        _ => None,
    }
}

/// The integer `v`: boxed when small, else a big integer, as the runtime builds both.
fn int_of_i128(v: i128) -> Int {
    match i64::try_from(v) {
        Ok(v) => Int::from_i64(v),
        Err(_) => Int::from_parts(
            v < 0,
            &[v.unsigned_abs() as u64, (v.unsigned_abs() >> 64) as u64],
        ),
    }
}

pub fn weight_compare(a: &Weight, b: &Weight) -> std::cmp::Ordering {
    use std::cmp::Ordering::*;
    // One comparison of the coefficients (one-limb ones as machine integers).
    let c = match (int_i128(a.k()), int_i128(b.k())) {
        (Some(x), Some(y)) => x.cmp(&y),
        _ => a.k().cmp(b.k()),
    };
    match c {
        Less => Less,
        Greater => Greater,
        Equal if a.strict() == b.strict() => Equal,
        Equal if a.strict() => Less,
        Equal => Greater,
    }
}

/// `a < b`.
pub fn weight_lt(a: &Weight, b: &Weight) -> bool {
    weight_compare(a, b) == std::cmp::Ordering::Less
}

/// `a ≤ b`.
pub fn weight_le(a: &Weight, b: &Weight) -> bool {
    weight_compare(a, b) != std::cmp::Ordering::Greater
}

/// `Weight.add a b`.
pub fn weight_add(a: &Weight, b: &Weight) -> Weight {
    let k = match (int_i128(a.k()), int_i128(b.k())) {
        (Some(x), Some(y)) => int_of_i128(x + y),
        _ => a.k().add(b.k()),
    };
    Weight::mk(k, a.strict() || b.strict())
}

/// The sign of a weight's coefficient.
fn weight_sign(a: &Weight) -> std::cmp::Ordering {
    match int_i128(a.k()) {
        Some(x) => x.cmp(&0),
        None => a.k().cmp(&Int::from_i64(0)),
    }
}

/// `Weight.isNeg a`.
pub fn weight_is_neg(a: &Weight) -> bool {
    match weight_sign(a) {
        std::cmp::Ordering::Less => true,
        std::cmp::Ordering::Equal => a.strict(),
        std::cmp::Ordering::Greater => false,
    }
}

/// `Weight.isZero a`.
pub fn weight_is_zero(a: &Weight) -> bool {
    weight_sign(a) == std::cmp::Ordering::Equal && !a.strict()
}

/// `Cnstr.getWeight c`.
pub fn cnstr_get_weight(c: &Cnstr<Nat>) -> Weight {
    use lean_types::lean::meta::tactic::grind::order::types::CnstrKind;
    Weight::mk(c.k().clone(), matches!(c.kind(), CnstrKind::Lt))
}

#[allow(dead_code)]
fn _list(_: List<Nat>) {}

/// `Weight.compare`'s C entry signature (`Ordering` as its byte: lt 0, eq 1, gt 2).
pub fn entry_weight_compare(a: &Weight, b: &Weight) -> u8 {
    match weight_compare(a, b) {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    }
}

/// `Weight.add`'s C entry signature (`b` owned).
pub fn entry_weight_add(a: &Weight, b: Weight) -> Weight {
    weight_add(a, &b)
}

/// `toString` of a `Weight`: `k`, or `k-ε` when strict.
fn weight_string(w: &Weight) -> String {
    if w.strict() {
        format!("{}-ε", w.k())
    } else {
        w.k().to_string()
    }
}

/// `ToPropagate.pp todo`: the pending propagation's trace message.
pub fn to_propagate_pp(
    m: &mut OrderM<'_>,
    todo: &lean_types::lean::meta::tactic::grind::order::types::ToPropagate,
) -> Res<lean_types::lean::message::MessageData> {
    use lean_types::lean::meta::tactic::grind::order::types::ToPropagateView;
    match todo.view() {
        ToPropagateView::EqTrue {
            e,
            u,
            v,
            k,
            k_prime,
            ..
        }
        | ToPropagateView::EqFalse {
            e,
            u,
            v,
            k,
            k_prime,
            ..
        } => {
            let tag = if matches!(todo.view(), ToPropagateView::EqTrue { .. }) {
                "eqTrue: "
            } else {
                "eqFalse: "
            };
            let (e, ks, ks2) = (e.clone(), weight_string(k), weight_string(k_prime));
            let eu = get_expr(m, u)?;
            let ev = get_expr(m, v)?;
            Ok(slean_core::m!(
                tag, e, ", ", eu, ", ", ev, ", ", ks, ", ", ks2
            ))
        }
        ToPropagateView::Eq { u, v } => {
            let eu = get_expr(m, u)?;
            let ev = get_expr(m, v)?;
            Ok(slean_core::m!("eq: ", eu, ", ", ev))
        }
        _ => crate::handles::panic_m("ToPropagate: no other constructor"),
    }
}

/// `Cnstr.getWeight`'s C entry signature (any carrier: the constraint's node type is erased).
pub fn entry_cnstr_get_weight(c: &Cnstr<lean_obj::Obj>) -> Weight {
    cnstr_get_weight(Cnstr::<Nat>::cast_ref(c.obj()))
}

/// `ToPropagate.pp`'s C entry signature.
pub fn entry_to_propagate_pp(
    m: &mut OrderM<'_>,
    todo: lean_types::lean::meta::tactic::grind::order::types::ToPropagate,
) -> Res<lean_types::lean::message::MessageData> {
    let todo = &todo;
    to_propagate_pp(m, todo)
}

/// `Cnstr.pp c`: `u ≤ v + k` / `u < v + k` (the offset omitted when zero), terms quoted when
/// arithmetic.
pub fn cnstr_pp(m: &mut OrderM<'_>, c: &Cnstr<Nat>) -> Res<lean_types::lean::message::MessageData> {
    use lean_types::lean::meta::tactic::grind::order::types::CnstrKind;
    let q = crate::arith::util::quote_if_arith_term;
    let u = get_expr(m, c.u())?;
    let v = get_expr(m, c.v())?;
    let op = if matches!(c.kind(), CnstrKind::Lt) {
        "<"
    } else {
        "≤"
    };
    if *c.k() != Int::from_i64(0) {
        Ok(slean_core::m!(
            q(u),
            " ",
            op,
            " ",
            q(v),
            " + ",
            c.k().to_string()
        ))
    } else {
        Ok(slean_core::m!(q(u), " ", op, " ", q(v)))
    }
}

/// `Cnstr.pp`'s C entry signature.
pub fn entry_cnstr_pp(
    m: &mut OrderM<'_>,
    c: &Cnstr<Nat>,
) -> Res<lean_types::lean::message::MessageData> {
    cnstr_pp(m, c)
}

/// `OrderM.run`'s C entry signature (`x` a Lean `OrderM α`).
pub fn entry_run(g: &mut GoalM<'_>, struct_id: Nat, x: lean_obj::Obj) -> Res<lean_obj::Obj> {
    run(g, struct_id, |m| {
        lean_obj::closure::Closure::cast_ref(&x)
            .call(m, vec![])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}

/// `Order.instLEWeight` (`Order/Util.lean`): an instance of a `Prop`-valued class, erased.
pub fn inst_le_weight() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

/// `Order.instLTWeight` (`Order/Util.lean`): erased like `instLEWeight`.
pub fn inst_lt_weight() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

/// `Order.instDecidableLEWeight a b` (`Order/Util.lean`): `compare a b ≠ .gt`.
pub fn inst_decidable_le_weight(a: &Weight, b: &Weight) -> bool {
    weight_compare(a, b) != std::cmp::Ordering::Greater
}

/// `Order.instDecidableLTWeight a b` (`Order/Util.lean`): `compare a b = .lt`.
pub fn inst_decidable_lt_weight(a: &Weight, b: &Weight) -> bool {
    weight_compare(a, b) == std::cmp::Ordering::Less
}

// `Weight`'s `Ord`, `Add` and `ToString` instances (`Order/Util.lean`), built as Lean builds
// them: paps over the functions (one-field classes: the closure itself).

lean_obj::import! {
    pap fn weight_compare_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Order_Weight_compare___boxed" / 2;
    pap fn weight_add_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Order_Weight_add___boxed" / 2;
    pap fn weight_to_string_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Order_instToStringWeight___lam__0___boxed" / 1;
}

/// `instOrdWeight` (`compare := Weight.compare`).
pub fn inst_ord_weight() -> Obj {
    static V: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(weight_compare_closure()));
    V.get().clone()
}

/// `instAddWeight` (`add := Weight.add`).
pub fn inst_add_weight() -> Obj {
    static V: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(weight_add_closure()));
    V.get().clone()
}

/// `instToStringWeight`'s `toString a`: `k`, or `k-ε` when strict.
pub fn inst_to_string_weight_lam(a: &Obj) -> lean_obj::LString {
    lean_obj::LString::new(&weight_string(Weight::cast_ref(a)))
}

/// `instToStringWeight`.
pub fn inst_to_string_weight() -> Obj {
    static V: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(weight_to_string_closure()));
    V.get().clone()
}

// ---- port-drift --route v4.35: the compiled originals of this file's ports held there ----
slean_version::if_4_35! {
    lean_obj::import! {
        /// `Lean.Meta.Grind.Order.getStruct` on v4.35: its compiled original.
        fn held_4_35_get_struct(m: & mut OrderM < '_ >) -> Res < Struct > = "l_Lean_Meta_Grind_Order_getStruct"(m..11);
        /// `Lean.Meta.Grind.Order.hasLt` on v4.35: its compiled original.
        fn held_4_35_has_lt(m: & mut OrderM < '_ >) -> Res < bool > = "l_Lean_Meta_Grind_Order_hasLt"(m..11);
        /// `Lean.Meta.Grind.Order.isInt` on v4.35: its compiled original.
        fn held_4_35_is_int(m: & mut OrderM < '_ >) -> Res < bool > = "l_Lean_Meta_Grind_Order_isInt"(m..11);
        /// `Lean.Meta.Grind.Order.isLinearPreorder` on v4.35: its compiled original.
        fn held_4_35_is_linear_preorder(m: & mut OrderM < '_ >) -> Res < bool > = "l_Lean_Meta_Grind_Order_isLinearPreorder"(m..11);
        /// `Lean.Meta.Grind.Order.isPartialOrder` on v4.35: its compiled original.
        fn held_4_35_is_partial_order(m: & mut OrderM < '_ >) -> Res < bool > = "l_Lean_Meta_Grind_Order_isPartialOrder"(m..11);
        /// `Lean.Meta.Grind.Order.isRing` on v4.35: its compiled original.
        fn held_4_35_is_ring(m: & mut OrderM < '_ >) -> Res < bool > = "l_Lean_Meta_Grind_Order_isRing"(m..11);
        /// `Lean.Meta.Grind.Order.modifyStruct` on v4.35: its compiled original.
        fn held_4_35_modify_struct(m: & mut OrderM < '_ >, f: Obj) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> = "l_Lean_Meta_Grind_Order_modifyStruct"(f, m..11);
    }
}
// ---- end of port-drift --route v4.35 ----
