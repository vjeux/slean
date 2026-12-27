//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Order/OrderM.lean`, with `get'`/`modify'`
//! from `src/Lean/Meta/Tactic/Grind/Order/Types.lean` and the `Weight` operations of `src/Lean/Meta/Tactic/Grind/Order/Util.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the order solver's state, its per-structure graphs, and
//! the `OrderM` reader (the structure id).
//!
//! Safe code over lean-types handles; entries from
//! export!.

use super::store::{lean_weight, read, weight_of};
use crate::data::data::assoc_list::find_number;
use crate::data::panic::{persistent_elem, persistent_expr};
use crate::grind::handles::{Res, no_solver_state, sym, throw_error};
use lean_obj::closure::Closure;
use lean_obj::monad::MonadHandle;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::lean::data::assoc_list::AssocList;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use slean_base::number::Cut;
use slean_rt::containers::PersistentHashMapExt;

pub use lean_types::lean::meta::sym::arith::types::Order as CompatOrder;

use crate::core::rt::message::indent_expr;
use crate::m;
use lean_types::Option as LOption;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
use lean_types::lean::meta::tactic::grind::order::order_m::{Context, ContextApi};
use lean_types::lean::meta::tactic::grind::order::types::{
    Cnstr as LCnstr, ProofInfo, State, StateApi, Struct, StructApi, Weight,
};
use lean_types::monad::{GoalM, OrderM};
use lean_types::prelude::*;
use slean_meta_arena::grind::order::{Cnstr, Node, Told};

/// `orderExt.id`: where its state is among `sstates`.
pub(crate) fn ext_id() -> Cut {
    let ext = &crate::lean_globals::lean::meta::tactic::grind::order::types::ORDER_EXT;
    ext.get().id().cut()
}

/// `get'`: the order solver's state in the goal (`orderExt.getState`).
pub fn get_prime(g: &mut GoalM<'_>) -> Res<State> {
    let id = ext_id();
    let s = g.with_state(|goal| id.of(goal.to_goal_state().sstates().as_slice()).cloned());
    match s {
        Some(s) => Ok(State::from_obj(s)),
        None => no_solver_state(),
    }
}

/// `modify' f` (`orderExt.modifyState f`): the state taken out of the goal's solver states,
/// updated, and put back.
pub fn modify_with(g: &mut GoalM<'_>, f: impl FnOnce(State) -> State) {
    let id = ext_id();
    crate::grind::goal_types::modify_solver_state(g, id, |s| f(State::from_obj(s)).into_obj());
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
#[lean_obj::lean_export("Lean.Meta.Grind.Order.getStructId", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_struct_id(m: &mut OrderM<'_>) -> Res<Nat> {
    Ok(m.ctx().struct_id().clone())
}

/// `getOrder`: the order structure's description (from `Sym.Arith` in >= v4.36, inline in `Order.Struct` in <= v4.35).
#[lean_obj::lean_export("Lean.Meta.Grind.Order.getOrder", boxed)]
pub fn get_order(m: &mut OrderM<'_>) -> Res<CompatOrder> {
    let s = crate::sym::arith::types::get_arith_state(sym(m.inner_mut()))?;
    match m.ctx().struct_id().cut().of(s.orders().as_slice()) {
        Some(o) => Ok(o.clone()),
        None => throw_error(
            m.inner_mut(),
            m!("`grind` internal error, invalid order structure id"),
        ),
    }
}

/// `{ id := structId }`: an empty structure.
fn empty_struct(id: Nat) -> Struct {
    static EMPTY: lean_obj::LeanLazy<Struct> =
        lean_obj::LeanLazy::new(<Struct as lean_types::derive::Inhabited>::default_value);
    EMPTY.get().clone().with_id(id)
}

/// `getStruct`: the current structure (`structs.getD structId { id := structId }`).
#[lean_obj::lean_export("Lean.Meta.Grind.Order.getStruct", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_struct(m: &mut OrderM<'_>) -> Res<Struct> {
    let s = get_prime(m.inner_mut())?;
    Ok(struct_in(&s, m.ctx().struct_id()))
}

/// The structure numbered `i` in the solver's state `s`, which may not have it yet.
pub(super) fn struct_in(s: &State, i: &Nat) -> Struct {
    let st = i.cut().of(s.structs().as_slice());
    st.cloned().unwrap_or_else(|| empty_struct(i.clone()))
}

/// The solver's state `s` with `f` applied to the structure numbered `i`: `structs` is padded with empty ones up to there.
pub(super) fn modify_struct_in(s: State, i: &Nat, f: impl FnOnce(Struct) -> Struct) -> State {
    let mut structs = s.structs().clone();
    let s = s.with_structs(LArray::new());
    while i.cut() >= structs.len() {
        structs = structs.push(empty_struct(i.clone()));
    }
    let n = i.cut().min(structs.len());
    let mut all = structs.make_mut();
    let st = all.take(n);
    all.set(n, f(st));
    s.with_structs(structs)
}

/// `modifyStruct f`.
pub fn modify_struct_with(m: &mut OrderM<'_>, f: impl FnOnce(Struct) -> Struct) {
    let i = m.ctx().struct_id().clone();
    modify_with(m.inner_mut(), |s| modify_struct_in(s, &i, f));
}

/// `modifyStruct f` with a Lean closure `f`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.modifyStruct", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn modify_struct(m: &mut OrderM<'_>, f: Obj) -> Res<()> {
    let f = Closure::from_obj(f);
    modify_struct_with(m, |s| Struct::from_obj(f.into_apply1(s.into_obj())));
    Ok(())
}

// ----- the structure's typed containers (generic objects in lean-types)

pub fn nodes(s: &Struct) -> &PersistentArray<Expr> {
    PersistentArray::cast_ref(s.nodes())
}

pub fn node_map(s: &Struct) -> &PersistentHashMap<ExprPtr, Nat> {
    PersistentHashMap::cast_ref(s.node_map())
}

pub fn cnstrs(s: &Struct) -> &PersistentHashMap<ExprPtr, LCnstr<Nat>> {
    PersistentHashMap::cast_ref(s.cnstrs())
}

/// `s.targets`: for each node, the nodes behind it with their distances.
pub fn targets(s: &Struct) -> &PersistentArray<AssocList<Nat, Weight>> {
    PersistentArray::cast_ref(s.targets())
}

/// `s.proofs`: for each node, the last edge of the path to each node behind it.
pub fn proofs(s: &Struct) -> &PersistentArray<AssocList<Nat, ProofInfo>> {
    PersistentArray::cast_ref(s.proofs())
}

/// `getExpr u`: the term of node `u`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.getExpr", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn get_expr(m: &mut OrderM<'_>, u: &Nat) -> Res<Expr> {
    Ok(persistent_expr(nodes(&get_struct(m)?), u))
}

/// `getExpr u`
pub(super) fn expr_of(m: &mut OrderM<'_>, u: Node) -> Res<Expr> {
    let u = read(m, |p| p.number(u))?;
    get_expr(m, &u)
}

/// `getDist? u v`: the weight of the shortest known path from `u` to `v`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.getDist?", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x3 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn get_dist_q(m: &mut OrderM<'_>, u: &Nat, v: &Nat) -> Res<LOption<Weight>> {
    let s = get_struct(m)?;
    let es = persistent_elem(targets(&s), u, AssocList::nil);
    Ok(LOption::from_option(find_number(&es, v).cloned()))
}

/// `getProof? u v`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.getProof?", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x3 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn get_proof_q(m: &mut OrderM<'_>, u: &Nat, v: &Nat) -> Res<LOption<ProofInfo>> {
    let s = get_struct(m)?;
    let es = persistent_elem(proofs(&s), u, AssocList::nil);
    Ok(LOption::from_option(find_number(&es, v).cloned()))
}

/// `getNodeId e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.getNodeId", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Meta.Grind.Order.getProof", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x3 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn get_proof(m: &mut OrderM<'_>, u: &Nat, v: &Nat) -> Res<ProofInfo> {
    match get_proof_q(m, u, v)?.get() {
        Some(p) => Ok(p.clone()),
        None => no_proof(m, u, v),
    }
}

/// What `getProof u v` says where there's none.
pub(super) fn no_proof<R>(m: &mut OrderM<'_>, u: &Nat, v: &Nat) -> Res<R> {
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
#[lean_obj::lean_export("Lean.Meta.Grind.Order.getCnstr?", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn get_cnstr_q(m: &mut OrderM<'_>, e: &Expr) -> Res<LOption<LCnstr<Nat>>> {
    let s = get_struct(m)?;
    Ok(LOption::from_option(
        cnstrs(&s).find(&ExprPtr::mk(e.clone())).cloned(),
    ))
}

/// `isRing`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.isRing", boxed)]
pub fn is_ring(m: &mut OrderM<'_>) -> Res<bool> {
    Ok(get_order(m)?.ring_id_q().get().is_some())
}

/// `isPartialOrder`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.isPartialOrder", boxed)]
pub fn is_partial_order(m: &mut OrderM<'_>) -> Res<bool> {
    Ok(get_order(m)?.is_partial_inst_q().get().is_some())
}

/// `isLinearPreorder`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.isLinearPreorder", boxed)]
pub fn is_linear_preorder(m: &mut OrderM<'_>) -> Res<bool> {
    Ok(get_order(m)?.is_linear_pre_inst_q().get().is_some())
}

/// `hasLt`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.hasLt", boxed)]
pub fn has_lt(m: &mut OrderM<'_>) -> Res<bool> {
    Ok(get_order(m)?.lawful_order_lt_inst_q().get().is_some())
}

/// `isInt`: the structure's type is (pointer-equal to) `Int`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.isInt", boxed)]
pub fn is_int(m: &mut OrderM<'_>) -> Res<bool> {
    let o = get_order(m)?;
    let int = crate::sym::sym_m::get_int_expr(sym(m.inner_mut()))?;
    Ok(o.r#type().ptr_eq(&int))
}

// ----- `Weight` (Order/Util.lean): the engine's functions, for a program's weights

/// `Weight.compare a b`, as the byte of an `Ordering`: `lt`, `eq`, `gt`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.Weight.compare", boxed, ret_repr = u8)]
pub fn weight_compare(a: &Weight, b: &Weight) -> u8 {
    (weight_of(a).compare(&weight_of(b)) as u8).wrapping_add(1)
}

/// `Weight.add a b`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.Weight.add", lends = [1], boxed)]
pub fn weight_add(a: &Weight, b: &Weight) -> Weight {
    lean_weight(&weight_of(a).plus(&weight_of(b)))
}

/// `ToPropagate.pp p`, of a path between the terms `u` and `v`.
pub(super) fn told_pp(p: &Told<Expr>, [u, v]: [Expr; 2]) -> MessageData {
    match p {
        Told::Eq(..) => m!("eq: ", u, ", ", v),
        Told::Cnstr {
            holds, e, k, k2, ..
        } => {
            let what = if *holds { "eqTrue: " } else { "eqFalse: " };
            let (k, k2) = (k.to_string(), k2.to_string());
            m!(what, e.clone(), ", ", u, ", ", v, ", ", k, ", ", k2)
        }
    }
}

/// `Cnstr.pp c`, between the terms `u` and `v`: without a `k` that's 0, and a term that's arithmetic is quoted.
pub(super) fn cnstr_pp(c: &Cnstr<Expr>, uv: [Expr; 2]) -> MessageData {
    let [u, v] = uv.map(crate::grind::arith::util::quote_if_arith_term);
    let op = if c.weight.strict() { "<" } else { "≤" };
    let k = c.weight.k();
    match k.is_zero() {
        true => m!(u, " ", op, " ", v),
        false => m!(u, " ", op, " ", v, " + ", k.to_string()),
    }
}

/// `OrderM.run`'s C entry signature (`x` a Lean `OrderM α`).
#[lean_obj::lean_export("Lean.Meta.Grind.Order.OrderM.run", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_run(g: &mut GoalM<'_>, struct_id: Nat, x: lean_obj::Obj) -> Res<lean_obj::Obj> {
    run(g, struct_id, |m| {
        lean_obj::closure::Closure::from_obj(x)
            .into_call(m, vec![])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}

/// `Order.instLEWeight` (`Order/Util.lean`): an instance of a `Prop`-valued class, erased.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Order.instLEWeight",
    module = "Lean.Meta.Tactic.Grind.Order.Util"
)]
pub fn inst_le_weight() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

/// `Order.instLTWeight` (`Order/Util.lean`): erased like `instLEWeight`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Order.instLTWeight",
    module = "Lean.Meta.Tactic.Grind.Order.Util"
)]
pub fn inst_lt_weight() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

// `Weight`'s `Ord`, `Add` and `ToString` instances (`Order/Util.lean`), built as Lean builds
// them: paps over the functions (one-field classes: the closure itself).

lean_obj::import! {
    pap fn weight_to_string_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Order_instToStringWeight___lam__0___boxed" / 1;
}

/// `instToStringWeight`'s `toString a`: `k`, or `k-ε` when strict.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.instToStringWeight._lam_0", boxed)]
pub fn inst_to_string_weight_lam(a: &Obj) -> lean_obj::LString {
    lean_obj::LString::new(&weight_of(Weight::cast_ref(a)).to_string())
}

/// `instToStringWeight`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Order.instToStringWeight",
    module = "Lean.Meta.Tactic.Grind.Order.Util"
)]
pub fn inst_to_string_weight() -> Obj {
    static V: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(weight_to_string_closure()));
    V.get().clone()
}
