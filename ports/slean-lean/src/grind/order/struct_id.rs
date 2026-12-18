//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Order/StructId.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the order structures of a goal, one per type with an `LE`
//! preorder, recording its order instances, its canonical `≤`/`<` functions and its (ordered)
//! ring, each type classified once (failures cached).
//!
//! Safe code over lean-types handles; entries from export!.

use super::order_m::{get_prime, modify_with};
use crate::grind::arith::comm_ring::non_comm::nc_get_ring;
use crate::grind::arith::comm_ring::ring_id::{get_comm_ring_id_q, get_non_comm_ring_id_q};
use crate::grind::arith::comm_ring::ring_m::get_comm_ring;
use crate::grind::arith::comm_ring::types::{non_comm_ring_m_run, ring_m_run};
use crate::grind::handles::{Res, grind_ctx, meta, sym};
use crate::grind::order_insts::{
    mk_is_linear_preorder_inst_q, mk_is_partial_order_inst_q, mk_is_preorder_inst_q,
    mk_lawful_order_lt_inst_q,
};
use crate::name;
use lean_obj::{Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    CommRingApi as _, RingApi as _,
};
use lean_types::lean::meta::tactic::grind::order::types::{State, StateApi as _, Struct};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt};

name! {
    LE = "LE",
    LT = "LT",
    LE_LE = "LE.le",
    LT_LT = "LT.lt",
    ORDERED_RING = "Lean.Grind.OrderedRing",
}

/// `mkConst n [u]`.
fn c1(n: &Name, u: &Level) -> Expr {
    Expr::r#const(
        n.clone(),
        lean_types::List::cons(u.clone(), lean_types::List::nil()),
    )
}

/// `mkApp f a₁ … aₙ`.
fn app(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

/// `synthInstance? type` (`Grind.synthInstance?` is `Sym.synthInstance?`).
fn synth(g: &mut GoalM<'_>, ty: Expr) -> Res<Option<Expr>> {
    Ok(crate::sym::synth_instance::synth_instance_q(sym(g), ty)?
        .get()
        .cloned())
}

/// `preprocess e` (private): `shareCommon (← canon e)`.
fn preprocess(g: &mut GoalM<'_>, e: Expr) -> Res<Expr> {
    let e = crate::sym::canon::sym_canon(sym(g), e)?;
    crate::sym::sym_m::share_common(sym(g), e)
}

/// `internalizeFn fn` (private): `preprocess fn`.
fn internalize_fn(g: &mut GoalM<'_>, f: Expr) -> Res<Expr> {
    preprocess(g, f)
}

/// `getInst? declName u type` (private).
fn get_inst_q(g: &mut GoalM<'_>, decl_name: &Name, u: &Level, ty: &Expr) -> Res<Option<Expr>> {
    synth(g, app(c1(decl_name, u), &[ty]))
}

/// `mkOrderedRingInst? u α semiringInst leInst ltInst isPreorderInst` (private).
fn mk_ordered_ring_inst_q(
    g: &mut GoalM<'_>,
    u: &Level,
    ty: &Expr,
    semiring_inst: &Expr,
    le_inst: &Expr,
    lt_inst: &Expr,
    is_preorder_inst: &Expr,
) -> Res<Option<Expr>> {
    let e = app(
        c1(ORDERED_RING.get(), u),
        &[ty, semiring_inst, le_inst, lt_inst, is_preorder_inst],
    );
    synth(g, e)
}

/// `ltInst?.get!`: the `LT` instance, present whenever a lawful `<` was found.
fn lt_get_bang(lt_inst: &Option<Expr>) -> Res<Expr> {
    match lt_inst {
        Some(e) => Ok(e.clone()),
        None => crate::grind::handles::panic_m(
            "PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none",
        ),
    }
}

/// `getStructId?.go? type` (private): the type's order structure, pushed to the state.
fn go_q(g: &mut GoalM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    let Some(u) = crate::meta::dec_level::get_dec_level_q(meta(g), ty)? else {
        return Ok(None);
    };
    let Some(le_inst) = get_inst_q(g, LE.get(), &u, ty)? else {
        return Ok(None);
    };
    let Some(is_preorder_inst) = mk_is_preorder_inst_q(g, &u, ty, Some(&le_inst))? else {
        return Ok(None);
    };
    let is_partial_inst = mk_is_partial_order_inst_q(g, &u, ty, Some(&le_inst))?;
    let is_linear_pre_inst = mk_is_linear_preorder_inst_q(g, &u, ty, Some(&le_inst))?;
    let lt_inst = get_inst_q(g, LT.get(), &u, ty)?;
    let le_fn = internalize_fn(g, app(c1(LE_LE.get(), &u), &[ty, &le_inst]))?;
    let (lawful_order_lt_inst, lt_fn) = match &lt_inst {
        Some(lt) => {
            let inst = mk_lawful_order_lt_inst_q(g, &u, ty, Some(lt), Some(&le_inst))?;
            if inst.is_none() {
                (None, None)
            } else {
                let lt_fn = internalize_fn(g, app(c1(LT_LT.get(), &u), &[ty, lt]))?;
                (inst, Some(lt_fn))
            }
        }
        None => (None, None),
    };
    let (ring_id, ring_inst, ordered_ring_inst, is_comm_ring) = if lawful_order_lt_inst.is_none() {
        (None, None, None, false)
    } else if let Some(ring_id) = get_comm_ring_id_q(g, ty)? {
        let ring_inst = ring_m_run(g, ring_id.clone(), |m| {
            Ok(get_comm_ring(m)?.to_ring().ring_inst().clone())
        })?;
        let semiring_inst = ring_m_run(g, ring_id.clone(), |m| {
            Ok(get_comm_ring(m)?.to_ring().semiring_inst().clone())
        })?;
        let lt = lt_get_bang(&lt_inst)?;
        match mk_ordered_ring_inst_q(g, &u, ty, &semiring_inst, &le_inst, &lt, &is_preorder_inst)? {
            None => (None, None, None, true),
            Some(ord) => (Some(ring_id), Some(ring_inst), Some(ord), true),
        }
    } else if let Some(ring_id) = get_non_comm_ring_id_q(g, ty)? {
        let semiring_inst = non_comm_ring_m_run(g, ring_id.clone(), |n| {
            Ok(nc_get_ring(n)?.semiring_inst().clone())
        })?;
        let ring_inst = non_comm_ring_m_run(g, ring_id.clone(), |n| {
            Ok(nc_get_ring(n)?.ring_inst().clone())
        })?;
        let lt = lt_get_bang(&lt_inst)?;
        match mk_ordered_ring_inst_q(g, &u, ty, &semiring_inst, &le_inst, &lt, &is_preorder_inst)? {
            None => (None, None, None, true),
            Some(ord) => (Some(ring_id), Some(ring_inst), Some(ord), false),
        }
    } else {
        (None, None, None, false)
    };
    let id = Nat::from_u64(get_prime(g)?.structs().len() as u64);
    let parray = || PersistentArray::<Obj>::empty().into_obj();
    let phashmap = || PersistentHashMap::<ExprPtr, Obj>::empty().into_obj();
    let s = Struct::mk(
        id.clone(),
        ty.clone(),
        u,
        is_preorder_inst,
        le_inst,
        LOption::from_option(lt_inst),
        LOption::from_option(is_partial_inst),
        LOption::from_option(is_linear_pre_inst),
        LOption::from_option(lawful_order_lt_inst),
        LOption::from_option(ring_id),
        is_comm_ring,
        LOption::from_option(ring_inst),
        LOption::from_option(ordered_ring_inst),
        le_fn,
        LOption::from_option(lt_fn),
        parray(),
        phashmap(),
        phashmap(),
        phashmap(),
        parray(),
        parray(),
        parray(),
        lean_types::List::nil(),
    );
    modify_with(g, move |st: State| {
        let structs = st.structs().clone();
        let st = st.with_structs(lean_obj::LArray::new());
        st.with_structs(structs.push(s))
    });
    Ok(Some(id))
}

/// `getStructId?.go?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.StructId.0.Lean.Meta.Grind.Order.getStructId?.go?",
    boxed
)]
pub fn entry_go_q(g: &mut GoalM<'_>, ty: Expr) -> Res<LOption<Nat>> {
    Ok(LOption::from_option(go_q(g, &ty)?))
}

/// `getStructId? type`: the order structure id of `type` (classified once per goal, failures
/// cached) when the `order` option is on.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.getStructId?", boxed)]
pub fn get_struct_id(g: &mut GoalM<'_>, ty: Expr) -> Res<LOption<Nat>> {
    if !grind_ctx(g).config().order() {
        return Ok(LOption::none());
    }
    if let Some(id) =
        PersistentHashMap::<ExprPtr, LOption<Nat>>::cast_ref(get_prime(g)?.type_id_of())
            .find(&ExprPtr::mk(ty.clone()))
            .cloned()
    {
        return Ok(id);
    }
    let id = LOption::from_option(go_q(g, &ty)?);
    let id2 = id.clone();
    modify_with(g, move |st: State| {
        let m = PersistentHashMap::<ExprPtr, LOption<Nat>>::cast_ref(st.type_id_of())
            .clone()
            .insert(ExprPtr::mk(ty), id2);
        st.with_type_id_of(m.into_obj())
    });
    Ok(id)
}
