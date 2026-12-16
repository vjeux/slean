//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Arith/Classify.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): classifying a type's algebraic structure (commutative ring,
//! non-commutative ring, commutative semiring through its envelope ring, non-commutative
//! semiring) and its order structure, the results recorded in the arithmetic state.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; its C entries
//! are generated (`ports.txt`, `gen/exports.rs`).

// spec 036 FR4: held on v4.37 (Lean.Meta.Sym.Arith.Classify builds v4.37's new Ring/Semiring fields): Rust callers reach the compiled originals.
slean_version::if_lt_4_37! {
use crate::arith::insts::{
    get_is_char_inst_q, get_no_zero_div_inst_q,
    mk_is_linear_preorder_inst_q, mk_is_partial_order_inst_q, mk_is_preorder_inst_q,
    mk_lawful_order_lt_inst_q,
};
use crate::arith::types::{get_arith_state, modify_arith_state};
use crate::expr_match::safe::{app_of, spine};
use crate::name;
use crate::sym_m::{lean_panic, report_issue_if_verbose, share_common};
use crate::synth_instance::{register_instance, synth_instance_q};
use lean_containers::PersistentHashMapExt;
use lean_obj::{LArray, Nat, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::arith::types::{
    ClassifyResult, ClassifyResultView, CommRing, CommSemiring, Ring, Semiring,
};
slean_version::if_ge_4_36! {
    use lean_types::lean::meta::sym::arith::types::Order;
}
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::monad::SymM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

name! {
    GRIND_RING = "grind.ring",
    NAT = "Nat",
    OF_COMM_SEMIRING = "Lean.Grind.CommRing.OfCommSemiring.ofCommSemiring",
    COMM_RING_TO_RING = "Lean.Grind.CommRing.toRing",
    RING_TO_SEMIRING = "Lean.Grind.Ring.toSemiring",
    COMM_RING_TO_COMM_SEMIRING = "Lean.Grind.CommRing.toCommSemiring",
    COMM_RING = "Lean.Grind.CommRing",
    RING = "Lean.Grind.Ring",
    SEMIRING = "Lean.Grind.Semiring",
    COMM_SEMIRING = "Lean.Grind.CommSemiring",
    NAT_MODULE = "Lean.Grind.NatModule",
    SEMIRING_TO_NAT_MODULE = "Lean.Grind.Semiring.toNatModule",
    HADD = "HAdd",
    INST_HADD = "instHAdd",
    SEMIRING_TO_ADD = "Lean.Grind.Semiring.toAdd",
    HMUL = "HMul",
    INST_HMUL = "instHMul",
    SEMIRING_TO_MUL = "Lean.Grind.Semiring.toMul",
    HSUB = "HSub",
    INST_HSUB = "instHSub",
    RING_TO_SUB = "Lean.Grind.Ring.toSub",
    NEG = "Neg",
    RING_TO_NEG = "Lean.Grind.Ring.toNeg",
    HPOW = "HPow",
    SEMIRING_NPOW = "Lean.Grind.Semiring.npow",
    NAT_CAST = "NatCast",
    SEMIRING_NAT_CAST = "Lean.Grind.Semiring.natCast",
    INT_CAST = "IntCast",
    RING_INT_CAST = "Lean.Grind.Ring.intCast",
    ADD = "Add",
    ADD_RIGHT_CANCEL = "Lean.Grind.AddRightCancel",
    INST_IS_CHAR_P_Q = "Lean.Grind.Ring.OfSemiring.instIsCharPQOfAddRightCancel",
    INST_NO_NAT_ZERO_DIVISORS_Q = "Lean.Grind.Ring.OfSemiring.instNoNatZeroDivisorsQOfAddRightCancel",
    FIELD = "Lean.Grind.Field",
    OF_SEMIRING_Q = "Lean.Grind.Ring.OfSemiring.Q",
    COMM_SEMIRING_TO_SEMIRING = "Lean.Grind.CommSemiring.toSemiring",
    ORDERED_RING = "Lean.Grind.OrderedRing",
    LE = "LE",
    LT = "LT",
    LE_LE = "LE.le",
    LT_LT = "LT.lt",
}

/// `mkConst n us`.
fn c(n: &Name, us: &[&Level]) -> Expr {
    let mut l = lean_types::List::nil();
    for u in us.iter().rev() {
        l = lean_types::List::cons((*u).clone(), l);
    }
    Expr::r#const(n.clone(), l)
}

/// `mkApp f a₁ … aₙ`.
fn app(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

/// `trace[grind.ring] msg`.
fn trace_ring(
    s: &mut SymM<'_>,
    msg: impl FnOnce() -> slean_core::rt::message::MessageData,
) -> Res<()> {
    // v4.35's classification traces nothing (spec 036 FR4).
    if slean_version::if_else_ge_4_36!({ false } else { true }) {
        let _ = msg;
        return Ok(());
    }
    let enabled =
        slean_core::rt::trace::is_tracing_enabled_for(s.inner_mut().inner_mut(), GRIND_RING.get());
    if enabled {
        slean_core::rt::trace::add_trace(s.inner_mut(), GRIND_RING.get(), msg())?;
    }
    Ok(())
}

/// `getDecLevel? type` (`MetaM`); v4.35's classification calls `getDecLevel type`, an error when
/// the level is not a successor (spec 036 FR4).
fn get_dec_level_q(s: &mut SymM<'_>, ty: &Expr) -> Res<Option<Level>> {
    slean_version::if_else_ge_4_36!({
        Ok(
            slean_meta::dec_level::exports::get_dec_level_q(s.inner_mut(), ty.clone())?
                .get()
                .cloned(),
        )
    } else {
        Ok(Some(slean_meta::dec_level::exports::get_dec_level(
            s.inner_mut(),
            ty.clone(),
        )?))
    })
}

/// `Sym.synthInstance? type` as a Rust option.
fn synth(s: &mut SymM<'_>, ty: Expr) -> Res<Option<Expr>> {
    Ok(synth_instance_q(s, ty)?.get().cloned())
}

/// A Rust option as a Lean one.
fn lopt<T: Value + Clone>(o: Option<T>) -> LOption<T> {
    LOption::from_option(o)
}

/// `Option.isSome` as the message `true`/`false`.
fn bool_msg(b: bool) -> slean_core::rt::message::MessageData {
    slean_core::m!(if b { "true" } else { "false" })
}

/// `tryCommRingQ? type base semiringInst commSemiringInst` (private): the envelope ring
/// `OfSemiring.Q base` of a commutative semiring, its instances registered.
fn try_comm_ring_q_q(
    s: &mut SymM<'_>,
    ty: &Expr,
    base: &Expr,
    semiring_inst: &Expr,
    comm_semiring_inst: &Expr,
) -> Res<Option<Nat>> {
    let Some(u) = get_dec_level_q(s, base)? else {
        return Ok(None);
    };
    let comm_ring_inst = app(
        c(OF_COMM_SEMIRING.get(), &[&u]),
        &[base, comm_semiring_inst],
    );
    let ring_inst = app(c(COMM_RING_TO_RING.get(), &[&u]), &[ty, &comm_ring_inst]);
    let semiring_inst_q = app(c(RING_TO_SEMIRING.get(), &[&u]), &[ty, &ring_inst]);
    let comm_semiring_inst_q = app(
        c(COMM_RING_TO_COMM_SEMIRING.get(), &[&u]),
        &[ty, &semiring_inst_q],
    );
    register_instance(
        s,
        app(c(COMM_RING.get(), &[&u]), &[ty]),
        comm_ring_inst.clone(),
    )?;
    register_instance(s, app(c(RING.get(), &[&u]), &[ty]), ring_inst.clone())?;
    register_instance(
        s,
        app(c(SEMIRING.get(), &[&u]), &[ty]),
        semiring_inst_q.clone(),
    )?;
    register_instance(
        s,
        app(c(COMM_SEMIRING.get(), &[&u]), &[ty]),
        comm_semiring_inst_q.clone(),
    )?;
    register_instance(
        s,
        app(c(NAT_MODULE.get(), &[&u]), &[ty]),
        app(
            c(SEMIRING_TO_NAT_MODULE.get(), &[&u]),
            &[ty, &semiring_inst_q],
        ),
    )?;
    register_instance(
        s,
        app(c(HADD.get(), &[&u, &u, &u]), &[ty, ty, ty]),
        app(
            c(INST_HADD.get(), &[&u]),
            &[
                ty,
                &app(c(SEMIRING_TO_ADD.get(), &[&u]), &[ty, &semiring_inst_q]),
            ],
        ),
    )?;
    register_instance(
        s,
        app(c(HMUL.get(), &[&u, &u, &u]), &[ty, ty, ty]),
        app(
            c(INST_HMUL.get(), &[&u]),
            &[
                ty,
                &app(c(SEMIRING_TO_MUL.get(), &[&u]), &[ty, &semiring_inst_q]),
            ],
        ),
    )?;
    register_instance(
        s,
        app(c(HSUB.get(), &[&u, &u, &u]), &[ty, ty, ty]),
        app(
            c(INST_HSUB.get(), &[&u]),
            &[ty, &app(c(RING_TO_SUB.get(), &[&u]), &[ty, &ring_inst])],
        ),
    )?;
    register_instance(
        s,
        app(c(NEG.get(), &[&u]), &[ty]),
        app(c(RING_TO_NEG.get(), &[&u]), &[ty, &ring_inst]),
    )?;
    let zero = Level::zero();
    let nat = Expr::r#const(NAT.get().clone(), lean_types::List::nil());
    register_instance(
        s,
        app(c(HPOW.get(), &[&u, &zero, &u]), &[ty, &nat, ty]),
        app(c(SEMIRING_NPOW.get(), &[&u]), &[ty, &semiring_inst_q]),
    )?;
    register_instance(
        s,
        app(c(NAT_CAST.get(), &[&u]), &[ty]),
        app(c(SEMIRING_NAT_CAST.get(), &[&u]), &[ty, &semiring_inst_q]),
    )?;
    register_instance(
        s,
        app(c(INT_CAST.get(), &[&u]), &[ty]),
        app(c(RING_INT_CAST.get(), &[&u]), &[ty, &ring_inst]),
    )?;
    trace_ring(s, || slean_core::m!("new ring: ", ty.clone()))?;
    // Premises on the base type for the conditional envelope instances.
    let add_right_cancel_inst = match synth(s, app(c(ADD.get(), &[&u]), &[base]))? {
        None => None,
        Some(add_inst) => synth(s, app(c(ADD_RIGHT_CANCEL.get(), &[&u]), &[base, &add_inst]))?,
    };
    let char_inst = match &add_right_cancel_inst {
        None => None,
        Some(arc) => match get_is_char_inst_q(s, &u, base, semiring_inst)? {
            None => None,
            Some((base_char_inst, n)) => {
                let inst = app(
                    c(INST_IS_CHAR_P_Q.get(), &[&u]),
                    &[
                        base,
                        &slean_data::vocab::expr::mk_raw_nat_lit(n.clone()),
                        semiring_inst,
                        arc,
                        &base_char_inst,
                    ],
                );
                Some((inst, n))
            }
        },
    };
    let no_zero_div_inst = match &add_right_cancel_inst {
        None => None,
        Some(arc) => match get_no_zero_div_inst_q(s, &u, base)? {
            None => None,
            Some(nzd) => Some(app(
                c(INST_NO_NAT_ZERO_DIVISORS_Q.get(), &[&u]),
                &[base, semiring_inst, arc, &nzd],
            )),
        },
    };
    let has_nzd = no_zero_div_inst.is_some();
    trace_ring(s, || {
        slean_core::m!("NoNatZeroDivisors available: ", bool_msg(has_nzd))
    })?;
    trace_ring(s, || slean_core::m!("PowIdentity available: false"))?;
    let id = Nat::from_u64(get_arith_state(s)?.rings().len() as u64);
    let ring_base = slean_version::if_else_ge_4_36!({
        Ring::mk(
            id.clone(),
            ty.clone(),
            u,
            ring_inst,
            semiring_inst_q.clone(),
            lopt(char_inst.map(|(e, n)| lean_types::Prod::new(e, n))),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
        )
    } else {
        Ring::mk(
            id.clone(),
            ty.clone(),
            u,
            ring_inst,
            semiring_inst_q.clone(),
            lopt(char_inst.map(|(e, n)| lean_types::Prod::new(e, n))),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
        )
    });
    let ring = slean_version::if_else_ge_4_36!({
        CommRing::mk(
            ring_base,
            LOption::none(),
            LOption::none(),
            LOption::none(),
            comm_semiring_inst_q,
            comm_ring_inst,
            lopt(no_zero_div_inst),
            LOption::none(),
            LOption::none(),
        )
    } else {
        CommRing::mk(
            ring_base,
            LOption::none(),
            LOption::none(),
            comm_semiring_inst_q,
            comm_ring_inst,
            lopt(no_zero_div_inst),
            LOption::none(),
        )
    });
    modify_arith_state(s, |st| {
        let rings = st.rings().clone().push(ring);
        st.with_rings(rings)
    });
    Ok(Some(id))
}

/// `tryCommRingCore? type` (private): a `CommRing` instance of `type`.
fn try_comm_ring_core_q(s: &mut SymM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    let Some(u) = get_dec_level_q(s, ty)? else {
        return Ok(None);
    };
    let comm_ring = app(c(COMM_RING.get(), &[&u]), &[ty]);
    let Some(comm_ring_inst) = synth(s, comm_ring)? else {
        return Ok(None);
    };
    let ring_inst = app(c(COMM_RING_TO_RING.get(), &[&u]), &[ty, &comm_ring_inst]);
    let semiring_inst = app(c(RING_TO_SEMIRING.get(), &[&u]), &[ty, &ring_inst]);
    let comm_semiring_inst = app(
        c(COMM_RING_TO_COMM_SEMIRING.get(), &[&u]),
        &[ty, &semiring_inst],
    );
    trace_ring(s, || slean_core::m!("new ring: ", ty.clone()))?;
    let char_inst = get_is_char_inst_q(s, &u, ty, &semiring_inst)?;
    let no_zero_div_inst = get_no_zero_div_inst_q(s, &u, ty)?;
    let has_nzd = no_zero_div_inst.is_some();
    trace_ring(s, || {
        slean_core::m!("NoNatZeroDivisors available: ", bool_msg(has_nzd))
    })?;
    let field_inst = synth(s, app(c(FIELD.get(), &[&u]), &[ty]))?;
    // v4.35 looks for no `PowIdentity` instance (spec 036 FR4).
    let pow_identity_inst: Option<(Expr, Expr, Nat)> = slean_version::if_else_ge_4_36!({
        crate::arith::insts::get_pow_identity_inst_q(s, &u, ty)?
    } else {
        None
    });
    let has_pi = pow_identity_inst.is_some();
    trace_ring(s, || {
        slean_core::m!("PowIdentity available: ", bool_msg(has_pi))
    })?;
    let id = Nat::from_u64(get_arith_state(s)?.rings().len() as u64);
    let ring_base = slean_version::if_else_ge_4_36!({
        Ring::mk(
            id.clone(),
            ty.clone(),
            u,
            ring_inst,
            semiring_inst,
            lopt(char_inst.map(|(e, n)| lean_types::Prod::new(e, n))),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
        )
    } else {
        Ring::mk(
            id.clone(),
            ty.clone(),
            u,
            ring_inst,
            semiring_inst,
            lopt(char_inst.map(|(e, n)| lean_types::Prod::new(e, n))),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
        )
    });
    let ring = slean_version::if_else_ge_4_36!({
        CommRing::mk(
            ring_base,
            LOption::none(),
            LOption::none(),
            LOption::none(),
            comm_semiring_inst,
            comm_ring_inst,
            lopt(no_zero_div_inst),
            lopt(field_inst),
            lopt(
                pow_identity_inst
                    .map(|(a, b, n)| lean_types::Prod::new(a, lean_types::Prod::new(b, n))),
            ),
        )
    } else {
        {
            let _ = pow_identity_inst;
            CommRing::mk(
                ring_base,
                LOption::none(),
                LOption::none(),
                comm_semiring_inst,
                comm_ring_inst,
                lopt(no_zero_div_inst),
                lopt(field_inst),
            )
        }
    });
    modify_arith_state(s, |st| {
        let rings = st.rings().clone().push(ring);
        st.with_rings(rings)
    });
    Ok(Some(id))
}

/// `tryCommRing? type` (private): the envelope path for `OfSemiring.Q base` over
/// `CommSemiring.toSemiring`, the generic path otherwise.
fn try_comm_ring_q(s: &mut SymM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    // v4.35 has no envelope fast path (spec 036 FR4).
    if slean_version::if_else_ge_4_36!({ false } else { true }) {
        return try_comm_ring_core_q(s, ty);
    }
    let (f, args) = spine(ty);
    let Some([base, semiring_inst]) = app_of(&f, &args, OF_SEMIRING_Q.get(), 2) else {
        return try_comm_ring_core_q(s, ty);
    };
    let (base, semiring_inst) = (base.clone(), semiring_inst.clone());
    let (f2, args2) = spine(&semiring_inst);
    let Some([_, comm_semiring_inst]) = app_of(&f2, &args2, COMM_SEMIRING_TO_SEMIRING.get(), 2)
    else {
        return try_comm_ring_core_q(s, ty);
    };
    let comm_semiring_inst = comm_semiring_inst.clone();
    try_comm_ring_q_q(s, ty, &base, &semiring_inst, &comm_semiring_inst)
}

/// `tryNonCommRing? type` (private): a `Ring` instance of `type`.
fn try_non_comm_ring_q(s: &mut SymM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    let Some(u) = get_dec_level_q(s, ty)? else {
        return Ok(None);
    };
    let ring = app(c(RING.get(), &[&u]), &[ty]);
    let Some(ring_inst) = synth(s, ring)? else {
        return Ok(None);
    };
    let semiring_inst = app(c(RING_TO_SEMIRING.get(), &[&u]), &[ty, &ring_inst]);
    trace_ring(s, || slean_core::m!("new ring: ", ty.clone()))?;
    let char_inst = get_is_char_inst_q(s, &u, ty, &semiring_inst)?;
    let id = Nat::from_u64(get_arith_state(s)?.nc_rings().len() as u64);
    let r = slean_version::if_else_ge_4_36!({
        Ring::mk(
            id.clone(),
            ty.clone(),
            u,
            ring_inst,
            semiring_inst,
            lopt(char_inst.map(|(e, n)| lean_types::Prod::new(e, n))),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
        )
    } else {
        Ring::mk(
            id.clone(),
            ty.clone(),
            u,
            ring_inst,
            semiring_inst,
            lopt(char_inst.map(|(e, n)| lean_types::Prod::new(e, n))),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
        )
    });
    modify_arith_state(s, |st| {
        let v = st.nc_rings().clone().push(r);
        st.with_nc_rings(v)
    });
    Ok(Some(id))
}

type ClassifyCache = PersistentHashMap<ExprPtr, ClassifyResult>;
type OrderCache = PersistentHashMap<ExprPtr, LOption<Nat>>;

/// The cached classification of `type`.
fn cached_classify(s: &mut SymM<'_>, ty: &Expr) -> Res<Option<ClassifyResult>> {
    let st = get_arith_state(s)?;
    Ok(ClassifyCache::cast_ref(st.type_classify())
        .find(&ExprPtr::mk(ty.clone()))
        .cloned())
}

/// The classification of `type` recorded.
fn cache_classify(s: &mut SymM<'_>, ty: &Expr, r: ClassifyResult) {
    modify_arith_state(s, |st| {
        let m =
            ClassifyCache::from_obj(st.type_classify().clone()).insert(ExprPtr::mk(ty.clone()), r);
        st.with_type_classify(m.into_obj())
    });
}

/// `tryCacheAndCommRing? type` (private): `tryCommRing?`, cached.
fn try_cache_and_comm_ring_q(s: &mut SymM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    if let Some(r) = cached_classify(s, ty)? {
        return Ok(match r.view() {
            ClassifyResultView::CommRing { id } => Some(id.clone()),
            _ => None,
        });
    }
    let id = try_comm_ring_q(s, ty)?;
    let r = match &id {
        None => ClassifyResult::none(),
        Some(id) => ClassifyResult::comm_ring(id.clone()),
    };
    cache_classify(s, ty, r);
    Ok(id)
}

/// `tryCommSemiring? type` (private): a `CommSemiring` instance of `type`, with its envelope
/// ring.
fn try_comm_semiring_q(s: &mut SymM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    let Some(u) = get_dec_level_q(s, ty)? else {
        return Ok(None);
    };
    let comm_semiring = app(c(COMM_SEMIRING.get(), &[&u]), &[ty]);
    let Some(comm_semiring_inst) = synth(s, comm_semiring)? else {
        return Ok(None);
    };
    let semiring_inst = app(
        c(COMM_SEMIRING_TO_SEMIRING.get(), &[&u]),
        &[ty, &comm_semiring_inst],
    );
    let q0 = app(c(OF_SEMIRING_Q.get(), &[&u]), &[ty, &semiring_inst]);
    let q0 = crate::canon::sym_canon(s, q0)?;
    let q = share_common(s, q0)?;
    let Some(ring_id) = try_cache_and_comm_ring_q(s, &q)? else {
        let msg = slean_core::m!(
            "unexpected failure initializing ring",
            slean_core::rt::message::indent_expr(&q)
        );
        report_issue_if_verbose(s, msg)?;
        return Ok(None);
    };
    let id = Nat::from_u64(get_arith_state(s)?.semirings().len() as u64);
    let sr_base = slean_version::if_else_ge_4_36!({
        Semiring::mk(
            id.clone(),
            ty.clone(),
            u,
            semiring_inst,
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
        )
    } else {
        Semiring::mk(
            id.clone(),
            ty.clone(),
            u,
            semiring_inst,
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
        )
    });
    let sr = CommSemiring::mk(
        sr_base,
        ring_id.clone(),
        comm_semiring_inst,
        LOption::none(),
        LOption::none(),
    );
    modify_arith_state(s, |st| {
        let v = st.semirings().clone().push(sr);
        st.with_semirings(v)
    });
    // Link the envelope ring back to this semiring.
    let rid = ring_id.to_u64().map_or(usize::MAX, |v| v as usize);
    let sid = id.clone();
    modify_arith_state(s, |st| {
        let mut rings: Vec<CommRing> = st.rings().iter().cloned().collect();
        if let Some(r) = rings.get_mut(rid) {
            *r = r.clone().with_semiring_id_q(LOption::some(sid));
        }
        st.with_rings(LArray::from_vec(rings))
    });
    Ok(Some(id))
}

/// `tryNonCommSemiring? type` (private): a `Semiring` instance of `type`.
fn try_non_comm_semiring_q(s: &mut SymM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    let Some(u) = get_dec_level_q(s, ty)? else {
        return Ok(None);
    };
    let semiring = app(c(SEMIRING.get(), &[&u]), &[ty]);
    let Some(semiring_inst) = synth(s, semiring)? else {
        return Ok(None);
    };
    let id = Nat::from_u64(get_arith_state(s)?.nc_semirings().len() as u64);
    let sr = slean_version::if_else_ge_4_36!({
        Semiring::mk(
            id.clone(),
            ty.clone(),
            u,
            semiring_inst,
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
        )
    } else {
        Semiring::mk(
            id.clone(),
            ty.clone(),
            u,
            semiring_inst,
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
        )
    });
    modify_arith_state(s, |st| {
        let v = st.nc_semirings().clone().push(sr);
        st.with_nc_semirings(v)
    });
    Ok(Some(id))
}

/// `classify? type`: the algebraic structure of `type`, cached (failures as `.none`).
pub fn classify_q(s: &mut SymM<'_>, ty: &Expr) -> Res<ClassifyResult> {
    if let Some(r) = cached_classify(s, ty)? {
        return Ok(r);
    }
    let r = classify_go(s, ty)?;
    cache_classify(s, ty, r.clone());
    Ok(r)
}

/// `classify?.go`: the strongest structure first (CommRing > Ring > CommSemiring > Semiring).
fn classify_go(s: &mut SymM<'_>, ty: &Expr) -> Res<ClassifyResult> {
    Ok(if let Some(id) = try_comm_ring_q(s, ty)? {
        ClassifyResult::comm_ring(id)
    } else if let Some(id) = try_non_comm_ring_q(s, ty)? {
        ClassifyResult::non_comm_ring(id)
    } else if let Some(id) = try_comm_semiring_q(s, ty)? {
        ClassifyResult::comm_semiring(id)
    } else if let Some(id) = try_non_comm_semiring_q(s, ty)? {
        ClassifyResult::non_comm_semiring(id)
    } else {
        ClassifyResult::none()
    })
}

/// `canonFn fn` (private).
fn canon_fn(s: &mut SymM<'_>, f: Expr) -> Res<Expr> {
    let f = crate::canon::sym_canon(s, f)?;
    share_common(s, f)
}

/// `mkOrderedRingInst? u type semiringInst leInst ltInst isPreorderInst` (private).
fn mk_ordered_ring_inst_q(
    s: &mut SymM<'_>,
    u: &Level,
    ty: &Expr,
    semiring_inst: &Expr,
    le_inst: &Expr,
    lt_inst: &Expr,
    is_preorder_inst: &Expr,
) -> Res<Option<Expr>> {
    synth(
        s,
        app(
            c(ORDERED_RING.get(), &[u]),
            &[ty, semiring_inst, le_inst, lt_inst, is_preorder_inst],
        ),
    )
}

/// `xs[i]!` of an arithmetic-state array (a panic and the default when out of bounds).
fn get_bang<T: Value + Clone>(xs: &LArray<T>, i: &Nat, default: impl FnOnce() -> T) -> T {
    let i = i.to_u64().map_or(usize::MAX, |v| v as usize);
    match xs.get(i) {
        Some(x) => x.clone(),
        None => {
            lean_panic("Error: index out of bounds");
            default()
        }
    }
}

/// `tryOrder? type` (private): the order structure of `type`.
fn try_order_q(s: &mut SymM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    let Some(u) = get_dec_level_q(s, ty)? else {
        return Ok(None);
    };
    let Some(le_inst) = synth(s, app(c(LE.get(), &[&u]), &[ty]))? else {
        return Ok(None);
    };
    let Some(is_preorder_inst) = mk_is_preorder_inst_q(s, &u, ty, Some(&le_inst))? else {
        return Ok(None);
    };
    let is_partial_inst = mk_is_partial_order_inst_q(s, &u, ty, Some(&le_inst))?;
    let is_linear_pre_inst = mk_is_linear_preorder_inst_q(s, &u, ty, Some(&le_inst))?;
    let lt_inst = synth(s, app(c(LT.get(), &[&u]), &[ty]))?;
    let le_fn = canon_fn(s, app(c(LE_LE.get(), &[&u]), &[ty, &le_inst]))?;
    let (lawful_order_lt_inst, lt_fn) = match &lt_inst {
        Some(lt) => {
            let inst = mk_lawful_order_lt_inst_q(s, &u, ty, Some(lt), Some(&le_inst))?;
            if inst.is_none() {
                (None, None)
            } else {
                let f = canon_fn(s, app(c(LT_LT.get(), &[&u]), &[ty, lt]))?;
                (inst, Some(f))
            }
        }
        None => (None, None),
    };
    // `ltInst?.get!` (an `LT` instance exists whenever `lawfulOrderLTInst?` does).
    let lt_get = |lt: &Option<Expr>| -> Expr {
        match lt {
            Some(e) => e.clone(),
            None => {
                lean_panic("PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none");
                Expr::bvar(Nat::small(0))
            }
        }
    };
    let none6 = (None, None, true, None, None);
    let (ring_id, semiring_id, is_comm_semiring, ring_inst, ordered_ring_inst, is_comm_ring) =
        if lawful_order_lt_inst.is_none() {
            (None, None, true, None, None, false)
        } else {
            let cr = classify_q(s, ty)?;
            match cr.view() {
                ClassifyResultView::CommRing { id } => {
                    let id = id.clone();
                    let st = get_arith_state(s)?;
                    let ring = get_bang(st.rings(), &id, || {
                        crate::lean_globals::lean::meta::sym::arith::types::INST_INHABITED_COMM_RING_DEFAULT.get().clone()
                    });
                    let sr_inst = ring.to_ring().semiring_inst().clone();
                    let lt = lt_get(&lt_inst);
                    match mk_ordered_ring_inst_q(
                        s,
                        &u,
                        ty,
                        &sr_inst,
                        &le_inst,
                        &lt,
                        &is_preorder_inst,
                    )? {
                        None => (none6.0, none6.1, none6.2, none6.3, none6.4, true),
                        Some(ori) => (
                            Some(id),
                            None,
                            true,
                            Some(ring.to_ring().ring_inst().clone()),
                            Some(ori),
                            true,
                        ),
                    }
                }
                ClassifyResultView::NonCommRing { id } => {
                    let id = id.clone();
                    let st = get_arith_state(s)?;
                    let ring = get_bang(st.nc_rings(), &id, || {
                        crate::lean_globals::lean::meta::sym::arith::types::INST_INHABITED_RING_DEFAULT.get().clone()
                    });
                    let sr_inst = ring.semiring_inst().clone();
                    let lt = lt_get(&lt_inst);
                    match mk_ordered_ring_inst_q(
                        s,
                        &u,
                        ty,
                        &sr_inst,
                        &le_inst,
                        &lt,
                        &is_preorder_inst,
                    )? {
                        None => (None, None, true, None, None, false),
                        Some(ori) => (
                            Some(id),
                            None,
                            true,
                            Some(ring.ring_inst().clone()),
                            Some(ori),
                            false,
                        ),
                    }
                }
                ClassifyResultView::CommSemiring { id } => {
                    let id = id.clone();
                    let st = get_arith_state(s)?;
                    let sr = get_bang(st.semirings(), &id, || {
                        crate::lean_globals::lean::meta::sym::arith::types::INST_INHABITED_COMM_SEMIRING_DEFAULT.get().clone()
                    });
                    let sr_inst = sr.to_semiring().semiring_inst().clone();
                    let lt = lt_get(&lt_inst);
                    match mk_ordered_ring_inst_q(
                        s,
                        &u,
                        ty,
                        &sr_inst,
                        &le_inst,
                        &lt,
                        &is_preorder_inst,
                    )? {
                        None => (None, None, true, None, None, false),
                        Some(ori) => (None, Some(id), true, None, Some(ori), false),
                    }
                }
                ClassifyResultView::NonCommSemiring { id } => {
                    let id = id.clone();
                    let st = get_arith_state(s)?;
                    let sr = get_bang(st.nc_semirings(), &id, || {
                        crate::lean_globals::lean::meta::sym::arith::types::INST_INHABITED_SEMIRING_DEFAULT.get().clone()
                    });
                    let sr_inst = sr.semiring_inst().clone();
                    let lt = lt_get(&lt_inst);
                    match mk_ordered_ring_inst_q(
                        s,
                        &u,
                        ty,
                        &sr_inst,
                        &le_inst,
                        &lt,
                        &is_preorder_inst,
                    )? {
                        None => (None, None, true, None, None, false),
                        Some(ori) => (None, Some(id), false, None, Some(ori), false),
                    }
                }
                _ => (None, None, true, None, None, false),
            }
        };
    slean_version::if_else_ge_4_36!({
        {
            let id = Nat::from_u64(get_arith_state(s)?.orders().len() as u64);
            let order = Order::mk(
                id.clone(),
                ty.clone(),
                u,
                is_preorder_inst,
                le_inst,
                lopt(lt_inst),
                lopt(is_partial_inst),
                lopt(is_linear_pre_inst),
                lopt(lawful_order_lt_inst),
                lopt(ring_id),
                is_comm_ring,
                lopt(semiring_id),
                is_comm_semiring,
                lopt(ring_inst),
                lopt(ordered_ring_inst),
                le_fn,
                lopt(lt_fn),
            );
            modify_arith_state(s, |st| {
                let v = st.orders().clone().push(order);
                st.with_orders(v)
            });
            Ok(Some(id))
        }
    } else {
        {
            let _ = (
                u,
                is_preorder_inst,
                le_inst,
                lt_inst,
                is_partial_inst,
                is_linear_pre_inst,
                lawful_order_lt_inst,
                ring_id,
                is_comm_ring,
                semiring_id,
                is_comm_semiring,
                ring_inst,
                ordered_ring_inst,
                le_fn,
                lt_fn,
            );
            Ok(None)
        }
    })
}

/// `classifyOrder? type`: the order structure of `type`, cached (failures as `none`).
pub fn classify_order_q(s: &mut SymM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    slean_version::if_else_ge_4_36!({
        {
            let st = get_arith_state(s)?;
            if let Some(id) = OrderCache::cast_ref(st.type_order_classify())
                .find(&ExprPtr::mk(ty.clone()))
                .cloned()
            {
                return Ok(id.get().cloned());
            }
            let id = try_order_q(s, ty)?;
            let v = lopt(id.clone());
            modify_arith_state(s, |st| {
                let m = OrderCache::from_obj(st.type_order_classify().clone())
                    .insert(ExprPtr::mk(ty.clone()), v);
                st.with_type_order_classify(m.into_obj())
            });
            Ok(id)
        }
    } else {
        {
            let _ = (s, ty);
            Ok(None)
        }
    })
}

// ----- C entries (the compiled signatures' argument forms)

/// `classify? type`.
pub fn entry_classify_q(s: &mut SymM<'_>, ty: Expr) -> Res<ClassifyResult> {
    classify_q(s, &ty)
}

/// `classifyOrder? type`.
pub fn entry_classify_order_q(s: &mut SymM<'_>, ty: Expr) -> Res<LOption<Nat>> {
    Ok(lopt(classify_order_q(s, &ty)?))
}

/// The private helpers' entries: their compiled symbols are lean-calls slots, so the all-Rust
/// link needs them from Rust.
pub mod helper_entries {
    use super::*;

    /// `tryCommRingQ? type base semiringInst commSemiringInst`.
    pub fn try_comm_ring_q_q(
        s: &mut SymM<'_>,
        ty: Expr,
        base: Expr,
        semiring_inst: Expr,
        comm_semiring_inst: Expr,
    ) -> Res<LOption<Nat>> {
        Ok(lopt(super::try_comm_ring_q_q(
            s,
            &ty,
            &base,
            &semiring_inst,
            &comm_semiring_inst,
        )?))
    }

    /// `tryCommRingCore? type`.
    pub fn try_comm_ring_core_q(s: &mut SymM<'_>, ty: Expr) -> Res<LOption<Nat>> {
        Ok(lopt(super::try_comm_ring_core_q(s, &ty)?))
    }

    /// `tryCommRing? type`.
    pub fn try_comm_ring_q(s: &mut SymM<'_>, ty: Expr) -> Res<LOption<Nat>> {
        Ok(lopt(super::try_comm_ring_q(s, &ty)?))
    }

    /// `tryNonCommRing? type`.
    pub fn try_non_comm_ring_q(s: &mut SymM<'_>, ty: Expr) -> Res<LOption<Nat>> {
        Ok(lopt(super::try_non_comm_ring_q(s, &ty)?))
    }

    /// `tryCacheAndCommRing? type`.
    pub fn try_cache_and_comm_ring_q(s: &mut SymM<'_>, ty: Expr) -> Res<LOption<Nat>> {
        Ok(lopt(super::try_cache_and_comm_ring_q(s, &ty)?))
    }

    /// `tryCommSemiring? type`.
    pub fn try_comm_semiring_q(s: &mut SymM<'_>, ty: Expr) -> Res<LOption<Nat>> {
        Ok(lopt(super::try_comm_semiring_q(s, &ty)?))
    }

    /// `tryNonCommSemiring? type`.
    pub fn try_non_comm_semiring_q(s: &mut SymM<'_>, ty: Expr) -> Res<LOption<Nat>> {
        Ok(lopt(super::try_non_comm_semiring_q(s, &ty)?))
    }

    /// `classify?.go` (over `classify?`'s `type`).
    pub fn classify_go(s: &mut SymM<'_>, ty: Expr) -> Res<ClassifyResult> {
        super::classify_go(s, &ty)
    }

    /// `canonFn fn`.
    pub fn canon_fn(s: &mut SymM<'_>, f: Expr) -> Res<Expr> {
        super::canon_fn(s, f)
    }

    /// `mkOrderedRingInst? u type semiringInst leInst ltInst isPreorderInst`.
    pub fn mk_ordered_ring_inst_q(
        s: &mut SymM<'_>,
        u: Level,
        ty: Expr,
        semiring_inst: Expr,
        le_inst: Expr,
        lt_inst: Expr,
        is_preorder_inst: Expr,
    ) -> Res<LOption<Expr>> {
        Ok(lopt(super::mk_ordered_ring_inst_q(
            s,
            &u,
            &ty,
            &semiring_inst,
            &le_inst,
            &lt_inst,
            &is_preorder_inst,
        )?))
    }

    /// `tryOrder? type`.
    pub fn try_order_q(s: &mut SymM<'_>, ty: Expr) -> Res<LOption<Nat>> {
        Ok(lopt(super::try_order_q(s, &ty)?))
    }
}

}

slean_version::if_ge_4_37! {
use lean_obj::Nat;
use lean_types::containers::OptionApi as _;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::arith::types::ClassifyResult;
use lean_types::monad::SymM;

/// `classify? type` on v4.37: its compiled original (held there; `Arith.Types` gained fields).
pub fn classify_q(s: &mut SymM<'_>, ty: &Expr) -> Result<ClassifyResult, Exception> {
    lean_calls::lean::meta::sym::arith::classify::classify_q(s, ty.clone()) // lean-calls: spec 036 FR4 (v4.37 held)
}

/// `classifyOrder? type` on v4.37: its compiled original.
pub fn classify_order_q(s: &mut SymM<'_>, ty: &Expr) -> Result<Option<Nat>, Exception> {
    Ok(lean_calls::lean::meta::sym::arith::classify::classify_order_q(s, ty.clone())?.get().cloned()) // lean-calls: spec 036 FR4 (v4.37 held)
}
}
