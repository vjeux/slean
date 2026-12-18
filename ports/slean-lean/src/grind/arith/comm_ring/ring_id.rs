//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/RingId.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the ids of the commutative rings, the
//! non-commutative rings, the commutative semirings (through their envelope ring
//! `OfSemiring.Q`) and the non-commutative semirings of a goal, each type classified once (failures
//! cached) and its record pushed to the ring solver's state.
//!
//! Safe code over lean-types handles; entries from export!.

use super::ring_m::{get_prime, modify_with};
use crate::grind::arith::insts::{
    get_is_char_inst_q, get_no_zero_div_inst_q, get_pow_identity_inst_q,
};
use crate::grind::handles::{Res, meta, sym, throw_error};
use crate::name;
use lean_obj::{Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    CommRing, CommRingApi as _, CommSemiring, CommSemiringApi as _, EqCnstr, Ring, RingApi as _,
    Semiring, SemiringApi as _,
};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use slean_rt::containers::{
    PersistentArrayExt, PersistentHashMapExt, PersistentHashSetExt, TreeSetExt,
};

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
}

fn c(n: &Name, us: &[&Level]) -> Expr {
    let l = us.iter().rev().fold(lean_types::List::nil(), |l, u| {
        lean_types::List::cons((*u).clone(), l)
    });
    Expr::r#const(n.clone(), l)
}

fn app(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

/// `trace_goal[grind.ring] msg`.
fn trace_ring(
    g: &mut GoalM<'_>,
    msg: impl FnOnce() -> crate::core::rt::message::MessageData,
) -> Res<()> {
    crate::grind::handles::trace_goal(g, GRIND_RING.get(), |_| Ok(msg()))
}

/// `Option.isSome` as the message `true`/`false`.
fn bool_msg(b: bool) -> crate::core::rt::message::MessageData {
    crate::m!(if b { "true" } else { "false" })
}

/// `synthInstance? type` (`Grind.synthInstance?` is `Sym.synthInstance?`).
fn synth(g: &mut GoalM<'_>, ty: Expr) -> Res<Option<Expr>> {
    Ok(crate::sym::synth_instance::synth_instance_q(sym(g), ty)?
        .get()
        .cloned())
}

/// `registerInstance type inst` (`Sym.registerInstance`).
fn register_instance(g: &mut GoalM<'_>, ty: Expr, inst: Expr) -> Res<()> {
    crate::sym::synth_instance::register_instance(sym(g), ty, inst)
}

/// `getDecLevel type`: an error when `type`'s universe is not a successor.
fn get_dec_level(g: &mut GoalM<'_>, ty: &Expr) -> Res<Level> {
    crate::meta::dec_level::get_dec_level(meta(g), ty)
}

/// `getDecLevel? type`.
fn get_dec_level_q(g: &mut GoalM<'_>, ty: &Expr) -> Res<Option<Level>> {
    crate::meta::dec_level::get_dec_level_q(meta(g), ty)
}

fn phash_map_empty() -> Obj {
    PersistentHashMap::<ExprPtr, Obj>::empty().into_obj()
}

fn parray_empty() -> Obj {
    PersistentArray::<Obj>::empty().into_obj()
}

/// A `Ring` record (`{ id, type, u, ringInst, semiringInst, charInst? }`, the other fields at
/// their defaults).
fn mk_ring(
    id: Nat,
    ty: Expr,
    u: Level,
    ring_inst: Expr,
    semiring_inst: Expr,
    char_inst: Option<(Expr, Nat)>,
) -> Ring {
    Ring::mk(
        id,
        ty,
        u,
        ring_inst,
        semiring_inst,
        LOption::from_option(char_inst.map(|(e, n)| lean_types::Prod::new(e, n))),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        parray_empty(),
        phash_map_empty(),
        phash_map_empty(),
    )
}

/// A `CommRing` record (the solver's fields at their defaults).
#[allow(clippy::too_many_arguments)]
fn mk_comm_ring(
    ring: Ring,
    semiring_id: Option<Nat>,
    comm_semiring_inst: Expr,
    comm_ring_inst: Expr,
    no_zero_div_inst: Option<Expr>,
    field_inst: Option<Expr>,
    pow_identity_inst: Option<(Expr, Expr, Nat)>,
) -> CommRing {
    CommRing::mk(
        ring,
        LOption::none(),
        LOption::from_option(semiring_id),
        comm_semiring_inst,
        comm_ring_inst,
        LOption::from_option(no_zero_div_inst),
        LOption::from_option(field_inst),
        LOption::from_option(
            pow_identity_inst
                .map(|(i, cs, p)| lean_types::Prod::new(i, lean_types::Prod::new(cs, p))),
        ),
        parray_empty(),
        Nat::small(0),
        Nat::small(0),
        TreeSet::<EqCnstr>::empty(),
        lean_types::List::nil(),
        parray_empty(),
        false,
        PersistentHashSet::<Expr>::empty().into_obj(),
        Nat::small(0),
        LOption::none(),
        false,
    )
}

/// A `Semiring` record (`{ id, type, u, semiringInst }`, the other fields at their defaults).
fn mk_semiring(id: Nat, ty: Expr, u: Level, semiring_inst: Expr) -> Semiring {
    Semiring::mk(
        id,
        ty,
        u,
        semiring_inst,
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        phash_map_empty(),
        parray_empty(),
        phash_map_empty(),
    )
}

/// `{ s with rings := s.rings.push ring }`, the new ring's id the old size.
fn push_ring(g: &mut GoalM<'_>, ring: CommRing) {
    modify_with(g, |s| {
        let a = s.rings().clone();
        let s = s.with_rings(lean_obj::LArray::new());
        s.with_rings(a.push(ring))
    });
}

/// The cached id of `type` in the type-to-id map `map` (`find? { expr := type }`).
fn cached(map: &Obj, ty: &Expr) -> Option<LOption<Nat>> {
    PersistentHashMap::<ExprPtr, LOption<Nat>>::cast_ref(map)
        .find(&ExprPtr::mk(ty.clone()))
        .cloned()
}

/// `map.insert { expr := type } id?`.
fn cache_insert(map: &Obj, ty: &Expr, id: &LOption<Nat>) -> Obj {
    PersistentHashMap::<ExprPtr, LOption<Nat>>::cast_ref(map)
        .clone()
        .insert(ExprPtr::mk(ty.clone()), id.clone())
        .into_obj()
}

/// `getCommRingId?.goQ? type base semiringInst`: the fast path for `grind`'s envelope type
/// `Ring.OfSemiring.Q base` of a commutative semiring, its instances registered.
fn comm_ring_go_q(
    g: &mut GoalM<'_>,
    ty: &Expr,
    base: &Expr,
    semiring_inst: &Expr,
) -> Res<Option<Nat>> {
    // `let_expr Grind.CommSemiring.toSemiring _ commSemiringInst := semiringInst | goCore?`.
    let comm_semiring_inst = {
        let si = crate::data::vocab::expr2::cleanup_annotations(semiring_inst);
        let (h, a) = crate::sym::expr_match::safe::spine(&si);
        match crate::sym::expr_match::safe::app_of(&h, &a, COMM_SEMIRING_TO_SEMIRING.get(), 2) {
            Some([_, i]) => i.clone(),
            _ => return comm_ring_go_core(g, ty),
        }
    };
    let Some(u) = get_dec_level_q(g, base)? else {
        return Ok(None);
    };
    let comm_ring_inst = app(
        c(OF_COMM_SEMIRING.get(), &[&u]),
        &[base, &comm_semiring_inst],
    );
    let ring_inst = app(c(COMM_RING_TO_RING.get(), &[&u]), &[ty, &comm_ring_inst]);
    let semiring_inst_q = app(c(RING_TO_SEMIRING.get(), &[&u]), &[ty, &ring_inst]);
    let comm_semiring_inst_q = app(
        c(COMM_RING_TO_COMM_SEMIRING.get(), &[&u]),
        &[ty, &semiring_inst_q],
    );
    register_instance(
        g,
        app(c(COMM_RING.get(), &[&u]), &[ty]),
        comm_ring_inst.clone(),
    )?;
    register_instance(g, app(c(RING.get(), &[&u]), &[ty]), ring_inst.clone())?;
    register_instance(
        g,
        app(c(SEMIRING.get(), &[&u]), &[ty]),
        semiring_inst_q.clone(),
    )?;
    register_instance(
        g,
        app(c(COMM_SEMIRING.get(), &[&u]), &[ty]),
        comm_semiring_inst_q.clone(),
    )?;
    register_instance(
        g,
        app(c(NAT_MODULE.get(), &[&u]), &[ty]),
        app(
            c(SEMIRING_TO_NAT_MODULE.get(), &[&u]),
            &[ty, &semiring_inst_q],
        ),
    )?;
    register_instance(
        g,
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
        g,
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
        g,
        app(c(HSUB.get(), &[&u, &u, &u]), &[ty, ty, ty]),
        app(
            c(INST_HSUB.get(), &[&u]),
            &[ty, &app(c(RING_TO_SUB.get(), &[&u]), &[ty, &ring_inst])],
        ),
    )?;
    register_instance(
        g,
        app(c(NEG.get(), &[&u]), &[ty]),
        app(c(RING_TO_NEG.get(), &[&u]), &[ty, &ring_inst]),
    )?;
    let zero = Level::zero();
    let nat = Expr::r#const(NAT.get().clone(), lean_types::List::nil());
    register_instance(
        g,
        app(c(HPOW.get(), &[&u, &zero, &u]), &[ty, &nat, ty]),
        app(c(SEMIRING_NPOW.get(), &[&u]), &[ty, &semiring_inst_q]),
    )?;
    register_instance(
        g,
        app(c(NAT_CAST.get(), &[&u]), &[ty]),
        app(c(SEMIRING_NAT_CAST.get(), &[&u]), &[ty, &semiring_inst_q]),
    )?;
    register_instance(
        g,
        app(c(INT_CAST.get(), &[&u]), &[ty]),
        app(c(RING_INT_CAST.get(), &[&u]), &[ty, &ring_inst]),
    )?;
    trace_ring(g, || crate::m!("new ring: ", ty.clone()))?;
    // Premises on the base type for the conditional envelope instances.
    let add_right_cancel_inst = match synth(g, app(c(ADD.get(), &[&u]), &[base]))? {
        None => None,
        Some(add_inst) => synth(g, app(c(ADD_RIGHT_CANCEL.get(), &[&u]), &[base, &add_inst]))?,
    };
    let char_inst = match &add_right_cancel_inst {
        None => None,
        Some(arc) => match get_is_char_inst_q(g, &u, base, semiring_inst)? {
            None => None,
            Some((base_char_inst, n)) => {
                let inst = app(
                    c(INST_IS_CHAR_P_Q.get(), &[&u]),
                    &[
                        base,
                        &crate::data::vocab::expr::mk_raw_nat_lit(n.clone()),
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
        Some(arc) => match get_no_zero_div_inst_q(g, &u, base)? {
            None => None,
            Some(nzd) => Some(app(
                c(INST_NO_NAT_ZERO_DIVISORS_Q.get(), &[&u]),
                &[base, semiring_inst, arc, &nzd],
            )),
        },
    };
    let has_nzd = no_zero_div_inst.is_some();
    trace_ring(g, || {
        crate::m!("NoNatZeroDivisors available: ", bool_msg(has_nzd))
    })?;
    trace_ring(g, || crate::m!("PowIdentity available: false"))?;
    let id = Nat::from_u64(get_prime(g)?.rings().len() as u64);
    let ring = mk_comm_ring(
        mk_ring(
            id.clone(),
            ty.clone(),
            u,
            ring_inst,
            semiring_inst_q,
            char_inst,
        ),
        None,
        comm_semiring_inst_q,
        comm_ring_inst,
        no_zero_div_inst,
        None,
        None,
    );
    push_ring(g, ring);
    Ok(Some(id))
}

/// `getCommRingId?.goCore? type`: a synthesized `CommRing` instance of `type`.
fn comm_ring_go_core(g: &mut GoalM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    let u = get_dec_level(g, ty)?;
    let comm_ring = app(c(COMM_RING.get(), &[&u]), &[ty]);
    let Some(comm_ring_inst) = synth(g, comm_ring)? else {
        return Ok(None);
    };
    let ring_inst = app(c(COMM_RING_TO_RING.get(), &[&u]), &[ty, &comm_ring_inst]);
    let semiring_inst = app(c(RING_TO_SEMIRING.get(), &[&u]), &[ty, &ring_inst]);
    let comm_semiring_inst = app(
        c(COMM_RING_TO_COMM_SEMIRING.get(), &[&u]),
        &[ty, &semiring_inst],
    );
    trace_ring(g, || crate::m!("new ring: ", ty.clone()))?;
    let char_inst = get_is_char_inst_q(g, &u, ty, &semiring_inst)?;
    let no_zero_div_inst = get_no_zero_div_inst_q(g, &u, ty)?;
    let has_nzd = no_zero_div_inst.is_some();
    trace_ring(g, || {
        crate::m!("NoNatZeroDivisors available: ", bool_msg(has_nzd))
    })?;
    let field_inst = synth(g, app(c(FIELD.get(), &[&u]), &[ty]))?;
    let pow_identity_inst = get_pow_identity_inst_q(g, &u, ty)?;
    let has_pi = pow_identity_inst.is_some();
    trace_ring(g, || crate::m!("PowIdentity available: ", bool_msg(has_pi)))?;
    let id = Nat::from_u64(get_prime(g)?.rings().len() as u64);
    let ring = mk_comm_ring(
        mk_ring(
            id.clone(),
            ty.clone(),
            u,
            ring_inst,
            semiring_inst,
            char_inst,
        ),
        None,
        comm_semiring_inst,
        comm_ring_inst,
        no_zero_div_inst,
        field_inst,
        pow_identity_inst,
    );
    push_ring(g, ring);
    Ok(Some(id))
}

/// `getCommRingId? type`: the id of `type`'s commutative ring (classified once per goal, failures
/// cached).
pub fn get_comm_ring_id_q(g: &mut GoalM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    if let Some(id) = cached(get_prime(g)?.type_id_of(), ty) {
        return Ok(id.get().cloned());
    }
    // `go?`: the fast path for `Ring.OfSemiring.Q base semiringInst`.
    let id = {
        let (h, a) = crate::sym::expr_match::safe::spine(ty);
        match crate::sym::expr_match::safe::app_of(&h, &a, OF_SEMIRING_Q.get(), 2) {
            Some([base, semiring_inst]) => {
                let (base, semiring_inst) = (base.clone(), semiring_inst.clone());
                comm_ring_go_q(g, ty, &base, &semiring_inst)?
            }
            _ => comm_ring_go_core(g, ty)?,
        }
    };
    let id = LOption::from_option(id);
    let id2 = id.clone();
    modify_with(g, |s| {
        let m = cache_insert(s.type_id_of(), ty, &id2);
        s.with_type_id_of(m)
    });
    Ok(id.get().cloned())
}

/// `getCommRingId?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.getCommRingId?", boxed)]
pub fn get_comm_ring_id(g: &mut GoalM<'_>, ty: Expr) -> Res<LOption<Nat>> {
    Ok(LOption::from_option(get_comm_ring_id_q(g, &ty)?))
}

/// `getNonCommRingId? type`: the id of `type`'s (non-commutative) ring; called only when
/// `getCommRingId?` has none.
pub fn get_non_comm_ring_id_q(g: &mut GoalM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    if let Some(id) = cached(get_prime(g)?.nctype_id_of(), ty) {
        return Ok(id.get().cloned());
    }
    let id = (|| -> Res<Option<Nat>> {
        let u = get_dec_level(g, ty)?;
        let ring = app(c(RING.get(), &[&u]), &[ty]);
        let Some(ring_inst) = synth(g, ring)? else {
            return Ok(None);
        };
        let semiring_inst = app(c(RING_TO_SEMIRING.get(), &[&u]), &[ty, &ring_inst]);
        trace_ring(g, || crate::m!("new ring: ", ty.clone()))?;
        let char_inst = get_is_char_inst_q(g, &u, ty, &semiring_inst)?;
        let id = Nat::from_u64(get_prime(g)?.nc_rings().len() as u64);
        let ring = mk_ring(
            id.clone(),
            ty.clone(),
            u,
            ring_inst,
            semiring_inst,
            char_inst,
        );
        modify_with(g, |s| {
            let a = s.nc_rings().clone();
            let s = s.with_nc_rings(lean_obj::LArray::new());
            s.with_nc_rings(a.push(ring))
        });
        Ok(Some(id))
    })()?;
    let id = LOption::from_option(id);
    let id2 = id.clone();
    modify_with(g, |s| {
        let m = cache_insert(s.nctype_id_of(), ty, &id2);
        s.with_nctype_id_of(m)
    });
    Ok(id.get().cloned())
}

/// `getNonCommRingId?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.getNonCommRingId?", boxed)]
pub fn get_non_comm_ring_id(g: &mut GoalM<'_>, ty: Expr) -> Res<LOption<Nat>> {
    Ok(LOption::from_option(get_non_comm_ring_id_q(g, &ty)?))
}

/// `setCommSemiringId ringId semiringId` (private): the envelope ring records its semiring.
fn set_comm_semiring_id(g: &mut GoalM<'_>, ring_id: Nat, semiring_id: Nat) -> Res<()> {
    super::types::ring_m_run(g, ring_id, |m| {
        super::ring_m::modify_comm_ring(m, |s| s.with_semiring_id_q(LOption::some(semiring_id)));
        Ok(())
    })
}

/// `getCommSemiringId? type`: the id of `type`'s commutative semiring, its envelope ring
/// `OfSemiring.Q type` classified too.
pub fn get_comm_semiring_id_q(g: &mut GoalM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    if let Some(id) = cached(get_prime(g)?.stype_id_of(), ty) {
        return Ok(id.get().cloned());
    }
    let id = (|| -> Res<Option<Nat>> {
        let u = get_dec_level(g, ty)?;
        let comm_semiring = app(c(COMM_SEMIRING.get(), &[&u]), &[ty]);
        let Some(comm_semiring_inst) = synth(g, comm_semiring)? else {
            return Ok(None);
        };
        let semiring_inst = app(
            c(COMM_SEMIRING_TO_SEMIRING.get(), &[&u]),
            &[ty, &comm_semiring_inst],
        );
        let q = app(c(OF_SEMIRING_Q.get(), &[&u]), &[ty, &semiring_inst]);
        let q = crate::sym::canon::sym_canon(sym(g), q)?;
        let q = crate::sym::sym_m::share_common(sym(g), q)?;
        let Some(ring_id) = get_comm_ring_id_q(g, &q)? else {
            return throw_error(
                g,
                crate::m!(
                    "`grind` unexpected failure, failure to initialize ring",
                    crate::core::rt::message::indent_expr(&q)
                ),
            );
        };
        let id = Nat::from_u64(get_prime(g)?.semirings().len() as u64);
        let semiring = CommSemiring::mk(
            mk_semiring(id.clone(), ty.clone(), u, semiring_inst),
            ring_id.clone(),
            comm_semiring_inst,
            LOption::none(),
            LOption::none(),
        );
        modify_with(g, |s| {
            let a = s.semirings().clone();
            let s = s.with_semirings(lean_obj::LArray::new());
            s.with_semirings(a.push(semiring))
        });
        set_comm_semiring_id(g, ring_id, id.clone())?;
        Ok(Some(id))
    })()?;
    let id = LOption::from_option(id);
    let id2 = id.clone();
    modify_with(g, |s| {
        let m = cache_insert(s.stype_id_of(), ty, &id2);
        s.with_stype_id_of(m)
    });
    Ok(id.get().cloned())
}

/// `getCommSemiringId?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.getCommSemiringId?", boxed)]
pub fn get_comm_semiring_id(g: &mut GoalM<'_>, ty: Expr) -> Res<LOption<Nat>> {
    Ok(LOption::from_option(get_comm_semiring_id_q(g, &ty)?))
}

/// `getNonCommSemiringId? type`: the id of `type`'s (non-commutative) semiring.
pub fn get_non_comm_semiring_id_q(g: &mut GoalM<'_>, ty: &Expr) -> Res<Option<Nat>> {
    if let Some(id) = cached(get_prime(g)?.ncstype_id_of(), ty) {
        return Ok(id.get().cloned());
    }
    let id = (|| -> Res<Option<Nat>> {
        let u = get_dec_level(g, ty)?;
        let semiring = app(c(SEMIRING.get(), &[&u]), &[ty]);
        let Some(semiring_inst) = synth(g, semiring)? else {
            return Ok(None);
        };
        let id = Nat::from_u64(get_prime(g)?.nc_semirings().len() as u64);
        let semiring = mk_semiring(id.clone(), ty.clone(), u, semiring_inst);
        modify_with(g, |s| {
            let a = s.nc_semirings().clone();
            let s = s.with_nc_semirings(lean_obj::LArray::new());
            s.with_nc_semirings(a.push(semiring))
        });
        Ok(Some(id))
    })()?;
    let id = LOption::from_option(id);
    let id2 = id.clone();
    modify_with(g, |s| {
        let m = cache_insert(s.ncstype_id_of(), ty, &id2);
        s.with_ncstype_id_of(m)
    });
    Ok(id.get().cloned())
}

/// `getNonCommSemiringId?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.getNonCommSemiringId?", boxed, red_arg(x0, x1 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn get_non_comm_semiring_id(g: &mut GoalM<'_>, ty: Expr) -> Res<LOption<Nat>> {
    Ok(LOption::from_option(get_non_comm_semiring_id_q(g, &ty)?))
}
