//! Std/Sat/AIG/CachedGates.lean (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0; spec 002 FR29,
//! spec 028): not, and, or, xor, equivalence and implication from `mkGateCached`'s and gates, which are
//! slean-sat's ([`AigOps`]).

use super::cached::{binary, build, of_ref, to_ref};
use lean_obj::Obj;
use lean_types::init::prelude::Hashable;
use lean_types::lean_std::sat::aig::basic::{AIG, BinaryInput, Entrypoint, EntrypointApi, Ref};
use slean_sat::aig::AigOps;

/// `mkNotCached aig gate`: the same AIG, the reference inverted.
#[lean_obj::lean_export("Std.Sat.AIG.mkNotCached", erased = [0], boxed, red_arg(x3, x4))]
pub fn mk_not_cached(
    _inst1: &Hashable<Obj>,
    _inst2: &Obj,
    aig: AIG<Obj>,
    gate: Ref<Obj>,
) -> Entrypoint<Obj> {
    Entrypoint::mk(aig, to_ref(!of_ref(&gate)))
}

/// `mkAndCached aig input` (`mkGateCached`).
#[lean_obj::lean_export("Std.Sat.AIG.mkAndCached", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn mk_and_cached(
    inst1: Hashable<Obj>,
    inst2: Obj,
    aig: AIG<Obj>,
    input: BinaryInput<Obj>,
) -> Entrypoint<Obj> {
    let (l, r) = binary(&input);
    build(&inst1, &inst2, aig, |b| b.mk_and(l, r))
}

/// `mkOrCached aig input`.
#[lean_obj::lean_export("Std.Sat.AIG.mkOrCached", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn mk_or_cached(
    inst1: Hashable<Obj>,
    inst2: Obj,
    aig: AIG<Obj>,
    input: BinaryInput<Obj>,
) -> Entrypoint<Obj> {
    let (l, r) = binary(&input);
    build(&inst1, &inst2, aig, |b| b.mk_or(l, r))
}

/// `mkXorCached aig input`.
#[lean_obj::lean_export("Std.Sat.AIG.mkXorCached", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn mk_xor_cached(
    inst1: Hashable<Obj>,
    inst2: Obj,
    aig: AIG<Obj>,
    input: BinaryInput<Obj>,
) -> Entrypoint<Obj> {
    let (l, r) = binary(&input);
    build(&inst1, &inst2, aig, |b| b.mk_xor(l, r))
}

/// `mkBEqCached aig input`.
#[lean_obj::lean_export("Std.Sat.AIG.mkBEqCached", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn mk_beq_cached(
    inst1: Hashable<Obj>,
    inst2: Obj,
    aig: AIG<Obj>,
    input: BinaryInput<Obj>,
) -> Entrypoint<Obj> {
    let (l, r) = binary(&input);
    build(&inst1, &inst2, aig, |b| b.mk_beq(l, r))
}

/// `mkImpCached aig input`.
#[lean_obj::lean_export("Std.Sat.AIG.mkImpCached", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn mk_imp_cached(
    inst1: Hashable<Obj>,
    inst2: Obj,
    aig: AIG<Obj>,
    input: BinaryInput<Obj>,
) -> Entrypoint<Obj> {
    let (l, r) = binary(&input);
    build(&inst1, &inst2, aig, |b| b.mk_imp(l, r))
}
