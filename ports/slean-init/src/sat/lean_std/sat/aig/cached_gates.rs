//! Std/Sat/AIG/CachedGates.lean (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0; spec 002 FR29,
//! spec 028): not, and, or, xor, equivalence and implication from `mkGateCached`'s and gates, in
//! Lean's order of gates (the cache and the node numbering depend on it).

use super::cached::{Builder, R, binary, entry};
use lean_obj::Obj;
use lean_types::init::prelude::Hashable;
use lean_types::lean_std::internal::sat::aig::basic::{
    AIG, BinaryInput, Entrypoint, EntrypointApi, Ref,
};

/// `mkOrCached`'s gates: `¬(¬lhs ∧ ¬rhs)`.
pub(crate) fn or(b: &mut Builder<'_>, lhs: R, rhs: R) -> R {
    b.gate(lhs.flip(true), rhs.flip(true)).not()
}

/// `mkXorCached`'s gates: `¬(lhs ∧ rhs) ∧ ¬(¬lhs ∧ ¬rhs)`.
pub(crate) fn xor(b: &mut Builder<'_>, lhs: R, rhs: R) -> R {
    let aux1 = b.gate(lhs, rhs);
    let aux2 = b.gate(lhs.flip(true), rhs.flip(true));
    b.gate(aux1.not(), aux2.not())
}

/// `mkBEqCached`'s gates: `¬(lhs ∧ ¬rhs) ∧ ¬(¬lhs ∧ rhs)`.
pub(crate) fn beq(b: &mut Builder<'_>, lhs: R, rhs: R) -> R {
    let aux1 = b.gate(lhs.flip(false), rhs.flip(true));
    let aux2 = b.gate(lhs.flip(true), rhs.flip(false));
    b.gate(aux1.not(), aux2.not())
}

/// `mkImpCached`'s gates: `¬(lhs ∧ ¬rhs)`.
pub(crate) fn imp(b: &mut Builder<'_>, lhs: R, rhs: R) -> R {
    b.gate(lhs.flip(false), rhs.flip(true)).not()
}

/// One binary builder over a whole `BinaryInput`.
fn binary_op(
    inst1: Hashable<Obj>,
    inst2: Obj,
    aig: AIG<Obj>,
    input: BinaryInput<Obj>,
    op: fn(&mut Builder<'_>, R, R) -> R,
) -> Entrypoint<Obj> {
    let (l, r) = binary(&input);
    let mut b = Builder::new(&inst1, &inst2, aig);
    let g = op(&mut b, l, r);
    entry(b, g)
}

/// `mkNotCached aig gate`: the same AIG, the reference inverted.
#[lean_obj::lean_export("Std.Internal.Sat.AIG.mkNotCached", erased = [0], boxed, red_arg(x3, x4))]
pub fn mk_not_cached(
    _inst1: &Hashable<Obj>,
    _inst2: &Obj,
    aig: AIG<Obj>,
    gate: Ref<Obj>,
) -> Entrypoint<Obj> {
    Entrypoint::mk(aig, R::of(&gate).not().to_ref())
}

/// `mkAndCached aig input` (`mkGateCached`).
#[lean_obj::lean_export("Std.Internal.Sat.AIG.mkAndCached", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn mk_and_cached(
    inst1: Hashable<Obj>,
    inst2: Obj,
    aig: AIG<Obj>,
    input: BinaryInput<Obj>,
) -> Entrypoint<Obj> {
    binary_op(inst1, inst2, aig, input, |b, l, r| b.gate(l, r))
}

/// `mkOrCached aig input`.
#[lean_obj::lean_export("Std.Internal.Sat.AIG.mkOrCached", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn mk_or_cached(
    inst1: Hashable<Obj>,
    inst2: Obj,
    aig: AIG<Obj>,
    input: BinaryInput<Obj>,
) -> Entrypoint<Obj> {
    binary_op(inst1, inst2, aig, input, or)
}

/// `mkXorCached aig input`.
#[lean_obj::lean_export("Std.Internal.Sat.AIG.mkXorCached", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn mk_xor_cached(
    inst1: Hashable<Obj>,
    inst2: Obj,
    aig: AIG<Obj>,
    input: BinaryInput<Obj>,
) -> Entrypoint<Obj> {
    binary_op(inst1, inst2, aig, input, xor)
}

/// `mkBEqCached aig input`.
#[lean_obj::lean_export("Std.Internal.Sat.AIG.mkBEqCached", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn mk_beq_cached(
    inst1: Hashable<Obj>,
    inst2: Obj,
    aig: AIG<Obj>,
    input: BinaryInput<Obj>,
) -> Entrypoint<Obj> {
    binary_op(inst1, inst2, aig, input, beq)
}

/// `mkImpCached aig input`.
#[lean_obj::lean_export("Std.Internal.Sat.AIG.mkImpCached", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn mk_imp_cached(
    inst1: Hashable<Obj>,
    inst2: Obj,
    aig: AIG<Obj>,
    input: BinaryInput<Obj>,
) -> Entrypoint<Obj> {
    binary_op(inst1, inst2, aig, input, imp)
}
