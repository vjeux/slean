//! Std/Sat/AIG/If.lean (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0; spec 002 FR29, spec
//! 028): if-then-else as `(discr ∧ lhs) ∨ (¬discr ∧ rhs)` over the cached gates, and its
//! bitwise extension to reference vectors.

use super::cached::{Builder, R, entry};
use super::cached_gates::or;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Hashable;
use lean_types::lean_std::internal::sat::aig::basic::{
    AIG, Entrypoint, Fanin, Ref, RefVec, RefVecEntry, RefVecEntryApi, TernaryInput, TernaryInputApi,
};
use lean_types::lean_std::internal::sat::aig::r#if::{IfInput, IfInputApi};

/// `mkIfCached`'s gates.
pub(crate) fn if_gates(b: &mut Builder<'_>, discr: R, lhs: R, rhs: R) -> R {
    let lhs_ref = b.gate(discr, lhs);
    // `mkNotCached` adds nothing.
    let not_discr = discr.not();
    let rhs_ref = b.gate(not_discr, rhs);
    or(b, lhs_ref, rhs_ref)
}

/// `mkIfCached aig input`.
#[lean_obj::lean_export("Std.Internal.Sat.AIG.mkIfCached", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn mk_if_cached(
    inst1: Hashable<Obj>,
    inst2: Obj,
    aig: AIG<Obj>,
    input: TernaryInput<Obj>,
) -> Entrypoint<Obj> {
    let (d, l, r) = (R::of(input.discr()), R::of(input.lhs()), R::of(input.rhs()));
    let mut b = Builder::new(&inst1, &inst2, aig);
    let g = if_gates(&mut b, d, l, r);
    entry(b, g)
}

/// A `RefVec`'s references (a `Vector Fanin w`, which is its array at run time).
fn refs(v: &RefVec<Obj>) -> &LArray<Fanin> {
    LArray::cast_ref(v.as_obj())
}

/// `RefVec.get v i` as a [`R`]: the packed fanin's node and polarity.
fn get(v: &RefVec<Obj>, i: usize) -> R {
    let f = refs(v)
        .get(i)
        .expect("a reference vector holds its width's references")
        .view()
        .to_u64()
        .expect("an AIG fanin is an array index");
    R {
        gate: f >> 1,
        invert: f & 1 != 0,
    }
}

/// `RefVec.ite.go aig curr hcurr discr lhs rhs s`: `s` extended with `mkIfCached`'s gate of each
/// bit from `curr` to `w`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Std.Internal.Sat.AIG.RefVec.ite.go", erased = [0, 6], boxed, red_arg(x1, x2, x3 borrowed, x4, x5, x7, x8 borrowed, x9 borrowed, x10), red_arg_boxed)]
pub fn ref_vec_ite_go(
    inst1: Hashable<Obj>,
    inst2: Obj,
    w: &Nat,
    aig: AIG<Obj>,
    curr: Nat,
    discr: Ref<Obj>,
    lhs: &RefVec<Obj>,
    rhs: &RefVec<Obj>,
    s: RefVec<Obj>,
) -> RefVecEntry<Obj> {
    let w = w.to_u64().expect("a vector's width is its array's size") as usize;
    let curr = curr.to_u64().map_or(usize::MAX, |c| c as usize);
    let d = R::of(&discr);
    let mut b = Builder::new(&inst1, &inst2, aig);
    let mut s = LArray::<Fanin>::from_obj(s.into_obj());
    for i in curr..w.max(curr) {
        let g = if_gates(&mut b, d, get(lhs, i), get(rhs, i));
        // `RefVec.push`: `refs.push (.mk ref.gate ref.invert)`.
        let packed = Nat::from_u64(g.gate)
            .mul(&Nat::from_u64(2))
            .lor(&Nat::from_u64(u64::from(g.invert)));
        s = s.push(Fanin::from_obj(packed.into_obj()));
    }
    RefVecEntry::mk(b.finish(), RefVec::from_obj(s.into_obj()))
}

/// `RefVec.ite aig ⟨discr, lhs, rhs⟩`: the bitwise if-then-else of two vectors of width `w`.
#[lean_obj::lean_export("Std.Internal.Sat.AIG.RefVec.ite", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4, x5), red_arg_boxed)]
pub fn ref_vec_ite(
    inst1: Hashable<Obj>,
    inst2: Obj,
    w: &Nat,
    aig: AIG<Obj>,
    input: IfInput<Obj>,
) -> RefVecEntry<Obj> {
    let width = w.to_u64().expect("a vector's width is its array's size") as usize;
    // `.emptyWithCapacity w`.
    let s = RefVec::from_obj(LArray::<Fanin>::with_capacity(width).into_obj());
    ref_vec_ite_go(
        inst1,
        inst2,
        w,
        aig,
        Nat::from_u64(0),
        input.discr().clone(),
        input.lhs(),
        input.rhs(),
        s,
    )
}
