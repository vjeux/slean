//! Std/Sat/AIG/If.lean (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0; spec 002 FR29, spec
//! 028): if-then-else over the cached gates, and its bitwise extension to reference vectors, by
//! slean-sat's [`AigOps`].

use super::cached::{Builder, build, of_fanin, of_ref, to_fanin};
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Hashable;
use lean_types::lean_std::sat::aig::basic::{
    AIG, Entrypoint, Fanin, Ref, RefVec, RefVecEntry, RefVecEntryApi, TernaryInput, TernaryInputApi,
};
use lean_types::lean_std::sat::aig::r#if::{IfInput, IfInputApi};
use slean_sat::aig::AigOps;

/// `mkIfCached aig input`.
#[lean_obj::lean_export("Std.Sat.AIG.mkIfCached", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn mk_if_cached(
    inst1: Hashable<Obj>,
    inst2: Obj,
    aig: AIG<Obj>,
    input: TernaryInput<Obj>,
) -> Entrypoint<Obj> {
    let (d, l, r) = (
        of_ref(input.discr()),
        of_ref(input.lhs()),
        of_ref(input.rhs()),
    );
    build(&inst1, &inst2, aig, |b| b.mk_if(d, l, r))
}

/// A `RefVec`'s references (a `Vector Fanin w`, which is its array at run time).
fn refs(v: &RefVec<Obj>) -> Vec<slean_sat::aig::Fanin> {
    let refs = LArray::<Fanin>::cast_ref(v.as_obj());
    refs.iter().map(of_fanin).collect()
}

/// `RefVec.ite.go aig curr hcurr discr lhs rhs s`: `s` extended with `mkIfCached`'s gate of each
/// bit from `curr` to `w`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Std.Sat.AIG.RefVec.ite.go", erased = [0, 6], boxed, red_arg(x1, x2, x3 borrowed, x4, x5, x7, x8 borrowed, x9 borrowed, x10), red_arg_boxed)]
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
    let bits = curr.to_u64().map_or(w, |c| w.min(c as usize))..w;
    let mut b = Builder::new(&inst1, &inst2, aig);
    let (lhs, rhs) = (refs(lhs), refs(rhs));
    let new = b.ite_vec(of_ref(&discr), &lhs[bits.clone()], &rhs[bits]);
    // `RefVec.push` of each: `refs.push (.mk ref.gate ref.invert)`.
    let s = LArray::<Fanin>::from_obj(s.into_obj());
    let s = new.into_iter().fold(s, |s, f| s.push(to_fanin(f)));
    RefVecEntry::mk(b.finish(), RefVec::from_obj(s.into_obj()))
}

/// `RefVec.ite aig ⟨discr, lhs, rhs⟩`: the bitwise if-then-else of two vectors of width `w`.
#[lean_obj::lean_export("Std.Sat.AIG.RefVec.ite", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4, x5), red_arg_boxed)]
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
