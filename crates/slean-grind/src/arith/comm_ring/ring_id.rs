//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/RingId.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the ring id of a type for each ring class, as
//! `Sym.Arith.classify?` assigned it.

use crate::monad::GoalOps;
use lean_abi::Handle;
use lean_abi::lean::meta::sym::arith::types::{ClassifyResult, ClassifyResultView};
use slean_rt::lean::*;
use slean_sym::monad::{SymM, SymResult};
use slean_sym::sym_call;

type O = *mut lean_abi::lean_object;

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.CommRing.RingId";

unsafe extern "C" {
    fn l_Lean_Meta_Sym_Arith_classify_x3f(ty: O, a: O, b: O, c: O, d: O, e: O, f: O) -> O;
}

/// Which class of `classify?`'s result a function selects.
#[derive(Clone, Copy, PartialEq)]
enum Class {
    CommRing,
    NonCommRing,
    CommSemiring,
    NonCommSemiring,
}

/// `getCommRingId? type` and its siblings: `some id` when `classify? type` is of class `class`.
fn ring_id(s: &SymM, ty: O, class: Class) -> SymResult<O> {
    let r = sym_call!(s, l_Lean_Meta_Sym_Arith_classify_x3f(ty))?;
    let r = unsafe { ClassifyResult::from_raw(r.into_raw()) };
    let (c, id) = match r.view() {
        ClassifyResultView::CommRing { id } => (Class::CommRing, id),
        ClassifyResultView::NonCommRing { id } => (Class::NonCommRing, id),
        ClassifyResultView::CommSemiring { id } => (Class::CommSemiring, id),
        ClassifyResultView::NonCommSemiring { id } => (Class::NonCommSemiring, id),
        ClassifyResultView::None => return Ok(lean_box(0)),
    };
    if c != class {
        return Ok(lean_box(0));
    }
    unsafe {
        let o = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(o, 0, id.clone().into_raw());
        Ok(o)
    }
}

macro_rules! ring_id_entries {
    ($class:expr, $lean:literal, $full:ident, $full_boxed:ident, $red:ident, $red_boxed:ident) => {
        crate::goal_entry!(MODULE, $lean, fn $full(ty), boxed $full_boxed, g, owned [ty], borrowed [],
            ring_id(&g.sym(), ty, $class));
        slean_sym::sym_entry!(MODULE, $lean, fn $red(ty), boxed $red_boxed, s, owned [ty], borrowed [],
            ring_id(&s, ty, $class));
    };
}

ring_id_entries!(
    Class::CommRing,
    "Lean.Meta.Grind.Arith.CommRing.getCommRingId?",
    l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f,
    l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___boxed,
    l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg,
    l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg___boxed
);
ring_id_entries!(
    Class::NonCommRing,
    "Lean.Meta.Grind.Arith.CommRing.getNonCommRingId?",
    l_Lean_Meta_Grind_Arith_CommRing_getNonCommRingId_x3f,
    l_Lean_Meta_Grind_Arith_CommRing_getNonCommRingId_x3f___boxed,
    l_Lean_Meta_Grind_Arith_CommRing_getNonCommRingId_x3f___redArg,
    l_Lean_Meta_Grind_Arith_CommRing_getNonCommRingId_x3f___redArg___boxed
);
ring_id_entries!(
    Class::CommSemiring,
    "Lean.Meta.Grind.Arith.CommRing.getCommSemiringId?",
    l_Lean_Meta_Grind_Arith_CommRing_getCommSemiringId_x3f,
    l_Lean_Meta_Grind_Arith_CommRing_getCommSemiringId_x3f___boxed,
    l_Lean_Meta_Grind_Arith_CommRing_getCommSemiringId_x3f___redArg,
    l_Lean_Meta_Grind_Arith_CommRing_getCommSemiringId_x3f___redArg___boxed
);
ring_id_entries!(
    Class::NonCommSemiring,
    "Lean.Meta.Grind.Arith.CommRing.getNonCommSemiringId?",
    l_Lean_Meta_Grind_Arith_CommRing_getNonCommSemiringId_x3f,
    l_Lean_Meta_Grind_Arith_CommRing_getNonCommSemiringId_x3f___boxed,
    l_Lean_Meta_Grind_Arith_CommRing_getNonCommSemiringId_x3f___redArg,
    l_Lean_Meta_Grind_Arith_CommRing_getNonCommSemiringId_x3f___redArg___boxed
);

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId, meta_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId, initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId;
    imports: [
        Lean_Meta_Tactic_Grind_Arith_CommRing_RingM: runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM, initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingM,
        Lean_Meta_Sym_Arith_Classify: runtime_initialize_Lean_Meta_Sym_Arith_Classify, initialize_Lean_Meta_Sym_Arith_Classify,
    ];
    globals: [];
    aliases: [];
    runtime: |_| None;
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f as *const (),
        l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___boxed as *const (),
        l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg as *const (),
        l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg___boxed as *const (),
        l_Lean_Meta_Grind_Arith_CommRing_getNonCommRingId_x3f as *const (),
        l_Lean_Meta_Grind_Arith_CommRing_getNonCommRingId_x3f___boxed as *const (),
        l_Lean_Meta_Grind_Arith_CommRing_getNonCommRingId_x3f___redArg as *const (),
        l_Lean_Meta_Grind_Arith_CommRing_getNonCommRingId_x3f___redArg___boxed as *const (),
        l_Lean_Meta_Grind_Arith_CommRing_getCommSemiringId_x3f as *const (),
        l_Lean_Meta_Grind_Arith_CommRing_getCommSemiringId_x3f___boxed as *const (),
        l_Lean_Meta_Grind_Arith_CommRing_getCommSemiringId_x3f___redArg as *const (),
        l_Lean_Meta_Grind_Arith_CommRing_getCommSemiringId_x3f___redArg___boxed as *const (),
        l_Lean_Meta_Grind_Arith_CommRing_getNonCommSemiringId_x3f as *const (),
        l_Lean_Meta_Grind_Arith_CommRing_getNonCommSemiringId_x3f___boxed as *const (),
        l_Lean_Meta_Grind_Arith_CommRing_getNonCommSemiringId_x3f___redArg as *const (),
        l_Lean_Meta_Grind_Arith_CommRing_getNonCommSemiringId_x3f___redArg___boxed as *const (),
        runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId as *const (),
        meta_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId as *const (),
        initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId as *const (),
    ]
}
