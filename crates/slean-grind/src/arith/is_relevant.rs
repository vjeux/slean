//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/IsRelevant.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0).

use crate::goal_call;
use crate::monad::GoalM;
use slean_leanobj::obj::ObjRef;
use slean_rt::lean::*;
use slean_sym::expr_match::{app_of, spine};
use slean_sym::monad::{SymResult, to_bool};

type O = *mut lean_abi::lean_object;

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.IsRelevant";

unsafe extern "C" {
    fn l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType(
        a: O,
        g: O,
        m: O,
        gc: O,
        gs: O,
        sc: O,
        ss: O,
        c: O,
        s: O,
        cc: O,
        cs: O,
    ) -> O;
    fn l_Lean_Meta_Grind_Arith_Linear_getStructId_x3f(
        a: O,
        g: O,
        m: O,
        gc: O,
        gs: O,
        sc: O,
        ss: O,
        c: O,
        s: O,
        cc: O,
        cs: O,
    ) -> O;
}

slean_leanobj::static_name!(NOT = "Not");
slean_leanobj::static_name!(AND = "And");
slean_leanobj::static_name!(OR = "Or");
slean_leanobj::static_name!(LE = "LE.le");
slean_leanobj::static_name!(LT = "LT.lt");
slean_leanobj::static_name!(EQ = "Eq");
slean_leanobj::static_name!(DVD = "Dvd.dvd");

/// `isSupportedType α`: a type cutsat handles or a linarith structure.
fn is_supported_type(g: &GoalM, a: &ObjRef) -> SymResult<bool> {
    let r = goal_call!(
        g,
        l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType(a.clone().into_raw())
    )?;
    if to_bool(&r) {
        return Ok(true);
    }
    let r = goal_call!(
        g,
        l_Lean_Meta_Grind_Arith_Linear_getStructId_x3f(a.clone().into_raw())
    )?;
    Ok(!r.is_scalar())
}

/// `isRelevantPred e`: whether `e` is built with `¬`, `∧` and `∨` from (in)equalities and
/// divisibility over supported types.
fn is_relevant_pred(g: &GoalM, e: &ObjRef) -> SymResult<bool> {
    let (head, args) = spine(e);
    if let Some([p]) = app_of(&head, &args, NOT.get(), 1) {
        return is_relevant_pred(g, p);
    }
    for c in [AND.get(), OR.get()] {
        if let Some([p, q]) = app_of(&head, &args, c, 2) {
            return Ok(is_relevant_pred(g, p)? || is_relevant_pred(g, q)?);
        }
    }
    for (c, n) in [(LE.get(), 4), (LT.get(), 4), (EQ.get(), 3), (DVD.get(), 4)] {
        if let Some(args) = app_of(&head, &args, c, n) {
            return is_supported_type(g, &args[0]);
        }
    }
    Ok(false)
}

fn boxed_bool(r: SymResult<bool>) -> SymResult<O> {
    r.map(|b| lean_box(usize::from(b)))
}

crate::goal_entry!(MODULE, "Lean.Meta.Grind.Arith.isSupportedType",
    fn l_Lean_Meta_Grind_Arith_isSupportedType(a), boxed l_Lean_Meta_Grind_Arith_isSupportedType___boxed, g,
    owned [a], borrowed [], boxed_bool(is_supported_type(&g, &ObjRef::from_owned(a))));
crate::goal_entry!(MODULE, "Lean.Meta.Grind.Arith.isRelevantPred",
    fn l_Lean_Meta_Grind_Arith_isRelevantPred(e), boxed l_Lean_Meta_Grind_Arith_isRelevantPred___boxed, g,
    owned [e], borrowed [], boxed_bool(is_relevant_pred(&g, &ObjRef::from_owned(e))));

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Tactic_Grind_Arith_IsRelevant, meta_initialize_Lean_Meta_Tactic_Grind_Arith_IsRelevant, initialize_Lean_Meta_Tactic_Grind_Arith_IsRelevant;
    imports: [
        Lean_Meta_Tactic_Grind_Types: runtime_initialize_Lean_Meta_Tactic_Grind_Types, initialize_Lean_Meta_Tactic_Grind_Types,
        Lean_Meta_Tactic_Grind_Arith_Util: runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Util, initialize_Lean_Meta_Tactic_Grind_Arith_Util,
        Lean_Meta_Tactic_Grind_Arith_Cutsat_Util: runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util, initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util,
        Lean_Meta_Tactic_Grind_Arith_Linear_StructId: runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_StructId, initialize_Lean_Meta_Tactic_Grind_Arith_Linear_StructId,
    ];
    globals: [];
    aliases: [];
    runtime: |_| None;
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_Grind_Arith_isSupportedType as *const (),
        l_Lean_Meta_Grind_Arith_isSupportedType___boxed as *const (),
        l_Lean_Meta_Grind_Arith_isRelevantPred as *const (),
        l_Lean_Meta_Grind_Arith_isRelevantPred___boxed as *const (),
        runtime_initialize_Lean_Meta_Tactic_Grind_Arith_IsRelevant as *const (),
        meta_initialize_Lean_Meta_Tactic_Grind_Arith_IsRelevant as *const (),
        initialize_Lean_Meta_Tactic_Grind_Arith_IsRelevant as *const (),
    ]
}
