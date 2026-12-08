//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Main.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the built-in downward propagators of `≤` and `<` into the
//! cutsat and linarith solvers.

use crate::goal_call;
use crate::monad::GoalM;
use lean_abi::lean::meta::tactic::grind::arith::main::registrations;
use slean_rt::lean::*;
use slean_sym::monad::{SymResult, to_bool};

type O = *mut lean_abi::lean_object;

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.Main";

unsafe extern "C" {
    fn l_Lean_Meta_Grind_isEqTrue(
        e: O,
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
    fn l_Lean_Meta_Grind_isEqFalse(
        e: O,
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
    fn l_Lean_Meta_Grind_Arith_Cutsat_propagateLe(
        e: O,
        eq_true: u8,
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
    fn l_Lean_Meta_Grind_Arith_Linear_propagateIneq(
        e: O,
        eq_true: u8,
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

fn owned(e: O) -> O {
    unsafe { lean_inc(e) };
    e
}

fn is_eq_true(g: &GoalM, e: O) -> SymResult<bool> {
    Ok(to_bool(&goal_call!(
        g,
        l_Lean_Meta_Grind_isEqTrue(owned(e))
    )?))
}

fn is_eq_false(g: &GoalM, e: O) -> SymResult<bool> {
    Ok(to_bool(&goal_call!(
        g,
        l_Lean_Meta_Grind_isEqFalse(owned(e))
    )?))
}

/// `propagateLE e`: a `≤` that is known true or false goes to cutsat and linarith.
fn propagate_le(g: &GoalM, e: O) -> SymResult<O> {
    for eq_true in [true, false] {
        let known = if eq_true {
            is_eq_true(g, e)?
        } else {
            is_eq_false(g, e)?
        };
        if known {
            goal_call!(
                g,
                l_Lean_Meta_Grind_Arith_Cutsat_propagateLe(owned(e), u8::from(eq_true))
            )?;
            goal_call!(
                g,
                l_Lean_Meta_Grind_Arith_Linear_propagateIneq(owned(e), u8::from(eq_true))
            )?;
            break;
        }
    }
    unsafe { lean_dec(e) };
    Ok(lean_box(0))
}

/// `propagateLT e`: a `<` that is known true or false goes to linarith.
fn propagate_lt(g: &GoalM, e: O) -> SymResult<O> {
    for eq_true in [true, false] {
        let known = if eq_true {
            is_eq_true(g, e)?
        } else {
            is_eq_false(g, e)?
        };
        if known {
            goal_call!(
                g,
                l_Lean_Meta_Grind_Arith_Linear_propagateIneq(owned(e), u8::from(eq_true))
            )?;
            break;
        }
    }
    unsafe { lean_dec(e) };
    Ok(lean_box(0))
}

crate::goal_entry!(MODULE, "Lean.Meta.Grind.Arith.propagateLE",
    fn l_Lean_Meta_Grind_Arith_propagateLE(e), boxed l_Lean_Meta_Grind_Arith_propagateLE___boxed, g,
    owned [e], borrowed [], propagate_le(&g, e));
crate::goal_entry!(MODULE, "Lean.Meta.Grind.Arith.propagateLT",
    fn l_Lean_Meta_Grind_Arith_propagateLT(e), boxed l_Lean_Meta_Grind_Arith_propagateLT___boxed, g,
    owned [e], borrowed [], propagate_lt(&g, e));

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Main, meta_initialize_Lean_Meta_Tactic_Grind_Arith_Main, initialize_Lean_Meta_Tactic_Grind_Arith_Main;
    imports: [
        Init_Grind_Propagator: runtime_initialize_Init_Grind_Propagator, initialize_Init_Grind_Propagator,
        Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr: runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr, initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr,
        Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr: runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr, initialize_Lean_Meta_Tactic_Grind_Arith_Linear_IneqCnstr,
        Lean_Meta_Tactic_Grind_PropagatorAttr: runtime_initialize_Lean_Meta_Tactic_Grind_PropagatorAttr, initialize_Lean_Meta_Tactic_Grind_PropagatorAttr,
    ];
    globals: [];
    aliases: [];
    runtime: |_| {
        for reg in [registrations::reg_0, registrations::reg_1] {
            let res = unsafe { reg() };
            if unsafe { lean_io_result_is_error(res) } {
                return Some(res);
            }
            unsafe { lean_dec(res) };
        }
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_Grind_Arith_propagateLE as *const (),
        l_Lean_Meta_Grind_Arith_propagateLE___boxed as *const (),
        l_Lean_Meta_Grind_Arith_propagateLT as *const (),
        l_Lean_Meta_Grind_Arith_propagateLT___boxed as *const (),
        runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Main as *const (),
        meta_initialize_Lean_Meta_Tactic_Grind_Arith_Main as *const (),
        initialize_Lean_Meta_Tactic_Grind_Arith_Main as *const (),
    ]
}
