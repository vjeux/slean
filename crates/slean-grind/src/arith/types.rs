//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Types.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the (empty) state of the arithmetic procedures.

use slean_rt::lean::*;

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.Types";

/// `instInhabitedState.default` (`⟨⟩`, a structure without fields: `box(0)`).
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Grind_Arith_instInhabitedState_default: *mut lean_object =
    std::ptr::null_mut();

/// `instInhabitedState`.
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Grind_Arith_instInhabitedState: *mut lean_object = std::ptr::null_mut();

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Types, meta_initialize_Lean_Meta_Tactic_Grind_Arith_Types, initialize_Lean_Meta_Tactic_Grind_Arith_Types;
    imports: [Init_Core: runtime_initialize_Init_Core, initialize_Init_Core];
    globals: [l_Lean_Meta_Grind_Arith_instInhabitedState_default, l_Lean_Meta_Grind_Arith_instInhabitedState];
    aliases: [];
    runtime: |_| unsafe {
        l_Lean_Meta_Grind_Arith_instInhabitedState_default = lean_box(0);
        lean_mark_persistent(l_Lean_Meta_Grind_Arith_instInhabitedState_default);
        l_Lean_Meta_Grind_Arith_instInhabitedState = lean_box(0);
        lean_mark_persistent(l_Lean_Meta_Grind_Arith_instInhabitedState);
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        &raw const l_Lean_Meta_Grind_Arith_instInhabitedState_default as *const (),
        &raw const l_Lean_Meta_Grind_Arith_instInhabitedState as *const (),
        runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Types as *const (),
        meta_initialize_Lean_Meta_Tactic_Grind_Arith_Types as *const (),
        initialize_Lean_Meta_Tactic_Grind_Arith_Types as *const (),
    ]
}
