//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/SynthInstance.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): it only re-exports `Lean.Meta.Sym`'s instance synthesis
//! (`export Sym (synthInstance ...)`), so the compiled module has nothing but its initializers.

const MODULE: &str = "Lean.Meta.Tactic.Grind.SynthInstance";

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Tactic_Grind_SynthInstance, meta_initialize_Lean_Meta_Tactic_Grind_SynthInstance, initialize_Lean_Meta_Tactic_Grind_SynthInstance;
    imports: [Lean_Meta_Sym_SynthInstance: runtime_initialize_Lean_Meta_Sym_SynthInstance, initialize_Lean_Meta_Sym_SynthInstance];
    globals: [];
    aliases: [];
    runtime: |_| None;
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        runtime_initialize_Lean_Meta_Tactic_Grind_SynthInstance as *const (),
        meta_initialize_Lean_Meta_Tactic_Grind_SynthInstance as *const (),
        initialize_Lean_Meta_Tactic_Grind_SynthInstance as *const (),
    ]
}
