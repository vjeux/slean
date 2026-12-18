//! Port of Lean v4.37.0's `src/Lean/ConstMap.lean` (Copyright Lean FRO, LLC, Apache 2.0): the
//! module's one computed constant, `instInhabitedConstMap`. The constant map itself (`find?`,
//! `insert`, the folds) is slean-rt's [`slean_rt::containers::const_map`], which the kernel
//! environment's Rust uses directly.

lean_obj::lean_const! {
    /// `instInhabitedConstMap`: `⟨{}⟩`, the empty constant map (`map₁ := .empty`, `map₂ := {}`).
    #[lean_obj::lean_export("Lean.instInhabitedConstMap", module = "Lean.ConstMap")]
    pub c_inst_inhabited_const_map "Lean.instInhabitedConstMap" = {
        slean_rt::containers::const_map::empty().into_obj()
    }
}
