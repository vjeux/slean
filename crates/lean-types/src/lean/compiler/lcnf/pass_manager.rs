//! Lean module `Lean.Compiler.LCNF.PassManager`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.Pass")]
pub struct Pass {
    occurrence: lean_obj::Nat,
    #[lean(scalar = u8)]
    phase: crate::lean::compiler::lcnf::compiler_m::Phase,
    #[lean(scalar = u8)]
    phase_out: crate::lean::compiler::lcnf::compiler_m::Phase,
    should_always_run_check: bool,
    name: crate::init::prelude::Name,
    run: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.PassInstaller")]
pub struct PassInstaller {
    #[lean(scalar = u8)]
    phase: crate::lean::compiler::lcnf::compiler_m::Phase,
    install: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.PassManager")]
#[derive(LeanInhabited)]
#[lean(default = <PassManager as PassManagerApi>::mk(<lean_obj::LArray<Pass>>::new(), <lean_obj::LArray<Pass>>::new(), <lean_obj::LArray<Pass>>::new(), <lean_obj::LArray<Pass>>::new()))]
pub struct PassManager {
    base_passes: lean_obj::LArray<Pass>,
    mono_passes: lean_obj::LArray<Pass>,
    mono_passes_no_lambda: lean_obj::LArray<Pass>,
    impure_passes: lean_obj::LArray<Pass>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Pass;
    pub struct PassInstaller;
    pub struct PassManager;
}
