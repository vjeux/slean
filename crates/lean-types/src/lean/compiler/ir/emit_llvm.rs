//! Lean module `Lean.Compiler.IR.EmitLLVM`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.IR.EmitLLVM.Context")]
pub struct Context {
    env: crate::lean::environment::LeanEnvironment,
    mod_name: crate::init::prelude::Name,
    jp_map: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::compiler::ir::basic::JoinPointId,
        lean_obj::LArray<crate::lean::compiler::ir::basic::Param>,
    >,
    main_fn: crate::init::prelude::Name,
    main_params: lean_obj::LArray<crate::lean::compiler::ir::basic::Param>,
    llvmmodule: usize,
}

#[lean_obj::lean_enum("Lean.IR.EmitLLVM.RefcountKind")]
pub enum RefcountKind {
    Inc,
    Dec,
}

#[lean_obj::lean_enum("Lean.IR.EmitLLVM.ShouldForwardControlFlow")]
pub enum ShouldForwardControlFlow {
    Yes,
    No,
}

#[lean_obj::lean_struct("Lean.IR.EmitLLVM.State")]
pub struct State {
    var2val: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::compiler::ir::basic::VarId,
        crate::Prod<crate::Boxed<usize>, crate::Boxed<usize>>,
    >,
    jp2bb: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::compiler::ir::basic::JoinPointId,
        crate::Boxed<usize>,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct State;
}
