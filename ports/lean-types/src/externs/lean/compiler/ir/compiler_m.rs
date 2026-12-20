lean_obj::import! {
    /// `_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.findInterpDecl`
    #[slot]
    pub fn find_interp_decl(env0: &lean_types::lean::environment::LeanEnvironment, decl_name1: &lean_types::init::prelude::Name) -> lean_types::Option<lean_types::Prod<lean_types::lean::compiler::ir::basic::Decl, lean_obj::Nat>> = "lean_ir_find_env_decl";
    /// `Lean.IR.getSorryDep`
    #[slot]
    pub fn get_sorry_dep(env0: &lean_types::lean::environment::LeanEnvironment, decl_name1: &lean_types::init::prelude::Name) -> lean_types::Option<lean_types::init::prelude::Name> = "lean_decl_get_sorry_dep";
}
