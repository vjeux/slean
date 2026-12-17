//! Lean module `Lake.CLI.Check`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lake.Check.Config")]
#[derive(LeanToJson, LeanFromJson, LeanRepr)]
pub struct Config {
    #[lean("challenge_module")]
    challenge_module: lean_obj::LString,
    #[lean("solution_module")]
    solution_module: lean_obj::LString,
    #[lean("theorem_names")]
    theorem_names: lean_obj::LArray<lean_obj::LString>,
    #[lean("definition_names")]
    definition_names: crate::Option<lean_obj::LArray<lean_obj::LString>>,
    #[lean("permitted_axioms")]
    permitted_axioms: lean_obj::LArray<lean_obj::LString>,
    #[lean("enable_nanoda?")]
    enable_nanoda_q: crate::Option<crate::Boxed<bool>>,
    #[lean("external_kernels?")]
    external_kernels_q: crate::Option<
        crate::lean_std::data::tree_map::basic::TreeMap<
            lean_obj::LString,
            lean_obj::LArray<lean_obj::LString>,
        >,
    >,
}

#[lean_obj::lean_enum("_private.Lake.CLI.Check.0.Lake.Check.ModuleKind")]
#[derive(LeanHashable, LeanRepr)]
pub enum ModuleKind {
    Check,
    Solution,
    Challenge,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Config;
}
