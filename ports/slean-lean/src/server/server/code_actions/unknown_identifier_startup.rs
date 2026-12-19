//! Own constants of `Lean.Server.CodeActions.UnknownIdentifier`
//! (`src/Lean/Server/CodeActions/UnknownIdentifier.lean`, spec 002 FR16): the two provider names.
//! Ported by compiler-ir for elaborator core (the coordinator's startup work).

/// `def importAllUnknownIdentifiersProvider : Name := `allUnknownIdentifiers`.
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.importAllUnknownIdentifiersProvider",
    module = "Lean.Server.CodeActions.UnknownIdentifier"
)]
pub fn import_all_unknown_identifiers_provider() -> lean_types::init::prelude::Name {
    static N: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
        lean_obj::LeanLazy::new(|| crate::core::rt::names::name(&["allUnknownIdentifiers"]));
    N.get().clone()
}

/// `def importUnknownIdentifiersProvider : Name := `unknownIdentifiers`.
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.importUnknownIdentifiersProvider",
    module = "Lean.Server.CodeActions.UnknownIdentifier"
)]
pub fn import_unknown_identifiers_provider() -> lean_types::init::prelude::Name {
    static N: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
        lean_obj::LeanLazy::new(|| crate::core::rt::names::name(&["unknownIdentifiers"]));
    N.get().clone()
}
