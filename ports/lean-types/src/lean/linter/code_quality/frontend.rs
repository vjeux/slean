//! Lean module `Lean.Linter.CodeQuality.Frontend`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Linter.CodeQuality.NamedPackageCheck")]
pub struct NamedPackageCheck {
    decl_name: crate::init::prelude::Name,
    run: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Linter.CodeQuality.PackageCheckContext")]
pub struct PackageCheckContext {
    pkg_root: crate::init::prelude::Name,
    src_search_path: crate::List<crate::init::system::file_path::FilePath>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct NamedPackageCheck;
    pub struct PackageCheckContext;
}
