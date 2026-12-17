//! Lean module `Lean.Linter.CodeQuality.Frontend`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Linter.CodeQuality.CheckResult")]
pub struct CheckResult {
    entries: lean_obj::LArray<crate::lean::linter::code_quality::basic::Entry>,
    errors: lean_obj::LArray<crate::lean::message::MessageData>,
}

#[lean_obj::lean_struct("Lean.Linter.CodeQuality.NamedPackageCheck")]
pub struct NamedPackageCheck {
    to_package_check: PackageCheck,
    decl_name: crate::init::prelude::Name,
}

#[lean_obj::lean_struct(
    "Lean.Linter.CodeQuality.PackageCheck",
    ctor = "Lean.Linter.CodeQuality.PackageCheck.ofFn",
    trivial
)]
pub struct PackageCheck {
    run: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Linter.CodeQuality.PackageCheckContext")]
pub struct PackageCheckContext {
    src_search_path: crate::List<crate::init::system::file_path::FilePath>,
    top_level_module: crate::init::prelude::Name,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CheckResult;
    pub struct NamedPackageCheck;
    pub struct PackageCheck;
    pub struct PackageCheckContext;
}
