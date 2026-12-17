//! Lean module `Lake.Load.Materialize`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lake.MaterializedDep")]
#[derive(LeanInhabited)]
#[lean(default = <MaterializedDep as MaterializedDepApi>::mk(<crate::init::system::file_path::FilePath as crate::derive::Inhabited>::default_value(), <crate::init::system::file_path::FilePath as crate::derive::Inhabited>::default_value(), lean_obj::LString::new(""), <crate::init::prelude::Except<crate::init::system::io_error::Error, crate::lake::load::manifest::Manifest> as crate::init::prelude::ExceptApi<crate::init::system::io_error::Error, crate::lake::load::manifest::Manifest>>::error(<crate::init::system::io_error::Error as crate::init::system::io_error::ErrorApi>::user_error(lean_obj::LString::new("(`Inhabited.default` for `IO.Error`)"))), <crate::lake::load::manifest::PackageEntry as crate::derive::Inhabited>::default_value()))]
pub struct MaterializedDep {
    pkg_dir: crate::init::system::file_path::FilePath,
    rel_pkg_dir: crate::init::system::file_path::FilePath,
    remote_url: lean_obj::LString,
    #[lean("manifest?")]
    manifest_q: crate::init::prelude::Except<
        crate::init::system::io_error::Error,
        crate::lake::load::manifest::Manifest,
    >,
    manifest_entry: crate::lake::load::manifest::PackageEntry,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MaterializedDep;
}
