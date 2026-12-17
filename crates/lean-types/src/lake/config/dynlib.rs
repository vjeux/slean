//! Lean module `Lake.Config.Dynlib`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lake.Dynlib")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <Dynlib as DynlibApi>::mk(<crate::init::system::file_path::FilePath as crate::derive::Inhabited>::default_value(), lean_obj::LString::new(""), false, lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![])))]
#[lean(no_red(Repr))]
pub struct Dynlib {
    path: crate::init::system::file_path::FilePath,
    name: lean_obj::LString,
    plugin: bool,
    deps: lean_obj::LArray<Dynlib>,
    runtime_only_deps: lean_obj::LArray<Dynlib>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Dynlib;
}
