//! Lean module `Lake.Build.Module`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lake.Build.Module.0.Lake.ModuleDeps")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(inst(Inhabited = "Lake.instInhabitedModuleDeps"))]
#[lean(default = <ModuleDeps as ModuleDepsApi>::mk(lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![])))]
pub struct ModuleDeps {
    dynlibs: lean_obj::LArray<crate::lake::config::dynlib::Dynlib>,
    plugins: lean_obj::LArray<crate::lake::config::dynlib::Dynlib>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ModuleDeps;
}
