//! Lean module `Lake.Config.Dependency`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lake.Dependency")]
#[derive(LeanInhabited)]
#[lean(default = <Dependency as DependencyApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new(""), <InputVer as crate::derive::Inhabited>::default_value(), <crate::Option<DependencySrc> as crate::OptionApi<_>>::none(), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf())))]
pub struct Dependency {
    name: crate::init::prelude::Name,
    scope: lean_obj::LString,
    version: InputVer,
    #[lean("src?")]
    src_q: crate::Option<DependencySrc>,
    opts: lean_obj::Obj,
}

#[lean_obj::lean_enum("Lake.DependencySrc")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <DependencySrc as DependencySrcApi>::path(<crate::init::system::file_path::FilePath as crate::derive::Inhabited>::default_value(), false))]
pub enum DependencySrc {
    Path {
        dir: crate::init::system::file_path::FilePath,
        copy: bool,
    },
    Git {
        url: lean_obj::LString,
        rev: crate::Option<lean_obj::LString>,
        sub_dir: crate::Option<crate::init::system::file_path::FilePath>,
    },
}

#[lean_obj::lean_enum("Lake.InputVer")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <InputVer as InputVerApi>::none())]
pub enum InputVer {
    None,
    Git {
        rev: lean_obj::LString,
    },
    Ver {
        ver: crate::lake::util::version::VerRange,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Dependency;
    pub struct DependencySrc;
    pub struct InputVer;
}
