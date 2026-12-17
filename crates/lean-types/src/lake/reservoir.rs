//! Lean module `Lake.Reservoir`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lake.RegistryPkg")]
#[derive(LeanInhabited)]
#[lean(default = <RegistryPkg as RegistryPkgApi>::mk(lean_obj::LString::new(""), lean_obj::LString::new(""), <lean_obj::LArray<RegistrySrc>>::new(), <crate::lean::data::json::basic::Json as crate::derive::Inhabited>::default_value()))]
pub struct RegistryPkg {
    name: lean_obj::LString,
    full_name: lean_obj::LString,
    sources: lean_obj::LArray<RegistrySrc>,
    data: crate::lean::data::json::basic::Json,
}

#[lean_obj::lean_enum("Lake.RegistrySrc")]
#[derive(LeanInhabited)]
#[lean(default = <RegistrySrc as RegistrySrcApi>::git(<crate::lean_std::data::tree_map::raw::basic::Raw<lean_obj::LString, crate::lean::data::json::basic::Json> as crate::lean_std::data::tree_map::raw::basic::RawApi<lean_obj::LString, crate::lean::data::json::basic::Json>>::mk(<crate::lean_std::data::d_tree_map::raw::basic::Raw<lean_obj::LString, lean_obj::Obj> as crate::lean_std::data::d_tree_map::raw::basic::RawApi<lean_obj::LString, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::LString, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::LString, lean_obj::Obj>>::leaf())), lean_obj::LString::new(""), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none(), <crate::Option<crate::init::system::file_path::FilePath> as crate::OptionApi<_>>::none()))]
pub enum RegistrySrc {
    Git {
        data: crate::lean_std::data::tree_map::raw::basic::Raw<
            lean_obj::LString,
            crate::lean::data::json::basic::Json,
        >,
        url: lean_obj::LString,
        #[lean("githubUrl?")]
        github_url_q: crate::Option<lean_obj::LString>,
        #[lean("defaultBranch?")]
        default_branch_q: crate::Option<lean_obj::LString>,
        #[lean("subDir?")]
        sub_dir_q: crate::Option<crate::init::system::file_path::FilePath>,
    },
    Other {
        data: crate::lean_std::data::tree_map::raw::basic::Raw<
            lean_obj::LString,
            crate::lean::data::json::basic::Json,
        >,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct RegistryPkg;
    pub struct RegistrySrc;
}
