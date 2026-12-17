//! Lean module `Lake.Load.Manifest`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lake.Manifest")]
pub struct Manifest {
    name: crate::init::prelude::Name,
    lake_dir: crate::init::system::file_path::FilePath,
    fixed_toolchain: bool,
    #[lean("packagesDir?")]
    packages_dir_q: crate::Option<crate::init::system::file_path::FilePath>,
    packages: lean_obj::LArray<PackageEntry>,
}

#[lean_obj::lean_struct("Lake.PackageEntry")]
#[derive(LeanInhabited)]
#[lean(default = <PackageEntry as PackageEntryApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new(""), false, <crate::init::system::file_path::FilePath as crate::init::system::file_path::FilePathApi>::mk(lean_obj::LString::new("lakefile")), <crate::Option<crate::init::system::file_path::FilePath> as crate::OptionApi<_>>::none(), <PackageEntrySrc as crate::derive::Inhabited>::default_value()))]
pub struct PackageEntry {
    name: crate::init::prelude::Name,
    scope: lean_obj::LString,
    inherited: bool,
    config_file: crate::init::system::file_path::FilePath,
    #[lean("manifestFile?")]
    manifest_file_q: crate::Option<crate::init::system::file_path::FilePath>,
    src: PackageEntrySrc,
}

#[lean_obj::lean_enum("Lake.PackageEntrySrc")]
#[derive(LeanInhabited)]
#[lean(default = <PackageEntrySrc as PackageEntrySrcApi>::path(<crate::init::system::file_path::FilePath as crate::derive::Inhabited>::default_value(), false))]
pub enum PackageEntrySrc {
    Path {
        dir: crate::init::system::file_path::FilePath,
        copy: bool,
    },
    Git {
        url: lean_obj::LString,
        rev: lean_obj::LString,
        #[lean("inputRev?")]
        input_rev_q: crate::Option<lean_obj::LString>,
        #[lean("subDir?")]
        sub_dir_q: crate::Option<crate::init::system::file_path::FilePath>,
    },
}

#[lean_obj::lean_enum("_private.Lake.Load.Manifest.0.Lake.PackageEntryV6")]
#[derive(LeanToJson, LeanFromJson, LeanInhabited)]
#[lean(inst(Inhabited = "Lake.instInhabitedPackageEntryV6"))]
#[lean(default = <PackageEntryV6 as PackageEntryV6Api>::path(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), false, <crate::init::system::file_path::FilePath as crate::derive::Inhabited>::default_value()))]
#[lean(ctor = "path", variant = Path, mk = <PackageEntryV6 as PackageEntryV6Api>::path(name, opts, inherited, dir), fields(name: crate::init::prelude::Name = "name", opts: lean_obj::Obj as crate::lean_std::data::tree_map::basic::TreeMap<crate::init::prelude::Name, lean_obj::LString> = "opts", inherited: bool = "inherited", dir: crate::init::system::file_path::FilePath = "dir"))]
#[lean(ctor = "git", variant = Git, mk = <PackageEntryV6 as PackageEntryV6Api>::git(name, opts, inherited, url, rev, input_rev_q, sub_dir_q), fields(name: crate::init::prelude::Name = "name", opts: lean_obj::Obj as crate::lean_std::data::tree_map::basic::TreeMap<crate::init::prelude::Name, lean_obj::LString> = "opts", inherited: bool = "inherited", url: lean_obj::LString = "url", rev: lean_obj::LString = "rev", input_rev_q: crate::Option<lean_obj::LString> = "inputRev?", sub_dir_q: crate::Option<crate::init::system::file_path::FilePath> = "subDir?"))]
pub enum PackageEntryV6 {
    Path {
        name: crate::init::prelude::Name,
        opts: lean_obj::Obj,
        inherited: bool,
        dir: crate::init::system::file_path::FilePath,
    },
    Git {
        name: crate::init::prelude::Name,
        opts: lean_obj::Obj,
        inherited: bool,
        url: lean_obj::LString,
        rev: lean_obj::LString,
        #[lean("inputRev?")]
        input_rev_q: crate::Option<lean_obj::LString>,
        #[lean("subDir?")]
        sub_dir_q: crate::Option<crate::init::system::file_path::FilePath>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Manifest;
    pub struct PackageEntry;
    pub struct PackageEntrySrc;
    pub struct PackageEntryV6;
}
