//! Lean module `Lake.Config.InstallPath`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lake.ElanInstall")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <ElanInstall as ElanInstallApi>::mk(<crate::init::system::file_path::FilePath as crate::derive::Inhabited>::default_value(), <crate::init::system::file_path::FilePath as crate::derive::Inhabited>::default_value(), <crate::init::system::file_path::FilePath as crate::init::system::file_path::FilePathApi>::mk(lean_obj::LString::new("/bin")), <crate::init::system::file_path::FilePath as crate::init::system::file_path::FilePathApi>::mk(lean_obj::LString::new("/toolchains"))))]
pub struct ElanInstall {
    home: crate::init::system::file_path::FilePath,
    elan: crate::init::system::file_path::FilePath,
    bin_dir: crate::init::system::file_path::FilePath,
    toolchains_dir: crate::init::system::file_path::FilePath,
}

#[lean_obj::lean_struct("Lake.LakeInstall")]
#[derive(LeanRepr)]
pub struct LakeInstall {
    home: crate::init::system::file_path::FilePath,
    src_dir: crate::init::system::file_path::FilePath,
    bin_dir: crate::init::system::file_path::FilePath,
    lib_dir: crate::init::system::file_path::FilePath,
    shared_dynlib: crate::lake::config::dynlib::Dynlib,
    lake: crate::init::system::file_path::FilePath,
}

#[lean_obj::lean_struct("Lake.LeanInstall")]
#[derive(LeanRepr)]
pub struct LeanInstall {
    sysroot: crate::init::system::file_path::FilePath,
    githash: lean_obj::LString,
    src_dir: crate::init::system::file_path::FilePath,
    lean_lib_dir: crate::init::system::file_path::FilePath,
    include_dir: crate::init::system::file_path::FilePath,
    system_lib_dir: crate::init::system::file_path::FilePath,
    bin_dir: crate::init::system::file_path::FilePath,
    lean: crate::init::system::file_path::FilePath,
    leanir: crate::init::system::file_path::FilePath,
    leanc: crate::init::system::file_path::FilePath,
    leantar: crate::init::system::file_path::FilePath,
    shared_dynlibs: lean_obj::LArray<crate::lake::config::dynlib::Dynlib>,
    shared_dynlib: crate::lake::config::dynlib::Dynlib,
    ar: crate::init::system::file_path::FilePath,
    cc: crate::init::system::file_path::FilePath,
    custom_cc: bool,
    c_flags: lean_obj::LArray<lean_obj::LString>,
    link_static_flags: lean_obj::LArray<lean_obj::LString>,
    link_shared_flags: lean_obj::LArray<lean_obj::LString>,
    cc_flags: lean_obj::LArray<lean_obj::LString>,
    cc_link_static_flags: lean_obj::LArray<lean_obj::LString>,
    cc_link_shared_flags: lean_obj::LArray<lean_obj::LString>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ElanInstall;
    pub struct LakeInstall;
    pub struct LeanInstall;
}
