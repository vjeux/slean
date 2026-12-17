//! Lean module `Lake.CLI.Main`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lake.CLI.Main.0.Lake.lake.ReservoirConfig")]
#[derive(LeanToJson)]
#[lean(field = "name", get = name, ty = lean_obj::LString)]
#[lean(field = "version", get = version, ty = crate::lake::util::version::StdVer)]
#[lean(field = "versionTags", get = version_tags, ty = crate::List<lean_obj::LString>)]
#[lean(field = "description", get = description, ty = lean_obj::LString)]
#[lean(field = "keywords", get = keywords, ty = lean_obj::LArray<lean_obj::LString>)]
#[lean(field = "homepage", get = homepage, ty = lean_obj::LString)]
#[lean(field = "platformIndependent", get = platform_independent, ty = crate::Option<crate::Boxed<bool>>)]
#[lean(field = "license", get = license, ty = lean_obj::LString)]
#[lean(field = "licenseFiles", get = license_files, ty = lean_obj::LArray<crate::init::system::file_path::FilePath>)]
#[lean(field = "readmeFile", get = readme_file, ty = crate::Option<crate::init::system::file_path::FilePath>)]
#[lean(field = "doIndex", get = do_index, ty = bool)]
#[lean(field = "schemaVersion", get = schema_version, ty = crate::lake::util::version::StdVer)]
pub struct ReservoirConfig {
    name: lean_obj::LString,
    version: crate::lake::util::version::StdVer,
    version_tags: crate::List<lean_obj::LString>,
    description: lean_obj::LString,
    keywords: lean_obj::LArray<lean_obj::LString>,
    homepage: lean_obj::LString,
    platform_independent: crate::Option<crate::Boxed<bool>>,
    license: lean_obj::LString,
    license_files: lean_obj::LArray<crate::init::system::file_path::FilePath>,
    readme_file: crate::Option<crate::init::system::file_path::FilePath>,
    do_index: bool,
    schema_version: crate::lake::util::version::StdVer,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ReservoirConfig;
}
