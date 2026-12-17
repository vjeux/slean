//! The name constants of `Lake/Build/Infos.lean` and `Lake/Build/Data.lean` (spec 002 FR16):
//! the data kinds (a `DataKind` instance is its kind's name) and the facet names
//! (`` `<kind>.<facet> ``).

use lean_obj::{LString, Obj};
use lean_types::init::prelude::{Name, NameApi};

fn name1(a: &str) -> Obj {
    Name::str(Name::anonymous(), LString::new(a)).into_obj()
}

fn name2(a: &str, b: &str) -> Obj {
    Name::str(
        Name::str(Name::anonymous(), LString::new(a)),
        LString::new(b),
    )
    .into_obj()
}

macro_rules! names {
    ($($(#[$doc:meta])* $f:ident = $($s:literal).+;)*) => {
        $($(#[$doc])* pub fn $f() -> Obj { names!(@ $($s),+) })*
    };
    (@ $a:literal) => { name1($a) };
    (@ $a:literal, $b:literal) => { name2($a, $b) };
}

names! {
    /// `Lake.instDataKindUnit`: `` `unit ``.
    #[lean_obj::lean_export("Lake.instDataKindUnit", module = "Lake.Build.Data")] inst_data_kind_unit = "unit";
    /// `Lake.instDataKindBool`: `` `bool ``.
    #[lean_obj::lean_export("Lake.instDataKindBool", module = "Lake.Build.Data")] inst_data_kind_bool = "bool";
    /// `Lake.instDataKindFilePath`: `` `filepath ``.
    #[lean_obj::lean_export("Lake.instDataKindFilePath", module = "Lake.Build.Data")] inst_data_kind_file_path = "filepath";
    /// `Lake.instDataKindDynlib`: `` `dynlib ``.
    #[lean_obj::lean_export("Lake.instDataKindDynlib", module = "Lake.Build.Data")] inst_data_kind_dynlib = "dynlib";
    /// `Lake.instDataKindModule`: `` `module ``.
    #[lean_obj::lean_export("Lake.instDataKindModule", module = "Lake.Build.Infos")] inst_data_kind_module = "module";
    /// `Lake.instDataKindPackage`: `` `package ``.
    #[lean_obj::lean_export("Lake.instDataKindPackage", module = "Lake.Build.Infos")] inst_data_kind_package = "package";
    /// `Lake.instDataKindLeanLib`: `` `lean_lib ``.
    #[lean_obj::lean_export("Lake.instDataKindLeanLib", module = "Lake.Build.Infos")] inst_data_kind_lean_lib = "lean_lib";
    /// `Lake.instDataKindLeanExe`: `` `lean_exe ``.
    #[lean_obj::lean_export("Lake.instDataKindLeanExe", module = "Lake.Build.Infos")] inst_data_kind_lean_exe = "lean_exe";
    /// `Lake.instDataKindExternLib`: `` `extern_lib ``.
    #[lean_obj::lean_export("Lake.instDataKindExternLib", module = "Lake.Build.Infos")] inst_data_kind_extern_lib = "extern_lib";
    /// `Lake.instDataKindInputFile`: `` `input_file ``.
    #[lean_obj::lean_export("Lake.instDataKindInputFile", module = "Lake.Build.Infos")] inst_data_kind_input_file = "input_file";
    /// `Lake.instDataKindInputDir`: `` `input_dir ``.
    #[lean_obj::lean_export("Lake.instDataKindInputDir", module = "Lake.Build.Infos")] inst_data_kind_input_dir = "input_dir";
    /// `Lake.Module.inputFacet`: `` `module.input ``.
    #[lean_obj::lean_export("Lake.Module.inputFacet", module = "Lake.Build.Infos")] module_input_facet = "module"."input";
    /// `Lake.Module.importsFacet`: `` `module.imports ``.
    #[lean_obj::lean_export("Lake.Module.importsFacet", module = "Lake.Build.Infos")] module_imports_facet = "module"."imports";
    /// `Lake.Module.presetupFacet`: `` `module.presetup ``.
    #[lean_obj::lean_export("Lake.Module.presetupFacet", module = "Lake.Build.Infos")] module_presetup_facet = "module"."presetup";
    /// `Lake.Module.transImportsFacet`: `` `module.transImports ``.
    #[lean_obj::lean_export("Lake.Module.transImportsFacet", module = "Lake.Build.Infos")] module_trans_imports_facet = "module"."transImports";
    /// `Lake.Module.precompileImportsFacet`: `` `module.precompileImports ``.
    #[lean_obj::lean_export("Lake.Module.precompileImportsFacet", module = "Lake.Build.Infos")] module_precompile_imports_facet = "module"."precompileImports";
    /// `Lake.Module.dynlibFacet`: `` `module.dynlib ``.
    #[lean_obj::lean_export("Lake.Module.dynlibFacet", module = "Lake.Build.Infos")] module_dynlib_facet = "module"."dynlib";
    /// `Lake.LeanLib.modulesFacet`: `` `lean_lib.modules ``.
    #[lean_obj::lean_export("Lake.LeanLib.modulesFacet", module = "Lake.Build.Infos")] lean_lib_modules_facet = "lean_lib"."modules";
    /// `Lake.Package.depsFacet`: `` `package.deps ``.
    #[lean_obj::lean_export("Lake.Package.depsFacet", module = "Lake.Build.Infos")] package_deps_facet = "package"."deps";
    /// `Lake.Package.transDepsFacet`: `` `package.transDeps ``.
    #[lean_obj::lean_export("Lake.Package.transDepsFacet", module = "Lake.Build.Infos")] package_trans_deps_facet = "package"."transDeps";
    /// `Lake.Package.defaultModulesFacet`: `` `package.defaultModules ``.
    #[lean_obj::lean_export("Lake.Package.defaultModulesFacet", module = "Lake.Build.Infos")] package_default_modules_facet = "package"."defaultModules";
}
