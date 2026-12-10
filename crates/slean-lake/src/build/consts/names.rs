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
    inst_data_kind_unit = "unit";
    /// `Lake.instDataKindBool`: `` `bool ``.
    inst_data_kind_bool = "bool";
    /// `Lake.instDataKindFilePath`: `` `filepath ``.
    inst_data_kind_file_path = "filepath";
    /// `Lake.instDataKindDynlib`: `` `dynlib ``.
    inst_data_kind_dynlib = "dynlib";
    /// `Lake.instDataKindModule`: `` `module ``.
    inst_data_kind_module = "module";
    /// `Lake.instDataKindPackage`: `` `package ``.
    inst_data_kind_package = "package";
    /// `Lake.instDataKindLeanLib`: `` `lean_lib ``.
    inst_data_kind_lean_lib = "lean_lib";
    /// `Lake.instDataKindLeanExe`: `` `lean_exe ``.
    inst_data_kind_lean_exe = "lean_exe";
    /// `Lake.instDataKindExternLib`: `` `extern_lib ``.
    inst_data_kind_extern_lib = "extern_lib";
    /// `Lake.instDataKindInputFile`: `` `input_file ``.
    inst_data_kind_input_file = "input_file";
    /// `Lake.instDataKindInputDir`: `` `input_dir ``.
    inst_data_kind_input_dir = "input_dir";
    /// `Lake.Module.inputFacet`: `` `module.input ``.
    module_input_facet = "module"."input";
    /// `Lake.Module.importsFacet`: `` `module.imports ``.
    module_imports_facet = "module"."imports";
    /// `Lake.Module.presetupFacet`: `` `module.presetup ``.
    module_presetup_facet = "module"."presetup";
    /// `Lake.Module.transImportsFacet`: `` `module.transImports ``.
    module_trans_imports_facet = "module"."transImports";
    /// `Lake.Module.precompileImportsFacet`: `` `module.precompileImports ``.
    module_precompile_imports_facet = "module"."precompileImports";
    /// `Lake.Module.dynlibFacet`: `` `module.dynlib ``.
    module_dynlib_facet = "module"."dynlib";
    /// `Lake.LeanLib.modulesFacet`: `` `lean_lib.modules ``.
    lean_lib_modules_facet = "lean_lib"."modules";
    /// `Lake.Package.depsFacet`: `` `package.deps ``.
    package_deps_facet = "package"."deps";
    /// `Lake.Package.transDepsFacet`: `` `package.transDeps ``.
    package_trans_deps_facet = "package"."transDeps";
    /// `Lake.Package.defaultModulesFacet`: `` `package.defaultModules ``.
    package_default_modules_facet = "package"."defaultModules";
}
