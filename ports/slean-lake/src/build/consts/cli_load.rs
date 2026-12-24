//! Constants of `Lake/CLI/{Check,Error,Init}.lean` and `Lake/Load/{Manifest,Materialize,Lean/Elab}.lean`
//! (spec 002 FR16): their `ToJson`/`FromJson`/`Repr`/`ToString` instances (closures of the
//! instances' functions), the `Inhabited` defaults, the manifest version, the configuration
//! module's name and the set of Lake's persistent extensions a configuration environment keeps.

use lean_obj::closure::Closure;
use lean_obj::{LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi};

lean_obj::global! {
    /// `Lake.defaultConfigFile`.
    pub static DEFAULT_CONFIG_FILE: Obj = "l_Lake_defaultConfigFile";
    /// `Lean.NameSet.empty`.
    pub static NAME_SET_EMPTY: Obj = "l_Lean_NameSet_empty";
}

lean_obj::import! {
    pap fn check_config_from_json() -> Closure = "l_Lake_Check_instFromJsonConfig_fromJson" / 1;
    pap fn check_config_repr() -> Closure = "l_Lake_Check_instReprConfig_repr___boxed" / 2;
    pap fn check_config_to_json() -> Closure = "l_Lake_Check_instToJsonConfig_toJson" / 1;
    pap fn cli_error_to_string() -> Closure = "l_Lake_CliError_toString" / 1;
    pap fn cli_error_repr() -> Closure = "l_Lake_instReprCliError_repr___boxed" / 2;
    pap fn init_template_repr() -> Closure = "l_Lake_instReprInitTemplate_repr___boxed" / 2;
    pap fn manifest_from_json() -> Closure = "l_Lake_Manifest_fromJson_x3f" / 1;
    pap fn manifest_to_json() -> Closure = "l_Lake_Manifest_toJson" / 1;
    pap fn package_entry_from_json() -> Closure = "l_Lake_PackageEntry_fromJson_x3f" / 1;
    pap fn package_entry_to_json() -> Closure = "l_Lake_PackageEntry_toJson" / 1;
    /// `NameSet.insert`.
    fn name_set_insert(s: Obj, n: Obj) -> Obj = "l_Lean_NameSet_insert";
}

/// `Lake.Check.instFromJsonConfig` (derived).
pub fn check_inst_from_json_config() -> Obj {
    check_config_from_json().into_obj()
}

/// `Lake.Check.instReprConfig` (derived).
pub fn check_inst_repr_config() -> Obj {
    check_config_repr().into_obj()
}

/// `Lake.Check.instToJsonConfig` (derived).
pub fn check_inst_to_json_config() -> Obj {
    check_config_to_json().into_obj()
}

/// `Lake.CliError.instToString`: `⟨CliError.toString⟩`.
#[lean_obj::lean_export("Lake.CliError.instToString", module = "Lake.CLI.Error")]
pub fn cli_error_inst_to_string() -> Obj {
    cli_error_to_string().into_obj()
}

/// `Lake.instReprCliError` (derived).
pub fn inst_repr_cli_error() -> Obj {
    cli_error_repr().into_obj()
}

/// `Lake.instInhabitedCliError.default` (derived): the first constructor, which has no fields.
pub fn inst_inhabited_cli_error_default() -> Obj {
    Obj::boxed(0)
}

/// `Lake.instInhabitedCliError`: `⟨default⟩`.
pub fn inst_inhabited_cli_error() -> Obj {
    Obj::boxed(0)
}

/// `Lake.instReprInitTemplate` (derived).
pub fn inst_repr_init_template() -> Obj {
    init_template_repr().into_obj()
}

/// `Lake.configModuleName`: `` `lakefile ``.
#[lean_obj::lean_export("Lake.configModuleName", module = "Lake.Load.Lean.Elab")]
pub fn config_module_name() -> Obj {
    Name::str(Name::anonymous(), LString::new("lakefile")).into_obj()
}

/// `Lake.Manifest.instFromJson`: `⟨Manifest.fromJson?⟩`.
#[lean_obj::lean_export("Lake.Manifest.instFromJson", module = "Lake.Load.Manifest")]
pub fn manifest_inst_from_json() -> Obj {
    manifest_from_json().into_obj()
}

/// `Lake.Manifest.instToJson`: `⟨Manifest.toJson⟩`.
#[lean_obj::lean_export("Lake.Manifest.instToJson", module = "Lake.Load.Manifest")]
pub fn manifest_inst_to_json() -> Obj {
    manifest_to_json().into_obj()
}

/// `Lake.PackageEntry.instFromJson`: `⟨PackageEntry.fromJson?⟩`.
#[lean_obj::lean_export("Lake.PackageEntry.instFromJson", module = "Lake.Load.Manifest")]
pub fn package_entry_inst_from_json() -> Obj {
    package_entry_from_json().into_obj()
}

/// `Lake.PackageEntry.instToJson`: `⟨PackageEntry.toJson⟩`.
#[lean_obj::lean_export("Lake.PackageEntry.instToJson", module = "Lake.Load.Manifest")]
pub fn package_entry_inst_to_json() -> Obj {
    package_entry_to_json().into_obj()
}

/// `Lake.Manifest.version`: `{major := 1, minor := 3}` (patch 0, no special description).
#[lean_obj::lean_export("Lake.Manifest.version", module = "Lake.Load.Manifest")]
pub fn manifest_version() -> Obj {
    let core = Obj::new_ctor(
        0,
        [
            Nat::from_u64(1).into_obj(),
            Nat::from_u64(3).into_obj(),
            Nat::from_u64(0).into_obj(),
        ],
        0,
    )
    .finish();
    Obj::new_ctor(0, [core, LString::new("").into_obj()], 0).finish()
}

static PACKAGE_ENTRY_SRC_DEFAULT: LeanLazy<Obj> = LeanLazy::new(|| {
    Obj::new_ctor(0, [LString::new("").into_obj()], 1)
        .u8(0, 0)
        .finish()
});

/// `Lake.instInhabitedPackageEntrySrc.default` (derived): `.path ""`.
pub fn inst_inhabited_package_entry_src_default() -> Obj {
    PACKAGE_ENTRY_SRC_DEFAULT.get().clone()
}

/// `Lake.instInhabitedPackageEntrySrc`: `⟨default⟩`.
pub fn inst_inhabited_package_entry_src() -> Obj {
    PACKAGE_ENTRY_SRC_DEFAULT.get().clone()
}

static PACKAGE_ENTRY_DEFAULT: LeanLazy<Obj> = LeanLazy::new(|| {
    Obj::new_ctor(
        0,
        [
            Obj::boxed(0),
            LString::new("").into_obj(),
            DEFAULT_CONFIG_FILE.get().clone(),
            Obj::boxed(0),
            PACKAGE_ENTRY_SRC_DEFAULT.get().clone(),
        ],
        1,
    )
    .u8(0, 0)
    .finish()
});

/// `Lake.instInhabitedPackageEntry.default` (derived): an anonymous, non-inherited entry with the
/// default configuration file, no manifest file and the default source.
pub fn inst_inhabited_package_entry_default() -> Obj {
    PACKAGE_ENTRY_DEFAULT.get().clone()
}

/// `Lake.instInhabitedPackageEntry`: `⟨default⟩`.
pub fn inst_inhabited_package_entry() -> Obj {
    PACKAGE_ENTRY_DEFAULT.get().clone()
}

static MATERIALIZED_DEP_DEFAULT: LeanLazy<Obj> = LeanLazy::new(|| {
    let empty = LString::new("").into_obj();
    // `default : IO.Error` is `.userError "(`Inhabited.default` for `IO.Error`)"`.
    let err = Obj::new_ctor(
        18,
        [LString::new("(`Inhabited.default` for `IO.Error`)").into_obj()],
        0,
    )
    .finish();
    let manifest = Obj::new_ctor(0, [err], 0).finish();
    Obj::new_ctor(
        0,
        [
            empty.clone(),
            empty.clone(),
            empty,
            manifest,
            PACKAGE_ENTRY_DEFAULT.get().clone(),
        ],
        0,
    )
    .finish()
});

/// `Lake.instInhabitedMaterializedDep.default` (derived): empty paths, the default manifest
/// error and the default entry.
pub fn inst_inhabited_materialized_dep_default() -> Obj {
    MATERIALIZED_DEP_DEFAULT.get().clone()
}

/// `Lake.instInhabitedMaterializedDep`: `⟨default⟩`.
pub fn inst_inhabited_materialized_dep() -> Obj {
    MATERIALIZED_DEP_DEFAULT.get().clone()
}

/// `importConfigFileCore.lakeExts`: Lake's persistent extensions (its attributes), the docstring
/// extension and the IR's declaration map, in the source's order.
#[lean_obj::lean_export(
    "_private.Lake.Load.Lean.Elab.0.Lake.importConfigFileCore.lakeExts",
    module = "Lake.Load.Lean.Elab"
)]
pub fn import_config_file_core_lake_exts() -> Obj {
    let name = |cs: &[&str]| {
        cs.iter()
            .fold(Name::anonymous(), |n, c| Name::str(n, LString::new(c)))
            .into_obj()
    };
    let lake = [
        "packageAttr",
        "packageDepAttr",
        "postUpdateAttr",
        // v4.37
        "cacheServiceAttr",
        "scriptAttr",
        "defaultScriptAttr",
        "leanLibAttr",
        "leanExeAttr",
        "externLibAttr",
        "targetAttr",
        "defaultTargetAttr",
        "testDriverAttr",
        "lintDriverAttr",
        "moduleFacetAttr",
        "packageFacetAttr",
        "libraryFacetAttr",
    ];
    let mut s = NAME_SET_EMPTY.get().clone();
    for a in lake {
        s = name_set_insert(s, name(&["Lake", a]));
    }
    s = name_set_insert(s, name(&["Lean", "docStringExt"]));
    name_set_insert(
        s,
        lean_types::names::of(slean_base::code_exts::CodeExt::Functions.name()).into_obj(),
    )
}
