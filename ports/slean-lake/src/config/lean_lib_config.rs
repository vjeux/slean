//! Port of Lake's `Lake.Config.LeanLibConfig` (`src/lake/Lake/Config/LeanLibConfig.lean`): which
//! modules a library holds. The configuration's generated code and instances are the original's.
//! Lake code is not under a heartbeat budget.
//!
//! A `LeanLibConfig` holds `srcDir` (field 1), `roots` (2) and `globs` (3), as the compiled code
//! reads them.

#![forbid(unsafe_code)]

use crate::config::glob::{is_prefix_of, matches};
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::Name;

fn roots(cfg: &Obj) -> &LArray<Obj> {
    LArray::<Obj>::cast_ref(cfg.ctor().expect("a LeanLibConfig is a structure").field(2))
}

fn globs(cfg: &Obj) -> &LArray<Obj> {
    LArray::<Obj>::cast_ref(cfg.ctor().expect("a LeanLibConfig is a structure").field(3))
}

fn any_glob(cfg: &Obj, m: &Name) -> bool {
    globs(cfg).iter().any(|g| matches(m, g))
}

/// `Lake.LeanLibConfig.isLocalModule mod self`: under a root, or matched by a glob.
#[lean_obj::lean_export("Lake.LeanLibConfig.isLocalModule", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn is_local_module(_n: &Name, m: &Name, cfg: &Obj) -> bool {
    roots(cfg)
        .iter()
        .any(|r| is_prefix_of(Name::cast_ref(r), m))
        || any_glob(cfg, m)
}

/// `Lake.LeanLibConfig.isBuildableModule mod self`: matched by a glob, or under a root that a
/// glob matches.
#[lean_obj::lean_export("Lake.LeanLibConfig.isBuildableModule", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn is_buildable_module(_n: &Name, m: &Name, cfg: &Obj) -> bool {
    any_glob(cfg, m)
        || roots(cfg).iter().any(|r| {
            let r = Name::cast_ref(r);
            is_prefix_of(r, m) && any_glob(cfg, r)
        })
}

// ----- The module's closed terms, built in Rust (spec 002 FR16): what `configuration`
// generates for the structure (see `lean_config`).

/// `Lake.LeanLibConfig._fields`: its own fields, then those of its parent `LeanConfig`, then
/// the parent projection `toLeanConfig`.
#[lean_obj::lean_export("Lake.LeanLibConfig._fields", module = "Lake.Config.LeanLibConfig")]
pub fn lean_lib_config_fields() -> lean_obj::Obj {
    use crate::config::lean_config::{LEAN_CONFIG_FIELDS, canonical_fields, config_field_info};
    let own = [
        name!("srcDir"),
        name!("roots"),
        name!("globs"),
        name!("libName"),
        name!("libPrefixOnWindows"),
        name!("needs"),
        name!("extraDepTargets"),
        name!("precompileLibrary"),
        name!("precompileModules"),
        name!("defaultFacets"),
        name!("nativeFacets"),
        name!("allowImportAll"),
    ];
    let mut fields = canonical_fields(&own);
    fields.extend(canonical_fields(&LEAN_CONFIG_FIELDS));
    fields.push(config_field_info(
        name!("toLeanConfig"),
        name!("toLeanConfig"),
        false,
        true,
    ));
    lean_obj::Value::into_obj(lean_obj::LArray::from_vec(fields))
}

/// `Lake.LeanLibConfig.instConfigInfo`: the fields of the structure (of one parameter, the
/// library's name).
#[lean_obj::lean_export(
    "Lake.LeanLibConfig.instConfigInfo",
    module = "Lake.Config.LeanLibConfig"
)]
pub fn lean_lib_config_inst_config_info() -> lean_obj::Obj {
    crate::config::lean_config::config_info(lean_lib_config_fields(), 1)
}

// ----- What `configuration` generates for each field: its `ConfigProj` of get, set, modify and
// default closures (`<field>._proj`; `_proj._redArg` with the library's name erased, which every
// field's projection but `roots` ignores), over the exported closures below (see `lean_config`).

use crate::config::lean_config::config_proj_fn;

config_proj_fn! {
    /// `Lake.LeanLibConfig.srcDir._proj._redArg`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.srcDir._proj._redArg", world, boxed)] src_dir_proj: src_dir_get = "l_Lake_LeanLibConfig_srcDir___proj___redArg___lam__0___boxed", src_dir_set = "l_Lake_LeanLibConfig_srcDir___proj___redArg___lam__1", src_dir_modify = "l_Lake_LeanLibConfig_srcDir___proj___redArg___lam__2", src_dir_default = "l_Lake_LeanLibConfig_srcDir___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanLibConfig.globs._proj._redArg`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.globs._proj._redArg", world, boxed)] globs_proj: globs_get = "l_Lake_LeanLibConfig_globs___proj___redArg___lam__0___boxed", globs_set = "l_Lake_LeanLibConfig_globs___proj___redArg___lam__1", globs_modify = "l_Lake_LeanLibConfig_globs___proj___redArg___lam__2", globs_default = "l_Lake_LeanLibConfig_globs___proj___redArg___lam__3";
}
config_proj_fn! {
    /// `Lake.LeanLibConfig.libName._proj._redArg`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.libName._proj._redArg", world, boxed)] lib_name_proj: lib_name_get = "l_Lake_LeanLibConfig_libName___proj___redArg___lam__0___boxed", lib_name_set = "l_Lake_LeanLibConfig_libName___proj___redArg___lam__1", lib_name_modify = "l_Lake_LeanLibConfig_libName___proj___redArg___lam__2", lib_name_default = "l_Lake_LeanLibConfig_libName___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanLibConfig.libPrefixOnWindows._proj._redArg`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.libPrefixOnWindows._proj._redArg", world, boxed)] lib_prefix_on_windows_proj: lib_prefix_on_windows_get = "l_Lake_LeanLibConfig_libPrefixOnWindows___proj___redArg___lam__0___boxed", lib_prefix_on_windows_set = "l_Lake_LeanLibConfig_libPrefixOnWindows___proj___redArg___lam__1___boxed", lib_prefix_on_windows_modify = "l_Lake_LeanLibConfig_libPrefixOnWindows___proj___redArg___lam__2", lib_prefix_on_windows_default = "l_Lake_LeanLibConfig_libPrefixOnWindows___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanLibConfig.needs._proj._redArg`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.needs._proj._redArg", world, boxed)] needs_proj: needs_get = "l_Lake_LeanLibConfig_needs___proj___redArg___lam__0___boxed", needs_set = "l_Lake_LeanLibConfig_needs___proj___redArg___lam__1", needs_modify = "l_Lake_LeanLibConfig_needs___proj___redArg___lam__2", needs_default = "l_Lake_LeanLibConfig_needs___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanLibConfig.extraDepTargets._proj._redArg`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.extraDepTargets._proj._redArg", world, boxed)] extra_dep_targets_proj: extra_dep_targets_get = "l_Lake_LeanLibConfig_extraDepTargets___proj___redArg___lam__0___boxed", extra_dep_targets_set = "l_Lake_LeanLibConfig_extraDepTargets___proj___redArg___lam__1", extra_dep_targets_modify = "l_Lake_LeanLibConfig_extraDepTargets___proj___redArg___lam__2", extra_dep_targets_default = "l_Lake_LeanLibConfig_extraDepTargets___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanLibConfig.precompileLibrary._proj._redArg` (the flags share
    /// `libPrefixOnWindows`'s default).
    #[lean_obj::lean_export("Lake.LeanLibConfig.precompileLibrary._proj._redArg", world, boxed)] precompile_library_proj: precompile_library_get = "l_Lake_LeanLibConfig_precompileLibrary___proj___redArg___lam__0___boxed", precompile_library_set = "l_Lake_LeanLibConfig_precompileLibrary___proj___redArg___lam__1___boxed", precompile_library_modify = "l_Lake_LeanLibConfig_precompileLibrary___proj___redArg___lam__2", precompile_library_default = "l_Lake_LeanLibConfig_libPrefixOnWindows___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanLibConfig.precompileModules._proj._redArg`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.precompileModules._proj._redArg", world, boxed)] precompile_modules_proj: precompile_modules_get = "l_Lake_LeanLibConfig_precompileModules___proj___redArg___lam__0___boxed", precompile_modules_set = "l_Lake_LeanLibConfig_precompileModules___proj___redArg___lam__1___boxed", precompile_modules_modify = "l_Lake_LeanLibConfig_precompileModules___proj___redArg___lam__2", precompile_modules_default = "l_Lake_LeanLibConfig_libPrefixOnWindows___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanLibConfig.defaultFacets._proj._redArg`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.defaultFacets._proj._redArg", world, boxed)] default_facets_proj: default_facets_get = "l_Lake_LeanLibConfig_defaultFacets___proj___redArg___lam__0___boxed", default_facets_set = "l_Lake_LeanLibConfig_defaultFacets___proj___redArg___lam__1", default_facets_modify = "l_Lake_LeanLibConfig_defaultFacets___proj___redArg___lam__2", default_facets_default = "l_Lake_LeanLibConfig_defaultFacets___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanLibConfig.allowImportAll._proj._redArg`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.allowImportAll._proj._redArg", world, boxed)] allow_import_all_proj: allow_import_all_get = "l_Lake_LeanLibConfig_allowImportAll___proj___redArg___lam__0___boxed", allow_import_all_set = "l_Lake_LeanLibConfig_allowImportAll___proj___redArg___lam__1___boxed", allow_import_all_modify = "l_Lake_LeanLibConfig_allowImportAll___proj___redArg___lam__2", allow_import_all_default = "l_Lake_LeanLibConfig_libPrefixOnWindows___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanLibConfig.toLeanConfig._proj._redArg`: the parent configuration.
    #[lean_obj::lean_export("Lake.LeanLibConfig.toLeanConfig._proj._redArg", world, boxed)] to_lean_config_proj: to_lean_config_get = "l_Lake_LeanLibConfig_toLeanConfig___proj___redArg___lam__0___boxed", to_lean_config_set = "l_Lake_LeanLibConfig_toLeanConfig___proj___redArg___lam__1", to_lean_config_modify = "l_Lake_LeanLibConfig_toLeanConfig___proj___redArg___lam__2", to_lean_config_default = "l_Lake_LeanLibConfig_toLeanConfig___proj___redArg___lam__3___boxed";
}

lean_obj::import! {
    pap fn roots_get_pap() -> lean_obj::closure::Closure = "l_Lake_LeanLibConfig_roots___proj___lam__0___boxed" / 1;
    pap fn roots_set_pap() -> lean_obj::closure::Closure = "l_Lake_LeanLibConfig_roots___proj___lam__1" / 2;
    pap fn roots_modify_pap() -> lean_obj::closure::Closure = "l_Lake_LeanLibConfig_roots___proj___lam__2" / 2;
    pap fn roots_default_pap(name: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lake_LeanLibConfig_roots___proj___lam__3___boxed" / 2;
}

/// `Lake.LeanLibConfig.roots._proj name`: its default, `#[name]`, closes over the library's name.
#[lean_obj::lean_export("Lake.LeanLibConfig.roots._proj")]
pub fn roots_proj(name: Name) -> Obj {
    crate::config::lean_config::config_proj(
        roots_get_pap().into_obj(),
        roots_set_pap().into_obj(),
        roots_modify_pap().into_obj(),
        roots_default_pap(name.into_obj()).into_obj(),
    )
}

/// The `LeanLibConfig` fields' closures: objects `toLeanConfig` 0, `srcDir` 1, `roots` 2,
/// `globs` 3, `libName` 4, `needs` 5, `extraDepTargets` 6, `defaultFacets` 7 (`nativeFacets` 8);
/// bytes `libPrefixOnWindows` 0, `precompileLibrary` 1, `precompileModules` 2,
/// `allowImportAll` 3.
pub mod lean_lib_config_lams {
    use crate::config::lean_config::{obj_field_lams, u8_field_lams};
    use lean_obj::{LArray, LString, Obj, Value};

    obj_field_lams!("LeanLibConfig.toLeanConfig": #[lean_obj::lean_export("Lake.LeanLibConfig.toLeanConfig._proj._redArg._lam_0", boxed)] to_lean_config_get, #[lean_obj::lean_export("Lake.LeanLibConfig.toLeanConfig._proj._redArg._lam_1")] to_lean_config_set, #[lean_obj::lean_export("Lake.LeanLibConfig.toLeanConfig._proj._redArg._lam_2")] to_lean_config_modify = 0);
    obj_field_lams!("LeanLibConfig.srcDir": #[lean_obj::lean_export("Lake.LeanLibConfig.srcDir._proj._redArg._lam_0", boxed)] src_dir_get, #[lean_obj::lean_export("Lake.LeanLibConfig.srcDir._proj._redArg._lam_1")] src_dir_set, #[lean_obj::lean_export("Lake.LeanLibConfig.srcDir._proj._redArg._lam_2")] src_dir_modify = 1);
    obj_field_lams!("LeanLibConfig.roots": #[lean_obj::lean_export("Lake.LeanLibConfig.roots._proj._lam_0", boxed)] roots_get, #[lean_obj::lean_export("Lake.LeanLibConfig.roots._proj._lam_1")] roots_set, #[lean_obj::lean_export("Lake.LeanLibConfig.roots._proj._lam_2")] roots_modify = 2);
    obj_field_lams!("LeanLibConfig.globs": #[lean_obj::lean_export("Lake.LeanLibConfig.globs._proj._redArg._lam_0", boxed)] globs_get, #[lean_obj::lean_export("Lake.LeanLibConfig.globs._proj._redArg._lam_1")] globs_set, #[lean_obj::lean_export("Lake.LeanLibConfig.globs._proj._redArg._lam_2")] globs_modify = 3);
    obj_field_lams!("LeanLibConfig.libName": #[lean_obj::lean_export("Lake.LeanLibConfig.libName._proj._redArg._lam_0", boxed)] lib_name_get, #[lean_obj::lean_export("Lake.LeanLibConfig.libName._proj._redArg._lam_1")] lib_name_set, #[lean_obj::lean_export("Lake.LeanLibConfig.libName._proj._redArg._lam_2")] lib_name_modify = 4);
    obj_field_lams!("LeanLibConfig.needs": #[lean_obj::lean_export("Lake.LeanLibConfig.needs._proj._redArg._lam_0", boxed)] needs_get, #[lean_obj::lean_export("Lake.LeanLibConfig.needs._proj._redArg._lam_1")] needs_set, #[lean_obj::lean_export("Lake.LeanLibConfig.needs._proj._redArg._lam_2")] needs_modify = 5);
    obj_field_lams!("LeanLibConfig.extraDepTargets": #[lean_obj::lean_export("Lake.LeanLibConfig.extraDepTargets._proj._redArg._lam_0", boxed)] extra_dep_targets_get, #[lean_obj::lean_export("Lake.LeanLibConfig.extraDepTargets._proj._redArg._lam_1")] extra_dep_targets_set, #[lean_obj::lean_export("Lake.LeanLibConfig.extraDepTargets._proj._redArg._lam_2")] extra_dep_targets_modify = 6);
    obj_field_lams!("LeanLibConfig.defaultFacets": #[lean_obj::lean_export("Lake.LeanLibConfig.defaultFacets._proj._redArg._lam_0", boxed)] default_facets_get, #[lean_obj::lean_export("Lake.LeanLibConfig.defaultFacets._proj._redArg._lam_1")] default_facets_set, #[lean_obj::lean_export("Lake.LeanLibConfig.defaultFacets._proj._redArg._lam_2")] default_facets_modify = 7);
    u8_field_lams!("LeanLibConfig.libPrefixOnWindows": #[lean_obj::lean_export("Lake.LeanLibConfig.libPrefixOnWindows._proj._redArg._lam_0", boxed)] lib_prefix_on_windows_get, #[lean_obj::lean_export("Lake.LeanLibConfig.libPrefixOnWindows._proj._redArg._lam_1", boxed)] lib_prefix_on_windows_set, #[lean_obj::lean_export("Lake.LeanLibConfig.libPrefixOnWindows._proj._redArg._lam_2")] lib_prefix_on_windows_modify = 0);
    u8_field_lams!("LeanLibConfig.precompileLibrary": #[lean_obj::lean_export("Lake.LeanLibConfig.precompileLibrary._proj._redArg._lam_0", boxed)] precompile_library_get, #[lean_obj::lean_export("Lake.LeanLibConfig.precompileLibrary._proj._redArg._lam_1", boxed)] precompile_library_set, #[lean_obj::lean_export("Lake.LeanLibConfig.precompileLibrary._proj._redArg._lam_2")] precompile_library_modify = 1);
    u8_field_lams!("LeanLibConfig.precompileModules": #[lean_obj::lean_export("Lake.LeanLibConfig.precompileModules._proj._redArg._lam_0", boxed)] precompile_modules_get, #[lean_obj::lean_export("Lake.LeanLibConfig.precompileModules._proj._redArg._lam_1", boxed)] precompile_modules_set, #[lean_obj::lean_export("Lake.LeanLibConfig.precompileModules._proj._redArg._lam_2")] precompile_modules_modify = 2);
    u8_field_lams!("LeanLibConfig.allowImportAll": #[lean_obj::lean_export("Lake.LeanLibConfig.allowImportAll._proj._redArg._lam_0", boxed)] allow_import_all_get, #[lean_obj::lean_export("Lake.LeanLibConfig.allowImportAll._proj._redArg._lam_1", boxed)] allow_import_all_set, #[lean_obj::lean_export("Lake.LeanLibConfig.allowImportAll._proj._redArg._lam_2")] allow_import_all_modify = 3);

    /// `LeanLibConfig.toLeanConfig`'s default: the default `LeanConfig`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.toLeanConfig._proj._redArg._lam_3", boxed)]
    pub fn to_lean_config_default(_cfg: &Obj) -> Obj {
        crate::config::lean_config::inst_inhabited_lean_config()
    }

    /// `LeanLibConfig.srcDir`'s default (`"."`).
    #[lean_obj::lean_export("Lake.LeanLibConfig.srcDir._proj._redArg._lam_3", boxed)]
    pub fn src_dir_default(_cfg: &Obj) -> Obj {
        LString::new(".").into_obj()
    }

    /// `LeanLibConfig.roots`'s default (`#[name]`, the library's name).
    #[lean_obj::lean_export("Lake.LeanLibConfig.roots._proj._lam_3", boxed)]
    pub fn roots_default(name: Obj, _cfg: &Obj) -> Obj {
        LArray::from_vec(vec![name]).into_obj()
    }

    /// `LeanLibConfig.globs`'s default (`roots.map Glob.one`; `Glob.one` is constructor 0).
    #[lean_obj::lean_export("Lake.LeanLibConfig.globs._proj._redArg._lam_3")]
    pub fn globs_default(cfg: Obj) -> Obj {
        let roots = cfg
            .ctor()
            .expect("a LeanLibConfig is a structure")
            .field(2)
            .clone();
        let globs: Vec<Obj> = LArray::<Obj>::cast_ref(&roots)
            .iter()
            .map(|r| Obj::new_ctor(0, [r.clone()], 0).finish())
            .collect();
        LArray::from_vec(globs).into_obj()
    }

    /// `LeanLibConfig.libName`'s default in the projection (`""`: the name-dependent default is
    /// the structure instance's).
    #[lean_obj::lean_export("Lake.LeanLibConfig.libName._proj._redArg._lam_3", boxed)]
    pub fn lib_name_default(_cfg: &Obj) -> Obj {
        LString::new("").into_obj()
    }

    /// `LeanLibConfig.libPrefixOnWindows`'s default (`false`; also the other flags').
    #[lean_obj::lean_export("Lake.LeanLibConfig.libPrefixOnWindows._proj._redArg._lam_3", boxed)]
    pub fn lib_prefix_on_windows_default(_cfg: &Obj) -> u8 {
        0
    }

    /// `LeanLibConfig.needs`'s default (`#[]`).
    #[lean_obj::lean_export("Lake.LeanLibConfig.needs._proj._redArg._lam_3", boxed)]
    pub fn needs_default(_cfg: &Obj) -> Obj {
        LArray::<Obj>::new().into_obj()
    }

    /// `LeanLibConfig.extraDepTargets`'s default (`#[]`).
    #[lean_obj::lean_export("Lake.LeanLibConfig.extraDepTargets._proj._redArg._lam_3", boxed)]
    pub fn extra_dep_targets_default(_cfg: &Obj) -> Obj {
        LArray::<Obj>::new().into_obj()
    }

    /// `LeanLibConfig.defaultFacets`'s default (`#[LeanLib.leanArtsFacet]`).
    #[lean_obj::lean_export("Lake.LeanLibConfig.defaultFacets._proj._redArg._lam_3", boxed)]
    pub fn default_facets_default(_cfg: &Obj) -> Obj {
        LArray::from_vec(vec![crate::build::facet_names::lean_lib_lean_arts_facet()]).into_obj()
    }
}

/// Each field's `instConfigField` (and `toLeanConfig.instConfigParent`), of the library's name:
/// the projection's `ConfigProj`, the closed term the compiled instance returns (`roots`'s
/// default closes over the name, so its instance builds it).
macro_rules! lib_inst_config_field {
    ($($(#[$doc:meta])* $f:ident = $proj:ident;)*) => {
        $(
            $(#[$doc])*
            pub fn $f(_name: &Name) -> Obj {
                $proj()
            }
        )*
    };
}

lib_inst_config_field! {
    /// `Lake.LeanLibConfig.allowImportAll.instConfigField`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.allowImportAll.instConfigField", boxed, red_arg(void), red_arg_boxed)] allow_import_all_inst_config_field = allow_import_all_proj;
    /// `Lake.LeanLibConfig.defaultFacets.instConfigField`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.defaultFacets.instConfigField", boxed, red_arg(void), red_arg_boxed)] default_facets_inst_config_field = default_facets_proj;
    /// `Lake.LeanLibConfig.extraDepTargets.instConfigField`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.extraDepTargets.instConfigField", boxed, red_arg(void), red_arg_boxed)] extra_dep_targets_inst_config_field = extra_dep_targets_proj;
    /// `Lake.LeanLibConfig.globs.instConfigField`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.globs.instConfigField", boxed, red_arg(void), red_arg_boxed)] globs_inst_config_field = globs_proj;
    /// `Lake.LeanLibConfig.libName.instConfigField`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.libName.instConfigField", boxed, red_arg(void), red_arg_boxed)] lib_name_inst_config_field = lib_name_proj;
    /// `Lake.LeanLibConfig.libPrefixOnWindows.instConfigField`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.libPrefixOnWindows.instConfigField", boxed, red_arg(void), red_arg_boxed)] lib_prefix_on_windows_inst_config_field = lib_prefix_on_windows_proj;
    /// `Lake.LeanLibConfig.needs.instConfigField`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.needs.instConfigField", boxed, red_arg(void), red_arg_boxed)] needs_inst_config_field = needs_proj;
    /// `Lake.LeanLibConfig.precompileLibrary.instConfigField`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.precompileLibrary.instConfigField", boxed, red_arg(void), red_arg_boxed)] precompile_library_inst_config_field = precompile_library_proj;
    /// `Lake.LeanLibConfig.precompileModules.instConfigField`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.precompileModules.instConfigField", boxed, red_arg(void), red_arg_boxed)] precompile_modules_inst_config_field = precompile_modules_proj;
    /// `Lake.LeanLibConfig.srcDir.instConfigField`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.srcDir.instConfigField", boxed, red_arg(void), red_arg_boxed)] src_dir_inst_config_field = src_dir_proj;
    /// `Lake.LeanLibConfig.toLeanConfig.instConfigParent`.
    #[lean_obj::lean_export("Lake.LeanLibConfig.toLeanConfig.instConfigParent", boxed, red_arg(void), red_arg_boxed)] to_lean_config_inst_config_parent = to_lean_config_proj;
}

/// `Lake.LeanLibConfig.roots.instConfigField name`: [`roots_proj`].
#[lean_obj::lean_export("Lake.LeanLibConfig.roots.instConfigField")]
pub fn roots_inst_config_field(name: Name) -> Obj {
    roots_proj(name)
}

/// `Lake.LeanLibConfig.instEmptyCollection name` (`{}`): every field's default, the library's
/// `roots` `#[name]` and `globs` `#[.one name]`. The compiled code builds
/// `instInhabitedLeanLibConfig.default name`'s value: the parent `LeanConfig`'s `{}` is
/// `LeanConfig`'s `Inhabited` default, and the other fields' values are equal.
#[lean_obj::lean_export("Lake.LeanLibConfig.instEmptyCollection")]
pub fn inst_empty_collection(name: Name) -> lean_types::init::core::EmptyCollection<Obj> {
    lean_types::init::core::EmptyCollection::from_obj(
        crate::config::lean_lib_config::derived::lake_inst_inhabited_lean_lib_config_default(name),
    )
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "lean_lib_config/derived.rs"]
pub mod derived;
