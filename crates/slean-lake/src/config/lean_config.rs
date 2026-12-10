//! Port of Lake's `Lake.Config.LeanConfig` (`src/lake/Lake/Config/LeanConfig.lean`): the backend and
//! build type enumerations and the build type's options. The `LeanConfig` configuration's generated
//! code and the derived instances are the original's. Lake code is not under a heartbeat budget.
//!
//! `Backend`: 0 `c`, 1 `llvm`, 2 `default`; `BuildType`: 0 `debug`, 1 `relWithDebInfo`,
//! 2 `minSizeRel`, 3 `release`.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;

fn some_enum(v: Option<u8>) -> LOption<Obj> {
    LOption::from_option(v.map(|v| Obj::boxed(usize::from(v))))
}

/// `Lake.Backend.ofString?`.
pub fn backend_of_string_q(s: &LString) -> LOption<Obj> {
    some_enum(match s.as_str() {
        "c" => Some(0),
        "llvm" => Some(1),
        "default" => Some(2),
        _ => None,
    })
}

/// `Lake.Backend.toString`.
pub fn backend_to_string(b: u8) -> LString {
    LString::new(["c", "llvm", "default"][usize::from(b.min(2))])
}

/// `Lake.Backend.orPreferLeft a b`: `b` when `a` is `default`, else `a`.
pub fn or_prefer_left(a: u8, b: u8) -> u8 {
    if a == 2 { b } else { a }
}

/// `Lake.BuildType.leancArgs`.
pub fn leanc_args(t: u8) -> LArray<LString> {
    let args: &[&str] = match t {
        0 => &["-O0", "-g"],
        1 => &["-O3", "-g", "-DNDEBUG"],
        2 => &["-Os", "-DNDEBUG"],
        _ => &["-O3", "-DNDEBUG"],
    };
    LArray::from_vec(args.iter().map(|a| LString::new(a)).collect())
}

/// `String.decapitalize`: the first character ASCII-lowercased.
fn decapitalize(s: &str) -> String {
    let mut cs = s.chars();
    match cs.next() {
        Some(c) => c.to_ascii_lowercase().to_string() + cs.as_str(),
        None => String::new(),
    }
}

/// `Lake.BuildType.ofString?`: the decapitalized name.
pub fn build_type_of_string_q(s: LString) -> LOption<Obj> {
    some_enum(match decapitalize(s.as_str()).as_str() {
        "debug" => Some(0),
        "relWithDebInfo" => Some(1),
        "minSizeRel" => Some(2),
        "release" => Some(3),
        _ => None,
    })
}

/// `Lake.BuildType.toString`.
pub fn build_type_to_string(t: u8) -> LString {
    LString::new(["debug", "relWithDebInfo", "minSizeRel", "release"][usize::from(t.min(3))])
}

/// `Lake.BuildType.leanArgs`: none.
pub fn lean_args(_t: u8) -> LArray<LString> {
    LArray::new()
}

/// `Lake.BuildType.leanArgs._redArg`: none, whatever the build type.
pub fn lean_args_red_arg() -> LArray<LString> {
    LArray::new()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn build_types_read_their_decapitalized_names() {
        assert_eq!(decapitalize("Release"), "release");
        assert_eq!(decapitalize("RelWithDebInfo"), "relWithDebInfo");
        assert_eq!(decapitalize(""), "");
        assert_eq!((or_prefer_left(2, 1), or_prefer_left(0, 1)), (1, 0));
    }
}

/// `Lake.BuildType.leanOptions t`: `debugAssertions := true` for `debug`, else none (a
/// `LeanOptions` is its `NameMap LeanOptionValue`).
pub fn build_type_lean_options(t: u8) -> Obj {
    use lean_containers::TreeMapExt;
    use lean_types::init::prelude::{Name, NameApi};
    type NameMap = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Obj>;
    let m = NameMap::empty();
    if t != 0 {
        return m.into_obj();
    }
    // `LeanOptionValue.ofBool true`: constructor 1 with the byte.
    let v = Obj::new_ctor(1, [], 1).u8(0, 1).finish();
    let k = Name::str(Name::anonymous(), LString::new("debugAssertions"));
    m.insert(lean_containers::name::quick_cmp, k, v).into_obj()
}

// ----- The module's closed terms, built in Rust (spec 002 FR16): the instances (closures over
// the methods' exported symbols), the default configuration, and what `configuration` generates
// for each field (its `ConfigProj` of get, set, modify and default closures) and for the
// structure (`_fields`, `ConfigInfo`).

/// `ConfigProj.mk get set modify mkDefault`.
pub fn config_proj(get: Obj, set: Obj, modify: Obj, mk_default: Obj) -> Obj {
    Obj::new_ctor(0, [get, set, modify, mk_default], 0).finish()
}

/// `ConfigFieldInfo.mk name realName canonical parent`.
pub fn config_field_info(name: &str, real_name: &str, canonical: bool, parent: bool) -> Obj {
    let n = |s: &str| crate::util::insts::dotted(s).into_obj();
    Obj::new_ctor(0, [n(name), n(real_name)], 2)
        .u8(0, canonical as u8)
        .u8(1, parent as u8)
        .finish()
}

/// The canonical fields (each its own real name, not a parent), in order.
pub fn canonical_fields(names: &[&str]) -> Vec<Obj> {
    names
        .iter()
        .map(|n| config_field_info(n, n, true, false))
        .collect()
}

/// `{ fields, arity }` of `ConfigInfo`: the field map indexes the fields by name (a later field
/// of the same name wins, as `fields.foldl (·.insert ·.name ·) ∅` does).
pub fn config_info(fields: Obj, arity: u64) -> Obj {
    let mut map = Obj::boxed(1);
    for f in lean_obj::LArray::<Obj>::cast_ref(&fields).iter() {
        let name = lean_types::init::prelude::Name::cast_ref(
            f.ctor().expect("a ConfigFieldInfo").field(0),
        )
        .clone();
        map = lean_calls::lean::data::name_map::basic::name_map_insert(map, name, f.clone())
            .into_obj();
    }
    Obj::new_ctor(
        0,
        [fields, map, lean_obj::Nat::from_u64(arity).into_obj()],
        0,
    )
    .finish()
}

/// A field's `ConfigProj` (`Lake.<Config>.<field>._proj`, also its `instConfigField`) over the
/// four closures `configuration` generates for it.
macro_rules! config_proj_fn {
    ($(#[$doc:meta])* $f:ident: $g:ident = $gs:tt, $s:ident = $ss:tt, $m:ident = $ms:tt, $d:ident = $ds:tt;) => {
        lean_obj::import! {
            pap fn $g() -> lean_obj::closure::Closure = $gs / 1;
            pap fn $s() -> lean_obj::closure::Closure = $ss / 2;
            pap fn $m() -> lean_obj::closure::Closure = $ms / 2;
            pap fn $d() -> lean_obj::closure::Closure = $ds / 1;
        }
        $(#[$doc])*
        pub fn $f() -> Obj {
            crate::config::lean_config::config_proj(
                lean_obj::Value::into_obj($g()),
                lean_obj::Value::into_obj($s()),
                lean_obj::Value::into_obj($m()),
                lean_obj::Value::into_obj($d()),
            )
        }
    };
}
pub(crate) use config_proj_fn;

config_proj_fn! {
    /// `Lake.LeanConfig.buildType._proj`.
    build_type_proj: build_type_get = "l_Lake_LeanConfig_buildType___proj___lam__0___boxed", build_type_set = "l_Lake_LeanConfig_buildType___proj___lam__1___boxed", build_type_modify = "l_Lake_LeanConfig_buildType___proj___lam__2", build_type_default = "l_Lake_LeanConfig_buildType___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanConfig.leanOptions._proj`.
    lean_options_proj: lean_options_get = "l_Lake_LeanConfig_leanOptions___proj___lam__0___boxed", lean_options_set = "l_Lake_LeanConfig_leanOptions___proj___lam__1", lean_options_modify = "l_Lake_LeanConfig_leanOptions___proj___lam__2", lean_options_default = "l_Lake_LeanConfig_leanOptions___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanConfig.moreLeanArgs._proj`.
    more_lean_args_proj: more_lean_args_get = "l_Lake_LeanConfig_moreLeanArgs___proj___lam__0___boxed", more_lean_args_set = "l_Lake_LeanConfig_moreLeanArgs___proj___lam__1", more_lean_args_modify = "l_Lake_LeanConfig_moreLeanArgs___proj___lam__2", more_lean_args_default = "l_Lake_LeanConfig_moreLeanArgs___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanConfig.weakLeanArgs._proj`.
    weak_lean_args_proj: weak_lean_args_get = "l_Lake_LeanConfig_weakLeanArgs___proj___lam__0___boxed", weak_lean_args_set = "l_Lake_LeanConfig_weakLeanArgs___proj___lam__1", weak_lean_args_modify = "l_Lake_LeanConfig_weakLeanArgs___proj___lam__2", weak_lean_args_default = "l_Lake_LeanConfig_moreLeanArgs___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanConfig.moreLeancArgs._proj`.
    more_leanc_args_proj: more_leanc_args_get = "l_Lake_LeanConfig_moreLeancArgs___proj___lam__0___boxed", more_leanc_args_set = "l_Lake_LeanConfig_moreLeancArgs___proj___lam__1", more_leanc_args_modify = "l_Lake_LeanConfig_moreLeancArgs___proj___lam__2", more_leanc_args_default = "l_Lake_LeanConfig_moreLeanArgs___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanConfig.moreServerOptions._proj`.
    more_server_options_proj: more_server_options_get = "l_Lake_LeanConfig_moreServerOptions___proj___lam__0___boxed", more_server_options_set = "l_Lake_LeanConfig_moreServerOptions___proj___lam__1", more_server_options_modify = "l_Lake_LeanConfig_moreServerOptions___proj___lam__2", more_server_options_default = "l_Lake_LeanConfig_leanOptions___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanConfig.weakLeancArgs._proj`.
    weak_leanc_args_proj: weak_leanc_args_get = "l_Lake_LeanConfig_weakLeancArgs___proj___lam__0___boxed", weak_leanc_args_set = "l_Lake_LeanConfig_weakLeancArgs___proj___lam__1", weak_leanc_args_modify = "l_Lake_LeanConfig_weakLeancArgs___proj___lam__2", weak_leanc_args_default = "l_Lake_LeanConfig_moreLeanArgs___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanConfig.moreLinkObjs._proj`.
    more_link_objs_proj: more_link_objs_get = "l_Lake_LeanConfig_moreLinkObjs___proj___lam__0___boxed", more_link_objs_set = "l_Lake_LeanConfig_moreLinkObjs___proj___lam__1", more_link_objs_modify = "l_Lake_LeanConfig_moreLinkObjs___proj___lam__2", more_link_objs_default = "l_Lake_LeanConfig_moreLinkObjs___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanConfig.moreLinkLibs._proj`.
    more_link_libs_proj: more_link_libs_get = "l_Lake_LeanConfig_moreLinkLibs___proj___lam__0___boxed", more_link_libs_set = "l_Lake_LeanConfig_moreLinkLibs___proj___lam__1", more_link_libs_modify = "l_Lake_LeanConfig_moreLinkLibs___proj___lam__2", more_link_libs_default = "l_Lake_LeanConfig_moreLinkObjs___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanConfig.moreLinkArgs._proj`.
    more_link_args_proj: more_link_args_get = "l_Lake_LeanConfig_moreLinkArgs___proj___lam__0___boxed", more_link_args_set = "l_Lake_LeanConfig_moreLinkArgs___proj___lam__1", more_link_args_modify = "l_Lake_LeanConfig_moreLinkArgs___proj___lam__2", more_link_args_default = "l_Lake_LeanConfig_moreLeanArgs___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanConfig.weakLinkArgs._proj`.
    weak_link_args_proj: weak_link_args_get = "l_Lake_LeanConfig_weakLinkArgs___proj___lam__0___boxed", weak_link_args_set = "l_Lake_LeanConfig_weakLinkArgs___proj___lam__1", weak_link_args_modify = "l_Lake_LeanConfig_weakLinkArgs___proj___lam__2", weak_link_args_default = "l_Lake_LeanConfig_moreLeanArgs___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanConfig.backend._proj`.
    backend_proj: backend_get = "l_Lake_LeanConfig_backend___proj___lam__0___boxed", backend_set = "l_Lake_LeanConfig_backend___proj___lam__1___boxed", backend_modify = "l_Lake_LeanConfig_backend___proj___lam__2", backend_default = "l_Lake_LeanConfig_backend___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanConfig.platformIndependent._proj`.
    platform_independent_proj: platform_independent_get = "l_Lake_LeanConfig_platformIndependent___proj___lam__0___boxed", platform_independent_set = "l_Lake_LeanConfig_platformIndependent___proj___lam__1", platform_independent_modify = "l_Lake_LeanConfig_platformIndependent___proj___lam__2", platform_independent_default = "l_Lake_LeanConfig_platformIndependent___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanConfig.precompileImports._proj`.
    precompile_imports_proj: precompile_imports_get = "l_Lake_LeanConfig_precompileImports___proj___lam__0___boxed", precompile_imports_set = "l_Lake_LeanConfig_precompileImports___proj___lam__1___boxed", precompile_imports_modify = "l_Lake_LeanConfig_precompileImports___proj___lam__2", precompile_imports_default = "l_Lake_LeanConfig_precompileImports___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanConfig.dynlibs._proj`.
    dynlibs_proj: dynlibs_get = "l_Lake_LeanConfig_dynlibs___proj___lam__0___boxed", dynlibs_set = "l_Lake_LeanConfig_dynlibs___proj___lam__1", dynlibs_modify = "l_Lake_LeanConfig_dynlibs___proj___lam__2", dynlibs_default = "l_Lake_LeanConfig_moreLinkObjs___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanConfig.plugins._proj`.
    plugins_proj: plugins_get = "l_Lake_LeanConfig_plugins___proj___lam__0___boxed", plugins_set = "l_Lake_LeanConfig_plugins___proj___lam__1", plugins_modify = "l_Lake_LeanConfig_plugins___proj___lam__2", plugins_default = "l_Lake_LeanConfig_moreLinkObjs___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanConfig.requiresModuleSystem._proj`.
    requires_module_system_proj: requires_module_system_get = "l_Lake_LeanConfig_requiresModuleSystem___proj___lam__0___boxed", requires_module_system_set = "l_Lake_LeanConfig_requiresModuleSystem___proj___lam__1___boxed", requires_module_system_modify = "l_Lake_LeanConfig_requiresModuleSystem___proj___lam__2", requires_module_system_default = "l_Lake_LeanConfig_precompileImports___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LeanConfig.allowNonModules._proj`.
    allow_non_modules_proj: allow_non_modules_get = "l_Lake_LeanConfig_allowNonModules___proj___lam__0___boxed", allow_non_modules_set = "l_Lake_LeanConfig_allowNonModules___proj___lam__1___boxed", allow_non_modules_modify = "l_Lake_LeanConfig_allowNonModules___proj___lam__2", allow_non_modules_default = "l_Lake_LeanConfig_precompileImports___proj___lam__3___boxed";
}

/// The fields of `LeanConfig`, in declaration order.
pub const LEAN_CONFIG_FIELDS: [&str; 18] = [
    "buildType",
    "leanOptions",
    "moreLeanArgs",
    "weakLeanArgs",
    "moreLeancArgs",
    "moreServerOptions",
    "weakLeancArgs",
    "moreLinkObjs",
    "moreLinkLibs",
    "moreLinkArgs",
    "weakLinkArgs",
    "backend",
    "platformIndependent",
    "precompileImports",
    "dynlibs",
    "plugins",
    "requiresModuleSystem",
    "allowNonModules",
];

/// `Lake.LeanConfig._fields` and `Lake.LeanConfig.instConfigFields`.
pub fn lean_config_fields() -> Obj {
    lean_obj::LArray::from_vec(canonical_fields(&LEAN_CONFIG_FIELDS)).into_obj()
}

/// `Lake.LeanConfig.instConfigInfo`: the fields of the structure (of no parameters).
pub fn lean_config_inst_config_info() -> Obj {
    config_info(lean_config_fields(), 0)
}

lean_obj::import! {
    pap fn build_type_max_pap() -> lean_obj::closure::Closure = "l_Lake_BuildType_instMax___lam__0___boxed" / 2;
    pap fn build_type_min_pap() -> lean_obj::closure::Closure = "l_Lake_BuildType_instMin___lam__0___boxed" / 2;
    pap fn build_type_to_string_pap() -> lean_obj::closure::Closure = "l_Lake_BuildType_toString___boxed" / 1;
    pap fn ord_build_type_pap() -> lean_obj::closure::Closure = "l_Lake_instOrdBuildType_ord___boxed" / 2;
    pap fn repr_backend_pap() -> lean_obj::closure::Closure = "l_Lake_instReprBackend_repr___boxed" / 2;
    pap fn repr_build_type_pap() -> lean_obj::closure::Closure = "l_Lake_instReprBuildType_repr___boxed" / 2;
    pap fn repr_lean_config_pap() -> lean_obj::closure::Closure = "l_Lake_instReprLeanConfig_repr___boxed" / 2;
}

/// `Lake.BuildType.instMax`: `maxOfLe`.
pub fn build_type_inst_max() -> Obj {
    build_type_max_pap().into_obj()
}

/// `Lake.BuildType.instMin`: `minOfLe`.
pub fn build_type_inst_min() -> Obj {
    build_type_min_pap().into_obj()
}

/// `Lake.BuildType.instToString`: `⟨BuildType.toString⟩`.
pub fn build_type_inst_to_string() -> Obj {
    build_type_to_string_pap().into_obj()
}

/// `Lake.instOrdBuildType` (derived).
pub fn inst_ord_build_type() -> Obj {
    ord_build_type_pap().into_obj()
}

/// `Lake.instReprBackend` (derived).
pub fn inst_repr_backend() -> Obj {
    repr_backend_pap().into_obj()
}

/// `Lake.instReprBuildType` (derived).
pub fn inst_repr_build_type() -> Obj {
    repr_build_type_pap().into_obj()
}

/// `Lake.instReprLeanConfig` (derived).
pub fn inst_repr_lean_config() -> Obj {
    repr_lean_config_pap().into_obj()
}

/// `Lake.BuildType.instLE` and `Lake.BuildType.instLT`: nothing at run time.
pub fn inst_le() -> Obj {
    crate::util::insts::prop_only()
}

/// `Lake.instInhabitedLeanConfig.default`, `Lake.instInhabitedLeanConfig` and
/// `Lake.LeanConfig.instEmptyCollection`: the configuration of default values (empty arrays,
/// `platformIndependent := none`, `buildType := .release`, `backend := .default`, the flags
/// false).
pub fn inst_inhabited_lean_config() -> Obj {
    let arr = || lean_obj::LArray::<Obj>::new().into_obj();
    let fields = [
        arr(),
        arr(),
        arr(),
        arr(),
        arr(),
        arr(),
        arr(),
        arr(),
        arr(),
        arr(),
        Obj::boxed(0),
        arr(),
        arr(),
    ];
    // `buildType` (`release` = 3), `backend` (`default` = 2), `precompileImports`,
    // `requiresModuleSystem`, `allowNonModules`
    Obj::new_ctor(0, fields, 5)
        .u8(0, 3)
        .u8(1, 2)
        .u8(2, 0)
        .u8(3, 0)
        .u8(4, 0)
        .finish()
}
