//! Port of Lake's `Lake.Config.LeanLib` (`src/lake/Lake/Config/LeanLib.lean`): a library's name
//! for linking and whether it is a plugin. The rest (paths, facets, options) is the original's or
//! inlined at its uses. Lake code is not under a heartbeat budget.
//!
//! A `LeanLib` holds its package (field 0), name (1) and `LeanLibConfig` (2: `roots` 2,
//! `libName` 4, and the `libPrefixOnWindows` byte); a `PackageConfig` holds the `bootstrap`
//! (byte 0) and `libPrefixOnWindows` (byte 4) flags after its objects; a `Package` its
//! `origName` (field 3).

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::Name;
use lean_types::names;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn byte(o: &Obj, off: usize) -> bool {
    o.ctor().expect("a structure").u8(off) != 0
}

/// `Package.id?`: nothing for a bootstrap package, else its original name unescaped.
pub(crate) fn pkg_id(pkg: &Obj) -> LOption<LString> {
    if byte(field(pkg, 6), 0) {
        LOption::none()
    } else {
        let orig = Name::cast_ref(field(pkg, 3)).clone();
        LOption::some(LString::new(&names::unquoted(&orig)))
    }
}

fn stem(name: &Name, pkg: &Obj) -> LString {
    slean_lean::compiler_ir::compiler::name_mangling::mk_module_initialization_stem(
        name.clone(),
        &pkg_id(pkg),
    )
}

fn lib_name_of(lib: &Obj) -> LString {
    let (pkg, cfg) = (field(lib, 0), field(lib, 2));
    let configured = LString::cast_ref(field(cfg, 4));
    let name = if configured.as_str().is_empty() {
        stem(Name::cast_ref(field(lib, 1)), pkg)
    } else {
        configured.clone()
    };
    // `libPrefixOnWindows && System.Platform.isWindows`.
    if cfg!(windows) && (byte(cfg, 0) || byte(field(pkg, 6), 4)) {
        LString::new(&format!("lib{}", name.as_str()))
    } else {
        name
    }
}

/// `Lake.LeanLib.libName`: the configured name, else the root's initialization stem.
#[lean_obj::lean_export("Lake.LeanLib.libName")]
pub fn lib_name(lib: Obj) -> LString {
    lib_name_of(&lib)
}

/// `Lake.LeanLib.isPlugin`: one root whose initialization stem is the library's name.
#[lean_obj::lean_export("Lake.LeanLib.isPlugin", boxed)]
pub fn is_plugin(lib: Obj) -> bool {
    let lib = &lib;
    let roots = LArray::<Obj>::cast_ref(field(field(lib, 2), 2));
    match roots.iter().collect::<Vec<_>>().as_slice() {
        [root] => {
            lib_name_of(lib).as_bytes() == stem(Name::cast_ref(root), field(lib, 0)).as_bytes()
        }
        _ => false,
    }
}

// ----- The library's configuration, combined with its package's.
//
// A `LeanLib` (a `ConfigTarget`) holds its package (0), name (1) and `LeanLibConfig` (2); the
// config holds `toLeanConfig` (0), `srcDir` (1), `roots` (2), `globs` (3), `libName` (4),
// `needs` (5), `extraDepTargets` (6), `defaultFacets` (7) and `nativeFacets` (8, a function of
// `shouldExport`), then the bytes `libPrefixOnWindows`, `precompileLibrary`,
// `precompileModules` and `allowImportAll`. Its `LeanConfig` is laid out as the package's (see
// config::package).

use crate::config::package as pkg_cfg;
use lean_obj::closure::Closure;
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::lean::util::lean_options::LeanOptions;

lean_obj::import! {
    /// `Lake.BuildType.leanOptions`
    fn build_type_lean_options(t0: u8) -> LeanOptions = "l_Lake_BuildType_leanOptions";
    /// `Lean.LeanOptions.ofArray`
    fn options_of_array(opts0: &LArray<Obj>) -> LeanOptions = "l_Lean_LeanOptions_ofArray";
    /// `Lean.LeanOptions.append`
    fn options_append(a0: LeanOptions, b1: LeanOptions) -> LeanOptions = "l_Lean_LeanOptions_append";
    /// `Lean.LeanOptions.appendArray`
    fn options_append_array(a0: LeanOptions, b1: &LArray<Obj>) -> LeanOptions = "l_Lean_LeanOptions_appendArray";
}

fn lib_pkg(lib: &Obj) -> &Obj {
    field(lib, 0)
}

/// `Lake.LeanLib.pkg`.
pub(crate) fn lib_package(lib: &Obj) -> Obj {
    lib_pkg(lib).clone()
}

/// spec 015 FR21: whether the library or its package links native code into its shared libraries:
/// a `moreLinkObjs`, `moreLinkLibs` or `moreLinkArgs` of its `LeanConfig` (6, 7, 8) or of its
/// package's.
pub(crate) fn links_native_code(lib: &Obj) -> bool {
    let pkg_lean = field(field(lib_pkg(lib), 6), 1);
    [lib_lean_cfg(lib), pkg_lean]
        .into_iter()
        .any(|cfg| (6..=8).any(|i| !LArray::<Obj>::cast_ref(field(cfg, i)).is_empty()))
}

/// Whether stock Lake makes the objects in the shared library of `lib` of its modules' C, as of anybody's: `nativeFacets` is Lake's own, it's not
/// for LLVM, and the package doesn't build Lean.
pub(crate) fn links_modules_c(lib: &Obj) -> bool {
    let facets = native_facets(lib.clone(), true);
    let is_lakes = |f: &Obj| {
        let own = crate::build::infos::MODULE_O_EXPORT.get();
        lean_types::externs::init::prelude::name_beq(Name::cast_ref(f), own)
    };
    let of_c = facets.len() == 1 && facets.iter().all(is_lakes) && backend(lib) != 1;
    of_c && !pkg_cfg::bootstrap(lib_pkg(lib))
}

fn lib_cfg(lib: &Obj) -> &Obj {
    field(lib, 2)
}

fn lib_lean_cfg(lib: &Obj) -> &Obj {
    field(lib_cfg(lib), 0)
}

fn lib_byte(lib: &Obj, i: usize) -> bool {
    lib_cfg(lib).ctor().expect("a LeanLibConfig").u8(i) != 0
}

fn lean_byte_of(lean_cfg: &Obj, i: usize) -> u8 {
    lean_cfg.ctor().expect("a LeanConfig").u8(i)
}

fn concat<T: Value + Clone>(a: &LArray<T>, b: &LArray<T>) -> LArray<T> {
    LArray::from_vec(a.iter().cloned().chain(b.iter().cloned()).collect())
}

fn arr<T: Value>(o: &Obj) -> &LArray<T> {
    LArray::cast_ref(o)
}

/// `Lake.LeanLib.config`.
#[lean_obj::lean_export("Lake.LeanLib.config", boxed)]
pub fn config(lib: &Obj) -> Obj {
    lib_cfg(lib).clone()
}

/// `Lake.LeanLib.srcDir`: the configured source directory in the package's.
#[lean_obj::lean_export("Lake.LeanLib.srcDir")]
pub fn src_dir(lib: Obj) -> FilePath {
    let sub = crate::config::module::normalize(FilePath::cast_ref(field(lib_cfg(&lib), 1)).clone());
    let base = pkg_cfg::src_dir(lib_pkg(&lib).clone());
    crate::util::file_path::join_relative_port(base, sub)
}

/// `Lake.LeanLib.rootDir`: the source directory.
#[lean_obj::lean_export("Lake.LeanLib.rootDir")]
pub fn root_dir(lib: Obj) -> FilePath {
    src_dir(lib)
}

/// `Lake.LeanLib.roots`.
#[lean_obj::lean_export("Lake.LeanLib.roots", boxed)]
pub fn roots(lib: &Obj) -> LArray<Name> {
    arr::<Name>(field(lib_cfg(lib), 2)).clone()
}

/// `Lake.LeanLib.extraDepTargets`.
#[lean_obj::lean_export("Lake.LeanLib.extraDepTargets", boxed)]
pub fn extra_dep_targets(lib: &Obj) -> LArray<Name> {
    arr::<Name>(field(lib_cfg(lib), 6)).clone()
}

/// `LeanLibConfig.needs`: the targets that are built before the library's modules.
pub(crate) fn needs(lib: &Obj) -> &LArray<Obj> {
    arr::<Obj>(field(lib_cfg(lib), 5))
}

/// `Lake.LeanLib.defaultFacets`.
#[lean_obj::lean_export("Lake.LeanLib.defaultFacets", boxed)]
pub fn default_facets(lib: &Obj) -> LArray<Name> {
    arr::<Name>(field(lib_cfg(lib), 7)).clone()
}

/// `Lake.LeanLib.nativeFacets shouldExport`: the configuration's function of it.
#[lean_obj::lean_export("Lake.LeanLib.nativeFacets", boxed)]
pub fn native_facets(lib: Obj, should_export: bool) -> LArray<Obj> {
    let f = Closure::cast_ref(field(lib_cfg(&lib), 8));
    LArray::from_obj(f.apply1(Obj::boxed(should_export as usize)))
}

/// `Lake.LeanLib.isLocalModule mod`.
#[lean_obj::lean_export("Lake.LeanLib.isLocalModule", boxed)]
pub fn is_local_module(m: &Name, lib: &Obj) -> bool {
    crate::config::lean_lib_config::is_local_module(Name::cast_ref(field(lib, 1)), m, lib_cfg(lib))
}

/// `Lake.LeanLib.isBuildableModule mod`.
#[lean_obj::lean_export("Lake.LeanLib.isBuildableModule", boxed)]
pub fn is_buildable_module(m: &Name, lib: &Obj) -> bool {
    crate::config::lean_lib_config::is_buildable_module(
        Name::cast_ref(field(lib, 1)),
        m,
        lib_cfg(lib),
    )
}

/// `Lake.LeanLib.libPrefixOnWindows`: the library's or the package's.
#[lean_obj::lean_export("Lake.LeanLib.libPrefixOnWindows", boxed)]
pub fn lib_prefix_on_windows(lib: &Obj) -> bool {
    lib_byte(lib, 0) || pkg_cfg::lib_prefix_on_windows(lib_pkg(lib))
}

/// `Lake.LeanLib.precompileModules`: the package's or the library's.
#[lean_obj::lean_export("Lake.LeanLib.precompileModules", boxed)]
pub fn precompile_modules(lib: &Obj) -> bool {
    pkg_cfg::precompile_modules(lib_pkg(lib)) || lib_byte(lib, 2)
}

/// `Lake.LeanLib.precompileImports`.
#[lean_obj::lean_export("Lake.LeanLib.precompileImports", boxed)]
pub fn precompile_imports(lib: &Obj) -> bool {
    precompile_modules(lib)
        || pkg_cfg::precompile_imports(lib_pkg(lib))
        || lean_byte_of(lib_lean_cfg(lib), 2) != 0
}

/// `Lake.LeanLib.shouldPrecompile`: modules precompiled, or the library.
#[lean_obj::lean_export("Lake.LeanLib.shouldPrecompile", boxed)]
pub fn should_precompile(lib: &Obj) -> bool {
    precompile_modules(lib) || lib_byte(lib, 1)
}

/// `Lake.LeanLib.platformIndependent`: the library's, else the package's.
#[lean_obj::lean_export("Lake.LeanLib.platformIndependent", boxed)]
pub fn platform_independent(lib: &Obj) -> lean_types::Option<lean_types::Boxed<bool>> {
    use lean_types::containers::OptionApi;
    let own = lean_types::Option::<lean_types::Boxed<bool>>::cast_ref(field(lib_lean_cfg(lib), 10));
    if own.get().is_some() {
        own.clone()
    } else {
        pkg_cfg::platform_independent(lib_pkg(lib))
    }
}

/// `Lake.LeanLib.buildType`: the lesser of the package's and the library's.
#[lean_obj::lean_export("Lake.LeanLib.buildType", boxed)]
pub fn build_type(lib: &Obj) -> u8 {
    pkg_cfg::build_type(lib_pkg(lib)).min(lean_byte_of(lib_lean_cfg(lib), 0))
}

/// `Lake.LeanLib.backend`: the library's unless it is the default, else the package's.
#[lean_obj::lean_export("Lake.LeanLib.backend", boxed)]
pub fn backend(lib: &Obj) -> u8 {
    crate::config::lean_config::or_prefer_left(
        lean_byte_of(lib_lean_cfg(lib), 1),
        pkg_cfg::backend(lib_pkg(lib)),
    )
}

/// `Lake.LeanLib.allowImportAll`.
#[lean_obj::lean_export("Lake.LeanLib.allowImportAll", boxed)]
pub fn allow_import_all(lib: &Obj) -> bool {
    lib_byte(lib, 3) || pkg_cfg::allow_import_all(lib_pkg(lib))
}

/// `Lake.LeanLib.requiresModuleSystem`.
#[lean_obj::lean_export("Lake.LeanLib.requiresModuleSystem", boxed)]
pub fn requires_module_system(lib: &Obj) -> bool {
    lean_byte_of(lib_lean_cfg(lib), 3) != 0 || pkg_cfg::requires_module_system(lib_pkg(lib))
}

/// `Lake.LeanLib.allowNonModules`.
#[lean_obj::lean_export("Lake.LeanLib.allowNonModules", boxed)]
pub fn allow_non_modules(lib: &Obj) -> bool {
    lean_byte_of(lib_lean_cfg(lib), 4) != 0 || pkg_cfg::allow_non_modules(lib_pkg(lib))
}

/// `Lake.LeanLib.leanOptions`: the build type's, the package's, then the library's.
#[lean_obj::lean_export("Lake.LeanLib.leanOptions", boxed)]
pub fn lean_options(lib: &Obj) -> LeanOptions {
    let bt = build_type_lean_options(build_type(lib));
    let with_pkg = options_append(bt, pkg_cfg::lean_options(lib_pkg(lib)));
    options_append(with_pkg, options_of_array(arr(field(lib_lean_cfg(lib), 0))))
}

/// `Lake.LeanLib.serverOptions`: the build type's, the package's server options, then the
/// library's options and server options.
#[lean_obj::lean_export("Lake.LeanLib.serverOptions", boxed)]
pub fn server_options(lib: &Obj) -> LeanOptions {
    let empty = options_of_array(&LArray::new());
    let o = options_append(empty, build_type_lean_options(build_type(lib)));
    let o = options_append(o, pkg_cfg::more_server_options(lib_pkg(lib)));
    let o = options_append_array(o, arr(field(lib_lean_cfg(lib), 0)));
    options_append_array(o, arr(field(lib_lean_cfg(lib), 4)))
}

/// `Lake.LeanLib.leanArgs`: the build type's, the package's, then the library's.
#[lean_obj::lean_export("Lake.LeanLib.leanArgs", boxed)]
pub fn lean_args(lib: &Obj) -> LArray<LString> {
    let bt = crate::config::lean_config::lean_args(build_type(lib));
    let a = concat(&bt, &pkg_cfg::more_lean_args(lib_pkg(lib)));
    concat(&a, arr(field(lib_lean_cfg(lib), 1)))
}

/// `Lake.LeanLib.leancArgs`: the build type's, the package's, then the library's.
#[lean_obj::lean_export("Lake.LeanLib.leancArgs", boxed)]
pub fn leanc_args(lib: &Obj) -> LArray<LString> {
    let bt = crate::config::lean_config::leanc_args(build_type(lib));
    let a = concat(&bt, &pkg_cfg::more_leanc_args(lib_pkg(lib)));
    concat(&a, arr(field(lib_lean_cfg(lib), 3)))
}

macro_rules! pkg_then_lib {
    ($($(#[$doc:meta])* $name:ident: $ty:ty = $pkg_fn:ident, $i:expr;)*) => {$(
        $(#[$doc])*
        pub fn $name(lib: Obj) -> LArray<$ty> {
            let p = pkg_cfg::$pkg_fn(lib_pkg(&lib));
            concat(LArray::<$ty>::cast_ref(&p.into_obj()), arr(field(lib_lean_cfg(&lib), $i)))
        }
    )*};
}

pkg_then_lib! {
    /// `Lake.LeanLib.weakLeanArgs`: the package's, then the library's.
    #[lean_obj::lean_export("Lake.LeanLib.weakLeanArgs")] weak_lean_args: LString = weak_lean_args, 2;
    /// `Lake.LeanLib.weakLeancArgs`.
    #[lean_obj::lean_export("Lake.LeanLib.weakLeancArgs")] weak_leanc_args: LString = weak_leanc_args, 5;
    /// `Lake.LeanLib.moreLinkObjs`.
    #[lean_obj::lean_export("Lake.LeanLib.moreLinkObjs")] more_link_objs: Obj = more_link_objs, 6;
    /// `Lake.LeanLib.moreLinkLibs`.
    #[lean_obj::lean_export("Lake.LeanLib.moreLinkLibs")] more_link_libs: Obj = more_link_libs, 7;
    /// `Lake.LeanLib.linkArgs`.
    #[lean_obj::lean_export("Lake.LeanLib.linkArgs")] link_args: LString = more_link_args, 8;
    /// `Lake.LeanLib.weakLinkArgs`.
    #[lean_obj::lean_export("Lake.LeanLib.weakLinkArgs")] weak_link_args: LString = weak_link_args, 9;
    /// `Lake.LeanLib.dynlibs`.
    #[lean_obj::lean_export("Lake.LeanLib.dynlibs")] dynlibs: Obj = dynlibs, 11;
    /// `Lake.LeanLib.plugins`.
    #[lean_obj::lean_export("Lake.LeanLib.plugins")] plugins: Obj = plugins, 12;
}

/// `Lake.LeanLib.staticLibFileName`: `lib<libName>.a`.
#[lean_obj::lean_export("Lake.LeanLib.staticLibFileName")]
pub fn static_lib_file_name(lib: Obj) -> FilePath {
    FilePath::mk(crate::util::native_lib::name_to_static_lib(
        lib_name(lib),
        false,
    ))
}

/// `Lake.LeanLib.sharedLibFileName`: `lib<libName>.<ext>`.
#[lean_obj::lean_export("Lake.LeanLib.sharedLibFileName")]
pub fn shared_lib_file_name(lib: Obj) -> FilePath {
    FilePath::mk(crate::util::native_lib::name_to_shared_lib(
        &lib_name(lib),
        false,
    ))
}

/// `Lake.LeanLib.staticLibFile`: in the package's static library directory.
#[lean_obj::lean_export("Lake.LeanLib.staticLibFile")]
pub fn static_lib_file(lib: Obj) -> FilePath {
    let dir = pkg_cfg::static_lib_dir(lib_pkg(&lib).clone());
    crate::util::file_path::join_relative_port(dir, static_lib_file_name(lib))
}

/// `Lake.LeanLib.staticExportLibFile`: the static library's `.export` variant.
#[lean_obj::lean_export("Lake.LeanLib.staticExportLibFile")]
pub fn static_export_lib_file(lib: Obj) -> FilePath {
    let dir = pkg_cfg::static_lib_dir(lib_pkg(&lib).clone());
    let name = static_lib_file_name(lib).to_string().as_str().to_string();
    let name = crate::config::module::add_extension(&name, "export");
    crate::util::file_path::join_relative_port(dir, FilePath::mk(LString::new(&name)))
}

/// `Lake.LeanLib.sharedLibFile`: in the package's shared library directory.
#[lean_obj::lean_export("Lake.LeanLib.sharedLibFile")]
pub fn shared_lib_file(lib: Obj) -> FilePath {
    let dir = pkg_cfg::shared_lib_dir(lib_pkg(&lib).clone());
    crate::util::file_path::join_relative_port(dir, shared_lib_file_name(lib))
}
