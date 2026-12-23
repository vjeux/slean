//! Port of Lake's `Lake.Config.Module` (`src/lake/Lake/Config/Module.lean`): a module's source and
//! build file paths, options, module sets and maps, and the library lookups. The instances are the
//! original's. Lake code is not under a heartbeat budget.
//!
//! A `Module` holds its `LeanLib` (field 0) and name (1); a `LeanLib` its `Package` (0) and
//! `LeanLibConfig` (2, whose `srcDir` is field 1); a `Package` its `dir` (4) and `PackageConfig`
//! (6: `srcDir` 4, `buildDir` 5, `leanLibDir` 6, `irDir` 9), as the compiled code reads them.

#![forbid(unsafe_code)]

use crate::util::file_path::join_relative_port;
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Name, NameView};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use slean_base::part::Part;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn fp(o: &Obj) -> FilePath {
    FilePath::cast_ref(o).clone()
}

pub(crate) use crate::util::path_ops::{add_extension, file_name, join, normalize, parent};

/// `Lean.modToFilePath base mod ext`: the module's components under `base`, then `ext`.
fn mod_to_file_path(base: &str, m: &Name, ext: &str) -> String {
    fn go(base: &str, m: &Name) -> String {
        match m.view() {
            NameView::Anonymous => base.to_string(),
            NameView::Str { pre, str } => join(&go(base, pre), str.as_str()),
            // `panic! "ill-formed import"`: the default path.
            NameView::Num { .. } => String::new(),
        }
    }
    add_extension(&go(base, m), ext)
}

/// The module's package, package configuration, library configuration and name.
fn parts(m: &Obj) -> (&Obj, &Obj, &Obj, &Name) {
    let lib = field(m, 0);
    let pkg = field(lib, 0);
    (
        pkg,
        field(pkg, 6),
        field(lib, 2),
        Name::cast_ref(field(m, 1)),
    )
}

/// `pkg.dir / buildDir / sub` with `joinRelative`, as the compiled code computes the package's
/// build subdirectories.
fn build_subdir(pkg: &Obj, cfg: &Obj, sub: usize) -> String {
    crate::config::package::joined(field(pkg, 4), &[field(cfg, 5), field(cfg, sub)])
}

/// The file `part` of the module `m`: what `lean` writes, and Lake's records of it, in the package's directory for its
/// library, and what goes to a compiler or to `lean` in the one for IR.
pub fn file(m: &Obj, part: Part) -> FilePath {
    use Part::*;
    let (pkg, cfg, _, name) = parts(m);
    let sub = match part {
        Olean | Server | Private | IrSig | Ir | Ilean | Slean | Trace | IrTrace => 6,
        Setup | IrSetup | C | Object | HidingObject | Bitcode | BitcodeObject | Ltar => 9,
    };
    let dir = build_subdir(pkg, cfg, sub);
    FilePath::mk(LString::new(&mod_to_file_path(&dir, name, part.ext())))
}

/// `Lake.Module.leanFile`: `pkg.dir / pkg.srcDir / lib.srcDir`, the module's path, `.lean`.
#[lean_obj::lean_export("Lake.Module.leanFile")]
pub fn lean_file(m: Obj) -> FilePath {
    let (pkg, cfg, lib_cfg, name) = parts(&m);
    let src = join_relative_port(fp(field(pkg, 4)), normalize(fp(field(cfg, 4))));
    let src = join_relative_port(src, normalize(fp(field(lib_cfg, 1))));
    FilePath::mk(LString::new(&mod_to_file_path(
        src.to_string().as_str(),
        name,
        "lean",
    )))
}

/// `Lake.Module.oleanFile`.
#[lean_obj::lean_export("Lake.Module.oleanFile")]
pub fn olean_file(m: Obj) -> FilePath {
    file(&m, Part::Olean)
}

/// `Lake.Module.oleanServerFile`.
#[lean_obj::lean_export("Lake.Module.oleanServerFile")]
pub fn olean_server_file(m: Obj) -> FilePath {
    file(&m, Part::Server)
}

/// `Lake.Module.oleanPrivateFile`.
#[lean_obj::lean_export("Lake.Module.oleanPrivateFile")]
pub fn olean_private_file(m: Obj) -> FilePath {
    file(&m, Part::Private)
}

/// `Lake.Module.ileanFile`.
#[lean_obj::lean_export("Lake.Module.ileanFile")]
pub fn ilean_file(m: Obj) -> FilePath {
    file(&m, Part::Ilean)
}

/// `Lake.Module.irSigFile`.
#[lean_obj::lean_export("Lake.Module.irSigFile")]
pub fn ir_sig_file(m: Obj) -> FilePath {
    file(&m, Part::IrSig)
}

/// `Lake.Module.irFile`.
#[lean_obj::lean_export("Lake.Module.irFile")]
pub fn ir_file(m: Obj) -> FilePath {
    file(&m, Part::Ir)
}

/// `Lake.Module.traceFile`.
#[lean_obj::lean_export("Lake.Module.traceFile")]
pub fn trace_file(m: Obj) -> FilePath {
    file(&m, Part::Trace)
}

/// `Lake.Module.irTraceFile`.
#[lean_obj::lean_export("Lake.Module.irTraceFile")]
pub fn ir_trace_file(m: Obj) -> FilePath {
    file(&m, Part::IrTrace)
}

/// `Lake.Module.setupFile`.
#[lean_obj::lean_export("Lake.Module.setupFile")]
pub fn setup_file(m: Obj) -> FilePath {
    file(&m, Part::Setup)
}

/// `Lake.Module.cFile`.
#[lean_obj::lean_export("Lake.Module.cFile")]
pub fn c_file(m: Obj) -> FilePath {
    file(&m, Part::C)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paths_split_and_extend_as_file_path_does() {
        assert_eq!(file_name("a/b.c"), Some("b.c"));
        assert_eq!(file_name("a/.."), None);
        assert_eq!(parent("/a"), Some("/".to_string()));
        assert_eq!(parent("/"), None);
        assert_eq!(parent("a"), None);
        assert_eq!(add_extension("x/Foo", "olean"), "x/Foo.olean");
        assert_eq!(add_extension("/Foo", "olean"), "//Foo.olean");
        assert_eq!(join("a", "/b"), "/b");
    }
}

// ----- Module paths and the module's build settings (its library's).
//
// A `Module` holds its library (0) and name (1).

use crate::config::lean_lib as lib_cfg;
use crate::config::package as pkg_cfg;
use lean_obj::LArray;
use lean_types::lean::util::lean_options::LeanOptions;

lean_obj::import! {
    /// `Lean.Name.getString!`
    fn name_get_string(n0: &Name) -> LString = "l_Lean_Name_getString_x21";
    /// `Lean.Name.getPrefix`
    fn name_get_prefix(n0: &Name) -> Name = "l_Lean_Name_getPrefix";
}

lean_obj::global! {
    /// `Lake.sharedLibExt`
    pub static SHARED_LIB_EXT: LString = "l_Lake_sharedLibExt";
}

fn m_lib(m: &Obj) -> &Obj {
    field(m, 0)
}

fn m_name(m: &Obj) -> &Name {
    Name::cast_ref(field(m, 1))
}

pub(crate) fn m_pkg(m: &Obj) -> &Obj {
    field(m_lib(m), 0)
}

fn mod_path(dir: &FilePath, name: Name, ext: &str) -> FilePath {
    slean_lean::data::util::path::mod_to_file_path(dir, name, &LString::new(ext))
}

/// `Lake.Module.pkg`: its library's package.
#[lean_obj::lean_export("Lake.Module.pkg", boxed)]
pub fn module_pkg(m: &Obj) -> Obj {
    m_pkg(m).clone()
}

/// `Lake.Module.rootDir`: its library's root directory.
#[lean_obj::lean_export("Lake.Module.rootDir")]
pub fn module_root_dir(m: Obj) -> FilePath {
    lib_cfg::root_dir(m_lib(&m).clone())
}

/// `Lake.Module.fileName ext`: the name's last component with the extension.
#[lean_obj::lean_export("Lake.Module.fileName", boxed)]
pub fn module_file_name(ext: &LString, m: &Obj) -> LString {
    let base = name_get_string(m_name(m));
    LString::new(&add_extension(base.as_str(), ext.as_str()))
}

/// `Lake.Module.filePath dir ext`: `Lean.modToFilePath dir name ext`.
#[lean_obj::lean_export("Lake.Module.filePath", boxed)]
pub fn module_file_path(dir: &FilePath, ext: &LString, m: Obj) -> FilePath {
    slean_lean::data::util::path::mod_to_file_path(dir, m_name(&m).clone(), ext)
}

/// `Lake.Module.srcPath ext`: in its library's source directory.
#[lean_obj::lean_export("Lake.Module.srcPath", boxed)]
pub fn module_src_path(ext: &LString, m: Obj) -> FilePath {
    let dir = lib_cfg::src_dir(m_lib(&m).clone());
    slean_lean::data::util::path::mod_to_file_path(&dir, m_name(&m).clone(), ext)
}

/// `Lake.Module.relLeanFile`: its `.lean` source relative to the package directory.
#[lean_obj::lean_export("Lake.Module.relLeanFile")]
pub fn module_rel_lean_file(m: Obj) -> FilePath {
    let dir = FilePath::cast_ref(field(m_pkg(&m), 4)).clone();
    let src = module_src_path(&LString::new("lean"), m);
    crate::util::file_path::rel_path_from_port(&dir, src)
}

/// `Lake.Module.leanLibPath ext`: in its package's Lean library directory.
#[lean_obj::lean_export("Lake.Module.leanLibPath", boxed)]
pub fn module_lean_lib_path(ext: &LString, m: Obj) -> FilePath {
    let dir = pkg_cfg::lean_lib_dir(m_pkg(&m).clone());
    slean_lean::data::util::path::mod_to_file_path(&dir, m_name(&m).clone(), ext)
}

/// `Lake.Module.leanLibDir`: its prefix's directory in the Lean library directory.
#[lean_obj::lean_export("Lake.Module.leanLibDir")]
pub fn module_lean_lib_dir(m: Obj) -> FilePath {
    let dir = pkg_cfg::lean_lib_dir(m_pkg(&m).clone());
    mod_path(&dir, name_get_prefix(m_name(&m)), "")
}

/// `Lake.Module.irPath ext`: in its package's IR directory.
#[lean_obj::lean_export("Lake.Module.irPath", boxed)]
pub fn module_ir_path(ext: &LString, m: Obj) -> FilePath {
    let dir = pkg_cfg::ir_dir(m_pkg(&m).clone());
    slean_lean::data::util::path::mod_to_file_path(&dir, m_name(&m).clone(), ext)
}

/// `Lake.Module.irDir`: its prefix's directory in the IR directory.
#[lean_obj::lean_export("Lake.Module.irDir")]
pub fn module_ir_dir(m: Obj) -> FilePath {
    let dir = pkg_cfg::ir_dir(m_pkg(&m).clone());
    mod_path(&dir, name_get_prefix(m_name(&m)), "")
}

macro_rules! ir_files {
    ($($(#[$doc:meta])* $name:ident = $ext:expr;)*) => {$(
        $(#[$doc])*
        pub fn $name(m: Obj) -> FilePath {
            module_ir_path(&LString::new($ext), m)
        }
    )*};
}

ir_files! {
    /// `Lake.Module.irSetupFile`.
    #[lean_obj::lean_export("Lake.Module.irSetupFile")] module_ir_setup_file = "irsetup.json";
    /// `Lake.Module.coExportFile`.
    #[lean_obj::lean_export("Lake.Module.coExportFile")] module_co_export_file = "c.o.export";
    /// `Lake.Module.coNoExportFile`.
    #[lean_obj::lean_export("Lake.Module.coNoExportFile")] module_co_no_export_file = "c.o.noexport";
    /// `Lake.Module.bcFile`.
    #[lean_obj::lean_export("Lake.Module.bcFile")] module_bc_file = "bc";
    /// `Lake.Module.bcoFile`.
    #[lean_obj::lean_export("Lake.Module.bcoFile")] module_bco_file = "bc.o";
    /// `Lake.Module.ltarFile`.
    #[lean_obj::lean_export("Lake.Module.ltarFile")] module_ltar_file = "ltar";
}

/// `Lake.Module.bcFile?`: the LLVM bitcode file, with an LLVM backend.
#[lean_obj::lean_export("Lake.Module.bcFile?")]
pub fn module_bc_file_q(m: Obj) -> lean_types::Option<FilePath> {
    use lean_types::containers::OptionApi;
    if lean_types::externs::init::meta::defs::has_llvm_backend(Obj::boxed(0)) {
        lean_types::Option::some(module_ir_path(&LString::new("bc"), m))
    } else {
        lean_types::Option::none()
    }
}

/// `Lake.Module.dynlibSuffix`: `-1`.
#[lean_obj::lean_export("Lake.Module.dynlibSuffix", module = "Lake.Config.Module")]
pub fn module_dynlib_suffix() -> LString {
    LString::new("-1")
}

lean_obj::global! {
    pub static POSTPONE_COMPILE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Compiler_compiler_postponeCompile";
}

lean_obj::import! {
    /// `Lean.LeanOptions.toOptions`.
    fn lean_options_to_options(o: LeanOptions) -> lean_types::lean::data::options::Options = "l_Lean_LeanOptions_toOptions";
}

/// `Lake.Module.postponeCompile`: the module's `compiler.postponeCompile` option (its options are
/// its library's).
#[lean_obj::lean_export("Lake.Module.postponeCompile", boxed)]
pub fn module_postpone_compile(m: &Obj) -> bool {
    use lean_types::containers::BoxedApi;
    let opts = lean_options_to_options(lib_cfg::lean_options(m_lib(m)));
    let inst = slean_lean::lean_globals::lean::data::kv_map::INST_VALUE_BOOL
        .get()
        .clone();
    slean_lean::data::data::options::option_get(inst, &opts, POSTPONE_COMPILE.get()).get()
}

/// `Lake.Module.dynlibName`: the module's initialization stem, under its package's id.
#[lean_obj::lean_export("Lake.Module.dynlibName")]
pub fn module_dynlib_name(m: Obj) -> LString {
    let id = pkg_cfg::id_q(m_pkg(&m).clone());
    slean_lean::compiler_ir::compiler::name_mangling::mk_module_initialization_stem(
        m_name(&m).clone(),
        &id,
    )
}

/// `Lake.Module.dynlibFile`: `<dynlibName>.<sharedLibExt>` in the Lean library directory.
#[lean_obj::lean_export("Lake.Module.dynlibFile")]
pub fn module_dynlib_file(m: Obj) -> FilePath {
    let dir = pkg_cfg::lean_lib_dir(m_pkg(&m).clone());
    let file = format!(
        "{}.{}",
        module_dynlib_name(m).as_str(),
        SHARED_LIB_EXT.get().as_str()
    );
    crate::util::file_path::join_relative_port(dir, FilePath::mk(LString::new(&file)))
}

macro_rules! from_lib_ref {
    ($($(#[$doc:meta])* $name:ident -> $ty:ty = $f:ident;)*) => {$(
        $(#[$doc])*
        pub fn $name(m: &Obj) -> $ty {
            lib_cfg::$f(m_lib(m))
        }
    )*};
}

macro_rules! from_lib_owned {
    ($($(#[$doc:meta])* $name:ident -> $ty:ty = $f:ident;)*) => {$(
        $(#[$doc])*
        pub fn $name(m: Obj) -> $ty {
            lib_cfg::$f(m_lib(&m).clone())
        }
    )*};
}

from_lib_ref! {
    /// `Lake.Module.serverOptions`.
    #[lean_obj::lean_export("Lake.Module.serverOptions", boxed)] module_server_options -> LeanOptions = server_options;
    /// `Lake.Module.buildType`.
    #[lean_obj::lean_export("Lake.Module.buildType", boxed)] module_build_type -> u8 = build_type;
    /// `Lake.Module.backend`.
    #[lean_obj::lean_export("Lake.Module.backend", boxed)] module_backend -> u8 = backend;
    /// `Lake.Module.allowImportAll`.
    #[lean_obj::lean_export("Lake.Module.allowImportAll", boxed)] module_allow_import_all -> bool = allow_import_all;
    /// `Lake.Module.requiresModuleSystem`.
    #[lean_obj::lean_export("Lake.Module.requiresModuleSystem", boxed)] module_requires_module_system -> bool = requires_module_system;
    /// `Lake.Module.allowNonModules`.
    #[lean_obj::lean_export("Lake.Module.allowNonModules", boxed)] module_allow_non_modules -> bool = allow_non_modules;
    /// `Lake.Module.leanOptions`.
    #[lean_obj::lean_export("Lake.Module.leanOptions", boxed)] module_lean_options -> LeanOptions = lean_options;
    /// `Lake.Module.leanArgs`.
    #[lean_obj::lean_export("Lake.Module.leanArgs", boxed)] module_lean_args -> LArray<LString> = lean_args;
    /// `Lake.Module.leancArgs`.
    #[lean_obj::lean_export("Lake.Module.leancArgs", boxed)] module_leanc_args -> LArray<LString> = leanc_args;
    /// `Lake.Module.platformIndependent`.
    #[lean_obj::lean_export("Lake.Module.platformIndependent", boxed)] module_platform_independent -> lean_types::Option<lean_types::Boxed<bool>> = platform_independent;
    /// `Lake.Module.shouldPrecompileImports`.
    #[lean_obj::lean_export("Lake.Module.shouldPrecompileImports", boxed)] module_should_precompile_imports -> bool = precompile_imports;
    /// `Lake.Module.shouldPrecompile`.
    #[lean_obj::lean_export("Lake.Module.shouldPrecompile", boxed)] module_should_precompile -> bool = precompile_modules;
}

from_lib_owned! {
    /// `Lake.Module.dynlibs`.
    #[lean_obj::lean_export("Lake.Module.dynlibs")] module_dynlibs -> LArray<Obj> = dynlibs;
    /// `Lake.Module.plugins`.
    #[lean_obj::lean_export("Lake.Module.plugins")] module_plugins -> LArray<Obj> = plugins;
    /// `Lake.Module.weakLeanArgs`.
    #[lean_obj::lean_export("Lake.Module.weakLeanArgs")] module_weak_lean_args -> LArray<LString> = weak_lean_args;
    /// `Lake.Module.weakLeancArgs`.
    #[lean_obj::lean_export("Lake.Module.weakLeancArgs")] module_weak_leanc_args -> LArray<LString> = weak_leanc_args;
    /// `Lake.Module.linkArgs`.
    #[lean_obj::lean_export("Lake.Module.linkArgs")] module_link_args -> LArray<LString> = link_args;
    /// `Lake.Module.weakLinkArgs`.
    #[lean_obj::lean_export("Lake.Module.weakLinkArgs")] module_weak_link_args -> LArray<LString> = weak_link_args;
}

/// `Lake.Module.nativeFacets shouldExport`: its library's.
#[lean_obj::lean_export("Lake.Module.nativeFacets", boxed)]
pub fn module_native_facets(m: Obj, should_export: bool) -> LArray<Obj> {
    lib_cfg::native_facets(m_lib(&m).clone(), should_export)
}

/// `Lake.Module.leanIncludeDir?`: the package's bootstrap include directory, when bootstrapped.
#[lean_obj::lean_export("Lake.Module.leanIncludeDir?")]
pub fn module_lean_include_dir_q(m: Obj) -> lean_types::Option<FilePath> {
    use lean_types::containers::OptionApi;
    let pkg = m_pkg(&m).clone();
    if pkg_cfg::bootstrap(&pkg) {
        lean_types::Option::some(pkg_cfg::bootstrap_include_dir(pkg))
    } else {
        lean_types::Option::none()
    }
}

/// `Lake.ModuleSet.empty`: `∅`.
#[lean_obj::lean_export("Lake.ModuleSet.empty", module = "Lake.Config.Module")]
pub fn module_set_empty() -> Obj {
    use slean_rt::containers::HashSetExt;
    // The empty set's layout does not depend on the element type.
    lean_types::lean_std::data::hash_set::basic::HashSet::<Name>::empty().into_obj()
}

/// `Lake.OrdModuleSet.empty`: `OrdHashSet.empty`, an empty set and array.
#[lean_obj::lean_export("Lake.OrdModuleSet.empty", module = "Lake.Config.Module")]
pub fn ord_module_set_empty() -> Obj {
    Obj::new_ctor(0, [module_set_empty(), LArray::<Obj>::new().into_obj()], 0).finish()
}

/// `Lake.ModuleMap.empty`.
#[lean_obj::lean_export("Lake.ModuleMap.empty", erased = [0])]
pub fn module_map_empty() -> Obj {
    use slean_rt::containers::TreeMapExt;
    lean_types::lean_std::data::tree_map::basic::TreeMap::<Obj, Obj>::empty().into_obj()
}

fn module_of(lib: &Obj, name: Name) -> Obj {
    Obj::new_ctor(0, [lib.clone(), name.into_obj()], 0).finish()
}

/// `Lake.LeanLib.findModule? mod`: the module, if the library builds it.
#[lean_obj::lean_export("Lake.LeanLib.findModule?")]
pub fn lean_lib_find_module_q(m: Name, lib: Obj) -> lean_types::Option<Obj> {
    use lean_types::containers::OptionApi;
    if lib_cfg::is_buildable_module(&m, &lib) {
        lean_types::Option::some(module_of(&lib, m))
    } else {
        lean_types::Option::none()
    }
}

/// `FilePath.fileStem` of a file name: up to its last `.`, unless that starts it.
fn file_stem(name: &str) -> &str {
    match name.rfind('.') {
        Some(i) if i > 0 => &name[..i],
        _ => name,
    }
}

/// `FilePath.extension` of a file name: after its last `.`, unless that starts it.
fn file_extension(name: &str) -> Option<&str> {
    match name.rfind('.') {
        Some(i) if i > 0 => Some(&name[i + 1..]),
        _ => None,
    }
}

/// `Lean.forEachModuleInDir dir f` in `getModuleArray`: the modules of the directory's `.lean`
/// files and subdirectories, recursively, in `readDir` order, named under `pre`.
fn modules_in_dir(
    dir: &FilePath,
    pre: &Name,
    out: &mut Vec<Name>,
) -> Result<(), lean_types::init::system::io_error::Error> {
    use lean_types::init::prelude::NameApi;
    use lean_types::init::system::io::DirEntryApi;
    for entry in lean_types::externs::init::system::io::read_dir(dir)?.iter() {
        let name = entry.file_name().as_str();
        // `DirEntry.path`: `root / fileName`.
        let path = FilePath::mk(LString::new(&join(entry.root().to_string().as_str(), name)));
        if slean_init::system::init::system::io::is_dir(&path) {
            modules_in_dir(&path, &Name::str(pre.clone(), LString::new(name)), out)?;
        } else if file_extension(name) == Some("lean") {
            out.push(Name::str(pre.clone(), LString::new(file_stem(name))));
        }
    }
    Ok(())
}

/// `Lake.LeanLib.getModuleArray self`: the library's modules, as its globs give them (`one`,
/// `submodules`, `andSubmodules`: the module and its submodules in its source directory).
#[lean_obj::lean_export("Lake.LeanLib.getModuleArray", io, boxed)]
pub fn lean_lib_get_module_array(
    lib: Obj,
) -> Result<LArray<Obj>, lean_types::init::system::io_error::Error> {
    let cfg = lib_cfg::config(&lib);
    let src = lib_cfg::src_dir(lib.clone());
    let mut mods = Vec::new();
    for g in LArray::<Obj>::cast_ref(field(&cfg, 3)).iter() {
        let c = g.ctor().expect("a Glob is a constructor");
        let n = Name::cast_ref(c.field(0));
        if c.tag() != 1 {
            mods.push(module_of(&lib, n.clone()));
        }
        if c.tag() != 0 {
            let dir =
                slean_lean::data::util::path::mod_to_file_path(&src, n.clone(), &LString::new(""));
            let mut names = Vec::new();
            modules_in_dir(&dir, n, &mut names)?;
            mods.extend(names.into_iter().map(|m| module_of(&lib, m)));
        }
    }
    Ok(LArray::from_vec(mods))
}

/// `Lake.LeanLib.rootModules`: the roots the library builds.
#[lean_obj::lean_export("Lake.LeanLib.rootModules")]
pub fn root_modules(lib: Obj) -> LArray<Obj> {
    let v = lib_cfg::roots(&lib)
        .iter()
        .filter(|r| lib_cfg::is_buildable_module(r, &lib))
        .map(|r| module_of(&lib, r.clone()))
        .collect();
    LArray::from_vec(v)
}

/// `Lake.ModuleMap.empty._redArg`: [`module_map_empty`] without the erased type.
#[lean_obj::lean_export("Lake.ModuleMap.empty._redArg", world, boxed)]
pub fn module_map_empty_red_arg() -> Obj {
    module_map_empty()
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

lean_obj::import! {
    pap fn beq_pap() -> lean_obj::closure::Closure = "l_Lake_instBEqModule___lam__0___boxed" / 2;
    pap fn hash_pap() -> lean_obj::closure::Closure = "l_Lake_instHashableModule___lam__0___boxed" / 1;
    pap fn to_json_pap() -> lean_obj::closure::Closure = "l_Lake_instToJsonModule___lam__0" / 1;
    pap fn to_string_pap() -> lean_obj::closure::Closure = "l_Lake_instToStringModule___lam__0" / 1;
}

/// `Lake.instBEqModule`: `beq m n := m.name == n.name`.
#[lean_obj::lean_export("Lake.instBEqModule", module = "Lake.Config.Module")]
pub fn inst_beq_module() -> Obj {
    beq_pap().into_obj()
}

/// `Lake.instHashableModule`: `hash m := hash m.name`.
#[lean_obj::lean_export("Lake.instHashableModule", module = "Lake.Config.Module")]
pub fn inst_hashable_module() -> Obj {
    hash_pap().into_obj()
}

/// `Lake.instToJsonModule`: `⟨(toJson ·.name)⟩`.
#[lean_obj::lean_export("Lake.instToJsonModule", module = "Lake.Config.Module")]
pub fn inst_to_json_module() -> Obj {
    to_json_pap().into_obj()
}

/// `Lake.instToStringModule`: `⟨(·.name.toString)⟩`.
#[lean_obj::lean_export("Lake.instToStringModule", module = "Lake.Config.Module")]
pub fn inst_to_string_module() -> Obj {
    to_string_pap().into_obj()
}

// ----- The instances' lambdas (the closures' code, exported for the instance paps).

/// A module's name (its second field).
fn module_name_of(m: &Obj) -> &Name {
    Name::cast_ref(m.ctor().expect("a Module").field(1))
}

/// `Lake.instBEqModule._lam_0`: `m.name == n.name`.
#[lean_obj::lean_export("Lake.instBEqModule._lam_0", boxed)]
pub fn inst_beq_module_lam_0(m: &Obj, n: &Obj) -> u8 {
    lean_types::externs::init::prelude::name_beq(module_name_of(m), module_name_of(n)) as u8
}

/// `Lake.instHashableModule._lam_0`: `hash m.name`.
#[lean_obj::lean_export("Lake.instHashableModule._lam_0", boxed)]
pub fn inst_hashable_module_lam_0(m: &Obj) -> u64 {
    <lean_types::init::prelude::kinds::Name as lean_obj::HashEq>::lean_hash(
        module_name_of(m).as_obj(),
    )
}

/// `Lake.instToJsonModule._lam_0`: `toJson m.name` (its string).
#[lean_obj::lean_export("Lake.instToJsonModule._lam_0")]
pub fn inst_to_json_module_lam_0(m: Obj) -> Obj {
    let s = slean_init::core_data::init::data::to_string::name::name_to_string(
        module_name_of(&m).clone(),
        true,
    );
    Obj::new_ctor(3, [s.into_obj()], 0).finish()
}

/// `Lake.instToStringModule._lam_0`: `m.name.toString`.
#[lean_obj::lean_export("Lake.instToStringModule._lam_0")]
pub fn inst_to_string_module_lam_0(m: Obj) -> Obj {
    slean_init::core_data::init::data::to_string::name::name_to_string(
        module_name_of(&m).clone(),
        true,
    )
    .into_obj()
}
