//! Port of Lake's `Lake.Config.InstallPath` (`src/lake/Lake/Config/InstallPath.lean`): environment
//! booleans, toolchain directories, the paths of a Lean installation's tools and shared
//! libraries, and the detection of Elan and Lake installations. Lean's detection (`findLeanSysroot?`,
//! `LeanInstall.get`, `findLeanInstall?`, `findInstall?`) and the derived instances are the original's.
//! Lake code is not under a heartbeat budget.
//!
//! An `ElanInstall` holds `home`, `elan`, `binDir`, `toolchainsDir`; a `Dynlib` holds `path`,
//! `name`, `deps`, `runtimeOnlyDeps` and the `plugin` byte.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Obj, Value};
use lean_types::containers::{BoxedApi, ListApi, OptionApi};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::{Boxed, Option as LOption};

fn path(s: &str) -> FilePath {
    FilePath::mk(LString::new(s))
}

/// `FilePath.exeExtension`.
fn exe_extension() -> &'static str {
    if cfg!(windows) { "exe" } else { "" }
}

/// `System.SharedLibraryExt`.
fn shared_lib_ext() -> &'static str {
    if cfg!(windows) {
        "dll"
    } else if cfg!(target_os = "macos") {
        "dylib"
    } else {
        "so"
    }
}

/// `Lake.envToBool?`: `y`/`yes`/`t`/`true`/`on`/`1` or their negations, ASCII case-insensitively.
pub fn env_to_bool_q(o: LString) -> LOption<Boxed<bool>> {
    let s = o.as_str().to_ascii_lowercase();
    let b = if ["y", "yes", "t", "true", "on", "1"].contains(&s.as_str()) {
        Some(true)
    } else if ["n", "no", "f", "false", "off", "0"].contains(&s.as_str()) {
        Some(false)
    } else {
        None
    };
    LOption::from_option(b.map(Boxed::new))
}

fn toolchain_dir_name(toolchain: &str) -> String {
    let mut acc = String::new();
    for c in toolchain.chars() {
        match c {
            '/' => acc.push_str("--"),
            ':' => acc.push_str("---"),
            c => acc.push(c),
        }
    }
    acc
}

/// `Lake.toolchain2Dir`: `/` becomes `--` and `:` becomes `---`.
pub fn toolchain2_dir(toolchain: &LString) -> FilePath {
    path(&toolchain_dir_name(toolchain.as_str()))
}

/// `Lake.ElanInstall.toolchainDir toolchain elan`: `elan.toolchainsDir / toolchain2Dir toolchain`.
pub fn toolchain_dir(toolchain: &LString, elan: Obj) -> FilePath {
    let dir = FilePath::cast_ref(elan.ctor().expect("an ElanInstall is a structure").field(3));
    path(&format!(
        "{}/{}",
        dir.to_string().as_str(),
        toolchain_dir_name(toolchain.as_str())
    ))
}

/// `sysroot / "bin" / name |>.addExtension FilePath.exeExtension`.
fn tool(sysroot: &FilePath, name: &str) -> FilePath {
    let ext = exe_extension();
    let file = if ext.is_empty() {
        name.to_string()
    } else {
        format!("{name}.{ext}")
    };
    path(&format!("{}/bin/{file}", sysroot.to_string().as_str()))
}

/// `Lake.leanExe`.
pub fn lean_exe(sysroot: FilePath) -> FilePath {
    tool(&sysroot, "lean")
}

/// `Lake.leanirExe`.
pub fn leanir_exe(sysroot: FilePath) -> FilePath {
    tool(&sysroot, "leanir")
}

/// `Lake.leancExe`.
pub fn leanc_exe(sysroot: FilePath) -> FilePath {
    tool(&sysroot, "leanc")
}

/// `Lake.leantarExe`.
pub fn leantar_exe(sysroot: FilePath) -> FilePath {
    tool(&sysroot, "leantar")
}

/// `Lake.leanArExe`.
pub fn lean_ar_exe(sysroot: FilePath) -> FilePath {
    tool(&sysroot, "llvm-ar")
}

/// `Lake.leanCcExe`.
pub fn lean_cc_exe(sysroot: FilePath) -> FilePath {
    tool(&sysroot, "clang")
}

/// `Lake.leanSharedLibDir`: `bin` on Windows, else `lib/lean`.
pub fn lean_shared_lib_dir(sysroot: FilePath) -> FilePath {
    let sub = if cfg!(windows) { "bin" } else { "lib/lean" };
    path(&format!("{}/{sub}", sysroot.to_string().as_str()))
}

/// A `Dynlib` that is not a plugin and has no runtime-only dependencies.
fn dynlib(p: FilePath, name: &str, deps: Vec<Obj>) -> Obj {
    Obj::new_ctor(
        0,
        [
            p.into_obj(),
            LString::new(name).into_obj(),
            LArray::from_vec(deps).into_obj(),
            LArray::<Obj>::new().into_obj(),
        ],
        1,
    )
    .u8(0, 0)
    .finish()
}

fn shared_dynlibs(sysroot: &FilePath) -> Vec<Obj> {
    let root = sysroot.to_string().as_str();
    let lib = |name: &str, deps: Vec<Obj>| {
        if cfg!(windows) {
            dynlib(path(&format!("{root}/bin/lib{name}.dll")), name, deps)
        } else {
            let ext = shared_lib_ext();
            dynlib(
                path(&format!("{root}/lib/lean/lib{name}.{ext}")),
                name,
                vec![],
            )
        }
    };
    let init = lib("Init_shared", vec![]);
    let lean1 = lib("leanshared_1", vec![init.clone()]);
    let lean2 = lib("leanshared_2", vec![lean1.clone(), init.clone()]);
    let lean = lib(
        "leanshared",
        vec![lean2.clone(), lean1.clone(), init.clone()],
    );
    vec![lean, lean2, lean1, init]
}

/// `Lake.leanSharedDynlibs sysroot`: `leanshared`, `leanshared_2`, `leanshared_1`, `Init_shared`
/// (with their dependencies on Windows).
pub fn lean_shared_dynlibs(sysroot: FilePath) -> LArray<Obj> {
    LArray::from_vec(shared_dynlibs(&sysroot))
}

/// `Lake.leanSharedDynlib sysroot`: the first of them, `leanshared`.
pub fn lean_shared_dynlib(sysroot: FilePath) -> Obj {
    shared_dynlibs(&sysroot).swap_remove(0)
}

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("an installation is a structure").field(i)
}

fn fp(o: &Obj) -> &FilePath {
    FilePath::cast_ref(o)
}

/// `p / sub` (`FilePath.join`: an absolute `sub` wins).
fn join_fp(p: &FilePath, sub: &str) -> FilePath {
    path(&crate::config::module::join(p.to_string().as_str(), sub))
}

/// `Lake.lakeExe`: `lake` with the executable extension.
fn lake_exe() -> String {
    crate::config::module::add_extension("lake", exe_extension())
}

/// `s.trimAscii.isEmpty` (`Char.isWhitespace`: space, tab, CR, LF).
fn is_blank(s: &str) -> bool {
    s.trim_matches([' ', '\t', '\r', '\n']).is_empty()
}

fn get_env(var: &str) -> Option<String> {
    lean_calls::init::system::io::get_env(&LString::new(var))
        .get()
        .map(|s| s.as_str().to_string())
}

/// `Lake.LeanInstall.sharedLib`: the path of its shared `Dynlib` (field 12).
pub fn lean_install_shared_lib(lean: &Obj) -> FilePath {
    fp(field(field(lean, 12), 0)).clone()
}

/// `Lake.LeanInstall.sharedLibPath`: `[binDir]` on Windows, else `[leanLibDir, systemLibDir]`.
pub fn lean_install_shared_lib_path(lean: &Obj) -> lean_types::List<FilePath> {
    let dirs = if cfg!(windows) {
        vec![fp(field(lean, 6)).clone()]
    } else {
        vec![fp(field(lean, 3)).clone(), fp(field(lean, 5)).clone()]
    };
    lean_types::List::<FilePath>::from_vec(dirs)
}

/// `Lake.LeanInstall.leanCc?`: the C compiler when it is custom (the scalar byte after the 21
/// fields).
pub fn lean_install_lean_cc_q(lean: &Obj) -> LOption<LString> {
    let c = lean.ctor().expect("a LeanInstall is a structure");
    if c.u8(0) != 0 {
        LOption::some(LString::cast_ref(c.field(14)).clone())
    } else {
        LOption::none()
    }
}

/// `Lake.LeanInstall.ccLinkFlags shared`: `ccLinkSharedFlags` (20) or `ccLinkStaticFlags` (19).
pub fn lean_install_cc_link_flags(shared: bool, lean: &Obj) -> LArray<LString> {
    LArray::<LString>::cast_ref(field(lean, if shared { 20 } else { 19 })).clone()
}

/// `Lake.LakeInstall.sharedLib`: the path of its shared `Dynlib` (field 4).
pub fn lake_install_shared_lib(lake: &Obj) -> FilePath {
    fp(field(field(lake, 4), 0)).clone()
}

/// A `LakeInstall`: `home`, `srcDir`, `binDir`, `libDir`, `sharedDynlib`, `lake`.
fn lake_install(home: Obj, src: Obj, bin: Obj, lib: Obj, dynlib: Obj, lake: Obj) -> Obj {
    Obj::new_ctor(0, [home, src, bin, lib, dynlib, lake], 0).finish()
}

/// `Lake.LakeInstall.ofLean lean`: Lake inside the Lean toolchain (`libLake_shared` next to
/// Lean's shared libraries, which it depends on).
pub fn lake_install_of_lean(lean: Obj) -> Obj {
    let lean = &lean;
    let (src, lib, bin) = (fp(field(lean, 2)), fp(field(lean, 3)), fp(field(lean, 6)));
    let lib_path = if cfg!(windows) {
        join_fp(bin, "libLake_shared.dll")
    } else {
        join_fp(lib, &format!("libLake_shared.{}", shared_lib_ext()))
    };
    let dynlib = Obj::new_ctor(
        0,
        [
            lib_path.into_obj(),
            LString::new("Lake_shared").into_obj(),
            field(lean, 11).clone(),
            LArray::<Obj>::new().into_obj(),
        ],
        1,
    )
    .u8(0, 0)
    .finish();
    lake_install(
        field(lean, 0).clone(),
        join_fp(src, "lake").into_obj(),
        bin.clone().into_obj(),
        lib.clone().into_obj(),
        dynlib,
        join_fp(bin, &lake_exe()).into_obj(),
    )
}

/// The default `LakeInstall` of a Lake home (`{home}` or `{home, lake}`): built under
/// `.lake/build`, with `Lake`'s shared library in its `lib/lean`.
fn lake_install_at(home: &FilePath, lake: Option<FilePath>) -> (Obj, FilePath) {
    let build = join_fp(home, ".lake/build");
    let (bin, lib) = (join_fp(&build, "bin"), join_fp(&build, "lib/lean"));
    let so = crate::util::native_lib::name_to_shared_lib(&LString::new("Lake"), true);
    let dynlib = dynlib(join_fp(&lib, so.as_str()), "Lake", vec![]);
    let lake = lake.unwrap_or_else(|| join_fp(&bin, &lake_exe()));
    let obj = lake_install(
        home.clone().into_obj(),
        home.clone().into_obj(),
        bin.into_obj(),
        lib.clone().into_obj(),
        dynlib,
        lake.into_obj(),
    );
    (obj, lib)
}

fn build_home(lake: &str) -> Option<String> {
    use crate::config::module::parent;
    parent(&parent(&parent(&parent(lake)?)?)?)
}

/// `Lake.lakeBuildHome? lake`: the executable's fourth parent (`<home>/.lake/build/bin/lake`).
pub fn lake_build_home_q(lake: FilePath) -> LOption<FilePath> {
    LOption::from_option(build_home(lake.to_string().as_str()).map(|h| path(&h)))
}

fn lake_install_of_exe(lake: &FilePath) -> Option<Obj> {
    let home = path(&build_home(lake.to_string().as_str())?);
    let (install, lib) = lake_install_at(&home, Some(lake.clone()));
    lean_calls::init::system::io::path_exists(&join_fp(&lib, "Lake.olean")).then_some(install)
}

/// `Lake.getLakeInstall? lake`: the build home of the executable, if it holds `Lake.olean`.
pub fn get_lake_install_q(lake: FilePath) -> LOption<Obj> {
    LOption::from_option(lake_install_of_exe(&lake))
}

/// `Lake.findElanInstall?`: from `ELAN_HOME`, and `ELAN` (default `elan`; blank disables Elan).
pub fn find_elan_install_q() -> LOption<Obj> {
    let Some(home) = get_env("ELAN_HOME") else {
        return LOption::none();
    };
    let elan = get_env("ELAN").unwrap_or_else(|| "elan".to_string());
    if is_blank(&elan) {
        return LOption::none();
    }
    let home = path(&home);
    let fields = [
        home.clone().into_obj(),
        LString::new(&elan).into_obj(),
        join_fp(&home, "bin").into_obj(),
        join_fp(&home, "toolchains").into_obj(),
    ];
    LOption::some(Obj::new_ctor(0, fields, 0).finish())
}

/// `Lake.findLakeLeanJointHome?`: the parent of the running executable's directory when `lean`
/// is next to it.
pub fn find_lake_lean_joint_home_q() -> LOption<FilePath> {
    use crate::config::module::{add_extension, join, parent};
    let Ok(app) = lean_calls::init::system::io::app_path() else {
        return LOption::none();
    };
    let Some(dir) = parent(app.to_string().as_str()) else {
        return LOption::none();
    };
    let lean = path(&add_extension(&join(&dir, "lean"), exe_extension()));
    if lean_calls::init::system::io::path_exists(&lean) {
        LOption::from_option(parent(&dir).map(|h| path(&h)))
    } else {
        LOption::none()
    }
}

/// `Lake.findLakeInstall?`: the running executable's build home, else `LAKE_HOME`.
pub fn find_lake_install_q() -> LOption<Obj> {
    if let Ok(app) = lean_calls::init::system::io::app_path()
        && let Some(lake) = lake_install_of_exe(&app)
    {
        return LOption::some(lake);
    }
    match get_env("LAKE_HOME") {
        Some(home) => LOption::some(lake_install_at(&path(&home), None).0),
        None => LOption::none(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn toolchains_name_their_directories_as_elan_does() {
        assert_eq!(
            toolchain_dir_name("leanprover/lean4:v4.36.0"),
            "leanprover--lean4---v4.36.0"
        );
    }
}
