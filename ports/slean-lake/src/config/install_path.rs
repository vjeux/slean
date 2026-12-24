//! Port of Lake's `Lake.Config.InstallPath` (`src/lake/Lake/Config/InstallPath.lean`): environment
//! booleans, toolchain directories, the paths of a Lean installation's tools and shared
//! libraries, and the detection of Elan, Lean and Lake installations. The derived instances are the
//! original's.
//! Lake code is not under a heartbeat budget.
//!
//! An `ElanInstall` holds `home`, `elan`, `binDir`, `toolchainsDir`; a `Dynlib` holds `path`,
//! `name`, `deps`, `runtimeOnlyDeps` and the `plugin` byte.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Obj, Value};
use lean_types::containers::{BoxedApi, ListApi, OptionApi};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io::OutputApi;
use lean_types::{Boxed, Option as LOption};
use slean_base::chars::trim_ascii;
use slean_base::part::Part;
use slean_base::toolchain::Toolchain;
use std::env::consts::{DLL_EXTENSION, EXE_EXTENSION};

fn path(s: &str) -> FilePath {
    FilePath::mk(LString::new(s))
}

/// `Lake.envToBool?`: `y`/`yes`/`t`/`true`/`on`/`1` or their negations, ASCII case-insensitively.
#[lean_obj::lean_export("Lake.envToBool?")]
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
#[lean_obj::lean_export("Lake.toolchain2Dir", boxed)]
pub fn toolchain2_dir(toolchain: &LString) -> FilePath {
    path(&toolchain_dir_name(toolchain.as_str()))
}

/// `Lake.ElanInstall.toolchainDir toolchain elan`: `elan.toolchainsDir / toolchain2Dir toolchain`.
#[lean_obj::lean_export("Lake.ElanInstall.toolchainDir", boxed)]
pub fn toolchain_dir(toolchain: &LString, elan: Obj) -> FilePath {
    let dir = FilePath::cast_ref(elan.ctor().expect("an ElanInstall is a structure").field(3));
    join_fp(dir, &toolchain_dir_name(toolchain.as_str()))
}

/// `sysroot / "bin" / name |>.addExtension FilePath.exeExtension`.
fn tool(sysroot: &FilePath, name: &str) -> FilePath {
    let file = crate::config::module::add_extension(name, EXE_EXTENSION);
    below(sysroot, &["bin", &file])
}

/// `Lake.leanExe`.
#[lean_obj::lean_export("Lake.leanExe")]
pub fn lean_exe(sysroot: FilePath) -> FilePath {
    tool(&sysroot, "lean")
}

/// `Lake.leanirExe`.
#[lean_obj::lean_export("Lake.leanirExe")]
pub fn leanir_exe(sysroot: FilePath) -> FilePath {
    tool(&sysroot, "leanir")
}

/// `Lake.leancExe`.
#[lean_obj::lean_export("Lake.leancExe")]
pub fn leanc_exe(sysroot: FilePath) -> FilePath {
    tool(&sysroot, "leanc")
}

/// `Lake.leantarExe`.
#[lean_obj::lean_export("Lake.leantarExe")]
pub fn leantar_exe(sysroot: FilePath) -> FilePath {
    tool(&sysroot, "leantar")
}

/// `Lake.leanArExe`.
#[lean_obj::lean_export("Lake.leanArExe")]
pub fn lean_ar_exe(sysroot: FilePath) -> FilePath {
    tool(&sysroot, "llvm-ar")
}

/// `Lake.leanCcExe`.
#[lean_obj::lean_export("Lake.leanCcExe")]
pub fn lean_cc_exe(sysroot: FilePath) -> FilePath {
    tool(&sysroot, "clang")
}

/// `Lake.leanSharedLibDir`: `bin` on Windows, else `lib/lean`.
#[lean_obj::lean_export("Lake.leanSharedLibDir")]
pub fn lean_shared_lib_dir(sysroot: FilePath) -> FilePath {
    let sub: &[&str] = match cfg!(windows) {
        true => &["bin"],
        false => &["lib", "lean"],
    };
    below(&sysroot, sub)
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

/// `leanSharedDynlibs`' library `name`, on Windows and elsewhere.
fn windows_dynlib(sysroot: &FilePath, name: &str, deps: Vec<Obj>) -> Obj {
    let file = below(sysroot, &["bin", &format!("lib{name}.dll")]);
    dynlib(file, name, deps)
}

/// See [`windows_dynlib`].
fn unix_dynlib(sysroot: &FilePath, name: &str) -> Obj {
    let file = format!("lib{name}.{DLL_EXTENSION}");
    dynlib(below(sysroot, &["lib", "lean", &file]), name, vec![])
}

fn shared_dynlibs(sysroot: &FilePath) -> Vec<Obj> {
    let lib = |name: &str, deps: Vec<Obj>| match cfg!(windows) {
        true => windows_dynlib(sysroot, name, deps),
        false => unix_dynlib(sysroot, name),
    };
    let init = lib("Init_shared", vec![]);
    let lean1 = lib("leanshared_1", vec![init.clone()]);
    let lean2 = lib("leanshared_2", vec![lean1.clone(), init.clone()]);
    let lean3 = lib(
        "leanshared_3",
        vec![lean2.clone(), lean1.clone(), init.clone()],
    );
    let lean = lib(
        "leanshared",
        vec![lean3.clone(), lean2.clone(), lean1.clone(), init.clone()],
    );
    vec![lean, lean3, lean2, lean1, init]
}

/// `Lake.leanSharedDynlibs sysroot`: `leanshared`, `leanshared_3` (new in v4.37),
/// `leanshared_2`, `leanshared_1`, `Init_shared` (with their dependencies on Windows).
#[lean_obj::lean_export("Lake.leanSharedDynlibs")]
pub fn lean_shared_dynlibs(sysroot: FilePath) -> LArray<Obj> {
    LArray::from_vec(shared_dynlibs(&sysroot))
}

/// `Lake.leanSharedDynlib sysroot`: the first of them, `leanshared`.
#[lean_obj::lean_export("Lake.leanSharedDynlib")]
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
    below(p, &[sub])
}

/// `p / a / b / …`.
fn below(p: &FilePath, subs: &[&str]) -> FilePath {
    path(&crate::config::module::join_all(
        p.to_string().as_str(),
        subs,
    ))
}

/// `Lake.lakeExe`: `lake` with the executable extension.
fn lake_exe() -> String {
    crate::config::module::add_extension("lake", EXE_EXTENSION)
}

/// `s.trimAscii.isEmpty`.
fn is_blank(s: &str) -> bool {
    trim_ascii(s).is_empty()
}

pub(crate) fn get_env(var: &str) -> Option<String> {
    lean_types::externs::init::system::io::get_env(&LString::new(var))
        .get()
        .map(|s| s.as_str().to_string())
}

/// `Lake.LeanInstall.sharedLib`: the path of its shared `Dynlib` (field 12).
#[lean_obj::lean_export("Lake.LeanInstall.sharedLib", boxed)]
pub fn lean_install_shared_lib(lean: &Obj) -> FilePath {
    fp(field(field(lean, 12), 0)).clone()
}

/// `Lake.LeanInstall.sharedLibPath`: `[binDir]` on Windows, else `[leanLibDir, systemLibDir]`.
#[lean_obj::lean_export("Lake.LeanInstall.sharedLibPath", boxed)]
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
#[lean_obj::lean_export("Lake.LeanInstall.leanCc?", boxed)]
pub fn lean_install_lean_cc_q(lean: &Obj) -> LOption<LString> {
    let c = lean.ctor().expect("a LeanInstall is a structure");
    if c.u8(0) != 0 {
        LOption::some(LString::cast_ref(c.field(14)).clone())
    } else {
        LOption::none()
    }
}

/// `Lake.LeanInstall.ccLinkFlags shared`: `ccLinkSharedFlags` (20) or `ccLinkStaticFlags` (19).
#[lean_obj::lean_export("Lake.LeanInstall.ccLinkFlags", boxed)]
pub fn lean_install_cc_link_flags(shared: bool, lean: &Obj) -> LArray<LString> {
    LArray::<LString>::cast_ref(field(lean, if shared { 20 } else { 19 })).clone()
}

/// `Lake.LakeInstall.sharedLib`: the path of its shared `Dynlib` (field 4).
#[lean_obj::lean_export("Lake.LakeInstall.sharedLib", boxed)]
pub fn lake_install_shared_lib(lake: &Obj) -> FilePath {
    fp(field(field(lake, 4), 0)).clone()
}

/// A `LakeInstall`: `home`, `srcDir`, `binDir`, `libDir`, `sharedDynlib`, `lake`.
fn lake_install(home: Obj, src: Obj, bin: Obj, lib: Obj, dynlib: Obj, lake: Obj) -> Obj {
    Obj::new_ctor(0, [home, src, bin, lib, dynlib, lake], 0).finish()
}

/// `Lake.LakeInstall.ofLean lean`: Lake inside the Lean toolchain (`libLake_shared` next to
/// Lean's shared libraries, which it depends on).
#[lean_obj::lean_export("Lake.LakeInstall.ofLean")]
pub fn lake_install_of_lean(lean: Obj) -> Obj {
    let lean = &lean;
    let (src, lib, bin) = (fp(field(lean, 2)), fp(field(lean, 3)), fp(field(lean, 6)));
    let lib_path = if cfg!(windows) {
        join_fp(bin, "libLake_shared.dll")
    } else {
        join_fp(lib, &format!("libLake_shared.{}", DLL_EXTENSION))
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
    let home_s = home.to_string();
    let its = slean_base::layout::Layout::by_default("lake", std::path::Path::new(home_s.as_str()));
    let at = |p: &std::path::Path| FilePath::mk(LString::new(&p.to_string_lossy()));
    let (bin, lib) = (join_fp(&at(&its.build), "bin"), at(&its.lib));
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
#[lean_obj::lean_export("Lake.lakeBuildHome?")]
pub fn lake_build_home_q(lake: FilePath) -> LOption<FilePath> {
    LOption::from_option(build_home(lake.to_string().as_str()).map(|h| path(&h)))
}

fn lake_install_of_exe(lake: &FilePath) -> Option<Obj> {
    let home = path(&build_home(lake.to_string().as_str())?);
    let (install, lib) = lake_install_at(&home, Some(lake.clone()));
    slean_init::system::init::system::io::path_exists(&join_fp(&lib, &Part::Olean.name("Lake")))
        .then_some(install)
}

/// `Lake.getLakeInstall? lake`: the build home of the executable, if it holds `Lake.olean`.
#[lean_obj::lean_export("Lake.getLakeInstall?", world, boxed)]
pub fn get_lake_install_q(lake: FilePath) -> LOption<Obj> {
    LOption::from_option(lake_install_of_exe(&lake))
}

/// `Lake.findElanInstall?`: from `ELAN_HOME`, and `ELAN` (default `elan`; blank disables Elan).
#[lean_obj::lean_export("Lake.findElanInstall?", world, boxed)]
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
#[lean_obj::lean_export("Lake.findLakeLeanJointHome?", world, boxed)]
pub fn find_lake_lean_joint_home_q() -> LOption<FilePath> {
    use crate::config::module::{add_extension, join, parent};
    let Ok(app) = lean_types::externs::init::system::io::app_path() else {
        return LOption::none();
    };
    let Some(dir) = parent(app.to_string().as_str()) else {
        return LOption::none();
    };
    let lean = path(&add_extension(&join(&dir, "lean"), EXE_EXTENSION));
    if slean_init::system::init::system::io::path_exists(&lean) {
        LOption::from_option(parent(&dir).map(|h| path(&h)))
    } else {
        LOption::none()
    }
}

/// `Lake.findLakeInstall?`: the running executable's build home, else `LAKE_HOME`.
#[lean_obj::lean_export("Lake.findLakeInstall?", world, boxed)]
pub fn find_lake_install_q() -> LOption<Obj> {
    if let Ok(app) = lean_types::externs::init::system::io::app_path()
        && let Some(lake) = lake_install_of_exe(&app)
    {
        return LOption::some(lake);
    }
    match get_env("LAKE_HOME") {
        Some(home) => LOption::some(lake_install_at(&path(&home), None).0),
        None => LOption::none(),
    }
}

/// `LeanInstall` with its 21 fields and the `customCc` byte.
fn lean_install(fields: [Obj; 21], custom_cc: bool) -> Obj {
    Obj::new_ctor(0, fields, 1).u8(0, custom_cc as u8).finish()
}

fn strings(a: LArray<LString>) -> Obj {
    a.into_obj()
}

/// A `LeanInstall`'s directories: `srcDir`, `leanLibDir`, `includeDir`, `systemLibDir`, `binDir`.
fn lean_dirs(sysroot: &FilePath) -> [FilePath; 5] {
    let dirs: [&[&str]; 5] = [
        &["src", "lean"],
        &["lib", "lean"],
        &["include"],
        &["lib"],
        &["bin"],
    ];
    dirs.map(|dir| below(sysroot, dir))
}

/// `{sysroot, githash, ar : LeanInstall}`: the other fields at their defaults (`cc`, custom,
/// and Lean's C and linker flags).
fn lean_install_default(sysroot: &FilePath, githash: LString, ar: FilePath) -> [Obj; 21] {
    let [src, lean_lib, include, lib, bin] = lean_dirs(sysroot).map(FilePath::into_obj);
    let c_flags = slean_lean::lean_globals::lean::compiler::ffi::GET_C_FLAGS_PRIME
        .get()
        .clone()
        .push(LString::new("-Wno-unused-command-line-argument"));
    let link_static = slean_lean::compiler_ir::compiler::ffi::get_linker_flags_prime(true);
    let link_shared = slean_lean::compiler_ir::compiler::ffi::get_linker_flags_prime(false);
    [
        sysroot.clone().into_obj(),
        githash.into_obj(),
        src,
        lean_lib,
        include,
        lib,
        bin,
        lean_exe(sysroot.clone()).into_obj(),
        leanir_exe(sysroot.clone()).into_obj(),
        leanc_exe(sysroot.clone()).into_obj(),
        leantar_exe(sysroot.clone()).into_obj(),
        lean_shared_dynlibs(sysroot.clone()).into_obj(),
        lean_shared_dynlib(sysroot.clone()),
        ar.into_obj(),
        path("cc").into_obj(),
        strings(c_flags.clone()),
        strings(link_static.clone()),
        strings(link_shared.clone()),
        strings(c_flags),
        strings(link_static),
        strings(link_shared),
    ]
}

fn concat(a: &Obj, b: &Obj) -> Obj {
    let (a, b) = (
        LArray::<LString>::cast_ref(a),
        LArray::<LString>::cast_ref(b),
    );
    let v: Vec<LString> = a.iter().chain(b.iter()).cloned().collect();
    LArray::from_vec(v).into_obj()
}

/// `LeanInstall.get sysroot collocated`: Lean's githash (the running Lake's when collocated,
/// else `lean --githash`), its `ar` (`LEAN_AR`, the bundled `llvm-ar`, `AR`, `ar`) and its C
/// compiler (`LEAN_CC`, the bundled `clang` with Lean's internal flags, `CC`, `cc`).
fn lean_install_get(sysroot: &FilePath, collocated: bool) -> Obj {
    let githash = if collocated {
        slean_init::core_data::init::meta::defs::githash()
    } else {
        let args = spawn_args(&s(&lean_exe(sysroot.clone())), &["--githash"], None);
        match slean_init::system::init::system::io::output(args, LOption::none()) {
            Ok(out) => LString::new(trim_ascii(out.stdout().as_str())),
            Err(_) => LString::new(""),
        }
    };
    let ar = if let Some(ar) = get_env("LEAN_AR") {
        path(&ar)
    } else {
        let bundled = lean_ar_exe(sysroot.clone());
        if slean_init::system::init::system::io::path_exists(&bundled) {
            bundled
        } else {
            path(&get_env("AR").unwrap_or_else(|| "ar".to_string()))
        }
    };
    let mut f = lean_install_default(sysroot, githash, ar);
    let custom = |f: &mut [Obj; 21], cc: &str| f[14] = path(cc).into_obj();
    if let Some(cc) = get_env("LEAN_CC") {
        custom(&mut f, &cc);
        return lean_install(f, true);
    }
    let bundled = lean_cc_exe(sysroot.clone());
    if slean_init::system::init::system::io::path_exists(&bundled) {
        let link =
            slean_lean::compiler_ir::compiler::ffi::get_internal_linker_flags(sysroot).into_obj();
        f[14] = bundled.into_obj();
        f[18] = concat(
            &f[15],
            &slean_lean::compiler_ir::compiler::ffi::get_internal_c_flags(sysroot).into_obj(),
        );
        f[19] = concat(&link, &f[16]);
        f[20] = concat(&link, &f[17]);
        return lean_install(f, false);
    }
    // spec 035 FR4, DEC-9: the host's compiler, `CC` else a `clang` on the path else `cc`
    // (Lake's `cc`), as `leanc` runs it.
    custom(&mut f, &slean_ir::leanc::host_cc(&get_env));
    lean_install(f, true)
}

/// `Lake.LeanInstall.get sysroot collocated`.
#[lean_obj::lean_export("Lake.LeanInstall.get", world, boxed)]
pub fn lean_install_get_port(sysroot: FilePath, collocated: bool) -> Obj {
    lean_install_get(&sysroot, collocated)
}

fn s(p: &FilePath) -> String {
    p.to_string().as_str().to_string()
}

/// `{cmd, args, cwd := dir}` with the other `SpawnArgs` fields at their defaults.
fn spawn_args(
    cmd: &str,
    args: &[&str],
    dir: Option<&FilePath>,
) -> lean_types::init::system::io::SpawnArgs {
    use lean_types::init::system::io::{
        SpawnArgs, SpawnArgsApi, Stdio, StdioConfig, StdioConfigApi,
    };
    let cfg = StdioConfig::mk(Stdio::Inherit, Stdio::Inherit, Stdio::Inherit);
    let args = LArray::from_vec(args.iter().map(|a| LString::new(a)).collect());
    SpawnArgs::mk(
        cfg,
        LString::new(cmd),
        args,
        LOption::from_option(dir.cloned()),
        LArray::new(),
        true,
        false,
    )
}

fn lean_sysroot(lean: &str, dir: Option<&FilePath>) -> Option<FilePath> {
    match slean_init::system::init::system::io::output(
        spawn_args(lean, &["--print-prefix"], dir),
        LOption::none(),
    ) {
        Ok(out) if out.exit_code() == 0 => Some(path(trim_ascii(out.stdout().as_str()))),
        _ => None,
    }
}

/// `Lake.findLeanSysroot? lean`: what `lean --print-prefix` prints, when it succeeds.
#[lean_obj::lean_export("Lake.findLeanSysroot?", world, boxed)]
pub fn find_lean_sysroot_q(lean: LString) -> LOption<FilePath> {
    LOption::from_option(lean_sysroot(lean.as_str(), None))
}

/// `Lake.findLeanCmdInstall? lean`.
#[lean_obj::lean_export("Lake.findLeanCmdInstall?", world, boxed)]
pub fn find_lean_cmd_install_q(lean: LString) -> LOption<Obj> {
    let root = lean_sysroot(lean.as_str(), None);
    LOption::from_option(root.map(|r| lean_install_get(&r, false)))
}

/// Where `Lake.findLeanInstall?` finds Lean; `LEAN`, or the `lean` in `PATH`, is asked in the directory `dir`.
fn lean_root_of_env(dir: Option<&FilePath>) -> Option<FilePath> {
    if let Some(sysroot) = get_env("LEAN_SYSROOT") {
        return Some(path(&sysroot));
    }
    let lean = match get_env("LEAN") {
        Some(lean) if is_blank(&lean) => return None,
        Some(lean) => lean,
        None => "lean".to_string(),
    };
    lean_sysroot(&lean, dir)
}

/// Whether `LAKE_OVERRIDE_LEAN` asks for another Lean than the one Lake is installed with.
fn overridden() -> bool {
    get_env("LAKE_OVERRIDE_LEAN")
        .and_then(|v| env_to_bool_q(LString::new(&v)).get().map(|b| b.get()))
        .unwrap_or(false)
}

/// spec 031 FR130: where the Lean that Lake builds with is installed, as [`find_install_q`] finds it: beside
/// this program, whatever `LEAN_SYSROOT` says (another Lake's `lake env` leaves it set), unless
/// `LAKE_OVERRIDE_LEAN` is; else as [`lean_root_of_env`] does in the directory `dir`.
pub fn lean_root(dir: Option<&std::path::Path>) -> Option<Toolchain> {
    let joint = find_lake_lean_joint_home_q().get().cloned();
    let dir = dir.map(|d| path(&d.to_string_lossy()));
    let root = joint
        .filter(|_| !overridden())
        .or_else(|| lean_root_of_env(dir.as_ref()));
    root.map(|r| Toolchain::at(r.to_string().as_str()))
}

/// `Lake.findLeanInstall?`: `LEAN_SYSROOT`, else the sysroot of `LEAN` (blank disables Lean) or
/// of the `lean` in `PATH`.
#[lean_obj::lean_export("Lake.findLeanInstall?", world, boxed)]
pub fn find_lean_install_q() -> LOption<Obj> {
    LOption::from_option(lean_root_of_env(None).map(|r| lean_install_get(&r, false)))
}

/// `Lake.findInstall?`: Elan, then Lean and Lake as one installation when `lake` sits next to
/// `lean` (unless `LAKE_OVERRIDE_LEAN`), else each found on its own.
#[lean_obj::lean_export("Lake.findInstall?", world, boxed)]
pub fn find_install_q()
-> lean_types::Prod<LOption<Obj>, lean_types::Prod<LOption<Obj>, LOption<Obj>>> {
    let elan = find_elan_install_q().into_obj();
    let (lean, lake) = match find_lake_lean_joint_home_q().get() {
        Some(sysroot) => {
            if overridden() {
                let bare = lean_install(
                    lean_install_default(sysroot, LString::new(""), path("ar")),
                    true,
                );
                let lake = lake_install_of_lean(bare);
                (
                    find_lean_install_q().into_obj(),
                    LOption::some(lake).into_obj(),
                )
            } else {
                let lean = lean_install_get(sysroot, true);
                let lake = lake_install_of_lean(lean.clone());
                (
                    LOption::some(lean).into_obj(),
                    LOption::some(lake).into_obj(),
                )
            }
        }
        None => (
            find_lean_install_q().into_obj(),
            find_lake_install_q().into_obj(),
        ),
    };
    let inner = Obj::new_ctor(0, [lean, lake], 0).finish();
    lean_types::Prod::from_obj(Obj::new_ctor(0, [elan, inner], 0).finish())
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn toolchains_name_their_directories_as_elan_does() {
        assert_eq!(
            toolchain_dir_name("leanprover/lean4:v4.37.0"),
            "leanprover--lean4---v4.37.0"
        );
    }

    /// spec 035 FR11: each path of an installation has the system's separator alone, as Lean's `/` on paths gives it: what
    /// `lake env` prints and what the C compiler is given. (On Windows a `/` stood in six of `lake env`'s variables.)
    #[test]
    fn an_installation_s_paths_have_one_separator() {
        let sep = std::path::MAIN_SEPARATOR;
        let at = |parts: &[&str]| format!("{sep}t{sep}{}", parts.join(&sep.to_string()));
        let root = path(&at(&[""]).trim_end_matches(sep).to_owned());
        assert_eq!(s(&root), format!("{sep}t"));
        let exe = |name: &str| at(&["bin", &format!("{name}{}", std::env::consts::EXE_SUFFIX)]);
        assert_eq!(s(&lean_exe(root.clone())), exe("lean"));
        assert_eq!(s(&lean_ar_exe(root.clone())), exe("llvm-ar"));

        let lib = at(&["lib", "lean"]);
        let want = [
            at(&["src", "lean"]),
            lib.clone(),
            at(&["include"]),
            at(&["lib"]),
            at(&["bin"]),
        ];
        assert_eq!(lean_dirs(&root).map(|dir| s(&dir)), want);
        let shared = if cfg!(windows) { at(&["bin"]) } else { lib };
        assert_eq!(s(&lean_shared_lib_dir(root.clone())), shared);
        for library in shared_dynlibs(&root) {
            let file = s(fp(field(&library, 0)));
            assert!(file.starts_with(&format!("{shared}{sep}lib")), "{file}");
        }
        // (both forms on every system, as the two functions of Lean's that make them have it)
        let library = |made: Obj| s(fp(field(&made, 0)));
        let init = library(windows_dynlib(&root, "Init_shared", vec![]));
        assert_eq!(init, at(&["bin", "libInit_shared.dll"]));
        let init = library(unix_dynlib(&root, "Init_shared"));
        assert_eq!(
            init,
            at(&["lib", "lean", &format!("libInit_shared.{DLL_EXTENSION}")])
        );
        // (elan's toolchains, where Lake's cache is)
        let elan = ["e", "elan", "e/bin", "/e/toolchains"].map(|f| path(f).into_obj());
        let elan = Obj::new_ctor(0, elan, 0).finish();
        let toolchain = toolchain_dir(&LString::new("a/b:c"), elan);
        assert_eq!(s(&toolchain), format!("/e/toolchains{sep}a--b---c"));
    }
}

// ----- The file-name constants and the private steps of `toolchain2Dir`, `leanSharedDynlibs`
// and `LeanInstall.get`.

/// `Lake.leanSharedLib`: `libleanshared` with the shared library extension.
#[lean_obj::lean_export("Lake.leanSharedLib", module = "Lake.Config.InstallPath")]
pub fn lean_shared_lib() -> FilePath {
    path(&crate::config::module::add_extension(
        "libleanshared",
        DLL_EXTENSION,
    ))
}

/// `Lake.initSharedLib` (deprecated): `libInit_shared` with the shared library extension.
#[lean_obj::lean_export("Lake.initSharedLib", module = "Lake.Config.InstallPath")]
pub fn lake_init_shared_lib() -> FilePath {
    path(&crate::config::module::add_extension(
        "libInit_shared",
        DLL_EXTENSION,
    ))
}

/// `Lake.lakeExe`.
#[lean_obj::lean_export("Lake.lakeExe", module = "Lake.Config.InstallPath")]
pub fn lake_exe_port() -> FilePath {
    path(&lake_exe())
}

/// `Lake.LeanInstall.initSharedLib self`: `initSharedLib` in Lean's shared library directory.
#[lean_obj::lean_export("Lake.LeanInstall.initSharedLib")]
pub fn lean_install_init_shared_lib(lean: Obj) -> FilePath {
    let dir = lean_shared_lib_dir(fp(field(&lean, 0)).clone());
    join_fp(&dir, lake_init_shared_lib().to_string().as_str())
}

/// `toolchain2Dir.go toolchain acc pos`: the rest of the toolchain from byte `pos`, converted.
#[lean_obj::lean_export("_private.Lake.Config.InstallPath.0.Lake.toolchain2Dir.go", boxed)]
pub fn toolchain2_dir_go(
    toolchain: &LString,
    acc: LString,
    pos: lean_types::init::prelude::PosRaw,
) -> FilePath {
    use lean_types::init::prelude::PosRawApi;
    // (`pos.get'` and `pos.next'`: a position inside a character has the default one, `A`, and the next is a byte on)
    let at = pos
        .byte_idx()
        .saturating_usize()
        .min(toolchain.as_str().len());
    let rest = &toolchain.as_bytes()[at..];
    let inside = rest.iter().take_while(|b| (**b as i8) < -0x40).count();
    let text = str::from_utf8(&rest[inside..]).expect("a string from the start of a character on");
    let default = "A".repeat(inside);
    path(&format!(
        "{}{default}{}",
        acc.as_str(),
        toolchain_dir_name(text)
    ))
}

/// `leanSharedDynlibs.unixLib sysroot name _`: in `lib/lean`, with no dependencies.
#[lean_obj::lean_export(
    "_private.Lake.Config.InstallPath.0.Lake.leanSharedDynlibs.unixLib",
    boxed,
    red_arg(x0, x1)
)]
pub fn shared_unix_lib(sysroot: FilePath, name: LString, _deps: &LArray<Obj>) -> Obj {
    unix_dynlib(&sysroot, name.as_str())
}

/// `leanSharedDynlibs.winLib sysroot name deps`: in `bin`, linked to its dependencies.
#[lean_obj::lean_export("_private.Lake.Config.InstallPath.0.Lake.leanSharedDynlibs.winLib")]
pub fn shared_win_lib(sysroot: FilePath, name: LString, deps: LArray<Obj>) -> Obj {
    windows_dynlib(&sysroot, name.as_str(), deps.iter().cloned().collect())
}

/// `leanSharedDynlibs.libs f`: `leanshared`, `leanshared_3` (new in v4.37), `leanshared_2`,
/// `leanshared_1` and `Init_shared` made by `f name deps`.
#[lean_obj::lean_export("_private.Lake.Config.InstallPath.0.Lake.leanSharedDynlibs.libs")]
pub fn shared_libs(f: Obj) -> LArray<Obj> {
    let f = lean_obj::closure::Closure::cast_ref(&f);
    let mk = |name: &str, deps: Vec<Obj>| {
        f.apply2(
            LString::new(name).into_obj(),
            LArray::from_vec(deps).into_obj(),
        )
    };
    let init = mk("Init_shared", vec![]);
    let lean1 = mk("leanshared_1", vec![init.clone()]);
    let lean2 = mk("leanshared_2", vec![lean1.clone(), init.clone()]);
    let lean3 = mk(
        "leanshared_3",
        vec![lean2.clone(), lean1.clone(), init.clone()],
    );
    let lean = mk(
        "leanshared",
        vec![lean3.clone(), lean2.clone(), lean1.clone(), init.clone()],
    );
    LArray::from_vec(vec![lean, lean3, lean2, lean1, init])
}

/// `LeanInstall.get.getGithash sysroot`: `lean --githash`, trimmed; `""` if it cannot run.
#[lean_obj::lean_export(
    "_private.Lake.Config.InstallPath.0.Lake.LeanInstall.get.getGithash",
    world,
    boxed
)]
pub fn get_githash(sysroot: FilePath) -> LString {
    let args = spawn_args(&s(&lean_exe(sysroot)), &["--githash"], None);
    match slean_init::system::init::system::io::output(args, LOption::none()) {
        Ok(out) => LString::new(trim_ascii(out.stdout().as_str())),
        Err(_) => LString::new(""),
    }
}

/// `LeanInstall.get.findAr sysroot`: `LEAN_AR`, the bundled `llvm-ar`, `AR`, then `ar`.
#[lean_obj::lean_export(
    "_private.Lake.Config.InstallPath.0.Lake.LeanInstall.get.findAr",
    world,
    boxed
)]
pub fn find_ar(sysroot: FilePath) -> FilePath {
    if let Some(ar) = get_env("LEAN_AR") {
        return path(&ar);
    }
    let bundled = lean_ar_exe(sysroot);
    if slean_init::system::init::system::io::path_exists(&bundled) {
        bundled
    } else {
        path(&get_env("AR").unwrap_or_else(|| "ar".to_string()))
    }
}

fn install_fields(i: &Obj) -> ([Obj; 21], bool) {
    let c = i.ctor().expect("a LeanInstall");
    (std::array::from_fn(|k| c.field(k).clone()), c.u8(0) != 0)
}

/// `LeanInstall.get.withCustomCc i cc`: `{i with cc}`.
#[lean_obj::lean_export("_private.Lake.Config.InstallPath.0.Lake.LeanInstall.get.withCustomCc")]
pub fn with_custom_cc(i: Obj, cc: LString) -> Obj {
    let (mut f, custom) = install_fields(&i);
    f[14] = path(cc.as_str()).into_obj();
    lean_install(f, custom)
}

/// `LeanInstall.get.withInternalCc sysroot i cc`: the bundled compiler, with Lean's internal C
/// and linker flags.
#[lean_obj::lean_export(
    "_private.Lake.Config.InstallPath.0.Lake.LeanInstall.get.withInternalCc",
    boxed
)]
pub fn with_internal_cc(sysroot: &FilePath, i: Obj, cc: FilePath) -> Obj {
    let (mut f, _) = install_fields(&i);
    let link =
        slean_lean::compiler_ir::compiler::ffi::get_internal_linker_flags(sysroot).into_obj();
    f[14] = cc.into_obj();
    f[18] = concat(
        &f[15],
        &slean_lean::compiler_ir::compiler::ffi::get_internal_c_flags(sysroot).into_obj(),
    );
    f[19] = concat(&link, &f[16]);
    f[20] = concat(&link, &f[17]);
    lean_install(f, false)
}

/// `LeanInstall.get.setCc sysroot i`: `LEAN_CC`, the bundled `clang`, `CC`, then `cc`.
#[lean_obj::lean_export(
    "_private.Lake.Config.InstallPath.0.Lake.LeanInstall.get.setCc",
    world,
    boxed
)]
pub fn set_cc(sysroot: FilePath, i: Obj) -> Obj {
    if let Some(cc) = get_env("LEAN_CC") {
        return with_custom_cc(i, LString::new(&cc));
    }
    let bundled = lean_cc_exe(sysroot.clone());
    if slean_init::system::init::system::io::path_exists(&bundled) {
        return with_internal_cc(&sysroot, i, bundled);
    }
    // spec 035 FR4, DEC-9: as `lean_install_get`.
    with_custom_cc(i, LString::new(&slean_ir::leanc::host_cc(&get_env)))
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

lean_obj::import! {
    pap fn repr_elan_install_pap() -> lean_obj::closure::Closure = "l_Lake_instReprElanInstall_repr___boxed" / 2;
    pap fn repr_lake_install_pap() -> lean_obj::closure::Closure = "l_Lake_instReprLakeInstall_repr___boxed" / 2;
    pap fn repr_lean_install_pap() -> lean_obj::closure::Closure = "l_Lake_instReprLeanInstall_repr___boxed" / 2;
}

/// `p / s`.
fn join_str(p: FilePath, s: &str) -> FilePath {
    slean_init::system::init::system::file_path::join(p, FilePath::mk(LString::new(s)))
}

/// `p / q`.
fn join_path(p: FilePath, q: FilePath) -> FilePath {
    slean_init::system::init::system::file_path::join(p, q)
}

fn empty_path() -> FilePath {
    FilePath::mk(LString::new(""))
}

/// `Lake.instReprElanInstall` (derived).
pub fn inst_repr_elan_install() -> Obj {
    repr_elan_install_pap().into_obj()
}

/// `Lake.instReprLakeInstall` (derived).
pub fn inst_repr_lake_install() -> Obj {
    repr_lake_install_pap().into_obj()
}

/// `Lake.instReprLeanInstall` (derived).
pub fn inst_repr_lean_install() -> Obj {
    repr_lean_install_pap().into_obj()
}

/// `Lake.instInhabitedElanInstall.default` and `Lake.instInhabitedElanInstall`: the derived
/// `{ home := "", elan := "" }` with the default directories (`home / "bin"`,
/// `home / "toolchains"`).
pub fn inst_inhabited_elan_install() -> Obj {
    Obj::new_ctor(
        0,
        [
            empty_path().into_obj(),
            empty_path().into_obj(),
            join_str(empty_path(), "bin").into_obj(),
            join_str(empty_path(), "toolchains").into_obj(),
        ],
        0,
    )
    .finish()
}

/// `Lake.instInhabitedLeanInstall.default` and `Lake.instInhabitedLeanInstall`: the derived
/// `{ sysroot := "" }` with every other field's default (the paths under the empty sysroot, the
/// FFI flags, `ar`, `cc` and `customCc := true`).
pub fn inst_inhabited_lean_install() -> Obj {
    let sysroot = empty_path;
    let c_flags = || {
        slean_lean::lean_globals::lean::compiler::ffi::GET_C_FLAGS_PRIME
            .get()
            .clone()
            .push(LString::new("-Wno-unused-command-line-argument"))
    };
    let link_flags = |s: bool| slean_lean::compiler_ir::compiler::ffi::get_linker_flags_prime(s);
    let fields = [
        sysroot().into_obj(),
        LString::new("").into_obj(),
        join_str(join_str(sysroot(), "src"), "lean").into_obj(),
        join_str(join_str(sysroot(), "lib"), "lean").into_obj(),
        join_str(sysroot(), "include").into_obj(),
        join_str(sysroot(), "lib").into_obj(),
        join_str(sysroot(), "bin").into_obj(),
        lean_exe(sysroot()).into_obj(),
        leanir_exe(sysroot()).into_obj(),
        leanc_exe(sysroot()).into_obj(),
        leantar_exe(sysroot()).into_obj(),
        lean_shared_dynlibs(sysroot()).into_obj(),
        lean_shared_dynlib(sysroot()),
        LString::new("ar").into_obj(),
        LString::new("cc").into_obj(),
        c_flags().into_obj(),
        link_flags(true).into_obj(),
        link_flags(false).into_obj(),
        c_flags().into_obj(),
        link_flags(true).into_obj(),
        link_flags(false).into_obj(),
    ];
    Obj::new_ctor(0, fields, 1).u8(0, 1).finish()
}

/// `Lake.instInhabitedLakeInstall.default` and `Lake.instInhabitedLakeInstall`: the derived
/// `{ home := "" }` with the default directories, the `Lake` shared library and the `lake`
/// executable under them.
pub fn inst_inhabited_lake_install() -> Obj {
    use crate::config::defaults;
    let home = empty_path;
    let bin_dir = || {
        join_path(
            join_path(home(), defaults::default_build_dir()),
            defaults::default_bin_dir(),
        )
    };
    let lib_dir = || {
        join_path(
            join_path(home(), defaults::default_build_dir()),
            defaults::default_lean_lib_dir(),
        )
    };
    let lib_name = crate::util::native_lib::name_to_shared_lib(&LString::new("Lake"), false);
    let dynlib = Obj::new_ctor(
        0,
        [
            join_path(lib_dir(), FilePath::mk(lib_name)).into_obj(),
            LString::new("Lake").into_obj(),
            LArray::<Obj>::new().into_obj(),
            LArray::<Obj>::new().into_obj(),
        ],
        1,
    )
    .u8(0, 0)
    .finish();
    let lake_exe = slean_init::system::init::system::file_path::add_extension(
        FilePath::mk(LString::new("lake")),
        slean_init::lean_globals::init::system::file_path::EXE_EXTENSION.get(),
    );
    Obj::new_ctor(
        0,
        [
            home().into_obj(),
            home().into_obj(),
            bin_dir().into_obj(),
            lib_dir().into_obj(),
            dynlib,
            join_path(bin_dir(), lake_exe).into_obj(),
        ],
        0,
    )
    .finish()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lake_leancexe(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_leancExe";
        fn f_l_lake_leanexe(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_leanExe";
        fn f_l_lake_leanirexe(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_leanirExe";
        fn f_l_lake_leanshareddynlib(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_leanSharedDynlib";
        fn f_l_lake_leanshareddynlibs(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_leanSharedDynlibs";
        fn f_l_lake_leantarexe(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_leantarExe";
        fn f_l_lake_nametosharedlib(a0: &lean_obj::Obj, a1: u8) -> lean_obj::Obj = "l_Lake_nameToSharedLib";
        fn f_l_lean_compiler_ffi_getlinkerflags_x27(a0: u8) -> lean_obj::Obj = "l_Lean_Compiler_FFI_getLinkerFlags_x27";
        fn f_l_system_filepath_addextension(a0: lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_System_FilePath_addExtension";
        fn f_l_system_filepath_join(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_System_FilePath_join";
    }
    lean_obj::global! {
        pub static G_L_LAKE_DEFAULTBINDIR: lean_obj::Obj = "l_Lake_defaultBinDir";
        pub static G_L_LAKE_DEFAULTBUILDDIR: lean_obj::Obj = "l_Lake_defaultBuildDir";
        pub static G_L_LAKE_DEFAULTLEANLIBDIR: lean_obj::Obj = "l_Lake_defaultLeanLibDir";
        pub static G_L_LEAN_COMPILER_FFI_GETCFLAGS_X27: lean_obj::Obj = "l_Lean_Compiler_FFI_getCFlags_x27";
        pub static G_L_SYSTEM_FILEPATH_EXEEXTENSION: lean_obj::Obj = "l_System_FilePath_exeExtension";
    }
    lean_obj::lean_const! { pub(crate) c_l_lake_instinhabitedelaninstall_default_closed_0 "Lake.instInhabitedElanInstall.default._closed_0" = { s("") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instInhabitedLakeInstall", module = "Lake.Config.InstallPath")] pub c_l_lake_instinhabitedlakeinstall "Lake.instInhabitedLakeInstall" = { c_l_lake_instinhabitedlakeinstall_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instInhabitedLakeInstall.default", module = "Lake.Config.InstallPath")] pub c_l_lake_instinhabitedlakeinstall_default "Lake.instInhabitedLakeInstall.default" = {
        let v268_x_1 = G_L_SYSTEM_FILEPATH_EXEEXTENSION.get().clone();
        let v268_x_2 = s("lake");
        let v214_x_1 = f_l_system_filepath_addextension(v268_x_2.clone(), &v268_x_1);
        let v214_x_2 = c_l_lake_instinhabitedlakeinstall_default_closed_1();
        let v215_x_1 = f_l_system_filepath_join(v214_x_2.clone(), v214_x_1.clone());
        let _x_1 = nat(0);
        let v213_x_1 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v213_x_2 = 0u8;
        let v213_x_3 = c_l_lake_instinhabitedlakeinstall_default_closed_3();
        let v211_x_1 = 0u8;
        let v211_x_2 = c_l_lake_instinhabitedlakeinstall_default_closed_3();
        let v212_x_1 = f_l_lake_nametosharedlib(&v211_x_2, v211_x_1);
        let v212_x_2 = c_l_lake_instinhabitedlakeinstall_default_closed_2();
        let v213_x_4 = f_l_system_filepath_join(v212_x_2.clone(), v212_x_1.clone());
        let v215_x_2 = ctor(0, [v213_x_4.clone(), v213_x_3.clone(), v213_x_1.clone(), v213_x_1.clone()], 1).u8(0, v213_x_2).finish();
        let v215_x_3 = c_l_lake_instinhabitedlakeinstall_default_closed_2();
        let v215_x_4 = c_l_lake_instinhabitedlakeinstall_default_closed_1();
        let v215_x_5 = c_l_lake_instinhabitedelaninstall_default_closed_0();
        ctor(0, [v215_x_5.clone(), v215_x_5.clone(), v215_x_4.clone(), v215_x_3.clone(), v215_x_2.clone(), v215_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_instinhabitedlakeinstall_default_closed_0 "Lake.instInhabitedLakeInstall.default._closed_0" = {
        let x_1 = G_L_LAKE_DEFAULTBUILDDIR.get().clone();
        let x_2 = c_l_lake_instinhabitedelaninstall_default_closed_0();
        f_l_system_filepath_join(x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_instinhabitedlakeinstall_default_closed_1 "Lake.instInhabitedLakeInstall.default._closed_1" = {
        let x_1 = G_L_LAKE_DEFAULTBINDIR.get().clone();
        let x_2 = c_l_lake_instinhabitedlakeinstall_default_closed_0();
        f_l_system_filepath_join(x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_instinhabitedlakeinstall_default_closed_2 "Lake.instInhabitedLakeInstall.default._closed_2" = {
        let x_1 = G_L_LAKE_DEFAULTLEANLIBDIR.get().clone();
        let x_2 = c_l_lake_instinhabitedlakeinstall_default_closed_0();
        f_l_system_filepath_join(x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_instinhabitedlakeinstall_default_closed_3 "Lake.instInhabitedLakeInstall.default._closed_3" = { s("Lake") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instInhabitedLeanInstall", module = "Lake.Config.InstallPath")] pub c_l_lake_instinhabitedleaninstall "Lake.instInhabitedLeanInstall" = { c_l_lake_instinhabitedleaninstall_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instInhabitedLeanInstall.default", module = "Lake.Config.InstallPath")] pub c_l_lake_instinhabitedleaninstall_default "Lake.instInhabitedLeanInstall.default" = {
        let v226_x_1 = 0u8;
        let v227_x_1 = f_l_lean_compiler_ffi_getlinkerflags_x27(v226_x_1);
        let v225_x_1 = 1u8;
        let v227_x_2 = f_l_lean_compiler_ffi_getlinkerflags_x27(v225_x_1);
        let v224_x_1 = s("-Wno-unused-command-line-argument");
        let v224_x_2 = G_L_LEAN_COMPILER_FFI_GETCFLAGS_X27.get().clone();
        let v227_x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v224_x_2.clone()).push(v224_x_1.clone()));
        let v227_x_4 = 1u8;
        let v227_x_5 = s("cc");
        let v227_x_6 = s("ar");
        let v220_x_1 = c_l_lake_instinhabitedelaninstall_default_closed_0();
        let v227_x_7 = f_l_lake_leanshareddynlib(v220_x_1.clone());
        let v219_x_1 = c_l_lake_instinhabitedelaninstall_default_closed_0();
        let v227_x_8 = f_l_lake_leanshareddynlibs(v219_x_1.clone());
        let v218_x_1 = c_l_lake_instinhabitedelaninstall_default_closed_0();
        let v227_x_9 = f_l_lake_leantarexe(v218_x_1.clone());
        let v234_x_1 = c_l_lake_instinhabitedelaninstall_default_closed_0();
        let v227_x_10 = f_l_lake_leancexe(v234_x_1.clone());
        let v233_x_1 = c_l_lake_instinhabitedelaninstall_default_closed_0();
        let v227_x_11 = f_l_lake_leanirexe(v233_x_1.clone());
        let v232_x_1 = c_l_lake_instinhabitedelaninstall_default_closed_0();
        let v227_x_12 = f_l_lake_leanexe(v232_x_1.clone());
        let v208_x_1 = s("bin");
        let v208_x_2 = c_l_lake_instinhabitedelaninstall_default_closed_0();
        let v227_x_13 = f_l_system_filepath_join(v208_x_2.clone(), v208_x_1.clone());
        let v227_x_14 = c_l_lake_instinhabitedleaninstall_default_closed_3();
        let v231_x_1 = s("include");
        let v231_x_2 = c_l_lake_instinhabitedelaninstall_default_closed_0();
        let v227_x_15 = f_l_system_filepath_join(v231_x_2.clone(), v231_x_1.clone());
        let v229_x_1 = c_l_lake_leanexe_closed_0();
        let v229_x_2 = c_l_lake_instinhabitedleaninstall_default_closed_3();
        let v227_x_16 = f_l_system_filepath_join(v229_x_2.clone(), v229_x_1.clone());
        let v228_x_1 = c_l_lake_leanexe_closed_0();
        let v217_x_1 = s("src");
        let v217_x_2 = c_l_lake_instinhabitedelaninstall_default_closed_0();
        let v228_x_2 = f_l_system_filepath_join(v217_x_2.clone(), v217_x_1.clone());
        let v227_x_17 = f_l_system_filepath_join(v228_x_2.clone(), v228_x_1.clone());
        let v227_x_18 = c_l_lake_instinhabitedelaninstall_default_closed_0();
        ctor(0, [v227_x_18.clone(), v227_x_18.clone(), v227_x_17.clone(), v227_x_16.clone(), v227_x_15.clone(), v227_x_14.clone(), v227_x_13.clone(), v227_x_12.clone(), v227_x_11.clone(), v227_x_10.clone(), v227_x_9.clone(), v227_x_8.clone(), v227_x_7.clone(), v227_x_6.clone(), v227_x_5.clone(), v227_x_3.clone(), v227_x_2.clone(), v227_x_1.clone(), v227_x_3.clone(), v227_x_2.clone(), v227_x_1.clone()], 1).u8(0, v227_x_4).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_instinhabitedleaninstall_default_closed_3 "Lake.instInhabitedLeanInstall.default._closed_3" = {
        let x_1 = s("lib");
        let x_2 = c_l_lake_instinhabitedelaninstall_default_closed_0();
        f_l_system_filepath_join(x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_leanexe_closed_0 "Lake.leanExe._closed_0" = { s("lean") } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "install_path/derived.rs"]
pub mod derived;
