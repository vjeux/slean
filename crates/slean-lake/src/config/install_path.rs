//! Port of Lake's `Lake.Config.InstallPath` (`src/lake/Lake/Config/InstallPath.lean`): environment
//! booleans, toolchain directories and the paths of a Lean installation's tools and shared
//! libraries. The installation structures' detection (`findElanInstall?`, `findLeanInstall?`, ...)
//! and the derived instances are the original's. Lake code is not under a heartbeat budget.
//!
//! An `ElanInstall` holds `home`, `elan`, `binDir`, `toolchainsDir`; a `Dynlib` holds `path`,
//! `name`, `deps`, `runtimeOnlyDeps` and the `plugin` byte.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Obj, Value};
use lean_types::containers::{BoxedApi, OptionApi};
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
