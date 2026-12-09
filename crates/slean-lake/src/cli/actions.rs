//! Port of Lake's `Lake.CLI.Actions` (`src/lake/Lake/CLI/Actions.lean`), its package actions
//! that need no build: packing, unpacking and uploading a package's build archive, and the
//! resolution of a test or lint driver (`pkg/driver` or `driver`). The ones that build first
//! (`exe`, `test`, `lint`, `evalLeanFile`, `env`) stay the original's. Lake code is not under
//! a heartbeat budget.
//!
//! Layouts: a `Package` holds `baseName` (1), `buildArchive` (21) among its 24 fields; a `LogIO`
//! result is an `EResult` (see `crate::util::elog`); `LakeT IO` takes the `Lake.Context`, which
//! is the workspace (an `Opaque` single-field structure).

#![forbid(unsafe_code)]

use crate::util::elog::{INFO, Log};
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io::{SpawnArgs, SpawnArgsApi, StdioConfig, StdioConfigApi};
use lean_types::init::system::io_error::{Error as IoError, ErrorApi};

lean_obj::import! {
    /// `Lake.tar` (LogIO)
    fn tar(dir: FilePath, file: FilePath, gzip: u8, exclude: &Obj, log: Obj) -> Obj = "l_Lake_tar";
    /// `Lake.untar` (LogIO)
    fn untar(file: FilePath, dir: FilePath, gzip: u8, log: Obj) -> Obj = "l_Lake_untar";
    /// `Lake.proc` (LogIO)
    fn proc(args: SpawnArgs, quiet: u8, input: &Obj, log: Obj) -> Obj = "l_Lake_proc";
    /// `Lake.Package.buildDir`
    fn pkg_build_dir(pkg: Obj) -> FilePath = "l_Lake_Package_buildDir";
    /// `Lake.Package.buildArchiveFile`
    fn pkg_build_archive_file(pkg: Obj) -> FilePath = "l_Lake_Package_buildArchiveFile";
    /// `Lake.Package.releaseRepo?`
    fn pkg_release_repo(pkg: &Obj) -> Obj = "l_Lake_Package_releaseRepo_x3f";
    /// `Lake.Workspace.findPackageByName?`
    fn ws_find_package(name: Obj, ws: Obj) -> Obj = "l_Lake_Workspace_findPackageByName_x3f";
    /// `String.toName`
    fn string_to_name(s: LString) -> Obj = "l_String_toName";
    /// `Lean.Name.toString`
    fn name_to_string(n: Name, escape: u8) -> LString = "l_Lean_Name_toString";
}

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a constructor object").field(i)
}

fn path_str(p: &FilePath) -> String {
    p.to_string().as_str().to_string()
}

/// `pkg.prettyName`: its base name, unescaped.
fn pretty_name(pkg: &Obj) -> String {
    name_to_string(Name::cast_ref(field(pkg, 1)).clone(), 0)
        .as_str()
        .to_string()
}

/// A `LogIO` result's failure (an `EResult.error`).
fn failed(r: &Obj) -> bool {
    r.ctor().is_some_and(|c| c.tag() != 0)
}

/// The log after an `ok` `LogIO` result.
fn log_of(r: &Obj) -> Obj {
    field(r, 1).clone()
}

/// `Lake.Package.pack pkg file`: the build directory archived into `file`, a `LogIO` computation.
pub fn pack(pkg: Obj, file: FilePath, log: Obj) -> Obj {
    let mut l = Log::of(log);
    l.push(INFO, &format!("packing {}", path_str(&file)));
    tar(
        pkg_build_dir(pkg),
        file,
        1,
        &LArray::<Obj>::new().into_obj(),
        l.take(),
    )
}

/// `Lake.Package.unpack pkg file`: `file` unpacked into the build directory.
pub fn unpack(pkg: Obj, file: FilePath, log: Obj) -> Obj {
    let mut l = Log::of(log);
    l.push(INFO, &format!("unpacking {}", path_str(&file)));
    untar(file, pkg_build_dir(pkg), 1, l.take())
}

/// `Lake.Package.uploadRelease pkg tag`: the package packed, then its archive uploaded to the
/// GitHub release `tag` (`gh release upload`).
pub fn upload_release(pkg: Obj, tag: LString, log: Obj) -> Obj {
    let file = pkg_build_archive_file(pkg.clone());
    let r = pack(pkg.clone(), file.clone(), log);
    if failed(&r) {
        return r;
    }
    let mut l = Log::of(log_of(&r));
    l.push(
        INFO,
        &format!(
            "uploading {}:{}",
            tag.as_str(),
            LString::cast_ref(field(&pkg, 21)).as_str()
        ),
    );
    let mut args: Vec<LString> = [
        "release",
        "upload",
        tag.as_str(),
        &path_str(&file),
        "--clobber",
    ]
    .iter()
    .map(|s| LString::new(s))
    .collect();
    let repo = pkg_release_repo(&pkg);
    if let Some(repo) = LOption::<Obj>::cast_ref(&repo).get() {
        args.push(LString::new("-R"));
        args.push(LString::cast_ref(repo).clone());
    }
    let stdio = StdioConfig::mk(inherit(), inherit(), inherit());
    let spawn = SpawnArgs::mk(
        stdio,
        LString::new("gh"),
        LArray::from_vec(args),
        LOption::none(),
        LArray::new(),
        true,
        false,
    );
    proc(spawn, 0, &LOption::<Obj>::none().into_obj(), l.take())
}

fn inherit() -> lean_types::init::system::io::Stdio {
    lean_types::init::system::io::Stdio::Inherit
}

/// `Lake.Package.resolveDriver pkg kind driver`: the package and name of a `pkg/driver` or
/// `driver` specifier, in `LakeT IO` (`ctx` is the workspace).
pub fn resolve_driver(
    pkg: Obj,
    kind: &LString,
    driver: LString,
    ctx: &Obj,
) -> Result<Obj, IoError> {
    let pretty = pretty_name(&pkg);
    let kind = kind.as_str();
    let d = driver.as_str();
    let err = |msg: String| Err(IoError::user_error(LString::new(&msg)));
    if d.is_empty() {
        return err(format!("{pretty}: no {kind} driver configured"));
    }
    let pair =
        |p: Obj, name: &str| Obj::new_ctor(0, [p, LString::new(name).into_obj()], 0).finish();
    let parts: Vec<&str> = d.split('/').collect();
    match parts.as_slice() {
        [driver_pkg, name] => {
            let found = ws_find_package(string_to_name(LString::new(driver_pkg)), ctx.clone());
            match LOption::<Obj>::cast_ref(&found).get() {
                Some(p) => Ok(pair(p.clone(), name)),
                None => err(format!(
                    "{pretty}: unknown {kind} driver package '{driver_pkg}'"
                )),
            }
        }
        [name] => Ok(pair(pkg, name)),
        _ => err(format!(
            "{pretty}: invalid {kind} driver '{d}' (too many '/')"
        )),
    }
}
