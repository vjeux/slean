//! Port of Lake's `Lake.Config.LeanExe` (`src/lake/Lake/Config/LeanExe.lean`): an executable's
//! file and link arguments. The library view, root module lookups and instances are the
//! original's. Lake code is not under a heartbeat budget.
//!
//! A `LeanExe` holds its package (field 0), name (1) and `LeanExeConfig` (2: `toLeanConfig` 0,
//! `exeName` 3, and the `supportInterpreter` byte); a `LeanConfig` holds `moreLinkArgs` (8); the
//! `PackageConfig`'s `LeanConfig` is its field 1, as the compiled code reads them.

#![forbid(unsafe_code)]

use crate::config::module::{add_extension, join, normalize};
use crate::util::file_path::join_relative_port;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::system::file_path::{FilePath, FilePathApi};

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn exe_extension() -> &'static str {
    if cfg!(windows) { "exe" } else { "" }
}

fn file_name_str(exe: &Obj) -> String {
    let name = LString::cast_ref(field(field(exe, 2), 3));
    add_extension(name.as_str(), exe_extension())
}

/// `Lake.LeanExe.fileName`: the executable's name with the platform's extension.
#[lean_obj::lean_export("Lake.LeanExe.fileName")]
pub fn file_name(exe: Obj) -> FilePath {
    FilePath::mk(LString::new(&file_name_str(&exe)))
}

/// `Lake.LeanExe.file`: `pkg.binDir / fileName`.
#[lean_obj::lean_export("Lake.LeanExe.file")]
pub fn file(exe: Obj) -> FilePath {
    let exe = &exe;
    let pkg = field(exe, 0);
    let cfg = field(pkg, 6);
    let fp = |o: &Obj| FilePath::cast_ref(o).clone();
    let build = join_relative_port(fp(field(pkg, 4)), normalize(fp(field(cfg, 5))));
    let bin = join_relative_port(build, normalize(fp(field(cfg, 8))));
    FilePath::mk(LString::new(&join(
        bin.to_string().as_str(),
        &file_name_str(exe),
    )))
}

fn exe_only(exe: &Obj) -> Vec<LString> {
    let args: &[&str] = if cfg!(windows) {
        &[
            "-Wl,--whole-archive",
            "-lleanmanifest",
            "-Wl,--no-whole-archive",
        ]
    } else if field(exe, 2).ctor().expect("a structure").u8(0) != 0 {
        &["-rdynamic"]
    } else {
        &[]
    };
    args.iter().map(|a| LString::new(a)).collect()
}

/// `Lake.LeanExe.exeOnlyLinkArgs`.
#[lean_obj::lean_export("Lake.LeanExe.exeOnlyLinkArgs", boxed)]
pub fn exe_only_link_args(exe: &Obj) -> LArray<LString> {
    LArray::from_vec(exe_only(exe))
}

/// `Lake.LeanExe.linkArgs`: `exeOnlyLinkArgs ++ pkg.moreLinkArgs ++ config.moreLinkArgs`.
#[lean_obj::lean_export("Lake.LeanExe.linkArgs", boxed)]
pub fn link_args(exe: &Obj) -> LArray<LString> {
    let mut v = exe_only(exe);
    let pkg_lean = field(field(field(exe, 0), 6), 1);
    let exe_lean = field(field(exe, 2), 0);
    for lc in [pkg_lean, exe_lean] {
        for a in LArray::<LString>::cast_ref(field(lc, 8)).iter() {
            v.push(a.clone());
        }
    }
    LArray::from_vec(v)
}
