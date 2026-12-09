//! Port of Lake's `Lake.Config.Package` (`src/lake/Lake/Config/Package.lean`): a package's
//! directories and files. The rest (its targets, configuration accessors and instances) is the
//! original's. Lake code is not under a heartbeat budget.
//!
//! A `Package` holds `wsIdx` (field 0), `baseName` (1), `dir` (4), `config` (6) and
//! `relManifestFile` (9); its `PackageConfig` holds `toWorkspaceConfig` (0, the packages
//! directory), `srcDir` (4), `buildDir` (5), `leanLibDir` (6), `binDir` (8) and `irDir` (9), as the
//! compiled code reads them.

#![forbid(unsafe_code)]

use crate::util::file_path::join_relative_port;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi};

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn fp(o: &Obj) -> FilePath {
    FilePath::cast_ref(o).clone()
}

/// `System.FilePath.normalize` (see `config::module`).
fn normalize(p: FilePath) -> FilePath {
    if !cfg!(windows) {
        return p;
    }
    let s = p.to_string().as_str();
    let mut out: String = s.chars().map(|c| if c == '/' { '\\' } else { c }).collect();
    let b = out.as_bytes();
    if b.len() >= 2 && b[1] == b':' && b[0].is_ascii_lowercase() {
        let up = (b[0] as char).to_ascii_uppercase().to_string();
        out.replace_range(0..1, &up);
    }
    FilePath::mk(LString::new(&out))
}

/// `pkg.dir` joined with the configuration's field `i`, normalized.
fn dir_with(pkg: &Obj, i: usize) -> FilePath {
    join_relative_port(fp(field(pkg, 4)), normalize(fp(field(field(pkg, 6), i))))
}

/// `pkg.buildDir` joined with the configuration's field `i`.
fn build_with(pkg: &Obj, i: usize) -> FilePath {
    join_relative_port(dir_with(pkg, 5), normalize(fp(field(field(pkg, 6), i))))
}

/// `Lake.Package.buildDir`.
pub fn build_dir(pkg: Obj) -> FilePath {
    dir_with(&pkg, 5)
}

/// `Lake.Package.leanLibDir`.
pub fn lean_lib_dir(pkg: Obj) -> FilePath {
    build_with(&pkg, 6)
}

/// `Lake.Package.irDir`.
pub fn ir_dir(pkg: Obj) -> FilePath {
    build_with(&pkg, 9)
}

/// `Lake.Package.binDir`.
pub fn bin_dir(pkg: Obj) -> FilePath {
    build_with(&pkg, 8)
}

/// `Lake.Package.srcDir`.
pub fn src_dir(pkg: Obj) -> FilePath {
    dir_with(&pkg, 4)
}

/// `Lake.Package.rootDir`.
pub fn root_dir(pkg: Obj) -> FilePath {
    dir_with(&pkg, 4)
}

/// `Lake.Package.lakeDir`: `dir / defaultLakeDir` (`.lake`).
pub fn lake_dir(pkg: Obj) -> FilePath {
    join_relative_port(fp(field(&pkg, 4)), FilePath::mk(LString::new(".lake")))
}

/// `Lake.Package.manifestFile`: `dir / relManifestFile`.
pub fn manifest_file(pkg: Obj) -> FilePath {
    join_relative_port(fp(field(&pkg, 4)), fp(field(&pkg, 9)))
}

/// `Lake.Package.relPkgsDir`: the configuration's packages directory, normalized.
pub fn rel_pkgs_dir(pkg: Obj) -> FilePath {
    normalize(fp(field(field(&pkg, 6), 0)))
}

/// `Lake.Package.pkgsDir`: `dir / relPkgsDir`.
pub fn pkgs_dir(pkg: Obj) -> FilePath {
    dir_with(&pkg, 0)
}

/// `Lake.Package.name`: the package's base name.
pub fn name(pkg: &Obj) -> Name {
    Name::cast_ref(field(pkg, 1)).clone()
}

/// `Lake.Package.isRoot`: workspace index 0.
pub fn is_root(pkg: &Obj) -> bool {
    Nat::cast_ref(field(pkg, 0)).is_zero()
}
