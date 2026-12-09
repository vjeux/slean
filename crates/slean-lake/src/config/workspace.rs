//! Port of Lake's `Lake.Config.Workspace` (`src/lake/Lake/Config/Workspace.lean`): the workspace's
//! root package and its directories. The rest (package and facet lookups, search paths, the
//! artifact cache settings, ...) is the original's. Lake code is not under a heartbeat budget.
//!
//! A `Workspace` holds its `packages` (field 4), the root package first (the structure's
//! invariant), as the compiled code reads it.

#![forbid(unsafe_code)]

use crate::util::file_path::join_relative_port;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::system::file_path::{FilePath, FilePathApi};

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

/// `ws.root`: `packages[0]`, which the workspace always has.
fn root_of(ws: &Obj) -> &Obj {
    LArray::<Obj>::cast_ref(field(ws, 4))
        .get(0)
        .expect("a workspace has its root package")
}

fn root_dir(ws: &Obj) -> FilePath {
    FilePath::cast_ref(field(root_of(ws), 4)).clone()
}

/// `Lake.Workspace.root`.
pub fn root(ws: &Obj) -> Obj {
    root_of(ws).clone()
}

/// `Lake.Workspace.dir`: the root package's directory.
pub fn dir(ws: &Obj) -> FilePath {
    root_dir(ws)
}

/// `Lake.Workspace.lakeDir`: `root.dir / defaultLakeDir` (`.lake`).
pub fn lake_dir(ws: &Obj) -> FilePath {
    join_relative_port(root_dir(ws), FilePath::mk(LString::new(".lake")))
}

/// `Lake.Workspace.manifestFile`: the root package's manifest file.
pub fn manifest_file(ws: &Obj) -> FilePath {
    let rel = FilePath::cast_ref(field(root_of(ws), 9)).clone();
    join_relative_port(root_dir(ws), rel)
}

/// `Lake.Workspace.pkgsDir`: the root package's packages directory.
pub fn pkgs_dir(ws: &Obj) -> FilePath {
    let cfg = field(root_of(ws), 6);
    let rel = FilePath::cast_ref(field(cfg, 0)).clone();
    join_relative_port(root_dir(ws), crate::config::module::normalize(rel))
}
