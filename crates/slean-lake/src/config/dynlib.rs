//! Port of Lake's `Lake.Config.Dynlib` (`src/lake/Lake/Config/Dynlib.lean`): a dynamic library's
//! directory. The instances are the original's. Lake code is not under a heartbeat budget.
//!
//! A `Dynlib` holds its `path`, `name`, `deps` and `runtimeOnlyDeps`, then the byte `plugin`.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::system::file_path::{FilePath, FilePathApi};

/// `Lake.Dynlib.dir? self`: the parent of the library's path (`FilePath.parent`).
pub fn dir_q(lib: Obj) -> LOption<FilePath> {
    let path = FilePath::cast_ref(lib.ctor().expect("a Dynlib").field(0));
    LOption::from_option(
        crate::config::module::parent(path.to_string().as_str())
            .map(|d| FilePath::mk(LString::new(&d))),
    )
}
