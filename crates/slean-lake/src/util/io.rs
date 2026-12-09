//! Port of Lake's `Lake.Util.IO` (`src/lake/Lake/Util/IO.lean`): file system helpers.
//! `writeFileIfNew`, `writeBinFileIfNew` and `removeDirAllIfExists` are the original's. Lake code
//! is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::{Error as IoError, ErrorView as IoErrorView};

/// `Lake.createParentDirs path`: `IO.FS.createDirAll` of the parent, if there is one.
pub fn create_parent_dirs(path: FilePath) -> Result<(), IoError> {
    match crate::config::module::parent(path.to_string().as_str()) {
        Some(dir) => lean_calls::init::system::io::create_dir_all(FilePath::mk(LString::new(&dir)))
            .map(|_| ()),
        None => Ok(()),
    }
}

/// `Lake.removeFileIfExists path`: `IO.FS.removeFile`, a missing file being no error.
pub fn remove_file_if_exists(path: &FilePath) -> Result<(), IoError> {
    match lean_calls::init::system::io::remove_file(path) {
        Ok(_) => Ok(()),
        Err(e) if matches!(e.view(), IoErrorView::NoFileOrDirectory { .. }) => Ok(()),
        Err(e) => Err(e),
    }
}
