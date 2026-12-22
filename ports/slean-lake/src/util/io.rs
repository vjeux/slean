//! Port of Lake's `Lake.Util.IO` (`src/lake/Lake/Util/IO.lean`): file system helpers.
//! `writeFileIfNew`, `writeBinFileIfNew` and `removeDirAllIfExists` are the original's. Lake code
//! is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::{LString, Value as _};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::{Error as IoError, ErrorView as IoErrorView};

/// `IO.FS.readFile path` (spec 031 FR85 step 2.1): read with `std::fs::read` (a status, an open,
/// the reads and a close; Lean's port asks for the file's status three times and copies it through
/// a byte array) and validated by `std::str::from_utf8`, one copy into the string. On any error,
/// invalid UTF-8 included, Lean's port reads the file again for its own error.
pub fn read_file(path: &FilePath) -> Result<LString, IoError> {
    // spec 031 FR118: a module's `.ilean` its pack holds is read there.
    if let Some(bytes) = slean_pack::ilean::get(std::path::Path::new(path.to_string().as_str()))
        && let Ok(s) = String::from_utf8(bytes)
    {
        return Ok(LString::new(&s));
    }
    // spec 031 FR106: observed, as Lean's own read would be.
    if let Ok(bytes) = crate::plan::obs::read(path.to_string().as_str())
        && let Ok(s) = std::str::from_utf8(&bytes)
    {
        return Ok(LString::new(s));
    }
    slean_init::system::init::system::io::read_file(path)
}

/// `IO.FS.readBinFile path`, but a module's `.ilean` its pack holds is read there (spec 031 FR118).
pub fn read_bin_file(path: &FilePath) -> Result<lean_types::ByteArray, IoError> {
    use lean_obj::Value as _;
    if let Some(bytes) = slean_pack::ilean::get(std::path::Path::new(path.to_string().as_str())) {
        return Ok(lean_types::ByteArray::from_obj(
            lean_obj::LByteArray::from_slice(&bytes).into_obj(),
        ));
    }
    slean_init::system::init::system::io::read_bin_file(path)
}

/// `Lake.createParentDirs path`: `IO.FS.createDirAll` of the parent, if there is one.
#[lean_obj::lean_export("Lake.createParentDirs", io, boxed)]
pub fn create_parent_dirs(path: FilePath) -> Result<(), IoError> {
    match crate::util::path_ops::parent(path.to_string().as_str()) {
        Some(dir) => {
            slean_init::system::init::system::io::create_dir_all(FilePath::mk(LString::new(&dir)))
                .map(|_| ())
        }
        None => Ok(()),
    }
}

/// `Lake.removeFileIfExists path`: `IO.FS.removeFile`, a missing file being no error.
#[lean_obj::lean_export("Lake.removeFileIfExists", io, boxed)]
pub fn remove_file_if_exists(path: &FilePath) -> Result<(), IoError> {
    match lean_types::externs::init::system::io::remove_file(path) {
        Ok(_) => Ok(()),
        Err(e) if matches!(e.view(), IoErrorView::NoFileOrDirectory { .. }) => Ok(()),
        Err(e) => Err(e),
    }
}

/// Whether the file system has the build output or cached artifact `path`. `pathExists` also says
/// yes of a part of a module whose `.slean` is beside it (spec 017 FR45), as stock Lean's file
/// would be there for user code: to Lake that part is no `.olean` it built, restored or cached.
pub fn on_disk(path: &FilePath) -> bool {
    slean_rt::io::path_exists_on_disk(path.to_string().as_bytes())
}

/// `Lake.resolvePath path`: the normalized real path of an existing file, else `""`.
#[lean_obj::lean_export("Lake.resolvePath", world, boxed)]
pub fn resolve_path(path: FilePath) -> FilePath {
    match lean_types::externs::init::system::io::real_path(path) {
        Ok(p) if slean_init::system::init::system::io::path_exists(&p) => {
            crate::util::path_ops::normalize(p)
        }
        _ => FilePath::mk(LString::new("")),
    }
}

/// `Lake.resolvePath? path`: the resolved path of an existing file.
#[lean_obj::lean_export("Lake.resolvePath?", world, boxed)]
pub fn resolve_path_q(path: FilePath) -> lean_types::Option<FilePath> {
    use lean_types::containers::OptionApi;
    let p = resolve_path(path);
    if p.to_string().as_str().is_empty() {
        lean_types::Option::none()
    } else {
        lean_types::Option::some(p)
    }
}

/// `IO.FS.Mode.writeNew`.
const WRITE_NEW: u8 = 2;

/// A new file at `path`, or nothing when one already exists.
fn create_new(path: &FilePath) -> Result<Option<lean_obj::Obj>, IoError> {
    match lean_types::externs::init::system::io::mk(path, WRITE_NEW) {
        Ok(h) => Ok(Some(h)),
        Err(e) if matches!(e.view(), IoErrorView::AlreadyExists { .. }) => Ok(None),
        Err(e) => Err(e),
    }
}

/// `Lake.writeFileIfNew path content`: write the file unless it exists.
#[lean_obj::lean_export("Lake.writeFileIfNew", io, boxed)]
pub fn write_file_if_new(path: &FilePath, content: &LString) -> Result<(), IoError> {
    if let Some(h) = create_new(path)? {
        lean_types::externs::init::system::io::put_str(&h, content)?;
    }
    Ok(())
}

/// `Lake.writeBinFileIfNew path content`: write the file unless it exists.
#[lean_obj::lean_export("Lake.writeBinFileIfNew", io, boxed)]
pub fn write_bin_file_if_new(
    path: &FilePath,
    content: &lean_types::ByteArray,
) -> Result<(), IoError> {
    if let Some(h) = create_new(path)? {
        lean_types::externs::init::system::io::write(&h, content)?;
    }
    Ok(())
}

/// `Lake.publishFileIfNew src dst` (private, v4.37): `src` atomically renamed to `dst`
/// (`IO.FS.renameIfNew`); when `dst` exists, it is left unchanged and `src` removed (a failed
/// removal ignored).
#[lean_obj::lean_export("_private.Lake.Util.IO.0.Lake.publishFileIfNew", io, boxed)]
pub fn publish_file_if_new(src: &FilePath, dst: &FilePath) -> Result<(), IoError> {
    match lean_types::externs::init::system::io::rename_if_new(src, dst) {
        Ok(_) => Ok(()),
        Err(e) => {
            if !slean_init::system::init::system::io::path_exists(dst) {
                return Err(e);
            }
            drop(lean_types::externs::init::system::io::remove_file(src));
            Ok(())
        }
    }
}

/// `IO.FS.Mode.readWrite`.
const READ_WRITE: u8 = 3;

/// `Lake.writeBinFileAtomicIfNew path content` (v4.37): the file at `path` with all of `content`,
/// in one atomic operation: written under its lock to `path.part.tmp` (created if new), which is
/// then renamed to `path` without replacing it. An existing `path` is left as is.
#[lean_obj::lean_export("Lake.writeBinFileAtomicIfNew", io, boxed)]
pub fn write_bin_file_atomic_if_new(
    path: FilePath,
    content: &lean_types::ByteArray,
) -> Result<(), IoError> {
    use lean_types::externs::init::system::io as prim;
    let tmp = FilePath::mk(LString::new(&crate::util::path_ops::add_extension(
        path.to_string().as_str(),
        "part.tmp",
    )));
    // `try discard <| IO.FS.Handle.mk tmpFile .writeNew catch _ => pure ()`
    drop(prim::mk(&tmp, WRITE_NEW));
    let h = prim::mk(&tmp, READ_WRITE)?;
    prim::lock(&h, true)?;
    if slean_init::system::init::system::io::path_exists(&path) {
        drop(h);
        // `try IO.FS.removeFile tmpFile catch _ => pure ()`
        drop(prim::remove_file(&tmp));
        return Ok(());
    }
    prim::rewind(&h)?;
    // A racing rename may leave this handle on `path`: no write when it already holds the content
    // (`(← h.readBinToEnd.toBaseIO).toOption.any (· == content)`).
    let same = slean_init::system::init::system::io::read_bin_to_end(&h).is_ok_and(|b| {
        lean_obj::LByteArray::cast_ref(b.obj()).as_slice()
            == lean_obj::LByteArray::cast_ref(content.obj()).as_slice()
    });
    if !same {
        prim::rewind(&h)?;
        // A nonatomic write under the lock.
        prim::truncate(&h)?;
        prim::write(&h, content)?;
        prim::flush(&h)?;
    }
    // The handle (and its lock) is released before the rename, as the compiled code does.
    drop(h);
    // Never a replacing rename: `tmp` could be an empty file a racing rename and write left.
    publish_file_if_new(&tmp, &path)
}

fn not_found(e: &IoError) -> bool {
    matches!(e.view(), IoErrorView::NoFileOrDirectory { .. })
}

fn entry_path(e: &lean_types::init::system::io::DirEntry) -> FilePath {
    use lean_types::init::system::io::DirEntryApi;
    let root = e.root().to_string().as_str().to_string();
    FilePath::mk(LString::new(&crate::util::path_ops::join(
        &root,
        e.file_name().as_str(),
    )))
}

/// `Lake.removeDirAllIfExists path`: remove the directory and its contents (not following
/// symlinks), tolerating entries that disappear meanwhile.
#[lean_obj::lean_export("Lake.removeDirAllIfExists", io, boxed)]
pub fn remove_dir_all_if_exists(path: &FilePath) -> Result<(), IoError> {
    use lean_types::init::system::io::MetadataApi;
    let ents = match lean_types::externs::init::system::io::read_dir(path) {
        Ok(es) => es,
        Err(e) if not_found(&e) => return Ok(()),
        Err(e) => return Err(e),
    };
    for ent in ents.iter() {
        let p = entry_path(ent);
        let md = match lean_types::externs::init::system::io::symlink_metadata(&p) {
            Ok(md) => md,
            Err(e) if not_found(&e) => continue,
            Err(e) => return Err(e),
        };
        if matches!(md.r#type(), lean_types::init::system::io::FileType::Dir) {
            remove_dir_all_if_exists(&p)?;
        } else {
            remove_file_if_exists(&p)?;
        }
    }
    match lean_types::externs::init::system::io::remove_dir(path) {
        Ok(_) => Ok(()),
        Err(e) if not_found(&e) => Ok(()),
        Err(e) => Err(e),
    }
}

/// `Lake.copyFile src dst`.
#[lean_obj::lean_export("Lake.copyFile", io, boxed)]
pub fn copy_file(src: &FilePath, dst: &FilePath) -> Result<(), IoError> {
    let contents = slean_init::system::init::system::io::read_bin_file(src)?;
    slean_init::system::init::system::io::write_bin_file(dst, &contents).map(|_| ())
}

/// `Lake.copyDirAll src dst`: copy the directory tree.
#[lean_obj::lean_export("Lake.copyDirAll", io, boxed)]
pub fn copy_dir_all(src: FilePath, dst: FilePath) -> Result<(), IoError> {
    use lean_types::init::system::io::DirEntryApi;
    slean_init::system::init::system::io::create_dir_all(dst.clone())?;
    let (s, d) = (
        src.to_string().as_str().to_string(),
        dst.to_string().as_str().to_string(),
    );
    for ent in lean_types::externs::init::system::io::read_dir(&src)?.iter() {
        let name = ent.file_name().as_str();
        let sp = FilePath::mk(LString::new(&crate::util::path_ops::join(&s, name)));
        let dp = FilePath::mk(LString::new(&crate::util::path_ops::join(&d, name)));
        if slean_init::system::init::system::io::is_dir(&sp) {
            copy_dir_all(sp, dp)?;
        } else {
            copy_file(&sp, &dp)?;
        }
    }
    Ok(())
}
