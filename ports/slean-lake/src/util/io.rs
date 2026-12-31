//! Port of Lake's `Lake.Util.IO` (`src/lake/Lake/Util/IO.lean`): file system helpers.
//! `writeFileIfNew`, `writeBinFileIfNew` and `removeDirAllIfExists` are the original's. Lake code
//! is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::{LString, Value as _};
use lean_types::externs::init::system::io as prim;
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
    let _again = slean_rt::runs::repeatable();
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
    let _again = slean_rt::runs::repeatable();
    match prim::remove_file(path) {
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

/// The size of the file `path`, if the file system has it.
pub fn size_on_disk(path: &FilePath) -> Option<u64> {
    let md = slean_base::observe::metadata(path.to_string().as_str());
    md.ok().map(|md| md.len())
}

/// `Lake.resolvePath path`: the normalized real path of an existing file, else `""`.
#[lean_obj::lean_export("Lake.resolvePath", world, boxed)]
pub fn resolve_path(path: FilePath) -> FilePath {
    match prim::real_path(path) {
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
/// `IO.FS.Mode.readWrite`.
const READ_WRITE: u8 = 3;

/// spec 017 FR77: a file at `path` that is whole from its first moment there: `write` writes it, and `ready` makes it what
/// it's to be, under another name. What Lake's cache holds is known by its name alone, and a restored file by being
/// there: of either a part would be taken for all of it from then on, by every build. By Lean's calls, as Lake does it:
/// an error has Lean's words, and what is changed is noted (spec 044 FR41).
fn put_whole(
    path: &FilePath,
    write: impl Fn(&lean_obj::Obj) -> Result<lean_obj::Obj, IoError>,
    ready: impl Fn(&FilePath) -> Result<(), IoError>,
    put: impl Fn(&FilePath, &FilePath) -> Result<(), IoError>,
) -> Result<(), IoError> {
    let part = slean_base::replace::beside(path.to_string().as_str().as_ref());
    let part = FilePath::mk(LString::new(&part.to_string_lossy()));
    let Ok(h) = prim::mk(&part, WRITE_NEW) else {
        // Nothing can be made beside it: Lean says why of the file itself.
        return prim::mk(path, WRITE_NEW).map(|_| ());
    };
    // (what the C library still holds goes out now, where it can fail: when the handle goes, nobody is told)
    let made = write(&h).and_then(|_| prim::flush(&h)).and_then(|_| {
        drop(h);
        ready(&part)?;
        put(&part, path)
    });
    let _ = remove_file_if_exists(&part);
    made
}

/// Puts `part` at `path`, where another one stays if it's there by then.
fn if_new(part: &FilePath, path: &FilePath) -> Result<(), IoError> {
    match prim::hard_link(part, path) {
        Err(e) if !matches!(e.view(), IoErrorView::AlreadyExists { .. }) => {
            // (a file system without links)
            prim::rename(part, path).map(|_| ())
        }
        _ => Ok(()),
    }
}

/// `Lake.writeFileIfNew path content`: write the file unless it exists; whole ([`put_whole`]).
#[lean_obj::lean_export("Lake.writeFileIfNew", io, boxed)]
pub fn write_file_if_new(path: &FilePath, content: &LString) -> Result<(), IoError> {
    if on_disk(path) {
        return Ok(());
    }
    put_whole(path, |h| prim::put_str(h, content), |_| Ok(()), if_new)
}

/// `Lake.writeBinFileIfNew path content`: write the file unless it exists; whole ([`put_whole`]).
#[lean_obj::lean_export("Lake.writeBinFileIfNew", io, boxed)]
pub fn write_bin_file_if_new(
    path: &FilePath,
    content: &lean_types::ByteArray,
) -> Result<(), IoError> {
    if on_disk(path) {
        return Ok(());
    }
    put_whole(path, |h| prim::write(h, content), |_| Ok(()), if_new)
}

/// The file at `path` with the text `text`, whole once it's there ([`put_whole`]), where Lake writes it in place: another `lake` may read it meanwhile, and would say of a
/// part of a trace that it's none. Where nothing can be put beside it, it's written in place.
pub fn write_text(path: &FilePath, text: &LString) -> Result<(), IoError> {
    let over = |part: &FilePath, path: &FilePath| prim::rename(part, path).map(|_| ());
    put_whole(path, |h| prim::put_str(h, text), |_| Ok(()), over)
        .or_else(|_| slean_init::system::init::system::io::write_file(path, text).map(drop))
}

/// The file `path`, if one is there, can be written: else Lean's error for that.
fn can_be_written(path: &FilePath) -> Result<(), IoError> {
    match prim::mk(path, READ_WRITE) {
        Err(e) if !not_found(&e) => Err(e),
        _ => Ok(()),
    }
}

/// [`write_text`] of a file that a user has, too: one that's there and can't be written is an error as with Lean's `IO.FS.writeFile`.
pub fn write_users_text(path: &FilePath, text: &LString) -> Result<(), IoError> {
    can_be_written(path)?;
    write_text(path, text)
}

/// `IO.FS.writeBinFile path contents`, the file being whole once it's there ([`put_whole`]): `ready` makes it what it's to
/// be before. One that is there and can't be written is an error as with Lean's.
pub fn write_whole(
    path: &FilePath,
    contents: &lean_types::ByteArray,
    ready: impl Fn(&FilePath) -> Result<(), IoError>,
) -> Result<(), IoError> {
    can_be_written(path)?;
    let over = |part: &FilePath, path: &FilePath| prim::rename(part, path).map(|_| ());
    put_whole(path, |h| prim::write(h, contents), ready, over)
}

/// The file `src` copied to `dst`, whole once it's there ([`write_whole`]).
pub fn copy_whole(
    src: &FilePath,
    dst: &FilePath,
    ready: impl Fn(&FilePath) -> Result<(), IoError>,
) -> Result<(), IoError> {
    let contents = slean_init::system::init::system::io::read_bin_file(src)?;
    write_whole(dst, &contents, ready)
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

/// `Lake.writeBinFileAtomicIfNew path content` (v4.37): the file at `path` with all of `content`,
/// in one atomic operation: written under its lock to `path.part.tmp` (created if new), which is
/// then renamed to `path` without replacing it. An existing `path` is left as is.
#[lean_obj::lean_export("Lake.writeBinFileAtomicIfNew", io, boxed)]
pub fn write_bin_file_atomic_if_new(
    path: FilePath,
    content: &lean_types::ByteArray,
) -> Result<(), IoError> {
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

/// `Lake.removeDirAllIfExists path`: remove the directory and its contents, tolerating entries that
/// disappear meanwhile. No link is followed, `path` itself neither (spec 010 FR94). What slean serves there (spec 017 FR45)
/// goes with the file that holds it.
#[lean_obj::lean_export("Lake.removeDirAllIfExists", io, boxed)]
pub fn remove_dir_all_if_exists(path: &FilePath) -> Result<(), IoError> {
    slean_rt::io::on_disk(|| remove_all_if_exists(path))
}

fn remove_all_if_exists(path: &FilePath) -> Result<(), IoError> {
    use lean_types::init::system::io::MetadataApi;
    if let Some(link) = slean_init::system::init::system::io::link_itself(path) {
        return remove_file_if_exists(&link);
    }
    let ents = match prim::read_dir(path) {
        Ok(es) => es,
        Err(e) if not_found(&e) => return Ok(()),
        Err(e) => return Err(e),
    };
    for ent in ents.iter() {
        let p = entry_path(ent);
        let md = match prim::symlink_metadata(&p) {
            Ok(md) => md,
            Err(e) if not_found(&e) => continue,
            Err(e) => return Err(e),
        };
        if matches!(md.r#type(), lean_types::init::system::io::FileType::Dir) {
            remove_all_if_exists(&p)?;
        } else {
            remove_file_if_exists(&p)?;
        }
    }
    match prim::remove_dir(path) {
        Ok(_) => Ok(()),
        Err(e) if not_found(&e) => Ok(()),
        Err(e) => Err(e),
    }
}

/// What `walkDir` finds below `dir`, by its default `enter`, and what's no directory of it: all that's an input of an `input_dir`. Each is
/// opened for its hash, so what slean serves there and the disk lacks (spec 017 FR45) is none.
pub fn files_below(dir: &FilePath) -> Result<Vec<FilePath>, IoError> {
    use slean_init::system::init::system::io::{is_dir, walk_dir};
    let enter = lean_obj::closure::Closure::from_fn(2, |_| {
        lean_obj::closure::est_out(Ok(lean_obj::Obj::boxed(1)))
    });
    slean_rt::io::on_disk(|| {
        let all = walk_dir(dir.clone(), lean_obj::Value::into_obj(enter))?;
        Ok(all.iter().filter(|p| !is_dir(p)).cloned().collect())
    })
}

/// `Lake.copyFile src dst`.
#[lean_obj::lean_export("Lake.copyFile", io, boxed)]
pub fn copy_file(src: &FilePath, dst: &FilePath) -> Result<(), IoError> {
    let contents = slean_init::system::init::system::io::read_bin_file(src)?;
    slean_init::system::init::system::io::write_bin_file(dst, &contents).map(|_| ())
}

/// `Lake.copyDirAll src dst`: copy the directory tree. A copy of a file that holds modules serves them as that one does
/// (spec 017 FR45), so what's on the disk is all that there is to copy.
#[lean_obj::lean_export("Lake.copyDirAll", io, boxed)]
pub fn copy_dir_all(src: FilePath, dst: FilePath) -> Result<(), IoError> {
    slean_rt::io::on_disk(|| copy_all(src, dst))
}

fn copy_all(src: FilePath, dst: FilePath) -> Result<(), IoError> {
    use lean_types::init::system::io::DirEntryApi;
    slean_init::system::init::system::io::create_dir_all(dst.clone())?;
    let (s, d) = (
        src.to_string().as_str().to_string(),
        dst.to_string().as_str().to_string(),
    );
    for ent in prim::read_dir(&src)?.iter() {
        let name = ent.file_name().as_str();
        let sp = FilePath::mk(LString::new(&crate::util::path_ops::join(&s, name)));
        let dp = FilePath::mk(LString::new(&crate::util::path_ops::join(&d, name)));
        if slean_init::system::init::system::io::is_dir(&sp) {
            copy_all(sp, dp)?;
        } else {
            copy_file(&sp, &dp)?;
        }
    }
    Ok(())
}
