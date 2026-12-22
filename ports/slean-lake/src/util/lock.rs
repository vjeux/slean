//! Port of Lake's `Lake.Util.Lock` (`src/lake/Lake/Util/Lock.lean`): acquiring a lock file by
//! busy waiting. `withLockFile` (generic in its monad) is the original's. Lake code is not under
//! a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::{LString, Obj, Value};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io::Stream;
use lean_types::init::system::io_error::{Error as IoError, ErrorView};

/// `IO.FS.Handle.lock` of a lock of Lake's own. Who else holds it, and how long that took, is no input
/// of a build (spec 031 FR106).
pub(crate) fn lock(h: &Obj, exclusive: bool) -> Result<Obj, IoError> {
    slean_rt::observe::own(|| lean_types::externs::init::system::io::lock(h, exclusive))
}

/// `IO.FS.Handle.tryLock` of a lock of Lake's own ([`lock`]).
pub(crate) fn try_lock(h: &Obj, exclusive: bool) -> Result<bool, IoError> {
    slean_rt::observe::own(|| lean_types::externs::init::system::io::try_lock(h, exclusive))
}

/// `IO.FS.Handle.unlock` of a lock of Lake's own ([`lock`]).
pub(crate) fn unlock(h: &Obj) -> Result<Obj, IoError> {
    slean_rt::observe::own(|| lean_types::externs::init::system::io::unlock(h))
}

/// `IO.FS.Mode.writeNew`.
const MODE_WRITE_NEW: u8 = 2;

/// `stream.flush` (the stream's first field, an `IO Unit`).
fn flush(stream: &Stream) -> Result<(), IoError> {
    let f = Closure::cast_ref(stream.as_obj().ctor().expect("a Stream").field(0));
    decode_est_out(f.apply1(Obj::boxed(0)))
        .map(drop)
        .map_err(IoError::from_obj)
}

/// `Lake.busyAcquireLockFile lockFile`: `busyLoop true`.
#[lean_obj::lean_export("Lake.busyAcquireLockFile", io, boxed, types(ret = "()"))]
pub fn busy_acquire_lock_file(lock_file: FilePath) -> Result<Obj, IoError> {
    busy_acquire_lock_file_busy_loop(lock_file, true)
}

/// The lock file created (failing if it exists) with this process's ID.
fn create(lock_file: &FilePath) -> Result<Obj, IoError> {
    if let Some(dir) = crate::config::module::parent(lock_file.to_string().as_str()) {
        slean_init::system::init::system::io::create_dir_all(FilePath::mk(LString::new(&dir)))?;
    }
    // Failing if the file exists is not POSIX, but every supported platform has it.
    let h = lean_types::externs::init::system::io::mk(lock_file, MODE_WRITE_NEW)?;
    let pid = lean_types::externs::init::system::io::get_pid();
    slean_init::system::init::system::io::handle_put_str_ln(&h, LString::new(&pid.to_string()))
        .map(|()| Obj::boxed(0))
}

/// `busyAcquireLockFile.busyLoop lockFile firstTime` (private): the lock file created, or, while
/// it exists, a wait of 300 ms before the next try (warning once on standard error).
#[lean_obj::lean_export(
    "_private.Lake.Util.Lock.0.Lake.busyAcquireLockFile.busyLoop",
    io,
    boxed,
    types(ret = "()")
)]
pub fn busy_acquire_lock_file_busy_loop(
    lock_file: FilePath,
    first_time: bool,
) -> Result<Obj, IoError> {
    let mut first = first_time;
    loop {
        match create(&lock_file) {
            Err(e) if matches!(e.view(), ErrorView::AlreadyExists { .. }) => {
                if first {
                    let stderr = lean_types::externs::init::system::io::get_stderr();
                    let msg = format!(
                        "warning: waiting for prior `lake build` invocation to finish... (remove '{}' if stuck)",
                        lock_file.to_string().as_str()
                    );
                    slean_init::system::init::system::io::stream_put_str_ln(
                        stderr.clone(),
                        LString::new(&msg),
                    )?;
                    flush(&stderr)?;
                }
                slean_init::system::init::system::io::sleep(300);
                first = false;
            }
            r => return r,
        }
    }
}

// ----- `withLockFile`

lean_obj::import! {
    pap fn busy_acquire_pap(lock_file: Obj) -> lean_obj::closure::Closure = "l_Lake_busyAcquireLockFile___boxed" / 2;
    pap fn remove_file_pap(path: Obj) -> lean_obj::closure::Closure = "l_IO_FS_removeFile___boxed" / 2;
    pap fn to_string_string_pap() -> lean_obj::closure::Closure = "l_instToStringString___lam__0___boxed" / 1;
    pap fn eio_try_catch_pap(a: Obj, b: Obj, x: Obj, h: Obj) -> lean_obj::closure::Closure = "l_instMonadExceptOfEIO___aux__3___boxed" / 5;
    pap fn with_lock_file_lam_0_pap(act: Obj) -> lean_obj::closure::Closure = "l_Lake_withLockFile___redArg___lam__0___boxed" / 2;
    pap fn with_lock_file_lam_1_pap() -> lean_obj::closure::Closure = "l_Lake_withLockFile___redArg___lam__1___boxed" / 1;
    pap fn with_lock_file_lam_2_pap(lock_file: Obj, to_string: Obj) -> lean_obj::closure::Closure = "l_Lake_withLockFile___redArg___lam__2___boxed" / 4;
    pap fn with_lock_file_lam_3_pap(fin: Obj) -> lean_obj::closure::Closure = "l_Lake_withLockFile___redArg___lam__3___boxed" / 2;
}

fn wl_field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("an instance").field(i).clone()
}

fn wl_app(f: &Obj, args: Vec<Obj>) -> Obj {
    lean_obj::closure::Closure::cast_ref(f).apply(args)
}

/// `Lake.withLockFile lockFile act`: `act` under the lock file (busily acquired), the lock file
/// removed afterwards (`try … finally`), a warning on stderr when it was already deleted.
#[lean_obj::lean_export("Lake.withLockFile", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn with_lock_file(
    monad: lean_types::init::prelude::Monad<Obj>,
    finally: lean_types::init::control::except::MonadFinally<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    lock_file: FilePath,
    act: Obj,
) -> Obj {
    let e = || Obj::boxed(0);
    let m = monad.into_obj();
    let map = wl_field(&wl_field(&wl_field(&m, 0), 0), 0);
    let bind = wl_field(&m, 1);
    let (lift, finally) = (lift.into_obj(), finally.into_obj());
    let lock_file = lock_file.into_obj();
    let acquire = wl_app(
        &lift,
        vec![e(), busy_acquire_pap(lock_file.clone()).into_obj()],
    );
    let body = wl_app(
        &bind,
        vec![e(), e(), acquire, with_lock_file_lam_0_pap(act).into_obj()],
    );
    let handler = with_lock_file_lam_2_pap(lock_file.clone(), to_string_string_pap().into_obj());
    let remove = eio_try_catch_pap(
        e(),
        e(),
        remove_file_pap(lock_file).into_obj(),
        handler.into_obj(),
    );
    let release = wl_app(&lift, vec![e(), remove.into_obj()]);
    let r = wl_app(
        &finally,
        vec![e(), e(), body, with_lock_file_lam_3_pap(release).into_obj()],
    );
    wl_app(
        &map,
        vec![e(), e(), with_lock_file_lam_1_pap().into_obj(), r],
    )
}

/// `Lake.withLockFile._redArg._lam_0 act _`: `act`.
#[lean_obj::lean_export("Lake.withLockFile._redArg._lam_0", boxed)]
pub fn with_lock_file_lam_0(act: &Obj, _u: Obj) -> Obj {
    act.clone()
}

/// `Lake.withLockFile._redArg._lam_1 p`: `p.1`.
#[lean_obj::lean_export("Lake.withLockFile._redArg._lam_1", boxed)]
pub fn with_lock_file_lam_1(p: &Obj) -> Obj {
    wl_field(p, 0)
}

/// `Lake.withLockFile._redArg._lam_3 fin _`: the release action.
#[lean_obj::lean_export("Lake.withLockFile._redArg._lam_3", boxed)]
pub fn with_lock_file_lam_3(fin: &Obj, _r: &Obj) -> Obj {
    fin.clone()
}

/// `Lake.withLockFile._redArg._lam_2 lockFile toString e`: the release's handler: a warning on
/// stderr when the lock file was already deleted (`noFileOrDirectory`), else `e` rethrown.
#[lean_obj::lean_export("Lake.withLockFile._redArg._lam_2", world, boxed)]
pub fn with_lock_file_lam_2(lock_file: &Obj, to_string: Obj, e: Obj) -> Obj {
    let err = IoError::from_obj(e);
    if !matches!(err.view(), ErrorView::NoFileOrDirectory { .. }) {
        return lean_obj::closure::est_out(Err(err.into_obj()));
    }
    let msg = format!(
        "warning: `{}` was deleted before the lock was released",
        LString::cast_ref(lock_file).as_str()
    );
    let inst =
        <lean_types::init::data::to_string::basic::ToString<Obj> as Value>::from_obj(to_string);
    let r = slean_init::system::init::system::io::eprintln(inst, LString::new(&msg).into_obj());
    lean_obj::closure::est_out(r.map(|()| Obj::boxed(0)).map_err(|e| e.into_obj()))
}
