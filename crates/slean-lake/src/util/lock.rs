//! Port of Lake's `Lake.Util.Lock` (`src/lake/Lake/Util/Lock.lean`): acquiring a lock file by
//! busy waiting. `withLockFile` (generic in its monad) is the original's. Lake code is not under
//! a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::{LString, Obj, Value};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io::Stream;
use lean_types::init::system::io_error::{Error as IoError, ErrorView};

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
pub fn busy_acquire_lock_file(lock_file: FilePath) -> Result<Obj, IoError> {
    busy_acquire_lock_file_busy_loop(lock_file, true)
}

/// The lock file created (failing if it exists) with this process's ID.
fn create(lock_file: &FilePath) -> Result<Obj, IoError> {
    if let Some(dir) = crate::config::module::parent(lock_file.to_string().as_str()) {
        lean_calls::init::system::io::create_dir_all(FilePath::mk(LString::new(&dir)))?;
    }
    // Failing if the file exists is not POSIX, but every supported platform has it.
    let h = lean_calls::init::system::io::mk(lock_file, MODE_WRITE_NEW)?;
    let pid = lean_calls::init::system::io::get_pid();
    lean_calls::init::system::io::handle_put_str_ln(&h, LString::new(&pid.to_string()))
}

/// `busyAcquireLockFile.busyLoop lockFile firstTime` (private): the lock file created, or, while
/// it exists, a wait of 300 ms before the next try (warning once on standard error).
pub fn busy_acquire_lock_file_busy_loop(
    lock_file: FilePath,
    first_time: bool,
) -> Result<Obj, IoError> {
    let mut first = first_time;
    loop {
        match create(&lock_file) {
            Err(e) if matches!(e.view(), ErrorView::AlreadyExists { .. }) => {
                if first {
                    let stderr = lean_calls::init::system::io::get_stderr();
                    let msg = format!(
                        "warning: waiting for prior `lake build` invocation to finish... (remove '{}' if stuck)",
                        lock_file.to_string().as_str()
                    );
                    lean_calls::init::system::io::stream_put_str_ln(
                        stderr.clone(),
                        LString::new(&msg),
                    )?;
                    flush(&stderr)?;
                }
                drop(lean_calls::init::system::io::sleep(300));
                first = false;
            }
            r => return r,
        }
    }
}
