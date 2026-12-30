lean_obj::import! {
    /// `IO.Process.Child.tryWait`
    pub fn try_wait(cfg0: &lean_types::init::system::io::StdioConfig, a1: &lean_types::init::system::io::Child) -> core::result::Result<lean_types::Option<lean_types::Boxed<u32>>, lean_types::init::system::io_error::Error> = "lean_io_process_child_try_wait";
    /// `IO.cancel`
    pub fn cancel<T0: lean_obj::Value>(a1: &lean_types::Task<T0>) -> lean_obj::Obj = "lean_io_cancel";
    /// `IO.FS.Handle.lock`
    pub fn lock(h0: &lean_obj::Obj, exclusive1: bool) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_io_prim_handle_lock";
    /// `IO.FS.Handle.unlock`
    pub fn unlock(h0: &lean_obj::Obj) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_io_prim_handle_unlock";
    /// `IO.FS.Handle.putStr`
    pub fn put_str(h0: &lean_obj::Obj, s1: &lean_obj::LString) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_io_prim_handle_put_str";
    /// `IO.FS.removeFile`
    pub fn remove_file(fname0: &lean_types::init::system::file_path::FilePath) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_io_remove_file";
    /// `IO.FS.Handle.read`
    pub fn handle_read(h0: &lean_obj::Obj, bytes1: usize) -> core::result::Result<lean_types::ByteArray, lean_types::init::system::io_error::Error> = "lean_io_prim_handle_read";
    /// `IO.checkCanceled`
    pub fn check_canceled() -> bool = "lean_io_check_canceled";
    /// `IO.FS.createTempDir`
    pub fn create_temp_dir() -> core::result::Result<lean_types::init::system::file_path::FilePath, lean_types::init::system::io_error::Error> = "lean_io_create_tempdir";
    /// `IO.setStdout`
    pub fn set_stdout(a0: lean_types::init::system::io::Stream) -> lean_types::init::system::io::Stream = "lean_get_set_stdout";
    /// `BaseIO.asTask`, as slean's own code makes a task: nobody is told, as somebody is where a program makes one (spec 043 FR34).
    pub fn base_io_as_task<T0: lean_obj::Value>(act1: lean_obj::Obj, prio2: lean_obj::Nat) -> lean_types::Task<T0> = "slean_io_as_task";
    /// `IO.FS.Handle.flush`
    pub fn flush(h0: &lean_obj::Obj) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_io_prim_handle_flush";
    /// `IO.Process.Child.takeStdin`
    pub fn take_stdin(cfg0: &lean_types::init::system::io::StdioConfig, a1: lean_types::init::system::io::Child) -> core::result::Result<lean_types::Prod<lean_obj::Obj, lean_types::init::system::io::Child>, lean_types::init::system::io_error::Error> = "lean_io_process_child_take_stdin";
    /// `IO.FS.rename`
    pub fn rename(old0: &lean_types::init::system::file_path::FilePath, new1: &lean_types::init::system::file_path::FilePath) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_io_rename";
    /// `IO.FS.renameIfNew` (v4.37)
    pub fn rename_if_new(old0: &lean_types::init::system::file_path::FilePath, new1: &lean_types::init::system::file_path::FilePath) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_io_rename_if_new";
    /// `System.FilePath.metadata`
    pub fn metadata(a0: &lean_types::init::system::file_path::FilePath) -> core::result::Result<lean_types::init::system::io::Metadata, lean_types::init::system::io_error::Error> = "lean_io_metadata";
    /// `IO.getEnv`
    pub fn get_env(var0: &lean_obj::LString) -> lean_types::Option<lean_obj::LString> = "lean_io_getenv";
    /// `IO.FS.removeDir`
    pub fn remove_dir(a0: &lean_types::init::system::file_path::FilePath) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_io_remove_dir";
    /// `System.FilePath.symlinkMetadata`
    pub fn symlink_metadata(a0: &lean_types::init::system::file_path::FilePath) -> core::result::Result<lean_types::init::system::io::Metadata, lean_types::init::system::io_error::Error> = "lean_io_symlink_metadata";
    /// `IO.Process.forceExit`
    pub fn force_exit<T0: lean_obj::Value>(a1: u8) -> core::result::Result<T0, lean_types::init::system::io_error::Error> = "lean_io_force_exit";
    /// `IO.getStdout`
    pub fn get_stdout() -> lean_types::init::system::io::Stream = "lean_get_stdout";
    /// `IO.Process.Child.wait`
    pub fn child_wait(cfg0: &lean_types::init::system::io::StdioConfig, a1: &lean_types::init::system::io::Child) -> core::result::Result<u32, lean_types::init::system::io_error::Error> = "lean_io_process_child_wait";
    /// `IO.monoMsNow`
    pub fn mono_ms_now() -> lean_obj::Nat = "lean_io_mono_ms_now";
    /// `IO.FS.Handle.tryLock`
    pub fn try_lock(h0: &lean_obj::Obj, exclusive1: bool) -> core::result::Result<bool, lean_types::init::system::io_error::Error> = "lean_io_prim_handle_try_lock";
    /// `IO.setNumHeartbeats`
    pub fn set_num_heartbeats(count0: lean_obj::Nat) -> lean_obj::Obj = "lean_io_set_heartbeats";
    /// `IO.waitAny`
    pub fn wait_any<T0: lean_obj::Value>(tasks1: &lean_types::List<lean_types::Task<T0>>) -> T0 = "lean_io_wait_any";
    /// `IO.Process.spawn`
    pub fn spawn(args0: lean_types::init::system::io::SpawnArgs) -> core::result::Result<lean_types::init::system::io::Child, lean_types::init::system::io_error::Error> = "lean_io_process_spawn";
    /// `BaseIO.mapTask`, the same.
    pub fn base_io_map_task<T0: lean_obj::Value, T1: lean_obj::Value>(f2: lean_obj::Obj, t3: lean_types::Task<T0>, prio4: lean_obj::Nat, sync5: bool) -> lean_types::Task<T1> = "slean_io_map_task";
    /// `IO.monoNanosNow`
    pub fn mono_nanos_now() -> lean_obj::Nat = "lean_io_mono_nanos_now";
    /// `IO.getStdin`
    pub fn get_stdin() -> lean_types::init::system::io::Stream = "lean_get_stdin";
    /// `IO.FS.Handle.isTty`
    pub fn is_tty(h0: &lean_obj::Obj) -> bool = "lean_io_prim_handle_is_tty";
    /// `IO.getStderr`
    pub fn get_stderr() -> lean_types::init::system::io::Stream = "lean_get_stderr";
    /// `IO.FS.Handle.write`
    pub fn write(h0: &lean_obj::Obj, buffer1: &lean_types::ByteArray) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_io_prim_handle_write";
    /// `IO.FS.Handle.mk`
    pub fn mk(r_fn0: &lean_types::init::system::file_path::FilePath, mode1: u8) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_io_prim_handle_mk";
    /// `IO.FS.createTempFile`
    pub fn create_temp_file() -> core::result::Result<lean_types::Prod<lean_obj::Obj, lean_types::init::system::file_path::FilePath>, lean_types::init::system::io_error::Error> = "lean_io_create_tempfile";
    /// `IO.setStderr`
    pub fn set_stderr(a0: lean_types::init::system::io::Stream) -> lean_types::init::system::io::Stream = "lean_get_set_stderr";
    /// `IO.FS.Handle.getLine`
    pub fn get_line(h0: &lean_obj::Obj) -> core::result::Result<lean_obj::LString, lean_types::init::system::io_error::Error> = "lean_io_prim_handle_get_line";
    /// `Runtime.forget`
    pub fn forget<T0: lean_obj::Value>(a1: T0) -> lean_obj::Obj = "lean_runtime_forget";
    /// `IO.appPath`
    pub fn app_path() -> core::result::Result<lean_types::init::system::file_path::FilePath, lean_types::init::system::io_error::Error> = "lean_io_app_path";
    /// `IO.FS.realPath`
    pub fn real_path(fname0: lean_types::init::system::file_path::FilePath) -> core::result::Result<lean_types::init::system::file_path::FilePath, lean_types::init::system::io_error::Error> = "lean_io_realpath";
    /// `IO.getTaskState`, the same.
    pub fn get_task_state<T0: lean_obj::Value>(a1: &lean_types::Task<T0>) -> u8 = "slean_io_get_task_state";
    /// `IO.Process.exit`
    pub fn exit<T0: lean_obj::Value>(a1: u8) -> core::result::Result<T0, lean_types::init::system::io_error::Error> = "lean_io_exit";
    /// `BaseIO.bindTask`, the same.
    pub fn base_io_bind_task<T0: lean_obj::Value, T1: lean_obj::Value>(t2: lean_types::Task<T0>, f3: lean_obj::Obj, prio4: lean_obj::Nat, sync5: bool) -> lean_types::Task<T1> = "slean_io_bind_task";
    /// `IO.setStdin`
    pub fn set_stdin(a0: lean_types::init::system::io::Stream) -> lean_types::init::system::io::Stream = "lean_get_set_stdin";
    /// `IO.initializing`
    pub fn initializing() -> bool = "lean_io_initializing";
    /// `System.FilePath.readDir`
    pub fn read_dir(a0: &lean_types::init::system::file_path::FilePath) -> core::result::Result<lean_obj::LArray<lean_types::init::system::io::DirEntry>, lean_types::init::system::io_error::Error> = "lean_io_read_dir";
    /// `IO.currentDir`
    pub fn current_dir() -> core::result::Result<lean_types::init::system::file_path::FilePath, lean_types::init::system::io_error::Error> = "lean_io_current_dir";
    /// `IO.FS.Handle.truncate`
    pub fn truncate(h0: &lean_obj::Obj) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_io_prim_handle_truncate";
    /// `IO.wait`
    pub fn io_wait<T0: lean_obj::Value>(t1: lean_types::Task<T0>) -> T0 = "lean_io_wait";
    /// `Runtime.markPersistent`
    pub fn mark_persistent<T0: lean_obj::Value>(a1: T0) -> T0 = "lean_runtime_mark_persistent";
    /// `IO.getRandomBytes`
    pub fn get_random_bytes(n_bytes0: usize) -> core::result::Result<lean_types::ByteArray, lean_types::init::system::io_error::Error> = "lean_io_get_random_bytes";
    /// `IO.Process.getPID`
    pub fn get_pid() -> u32 = "lean_io_process_get_pid";
    /// `IO.Process.Child.pid`.
    pub fn child_pid(cfg0: &lean_types::init::system::io::StdioConfig, a1: &lean_types::init::system::io::Child) -> u32 = "lean_io_process_child_pid";
    /// `IO.Process.Child.kill`
    pub fn kill(cfg0: &lean_types::init::system::io::StdioConfig, a1: &lean_types::init::system::io::Child, force2: bool) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_io_process_child_kill";
    /// `IO.FS.hardLink`
    pub fn hard_link(orig0: &lean_types::init::system::file_path::FilePath, link1: &lean_types::init::system::file_path::FilePath) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_io_hard_link";
    /// `IO.FS.Handle.rewind`
    pub fn rewind(h0: &lean_obj::Obj) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_io_prim_handle_rewind";
    /// `IO.FS.createDir`
    pub fn create_dir(a0: &lean_types::init::system::file_path::FilePath) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_io_create_dir";
}

/// `IO.getNumHeartbeats`, for slean's own code, which may put it into a context of Lean's: a run notes the number, and hears of a program that reads one of these
/// there (spec 043 FR34). The C function of the name is Lean code's: a run says that a program was given the count.
pub fn get_num_heartbeats() -> lean_obj::Nat {
    let count = lean_obj::heartbeats();
    slean_rt::observe::count_taken(count);
    lean_obj::Nat::from_u64(count)
}
