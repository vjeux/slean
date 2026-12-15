//! Child processes: `IO.Process.spawn`, `wait`, `tryWait`, `kill`, `takeStdin`, pid. Ported from
//! `src/runtime/process.cpp` (Lean 4, Apache 2.0): `fork`/`execvp` on Unix and `CreateProcessW`
//! (via `std::process::Command`) on Windows.

use crate::abi;
#[cfg(unix)]
use crate::io::errno;
use crate::io::io_wrap_handle;
use crate::lean::*;
#[cfg(unix)]
use core::ffi::c_char;
use core::ffi::c_int;
#[cfg(unix)]
use std::ffi::CString;

const PIPED: u8 = 0;
const INHERIT: u8 = 1;
#[cfg(unix)]
const NUL: u8 = 2;

#[cfg(unix)]
type Pid = libc::pid_t;
#[cfg(windows)]
type Pid = u32;

#[cfg(target_os = "linux")]
unsafe extern "C" {
    fn clearenv() -> c_int;
}
// Darwin has no `clearenv`: a child with no inherited environment gets a null `environ`, as in
// Lean's process.cpp.
#[cfg(target_os = "macos")]
unsafe extern "C" {
    static mut environ: *mut *mut c_char;
}

/// The process of a v4.37 `Child` (borrowed, alive for the call), in an `unsafe` block.
macro_rules! proc_of {
    ($child:expr) => {
        &*(lean_get_external_data(lean_ctor_get($child, 3)) as *const Proc)
    };
}

unsafe fn pid_of(child: b_lean_obj_arg) -> Pid {
    // SAFETY: `child` is a borrowed `IO.Process.Child`: external `Proc` handle on >= v4.37,
    // or three handle fields then its pid as `UInt32` at scalar offset 3 * 8 on <= v4.36.
    unsafe {
        if V4_37 {
            proc_of!(child).pid
        } else {
            lean_ctor_get_uint32(child, 3 * 8) as Pid
        }
    }
}

/// The exit code, with bash's `128 + signal` convention for a child killed by a signal.
#[cfg(unix)]
fn exit_code(status: c_int) -> u32 {
    if libc::WIFEXITED(status) {
        libc::WEXITSTATUS(status) as u32
    } else {
        128 + libc::WTERMSIG(status) as u32
    }
}

unsafe fn io_error(err: c_int) -> lean_obj_res {
    // SAFETY: a fresh `IO` error result decoded from an errno value, without a file name.
    unsafe { lean_io_result_mk_error(lean_decode_io_error(err, core::ptr::null_mut())) }
}

/// v4.37's spawn (uv/process.cpp, spec 036 FR3): a command that cannot start is the spawn's error, not a
/// child exiting with 255 after a message; a string with a NUL byte is refused before anything runs.
const V4_37: bool = slean_version::LEAN_MINOR >= 37;

/// The spawn error of a command that could not start (uv/process.cpp's `mk_spawn_error`): about the
/// working directory when it is not a directory (the same `errno` reports a missing directory and a
/// missing executable), else about the command.
unsafe fn spawn_error(err: c_int, cmd: b_lean_obj_arg, cwd: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: caller guarantees `cmd` is a borrowed Lean `String` and `cwd` a borrowed `Option String`.
    unsafe {
        if !lean_is_scalar(cwd) {
            let dir = lean_ctor_get(cwd, 0);
            let st = std::fs::metadata(std::ffi::OsStr::from_encoded_bytes_unchecked(
                lean_string_bytes(dir),
            ));
            match st {
                Ok(m) if m.is_dir() => {}
                Ok(_) => return lean_io_result_mk_error(lean_decode_io_error(libc::ENOTDIR, dir)),
                Err(e) => {
                    #[cfg(unix)]
                    let code = e.raw_os_error().unwrap_or(libc::ENOENT);
                    #[cfg(windows)]
                    let code = crate::io::win32_to_errno(e.raw_os_error().unwrap_or(2) as u32);
                    return lean_io_result_mk_error(lean_decode_io_error(code, dir));
                }
            }
        }
        lean_io_result_mk_error(lean_decode_io_error(err, cmd))
    }
}

/// The first string of a spawn's arguments that a C string cannot carry (uv/process.cpp's `find_nul`):
/// the command, an argument, the working directory, an environment variable's name or value.
unsafe fn find_nul(
    cmd: b_lean_obj_arg,
    args: b_lean_obj_arg,
    cwd: b_lean_obj_arg,
    env: b_lean_obj_arg,
) -> Option<b_lean_obj_arg> {
    // SAFETY: caller guarantees `cmd`, `args`, `cwd`, and `env` are valid borrowed Lean objects.
    unsafe {
        let has_nul = |s: b_lean_obj_arg| lean_string_bytes(s).contains(&0);
        let mut all = vec![cmd];
        all.extend((0..lean_array_size(args)).map(|i| lean_array_get_core(args, i)));
        if !lean_is_scalar(cwd) {
            all.push(lean_ctor_get(cwd, 0));
        }
        for i in 0..lean_array_size(env) {
            let pair = lean_array_get_core(env, i);
            all.push(lean_ctor_get(pair, 0));
            let v = lean_ctor_get(pair, 1);
            if !lean_is_scalar(v) {
                all.push(lean_ctor_get(v, 0));
            }
        }
        all.into_iter().find(|&s| has_nul(s))
    }
}

/// v4.37's child process (uv/process.cpp's `lean_uv_process_object`, spec 036 FR3): its exit, recorded
/// by a thread of its own that reaps it as soon as it exits, whether or not anyone waits for it, so
/// that no child lingers as a zombie once its `Child` is dropped (v4.37's `spawn` says so), a second
/// `wait` answers the same exit code, and `kill` after the exit signals nothing. The `Child` holds it
/// as its fourth field, an external object.
struct Proc {
    pid: Pid,
    #[cfg(windows)]
    handle: core::sync::atomic::AtomicIsize,
    #[cfg_attr(not(feature = "lean_4_37"), allow(dead_code))] // read by v4.37's `kill`
    setsid: bool,
    /// Whether a thread of its own reaps it (else `wait` and `tryWait` do, as before v4.37).
    watched: core::sync::atomic::AtomicBool,
    exit: std::sync::Mutex<Option<u32>>,
    exited: std::sync::Condvar,
}

#[cfg(windows)]
impl Drop for Proc {
    fn drop(&mut self) {
        let h = self.handle.swap(0, core::sync::atomic::Ordering::AcqRel);
        if h != 0 {
            // SAFETY: owns the Win32 process handle until `Proc` drops.
            unsafe {
                windows_sys::Win32::Foundation::CloseHandle(h as _);
            }
        }
    }
}

extern "C-unwind" fn proc_finalize(p: *mut core::ffi::c_void) {
    // SAFETY: the `Arc` the external object was made from (`spawn`), released once.
    drop(unsafe { std::sync::Arc::from_raw(p as *const Proc) });
}

extern "C-unwind" fn proc_foreach(_: *mut core::ffi::c_void, _: b_lean_obj_arg) {}

fn proc_class() -> *mut lean_external_class {
    static CLASS: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *CLASS.get_or_init(|| {
        crate::object::lean_register_external_class(Some(proc_finalize), Some(proc_foreach))
            as usize
    }) as *mut lean_external_class
}

/// On Windows (<= v4.36), `IO.Process.Child` carries only `pid: u32`; keep each spawned child's
/// Win32 process handle here until `wait` / `tryWait` reaps it.
#[cfg(windows)]
fn win_handles() -> &'static std::sync::Mutex<std::collections::HashMap<u32, isize>> {
    static M: std::sync::OnceLock<std::sync::Mutex<std::collections::HashMap<u32, isize>>> =
        std::sync::OnceLock::new();
    M.get_or_init(Default::default)
}

#[cfg(windows)]
unsafe fn win_wait_handle(handle: isize, blocking: bool) -> Result<Option<u32>, c_int> {
    use windows_sys::Win32::Foundation::{GetLastError, WAIT_FAILED, WAIT_OBJECT_0, WAIT_TIMEOUT};
    use windows_sys::Win32::System::Threading::{
        GetExitCodeProcess, INFINITE, WaitForSingleObject,
    };
    let timeout = if blocking { INFINITE } else { 0 };
    // SAFETY: `handle` is a valid Win32 process handle owned by the caller.
    unsafe {
        let r = WaitForSingleObject(handle as _, timeout);
        if r == WAIT_TIMEOUT {
            return Ok(None);
        }
        if r == WAIT_FAILED || r != WAIT_OBJECT_0 {
            return Err(crate::io::win32_to_errno(GetLastError()));
        }
        let mut code: u32 = 0;
        if GetExitCodeProcess(handle as _, &mut code) == 0 {
            return Err(crate::io::win32_to_errno(GetLastError()));
        }
        Ok(Some(code))
    }
}

/// The reaping thread's body: waits for the child's exit without reaping it, then reaps it with the
/// lock held that `kill` takes, so that the pid is free for reuse only once `kill` sees the exit.
#[cfg(unix)]
fn reap(p: &Proc) {
    // SAFETY: `waitid` writes `info` and reaps nothing (`WNOWAIT`); its report's status is read for
    // an exited child only; `waitpid` then reaps that child, this process's own.
    unsafe {
        let code = loop {
            let mut info: libc::siginfo_t = core::mem::zeroed();
            let r = libc::waitid(
                libc::P_PID,
                p.pid as libc::id_t,
                &mut info,
                libc::WEXITED | libc::WNOWAIT,
            );
            if r == 0 {
                // bash's `128 + signal` for a child a signal ended
                let status = info.si_status() as u32;
                break if info.si_code == libc::CLD_EXITED {
                    status
                } else {
                    128 + status
                };
            }
            if errno() != libc::EINTR {
                // reaped by someone else (a `waitpid(-1)` of the program's): its status is lost
                break 255;
            }
        };
        let mut exit = p.exit.lock().unwrap();
        libc::waitpid(p.pid, core::ptr::null_mut(), 0);
        *exit = Some(code);
        p.exited.notify_all();
    }
}

#[cfg(windows)]
fn reap(p: &Proc) {
    let h = p.handle.load(core::sync::atomic::Ordering::Acquire);
    // SAFETY: `h` stays valid for the lifetime of `Arc<Proc>` (closed only in `Proc::drop`).
    let code = unsafe { win_wait_handle(h, true) }
        .ok()
        .flatten()
        .unwrap_or(255);
    let mut exit = p.exit.lock().unwrap();
    *exit = Some(code);
    p.exited.notify_all();
}

/// A v4.37 `Child` for the process `pid`: its standard stream handles, then its process object, whose
/// reaping thread starts here (a thread that runs no Lean code: a small stack). Should no thread
/// start, `wait` and `tryWait` reap the child themselves, as before v4.37.
#[cfg(unix)]
fn new_proc(pid: Pid, setsid: bool) -> std::sync::Arc<Proc> {
    let p = std::sync::Arc::new(Proc {
        pid,
        setsid,
        watched: core::sync::atomic::AtomicBool::new(true),
        exit: std::sync::Mutex::new(None),
        exited: std::sync::Condvar::new(),
    });
    let reaper = p.clone();
    let watched = std::thread::Builder::new()
        .name("lean-child-reaper".into())
        .stack_size(64 * 1024)
        .spawn(move || reap(&reaper))
        .is_ok();
    if !watched {
        p.watched
            .store(false, core::sync::atomic::Ordering::Relaxed);
    }
    p
}

#[cfg(windows)]
fn new_proc(pid: Pid, handle: isize, setsid: bool) -> std::sync::Arc<Proc> {
    let p = std::sync::Arc::new(Proc {
        pid,
        handle: core::sync::atomic::AtomicIsize::new(handle),
        setsid,
        watched: core::sync::atomic::AtomicBool::new(true),
        exit: std::sync::Mutex::new(None),
        exited: std::sync::Condvar::new(),
    });
    let reaper = p.clone();
    let watched = std::thread::Builder::new()
        .name("lean-child-reaper".into())
        .stack_size(64 * 1024)
        .spawn(move || reap(&reaper))
        .is_ok();
    if !watched {
        p.watched
            .store(false, core::sync::atomic::Ordering::Relaxed);
    }
    p
}

/// An unwatched child's exit (`waitpid`'s result and status): `None` while it runs.
#[cfg(unix)]
fn exit_of_waitpid(r: libc::pid_t, status: c_int) -> Result<Option<u32>, c_int> {
    match r {
        -1 => Err(errno()),
        0 => Ok(None),
        _ => Ok(Some(exit_code(status))),
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_process_child_wait(
    _: b_lean_obj_arg,
    child: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: waits for the borrowed child's process and builds a fresh result.
    unsafe {
        if V4_37 {
            // v4.37: the exit code once the child has exited; refused on the event loop thread,
            // whose waits never end in Lean, where its callbacks reap children
            let p: &Proc = proc_of!(child);
            let mut exit = p.exit.lock().unwrap();
            if exit.is_none() && crate::uv::event_loop::on_loop_thread() {
                return crate::io::io_result_mk_error_str(
                    "cannot wait for a child process on the event loop thread",
                );
            }
            if exit.is_none() && !p.watched.load(core::sync::atomic::Ordering::Relaxed) {
                #[cfg(unix)]
                {
                    let mut status = 0;
                    match exit_of_waitpid(libc::waitpid(p.pid, &mut status, 0), status) {
                        Ok(e) => *exit = e,
                        Err(e) => return io_error(e),
                    }
                }
                #[cfg(windows)]
                {
                    let h = p.handle.load(core::sync::atomic::Ordering::Acquire);
                    match win_wait_handle(h, true) {
                        Ok(e) => *exit = e,
                        Err(e) => return io_error(e),
                    }
                }
            }
            while exit.is_none() {
                exit = p.exited.wait(exit).unwrap();
            }
            return lean_io_result_mk_ok(lean_box_uint32(exit.unwrap()));
        }
        #[cfg(unix)]
        {
            let mut status = 0;
            if libc::waitpid(pid_of(child), &mut status, 0) == -1 {
                return io_error(errno());
            }
            lean_io_result_mk_ok(lean_box_uint32(exit_code(status)))
        }
        #[cfg(windows)]
        {
            let pid = pid_of(child);
            let h = win_handles().lock().unwrap().remove(&pid);
            let Some(h) = h else {
                return io_error(libc::ECHILD);
            };
            let res = win_wait_handle(h, true);
            windows_sys::Win32::Foundation::CloseHandle(h as _);
            match res {
                Ok(Some(code)) => lean_io_result_mk_ok(lean_box_uint32(code)),
                Ok(None) => io_error(libc::EIO),
                Err(e) => io_error(e),
            }
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_process_child_try_wait(
    _: b_lean_obj_arg,
    child: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: non-blocking exit check on the borrowed child; `some status` is fresh and set.
    unsafe {
        if V4_37 {
            // v4.37: the exit code if the child has exited, without waiting
            let p: &Proc = proc_of!(child);
            let mut exit = p.exit.lock().unwrap();
            if exit.is_none() && !p.watched.load(core::sync::atomic::Ordering::Relaxed) {
                #[cfg(unix)]
                {
                    let mut status = 0;
                    match exit_of_waitpid(libc::waitpid(p.pid, &mut status, libc::WNOHANG), status)
                    {
                        Ok(e) => *exit = e,
                        Err(e) => return io_error(e),
                    }
                }
                #[cfg(windows)]
                {
                    let h = p.handle.load(core::sync::atomic::Ordering::Acquire);
                    match win_wait_handle(h, false) {
                        Ok(e) => *exit = e,
                        Err(e) => return io_error(e),
                    }
                }
            }
            return match *exit {
                None => lean_io_result_mk_ok(lean_box(0)),
                Some(code) => {
                    let some = lean_alloc_ctor(1, 1, 0);
                    lean_ctor_set(some, 0, lean_box_uint32(code));
                    lean_io_result_mk_ok(some)
                }
            };
        }
        #[cfg(unix)]
        {
            let mut status = 0;
            match libc::waitpid(pid_of(child), &mut status, libc::WNOHANG) {
                -1 => io_error(errno()),
                0 => lean_io_result_mk_ok(lean_box(0)),
                _ => {
                    let some = lean_alloc_ctor(1, 1, 0);
                    lean_ctor_set(some, 0, lean_box_uint32(exit_code(status)));
                    lean_io_result_mk_ok(some)
                }
            }
        }
        #[cfg(windows)]
        {
            let pid = pid_of(child);
            let h = win_handles().lock().unwrap().get(&pid).copied();
            let Some(h) = h else {
                return io_error(libc::ECHILD);
            };
            match win_wait_handle(h, false) {
                Err(e) => io_error(e),
                Ok(None) => lean_io_result_mk_ok(lean_box(0)),
                Ok(Some(code)) => {
                    if let Some(h) = win_handles().lock().unwrap().remove(&pid) {
                        windows_sys::Win32::Foundation::CloseHandle(h as _);
                    }
                    let some = lean_alloc_ctor(1, 1, 0);
                    lean_ctor_set(some, 0, lean_box_uint32(code));
                    lean_io_result_mk_ok(some)
                }
            }
        }
    }
}

slean_version::if_lt_4_37! {
    /// Sends `sig` to `child` (to its process group under `setsid`) on Unix, or calls
    /// `TerminateProcess` on Windows.
    ///
    /// # Safety
    /// `child` is a live borrowed `IO.Process.Child`.
    #[cfg(unix)]
    unsafe fn kill_child(child: b_lean_obj_arg, sig: c_int) -> lean_obj_res {
        // SAFETY: reads the borrowed child's pid and `setsid` flag, then signals it.
        unsafe {
            let pid = pid_of(child);
            let setsid = lean_ctor_get_uint8(child, 3 * 8 + 4) != 0;
            let r = if setsid {
                libc::killpg(pid, sig)
            } else {
                libc::kill(pid, sig)
            };
            if r == -1 {
                return io_error(errno());
            }
            lean_io_result_mk_ok(lean_box(0))
        }
    }

    /// `IO.Process.Child.kill` (<= v4.36): `SIGKILL` on Unix, `TerminateProcess` on Windows.
    ///
    /// # Safety
    /// `child` is a live borrowed `IO.Process.Child`.
    #[abi]
    pub unsafe extern "C-unwind" fn lean_io_process_child_kill(
        _: b_lean_obj_arg,
        child: b_lean_obj_arg,
    ) -> lean_obj_res {
        #[cfg(unix)]
        // SAFETY: `child` satisfies `kill_child`'s contract.
        unsafe {
            kill_child(child, libc::SIGKILL)
        }
        #[cfg(windows)]
        // SAFETY: reads the borrowed child's pid and terminates its Win32 process handle.
        unsafe {
            use windows_sys::Win32::Foundation::GetLastError;
            use windows_sys::Win32::System::Threading::TerminateProcess;
            let pid = pid_of(child);
            let h = win_handles().lock().unwrap().get(&pid).copied();
            let Some(h) = h else {
                return io_error(libc::ESRCH);
            };
            if TerminateProcess(h as _, 1) == 0 {
                return io_error(crate::io::win32_to_errno(GetLastError()));
            }
            lean_io_result_mk_ok(lean_box(0))
        }
    }
}

slean_version::if_ge_4_37! {
    /// `IO.Process.Child.kill (force := true)` (v4.37, uv/process.cpp): `SIGKILL`, or `SIGTERM` when not
    /// `force` (on Windows, `TerminateProcess`).
    ///
    /// # Safety
    /// `child` is a live borrowed `IO.Process.Child`.
    #[abi]
    pub unsafe extern "C-unwind" fn lean_io_process_child_kill(
        _: b_lean_obj_arg,
        child: b_lean_obj_arg,
        force: u8,
    ) -> lean_obj_res {
        // SAFETY: `child` carries a live `Proc` handle whose lock guards pid reuse.
        unsafe {
            #[cfg(unix)]
            {
                let sig = if force != 0 {
                    libc::SIGKILL
                } else {
                    libc::SIGTERM
                };
                let p: &Proc = proc_of!(child);
                // the reaping thread reaps only with this lock held: the pid is still the child's
                let exit = p.exit.lock().unwrap();
                // a process group outlives its leader as long as it has members: signaled after the
                // child's exit too; nothing left to signal (`ESRCH`, an exited child) is no error
                let r = if p.setsid {
                    libc::killpg(p.pid, sig)
                } else if exit.is_some() {
                    0
                } else {
                    libc::kill(p.pid, sig)
                };
                if r == -1 && errno() != libc::ESRCH {
                    return io_error(errno());
                }
                lean_io_result_mk_ok(lean_box(0))
            }
            #[cfg(windows)]
            {
                let _ = force;
                use windows_sys::Win32::Foundation::GetLastError;
                use windows_sys::Win32::System::Threading::TerminateProcess;
                let p: &Proc = proc_of!(child);
                let exit = p.exit.lock().unwrap();
                if exit.is_some() {
                    return lean_io_result_mk_ok(lean_box(0));
                }
                let h = p.handle.load(core::sync::atomic::Ordering::Acquire);
                if h != 0 && TerminateProcess(h as _, 1) == 0 {
                    let err = GetLastError();
                    // Access denied after the process already terminated is harmless.
                    if win_wait_handle(h, false).ok().flatten().is_none() {
                        return io_error(crate::io::win32_to_errno(err));
                    }
                }
                lean_io_result_mk_ok(lean_box(0))
            }
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_process_child_pid(
    _: b_lean_obj_arg,
    child: b_lean_obj_arg,
) -> u32 {
    // SAFETY: as `pid_of`.
    unsafe { pid_of(child) as u32 }
}

/// `takeStdin : Child cfg → IO (cfg.stdin.toHandleType × Child {cfg with stdin := .null})`
#[abi]
pub unsafe extern "C-unwind" fn lean_io_process_child_take_stdin(
    _: b_lean_obj_arg,
    child: lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: `child2` is a fresh `Child` of the same layout (three objects, the pid and the
    // flag); each field copied from the owned `child` takes its own reference before `child` is
    // released; the pair is fresh and set before it is returned.
    unsafe {
        if V4_37 {
            // v4.37: the handles and the process object, its stdin taken
            let child2 = lean_alloc_ctor(0, 4, 0);
            lean_ctor_set(child2, 0, lean_box(0));
            for i in 1..4 {
                let o = lean_ctor_get(child, i);
                lean_inc(o);
                lean_ctor_set(child2, i, o);
            }
            let stdin = lean_ctor_get(child, 0);
            lean_inc(stdin);
            lean_dec(child);
            let r = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(r, 0, stdin);
            lean_ctor_set(r, 1, child2);
            return lean_io_result_mk_ok(r);
        }
        let child2 = lean_alloc_ctor(0, 3, 4 + 1);
        lean_ctor_set(child2, 0, lean_box(0));
        for i in 1..3 {
            let h = lean_ctor_get(child, i);
            lean_inc(h);
            lean_ctor_set(child2, i, h);
        }
        lean_ctor_set_uint32(child2, 3 * 8, lean_ctor_get_uint32(child, 3 * 8));
        lean_ctor_set_uint8(child2, 3 * 8 + 4, lean_ctor_get_uint8(child, 3 * 8 + 4));
        let stdin = lean_ctor_get(child, 0);
        lean_inc(stdin);
        lean_dec(child);
        let r = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(r, 0, stdin);
        lean_ctor_set(r, 1, child2);
        lean_io_result_mk_ok(r)
    }
}

#[cfg(unix)]
struct Pipe {
    read: c_int,
    write: c_int,
}

#[cfg(unix)]
fn setup_stdio(mode: u8) -> Result<Option<Pipe>, c_int> {
    if mode != PIPED {
        return Ok(None);
    }
    let mut fds = [0; 2];
    let e = crate::os::pipe_cloexec(&mut fds, false);
    if e != 0 {
        return Err(-e);
    }
    Ok(Some(Pipe {
        read: fds[0],
        write: fds[1],
    }))
}

/// The C string Lean's `string.data()` denotes: the bytes up to the first NUL.
#[cfg(unix)]
unsafe fn cstring(s: b_lean_obj_arg) -> CString {
    // SAFETY: `s` is a borrowed Lean string, whose bytes live as long as the borrow.
    let b = unsafe { lean_string_bytes(s) };
    let end = b.iter().position(|&c| c == 0).unwrap_or(b.len());
    CString::new(&b[..end]).unwrap()
}

/// Writes `msg` to the child's stderr and exits with 255 without running exit handlers. As in
/// Lean, where the message goes through `std::cerr` (tied to `std::cout`, synchronized with C
/// stdio), the inherited stdout buffer is flushed first: whatever the parent had buffered lands in
/// the child's stdout.
#[cfg(unix)]
unsafe fn child_fail(parts: &[&[u8]]) -> ! {
    // SAFETY: in the forked child: flushes the inherited `stdout` stream, writes the message's
    // byte slices to fd 2, then `_exit`s without running the parent's exit handlers.
    unsafe {
        libc::fflush(crate::io::stdio_out());
        for p in parts {
            libc::write(2, p.as_ptr() as *const libc::c_void, p.len());
        }
        libc::_exit(-1)
    }
}

#[cfg(unix)]
unsafe fn redirect(mode: u8, pipe: &Option<Pipe>, target: c_int) {
    // SAFETY: in the forked child, on descriptors it owns: the pipe ends `spawn` made before the
    // fork, standard descriptor `target`, and `/dev/null` opened here.
    unsafe {
        if let Some(p) = pipe {
            if target == 0 {
                libc::dup2(p.read, 0);
                libc::close(p.write);
            } else {
                libc::dup2(p.write, target);
                libc::close(p.read);
            }
        } else if mode == NUL {
            let fd = libc::open(
                c"/dev/null".as_ptr(),
                if target == 0 {
                    libc::O_RDONLY
                } else {
                    libc::O_WRONLY
                },
            );
            libc::dup2(fd, target);
        }
    }
}

#[cfg(unix)]
#[allow(clippy::too_many_arguments)]
unsafe fn spawn(
    cmd: b_lean_obj_arg,
    args: b_lean_obj_arg,
    modes: [u8; 3],
    cwd: b_lean_obj_arg,
    env: b_lean_obj_arg,
    inherit_env: bool,
    do_setsid: bool,
) -> Result<lean_obj_res, c_int> {
    // SAFETY: the borrowed `SpawnArgs` fields are read as Lean lays them out (arrays of strings,
    // `Option String`s, pairs). Every C string and argv pointer is built before `fork`; the child
    // only sets up its environment, descriptors, directory and session, then `execvp`s or
    // `_exit`s. The parent closes its pipe ends and wraps the others in fresh handles, and the
    // `Child` cell it returns is fresh, with every field set.
    unsafe {
        let pipes = [
            setup_stdio(modes[0])?,
            setup_stdio(modes[1])?,
            setup_stdio(modes[2])?,
        ];
        // Everything the child needs is prepared before `fork`.
        let mut argv_c = vec![cstring(cmd)];
        for i in 0..lean_array_size(args) {
            argv_c.push(cstring(lean_array_get_core(args, i)));
        }
        let mut argv: Vec<*const c_char> = argv_c.iter().map(|s| s.as_ptr()).collect();
        argv.push(core::ptr::null());
        let mut env_c = Vec::new();
        for i in 0..lean_array_size(env) {
            let pair = lean_array_get_core(env, i);
            let (k, v) = (lean_ctor_get(pair, 0), lean_ctor_get(pair, 1));
            let val = if lean_is_scalar(v) {
                None
            } else {
                Some(cstring(lean_ctor_get(v, 0)))
            };
            env_c.push((cstring(k), val));
        }
        let cwd_c = if lean_is_scalar(cwd) {
            None
        } else {
            Some(cstring(lean_ctor_get(cwd, 0)))
        };

        // v4.37: the child writes why it could not start (its `errno`) to this pipe, which `exec` closes
        let mut start = [-1; 2];
        if V4_37 {
            let e = crate::os::pipe_cloexec(&mut start, false);
            if e != 0 {
                return Err(-e);
            }
        }
        let fail = |parts: &[&[u8]]| -> ! {
            if V4_37 {
                let e = errno();
                libc::write(start[1], (&raw const e) as *const libc::c_void, 4);
                libc::_exit(127)
            }
            child_fail(parts)
        };
        let pid = libc::fork();
        if pid == 0 {
            if V4_37 {
                // libuv's child setup (uv__process_child_init): the signals this process ignores or
                // handles (`SIGPIPE`, ignored by the runtime) have their default dispositions in the
                // child, and none is blocked
                for sig in 1..32 {
                    if sig != libc::SIGKILL && sig != libc::SIGSTOP {
                        libc::signal(sig, libc::SIG_DFL);
                    }
                }
                let mut set: libc::sigset_t = core::mem::zeroed();
                libc::sigemptyset(&mut set);
                libc::sigprocmask(libc::SIG_SETMASK, &set, core::ptr::null_mut());
            }
            if !inherit_env {
                #[cfg(target_os = "linux")]
                clearenv();
                #[cfg(target_os = "macos")]
                {
                    environ = core::ptr::null_mut();
                }
            }
            for (k, v) in &env_c {
                match v {
                    Some(v) => libc::setenv(k.as_ptr(), v.as_ptr(), 1),
                    None => libc::unsetenv(k.as_ptr()),
                };
            }
            redirect(modes[0], &pipes[0], 0);
            redirect(modes[1], &pipes[1], 1);
            redirect(modes[2], &pipes[2], 2);
            if let Some(dir) = &cwd_c
                && libc::chdir(dir.as_ptr()) < 0
            {
                fail(&[b"could not change directory to ", dir.as_bytes(), b"\n"]);
            }
            if do_setsid && libc::setsid() < 0 {
                fail(&[b"setsid failed\n"]);
            }
            libc::execvp(argv[0], argv.as_ptr());
            fail(&[
                b"could not execute external process '",
                argv_c[0].as_bytes(),
                b"'\n",
            ]);
        } else if pid == -1 {
            let e = errno();
            if V4_37 {
                libc::close(start[0]);
                libc::close(start[1]);
            }
            return Err(e);
        }
        if V4_37 {
            libc::close(start[1]);
            let mut e: c_int = 0;
            let n = loop {
                let n = libc::read(start[0], (&raw mut e) as *mut libc::c_void, 4);
                if !(n < 0 && errno() == libc::EINTR) {
                    break n;
                }
            };
            libc::close(start[0]);
            if n == 4 {
                // it did not start: reaped, its pipes closed, the error the spawn's
                let mut status = 0;
                libc::waitpid(pid, &mut status, 0);
                for p in pipes.iter().flatten() {
                    libc::close(p.read);
                    libc::close(p.write);
                }
                return Ok(spawn_error(e, cmd, cwd));
            }
        }

        let mut handles = [lean_box(0); 3];
        for (i, p) in pipes.iter().enumerate() {
            if let Some(p) = p {
                let (keep, close, mode) = if i == 0 {
                    (p.write, p.read, c"w")
                } else {
                    (p.read, p.write, c"r")
                };
                libc::close(close);
                handles[i] = io_wrap_handle(libc::fdopen(keep, mode.as_ptr()));
            }
        }
        if V4_37 {
            // v4.37: the handles, then the process object, whose reaping thread starts now
            let r = lean_alloc_ctor(0, 4, 0);
            for (i, h) in handles.into_iter().enumerate() {
                lean_ctor_set(r, i as u32, h);
            }
            let p = new_proc(pid, do_setsid);
            let ext = lean_alloc_external(proc_class(), std::sync::Arc::into_raw(p) as *mut _);
            lean_ctor_set(r, 3, ext);
            return Ok(lean_io_result_mk_ok(r));
        }
        let r = lean_alloc_ctor(0, 3, 4 + 1);
        for (i, h) in handles.into_iter().enumerate() {
            lean_ctor_set(r, i as u32, h);
        }
        lean_ctor_set_uint32(r, 3 * 8, pid as u32);
        lean_ctor_set_uint8(r, 3 * 8 + 4, do_setsid as u8);
        Ok(lean_io_result_mk_ok(r))
    }
}

#[cfg(windows)]
#[allow(clippy::too_many_arguments)]
unsafe fn spawn(
    cmd: b_lean_obj_arg,
    args: b_lean_obj_arg,
    modes: [u8; 3],
    cwd: b_lean_obj_arg,
    env: b_lean_obj_arg,
    inherit_env: bool,
    do_setsid: bool,
) -> Result<lean_obj_res, c_int> {
    use std::os::windows::io::IntoRawHandle;
    use std::os::windows::process::CommandExt;
    use std::process::{Command, Stdio};
    unsafe extern "C" {
        fn _open_osfhandle(osfhandle: isize, flags: c_int) -> c_int;
        fn _fdopen(fd: c_int, mode: *const core::ffi::c_char) -> *mut libc::FILE;
    }
    const O_BINARY: c_int = 0x8000;
    const CREATE_NEW_PROCESS_GROUP: u32 = 0x0000_0200;
    let to_stdio = |m: u8| match m {
        PIPED => Stdio::piped(),
        INHERIT => Stdio::inherit(),
        _ => Stdio::null(),
    };
    let read_str = |o: b_lean_obj_arg| -> String {
        // SAFETY: `o` is a borrowed Lean string.
        let b = unsafe { lean_string_bytes(o) };
        let end = b.iter().position(|&c| c == 0).unwrap_or(b.len());
        String::from_utf8_lossy(&b[..end]).into_owned()
    };
    // SAFETY: reads borrowed `SpawnArgs` fields per Lean's layout, spawns via `Command`, wraps
    // owned Win32 pipe handles into UCRT `FILE *` streams, and builds a fresh `Child` object.
    unsafe {
        let mut c = Command::new(read_str(cmd));
        for i in 0..lean_array_size(args) {
            c.arg(read_str(lean_array_get_core(args, i)));
        }
        if !lean_is_scalar(cwd) {
            c.current_dir(read_str(lean_ctor_get(cwd, 0)));
        }
        if !inherit_env {
            c.env_clear();
        }
        for i in 0..lean_array_size(env) {
            let pair = lean_array_get_core(env, i);
            let k = read_str(lean_ctor_get(pair, 0));
            let v = lean_ctor_get(pair, 1);
            if lean_is_scalar(v) {
                c.env_remove(k);
            } else {
                c.env(k, read_str(lean_ctor_get(v, 0)));
            }
        }
        c.stdin(to_stdio(modes[0]))
            .stdout(to_stdio(modes[1]))
            .stderr(to_stdio(modes[2]));
        if do_setsid {
            c.creation_flags(CREATE_NEW_PROCESS_GROUP);
        }
        let mut child = match c.spawn() {
            Ok(ch) => ch,
            Err(e) => {
                let code = crate::io::win32_to_errno(e.raw_os_error().unwrap_or(2) as u32);
                if V4_37 {
                    return Ok(spawn_error(code, cmd, cwd));
                }
                return Err(code);
            }
        };
        let wrap_pipe = |raw: *mut core::ffi::c_void, mode: &core::ffi::CStr| -> lean_obj_res {
            let fd = _open_osfhandle(raw as isize, O_BINARY);
            if fd < 0 {
                windows_sys::Win32::Foundation::CloseHandle(raw);
                return lean_box(0);
            }
            let fp = _fdopen(fd, mode.as_ptr());
            if fp.is_null() {
                libc::close(fd);
                return lean_box(0);
            }
            io_wrap_handle(fp)
        };
        let mut handles = [lean_box(0); 3];
        if let Some(s) = child.stdin.take() {
            handles[0] = wrap_pipe(s.into_raw_handle(), c"wb");
        }
        if let Some(s) = child.stdout.take() {
            handles[1] = wrap_pipe(s.into_raw_handle(), c"rb");
        }
        if let Some(s) = child.stderr.take() {
            handles[2] = wrap_pipe(s.into_raw_handle(), c"rb");
        }
        let pid = child.id();
        let proc_handle = child.into_raw_handle() as isize;
        if V4_37 {
            let r = lean_alloc_ctor(0, 4, 0);
            for (i, h) in handles.into_iter().enumerate() {
                lean_ctor_set(r, i as u32, h);
            }
            let p = new_proc(pid, proc_handle, do_setsid);
            let ext = lean_alloc_external(proc_class(), std::sync::Arc::into_raw(p) as *mut _);
            lean_ctor_set(r, 3, ext);
            return Ok(lean_io_result_mk_ok(r));
        }
        win_handles().lock().unwrap().insert(pid, proc_handle);
        let r = lean_alloc_ctor(0, 3, 4 + 1);
        for (i, h) in handles.into_iter().enumerate() {
            lean_ctor_set(r, i as u32, h);
        }
        lean_ctor_set_uint32(r, 3 * 8, pid);
        lean_ctor_set_uint8(r, 3 * 8 + 4, do_setsid as u8);
        Ok(lean_io_result_mk_ok(r))
    }
}

/// `spawn (args : SpawnArgs) : IO (Child args.toStdioConfig)`
#[abi]
pub unsafe extern "C-unwind" fn lean_io_process_spawn(args: lean_obj_arg) -> lean_obj_res {
    // SAFETY: the owned `SpawnArgs`: its stdio config's three `UInt8` modes, its five object
    // fields (borrowed by `spawn`) and two `UInt8` flags at scalar offset 5 * 8; released after.
    unsafe {
        let cfg = lean_ctor_get(args, 0);
        let modes = [
            lean_ctor_get_uint8(cfg, 0),
            lean_ctor_get_uint8(cfg, 1),
            lean_ctor_get_uint8(cfg, 2),
        ];
        if V4_37
            && let Some(s) = find_nul(
                lean_ctor_get(args, 1),
                lean_ctor_get(args, 2),
                lean_ctor_get(args, 3),
                lean_ctor_get(args, 4),
            )
        {
            let r = crate::io::embedded_nul_error(s);
            lean_dec(args);
            return r;
        }
        if modes[0] == INHERIT {
            libc::fflush(crate::io::stdio_out());
        }
        let r = spawn(
            lean_ctor_get(args, 1),
            lean_ctor_get(args, 2),
            modes,
            lean_ctor_get(args, 3),
            lean_ctor_get(args, 4),
            lean_ctor_get_uint8(args, 5 * 8) != 0,
            lean_ctor_get_uint8(args, 5 * 8 + 1) != 0,
        );
        lean_dec(args);
        match r {
            Ok(r) => r,
            Err(e) => io_error(e),
        }
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    /// A child of this process running `sh -c script`; its pid. The runtime under test reaps it
    /// (`std`'s handle, dropped here, never would).
    #[allow(clippy::zombie_processes)]
    fn sh(script: &str) -> libc::pid_t {
        let c = std::process::Command::new("sh")
            .args(["-c", script])
            .spawn()
            .expect("sh");
        // `std`'s handle reaps nothing when dropped
        c.id() as libc::pid_t
    }

    fn exit_of(p: &Proc) -> u32 {
        let mut exit = p.exit.lock().unwrap();
        while exit.is_none() {
            exit = p.exited.wait(exit).unwrap();
        }
        exit.unwrap()
    }

    /// spec 036 FR3: v4.37's children are reaped by a thread of their own as soon as they exit: the
    /// exit code (bash's `128 + signal` for a signal) is recorded for every later `wait`, and a child
    /// whose process object is dropped before it exits does not linger as a zombie.
    #[test]
    fn children_are_reaped_as_they_exit() {
        let p = new_proc(sh("exit 7"), false);
        assert!(p.watched.load(core::sync::atomic::Ordering::Relaxed));
        assert_eq!(exit_of(&p), 7);
        assert_eq!(exit_of(&p), 7, "a second wait answers the same exit code");
        let p = new_proc(sh("kill -9 $$"), false);
        assert_eq!(exit_of(&p), 128 + libc::SIGKILL as u32);
        // dropped before its exit: reaped all the same (no `/proc` entry left, not even a zombie)
        let pid = sh("sleep 0.2");
        drop(new_proc(pid, false));
        let reaped = (0..500).any(|_| {
            std::thread::sleep(std::time::Duration::from_millis(10));
            std::fs::metadata(format!("/proc/{pid}")).is_err()
        });
        assert!(reaped, "the dropped child {pid} was not reaped");
    }
}

/// spec 010 FR28: points this process's standard output and error at `out` and `err` (a forked
/// child's job pipes or files, after [`crate::task::fork_runtime`]). Every C stream (Lean's
/// handles are C streams) and Rust's standard streams are flushed first, so that nothing written
/// before lands in the new files; then `dup2` puts the new files on descriptors 1 and 2, where every
/// writer writes (Lean's `IO.println`, Rust's `println!`, a panic's message, C code), and the
/// originals are closed (a file already on its descriptor stays).
#[cfg(unix)]
pub fn redirect_stdio(out: std::os::fd::OwnedFd, err: std::os::fd::OwnedFd) -> std::io::Result<()> {
    use std::io::Write as _;
    use std::os::fd::{AsRawFd as _, IntoRawFd as _};
    let _ = std::io::stdout().flush();
    let _ = std::io::stderr().flush();
    // SAFETY: `fflush(NULL)` flushes every open C stream, each under its own lock.
    unsafe { libc::fflush(core::ptr::null_mut()) };
    for (fd, target) in [(out, 1), (err, 2)] {
        if fd.as_raw_fd() == target {
            // already in place: keep it open
            let _ = fd.into_raw_fd();
            continue;
        }
        // SAFETY: `fd` is an open descriptor owned here; `dup2` replaces `target` atomically.
        if unsafe { libc::dup2(fd.as_raw_fd(), target) } < 0 {
            return Err(std::io::Error::last_os_error());
        }
    }
    Ok(())
}
