//! Child processes: `IO.Process.spawn`, `wait`, `tryWait`, `kill`, `takeStdin`, pid. Ported from
//! `src/runtime/uv/process.cpp` (Lean v4.37.0, Apache 2.0): `posix_spawnp` on Unix (spec 010 FR50;
//! `fork` and `execvp` for a child that did not start, which says why) and `CreateProcessW` (via
//! `std::process::Command`) on Windows.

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
    unsafe { proc_of!(child).pid }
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

/// The spawn error of a command that could not start (uv/process.cpp's `mk_spawn_error`): about the
/// working directory when it is not a directory (the same `errno` reports a missing directory and a
/// missing executable), else about the command.
unsafe fn spawn_error(err: c_int, cmd: b_lean_obj_arg, cwd: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: caller guarantees `cmd` is a borrowed Lean `String` and `cwd` a borrowed `Option String`.
    unsafe {
        if !lean_is_scalar(cwd) {
            let dir = lean_ctor_get(cwd, 0);
            let given = std::path::Path::new(std::ffi::OsStr::from_encoded_bytes_unchecked(
                lean_string_bytes(dir),
            ));
            // spec 044 FR8: a relative directory is in the bound session's own
            let st = match crate::session::resolve(given) {
                Some(d) => std::fs::metadata(d),
                None => std::fs::metadata(given),
            };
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
    // read by `kill` on Unix: Windows ignores `setsid` (uv/process.cpp)
    #[cfg_attr(windows, allow(dead_code))]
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

/// uv/process.cpp `find_command` (Windows): the file a command without a directory names, looked
/// for where `CreateProcess` looks for it: in this executable's directory, the working directory and
/// the system directories, and only then in `PATH`, with `.exe` added to a name without an extension
/// (`SearchPathW`); `None` for a command with a directory or none found.
#[cfg(windows)]
fn find_command(cmd: &str) -> Option<std::path::PathBuf> {
    use windows_sys::Win32::Storage::FileSystem::SearchPathW;
    if cmd.contains([b'/' as char, b'\\' as char, b':' as char]) {
        return None;
    }
    let name: Vec<u16> = cmd.encode_utf16().chain([0]).collect();
    let ext: Vec<u16> = ".exe".encode_utf16().chain([0]).collect();
    let mut buf = vec![0u16; 260];
    loop {
        // SAFETY: `name` and `ext` are NUL-terminated; `SearchPathW` writes at most `buf.len()`
        // units to `buf`, and returns the length the path and its terminator need when larger.
        let n = unsafe {
            SearchPathW(
                core::ptr::null(),
                name.as_ptr(),
                ext.as_ptr(),
                buf.len() as u32,
                buf.as_mut_ptr(),
                core::ptr::null_mut(),
            )
        } as usize;
        if n == 0 {
            return None;
        }
        if n < buf.len() {
            return Some(String::from_utf16_lossy(&buf[..n]).into());
        }
        buf.resize(n + 1, 0);
    }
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
        lean_io_result_mk_ok(lean_box_uint32(exit.unwrap()))
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_process_child_try_wait(
    _: b_lean_obj_arg,
    child: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: non-blocking exit check on the borrowed child; `some status` is fresh and set.
    unsafe {
        // v4.37: the exit code if the child has exited, without waiting
        let p: &Proc = proc_of!(child);
        let mut exit = p.exit.lock().unwrap();
        if exit.is_none() && !p.watched.load(core::sync::atomic::Ordering::Relaxed) {
            #[cfg(unix)]
            {
                let mut status = 0;
                match exit_of_waitpid(libc::waitpid(p.pid, &mut status, libc::WNOHANG), status) {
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
        match *exit {
            None => lean_io_result_mk_ok(lean_box(0)),
            Some(code) => {
                let some = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(some, 0, lean_box_uint32(code));
                lean_io_result_mk_ok(some)
            }
        }
    }
}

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

/// A path as the C string `posix_spawn` and `chdir` take (spec 044 FR8: a session's directory).
#[cfg(unix)]
fn cstring_of_path(p: &std::path::Path) -> CString {
    use std::os::unix::ffi::OsStrExt as _;
    CString::new(p.as_os_str().as_bytes()).unwrap_or_default()
}

/// spec 010 FR50: the environment a child gets (uv/process.cpp's `build_env`): this process's (when
/// `inherit`) with `vars` applied in order: a value set, in its place when the name is there; `None`
/// unset. A name that is empty or holds `=` would set another variable or none: it is skipped.
/// `None` when an entry holds a NUL byte.
#[cfg(unix)]
fn child_environment(inherit: bool, vars: &[(CString, Option<CString>)]) -> Option<Vec<CString>> {
    let mut env: Vec<(Vec<u8>, Vec<u8>)> = if inherit {
        std::env::vars_os()
            .map(|(k, v)| (k.into_encoded_bytes(), v.into_encoded_bytes()))
            .collect()
    } else {
        Vec::new()
    };
    for (k, v) in vars {
        if !crate::io::is_env_var_name(k) {
            continue;
        }
        let at = env.iter().position(|(ek, _)| ek.as_slice() == k.as_bytes());
        match (at, v) {
            (Some(i), Some(v)) => env[i].1 = v.as_bytes().to_vec(),
            (None, Some(v)) => env.push((k.as_bytes().to_vec(), v.as_bytes().to_vec())),
            (Some(i), None) => {
                env.remove(i);
            }
            (None, None) => {}
        }
    }
    env.into_iter()
        .map(|(mut k, v)| {
            k.push(b'=');
            k.extend_from_slice(&v);
            CString::new(k).ok()
        })
        .collect()
}

/// The signals a child starts with their default action (libuv's `uv__process_child_init`): all but
/// `SIGKILL` and `SIGSTOP`, which have no other.
#[cfg(unix)]
fn defaulted_signals() -> impl Iterator<Item = c_int> {
    (1..32).filter(|&s| s != libc::SIGKILL && s != libc::SIGSTOP)
}

/// `posix_spawn_file_actions_addchdir_np` (glibc 2.29, macOS 10.15), looked up when first needed as
/// Rust's std looks it up: a program linked against an older C library (stock Lean's bundled
/// sysroot) still links, and its children with a directory are forked.
#[cfg(unix)]
type AddChdir = unsafe extern "C" fn(*mut libc::posix_spawn_file_actions_t, *const c_char) -> c_int;

#[cfg(unix)]
fn addchdir_np() -> Option<AddChdir> {
    static F: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    let p = *F.get_or_init(|| {
        // SAFETY: a lookup of a NUL-terminated symbol name in the process.
        unsafe {
            crate::os::lookup_process_symbol(c"posix_spawn_file_actions_addchdir_np") as usize
        }
    });
    // SAFETY: the C library's function of that name, whose signature is `AddChdir`'s.
    (p != 0).then(|| unsafe { core::mem::transmute::<usize, AddChdir>(p) })
}

/// spec 010 FR50: the child of [`spawn`] started by `posix_spawnp` (glibc: `clone` with
/// `CLONE_VM | CLONE_VFORK`), which copies none of this process's memory, its page tables
/// included: its standard streams, directory, environment, session and signals set up as the forked
/// child has them (Lean's: every signal at its default action, none blocked). `None` when it did not start:
/// a program that cannot run, a directory that cannot be entered, an environment entry with a NUL
/// byte, a session on macOS (no `POSIX_SPAWN_SETSID` there), a file without a shebang (`ENOEXEC`: `execvp` runs
/// it with the shell); [`spawn`] then forks a child that says why.
#[cfg(unix)]
#[allow(clippy::too_many_arguments)]
unsafe fn posix_spawn_child(
    argv: &[*const c_char],
    env: &[(CString, Option<CString>)],
    inherit_env: bool,
    modes: [u8; 3],
    pipes: &[Option<Pipe>; 3],
    cwd: &Option<CString>,
    do_setsid: bool,
) -> Option<Pid> {
    if cfg!(not(target_os = "linux")) && do_setsid {
        return None;
    }
    let envp_c = child_environment(inherit_env, env)?;
    let mut envp: Vec<*mut c_char> = envp_c.iter().map(|c| c.as_ptr() as *mut c_char).collect();
    envp.push(core::ptr::null_mut());
    // SAFETY: the file actions and attributes are initialized before use and destroyed after;
    // every pointer they and `posix_spawnp` take (argv, envp, the directory, `/dev/null`) is a
    // NUL-terminated string or array that outlives the call; the descriptors are the pipe ends
    // `spawn` made.
    unsafe {
        let mut fa: libc::posix_spawn_file_actions_t = core::mem::zeroed();
        if libc::posix_spawn_file_actions_init(&mut fa) != 0 {
            return None;
        }
        let mut attr: libc::posix_spawnattr_t = core::mem::zeroed();
        if libc::posix_spawnattr_init(&mut attr) != 0 {
            libc::posix_spawn_file_actions_destroy(&mut fa);
            return None;
        }
        let mut ready = true;
        for (target, (mode, pipe)) in modes.iter().zip(pipes).enumerate() {
            let target = target as c_int;
            let r = match pipe {
                Some(p) => libc::posix_spawn_file_actions_adddup2(
                    &mut fa,
                    if target == 0 { p.read } else { p.write },
                    target,
                ),
                None if *mode == NUL => libc::posix_spawn_file_actions_addopen(
                    &mut fa,
                    target,
                    c"/dev/null".as_ptr(),
                    if target == 0 {
                        libc::O_RDONLY
                    } else {
                        libc::O_WRONLY
                    },
                    0,
                ),
                None => 0,
            };
            ready &= r == 0;
        }
        if let Some(dir) = cwd {
            ready &= addchdir_np().is_some_and(|f| f(&mut fa, dir.as_ptr()) == 0);
        }
        let mut flags = libc::POSIX_SPAWN_SETSIGDEF | libc::POSIX_SPAWN_SETSIGMASK;
        #[cfg(target_os = "linux")]
        if do_setsid {
            flags |= libc::POSIX_SPAWN_SETSID as c_int;
        }
        let mut defaults: libc::sigset_t = core::mem::zeroed();
        let mut mask: libc::sigset_t = core::mem::zeroed();
        libc::sigemptyset(&mut defaults);
        libc::sigemptyset(&mut mask);
        for sig in defaulted_signals() {
            libc::sigaddset(&mut defaults, sig);
        }
        ready &= libc::posix_spawnattr_setsigdefault(&mut attr, &defaults) == 0
            && libc::posix_spawnattr_setsigmask(&mut attr, &mask) == 0
            && libc::posix_spawnattr_setflags(&mut attr, flags as _) == 0;
        let mut pid: Pid = 0;
        let r = if ready {
            libc::posix_spawnp(
                &mut pid,
                argv[0],
                &fa,
                &attr,
                argv.as_ptr() as *const *mut c_char,
                envp.as_ptr(),
            )
        } else {
            -1
        };
        libc::posix_spawnattr_destroy(&mut attr);
        libc::posix_spawn_file_actions_destroy(&mut fa);
        (r == 0).then_some(pid)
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

/// The child of [`spawn`] by `fork` and `execvp`, which runs a file without a shebang with the shell as
/// Lean's `retry_spawn_with_shell` does: the `errno` of the step that failed when it did not start,
/// which the child writes to a pipe `exec` closes; such a child is reaped here.
#[cfg(unix)]
#[allow(clippy::too_many_arguments)]
unsafe fn fork_child(
    argv: &[*const c_char],
    env: &[(CString, Option<CString>)],
    inherit_env: bool,
    modes: [u8; 3],
    pipes: &[Option<Pipe>; 3],
    cwd: &Option<CString>,
    do_setsid: bool,
) -> Result<Pid, c_int> {
    let mut start = [-1; 2];
    let e = crate::os::pipe_cloexec(&mut start, false);
    if e != 0 {
        return Err(-e);
    }
    // SAFETY: the forked child calls only what sets up its signals, environment, descriptors,
    // directory and session, on strings and arrays built before the fork, then `execvp`s or
    // `_exit`s; the parent reads the child's four bytes into a local and closes its own descriptors.
    unsafe {
        let fail = || -> ! {
            let e = errno();
            libc::write(start[1], (&raw const e) as *const libc::c_void, 4);
            libc::_exit(127)
        };
        let pid = libc::fork();
        if pid == 0 {
            for sig in defaulted_signals() {
                libc::signal(sig, libc::SIG_DFL);
            }
            let mut set: libc::sigset_t = core::mem::zeroed();
            libc::sigemptyset(&mut set);
            libc::sigprocmask(libc::SIG_SETMASK, &set, core::ptr::null_mut());
            if !inherit_env {
                #[cfg(target_os = "linux")]
                clearenv();
                #[cfg(target_os = "macos")]
                {
                    environ = core::ptr::null_mut();
                }
            }
            for (k, v) in env {
                // a name that is empty or holds `=` is refused by both (`EINVAL`): skipped
                match v {
                    Some(v) => libc::setenv(k.as_ptr(), v.as_ptr(), 1),
                    None => libc::unsetenv(k.as_ptr()),
                };
            }
            redirect(modes[0], &pipes[0], 0);
            redirect(modes[1], &pipes[1], 1);
            redirect(modes[2], &pipes[2], 2);
            if let Some(dir) = cwd
                && libc::chdir(dir.as_ptr()) < 0
            {
                fail();
            }
            if do_setsid && libc::setsid() < 0 {
                fail();
            }
            libc::execvp(argv[0], argv.as_ptr());
            fail();
        } else if pid == -1 {
            let e = errno();
            libc::close(start[0]);
            libc::close(start[1]);
            return Err(e);
        }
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
            let mut status = 0;
            libc::waitpid(pid, &mut status, 0);
            return Err(e);
        }
        Ok(pid)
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
    // `Option String`s, pairs). Every C string and argv pointer is built before `posix_spawnp` or
    // `fork`; a forked child only sets up its signals, environment, descriptors, directory and
    // session, then `execvp`s or `_exit`s. The parent closes its pipe ends and wraps the others in fresh handles, and the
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
        // spec 044 FR8: a child inheriting the environment sees the bound session's env overrides
        // before any explicit `SpawnArgs.env` entries.
        if inherit_env {
            for (k, v) in crate::session::current_env_overrides() {
                if let Ok(kc) = CString::new(k) {
                    let vc = v.and_then(|s| CString::new(s).ok());
                    env_c.push((kc, vc));
                }
            }
        }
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
        // spec 044 FR8: the child starts in the bound session's own directory (a relative `cwd`
        // in it), once the session set one
        let cwd_c = if lean_is_scalar(cwd) {
            crate::session::current_dir().map(|d| cstring_of_path(&d))
        } else {
            let given = cstring(lean_ctor_get(cwd, 0));
            match crate::session::resolve(std::path::Path::new(
                String::from_utf8_lossy(given.as_bytes()).as_ref(),
            )) {
                Some(d) => Some(cstring_of_path(&d)),
                None => Some(given),
            }
        };
        if slean_base::observe::on() {
            let argv_b: Vec<&[u8]> = argv_c.iter().map(|s| s.as_bytes()).collect();
            slean_base::observe::emit(&slean_base::observe::Event::Spawn {
                argv: &argv_b,
                cwd: cwd_c.as_ref().map(|c| c.as_bytes()),
            });
        }

        // spec 010 FR50: `posix_spawn`, which copies nothing of this process (Lake's gigabytes).
        // It does not say why a child did not start: the forked child below does.
        let spawned =
            posix_spawn_child(&argv, &env_c, inherit_env, modes, &pipes, &cwd_c, do_setsid);
        let pid = match spawned {
            Some(pid) => pid,
            None => {
                match fork_child(&argv, &env_c, inherit_env, modes, &pipes, &cwd_c, do_setsid) {
                    Ok(pid) => pid,
                    Err(e) => {
                        // it did not start: its pipes closed, the error the spawn's
                        for p in pipes.iter().flatten() {
                            libc::close(p.read);
                            libc::close(p.write);
                        }
                        return Ok(spawn_error(e, cmd, cwd));
                    }
                }
            }
        };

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
        // v4.37: the handles, then the process object, whose reaping thread starts now
        let r = lean_alloc_ctor(0, 4, 0);
        for (i, h) in handles.into_iter().enumerate() {
            lean_ctor_set(r, i as u32, h);
        }
        let p = new_proc(pid, do_setsid);
        let ext = lean_alloc_external(proc_class(), std::sync::Arc::into_raw(p) as *mut _);
        lean_ctor_set(r, 3, ext);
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
    use std::process::{Command, Stdio};
    unsafe extern "C" {
        fn _open_osfhandle(osfhandle: isize, flags: c_int) -> c_int;
        fn _fdopen(fd: c_int, mode: *const core::ffi::c_char) -> *mut libc::FILE;
    }
    const O_BINARY: c_int = 0x8000;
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
        // uv/process.cpp `find_command`: a command without a directory is looked for where
        // `CreateProcess` looks for it (libuv would search the working directory and `PATH` only)
        let cmd_s = read_str(cmd);
        let mut c = Command::new(find_command(&cmd_s).unwrap_or_else(|| cmd_s.into()));
        for i in 0..lean_array_size(args) {
            c.arg(read_str(lean_array_get_core(args, i)));
        }
        // spec 044 FR8: the child starts in the bound session's own directory (a relative `cwd`
        // in it), once the session set one
        if !lean_is_scalar(cwd) {
            let given = read_str(lean_ctor_get(cwd, 0));
            match crate::session::resolve(std::path::Path::new(&given)) {
                Some(d) => c.current_dir(d),
                None => c.current_dir(given),
            };
        } else if let Some(d) = crate::session::current_dir() {
            c.current_dir(d);
        }
        if !inherit_env {
            c.env_clear();
        } else {
            // spec 044 FR8: inherit the bound session's environment overrides.
            for (k, v) in crate::session::current_env_overrides() {
                match v {
                    Some(v) => {
                        c.env(k, v);
                    }
                    None => {
                        c.env_remove(k);
                    }
                }
            }
        }
        for i in 0..lean_array_size(env) {
            let pair = lean_array_get_core(env, i);
            let k = read_str(lean_ctor_get(pair, 0));
            // as an entry, such a name would set a different variable or none (uv/process.cpp)
            if !std::ffi::CString::new(k.as_str()).is_ok_and(|k| crate::io::is_env_var_name(&k)) {
                continue;
            }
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
        // uv/process.cpp: `setsid` is ignored on Windows (it would detach the child from the console)
        let mut child = match c.spawn() {
            Ok(ch) => ch,
            Err(e) => {
                let code = crate::io::win32_to_errno(e.raw_os_error().unwrap_or(2) as u32);
                return Ok(spawn_error(code, cmd, cwd));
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
        let r = lean_alloc_ctor(0, 4, 0);
        for (i, h) in handles.into_iter().enumerate() {
            lean_ctor_set(r, i as u32, h);
        }
        let p = new_proc(pid, proc_handle, do_setsid);
        let ext = lean_alloc_external(proc_class(), std::sync::Arc::into_raw(p) as *mut _);
        lean_ctor_set(r, 3, ext);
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
        if let Some(s) = find_nul(
            lean_ctor_get(args, 1),
            lean_ctor_get(args, 2),
            lean_ctor_get(args, 3),
            lean_ctor_get(args, 4),
        ) {
            let r = crate::io::embedded_nul_error(s);
            lean_dec(args);
            return r;
        }
        if modes[0] == INHERIT {
            libc::fflush(crate::io::stdio_out());
        }
        // spec 031 FR105: a process a lake worker's run spawned.
        crate::observe::spawn(
            crate::io::c_path(lean_ctor_get(args, 1))
                .map_or(&[][..], |p| core::ffi::CStr::from_ptr(p).to_bytes()),
        );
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
