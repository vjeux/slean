//! Child processes: `IO.Process.spawn`, `wait`, `tryWait`, `kill`, `takeStdin`, pid. Ported from
//! `src/runtime/process.cpp` (Lean 4, Apache 2.0): `posix_spawnp` on Unix (spec 010 FR50; `fork`
//! and `execvp` for a child that fails, which reports it as Lean's does) and `CreateProcessW` (via
//! `std::process::Command`) on Windows.

use crate::abi;
use crate::frame::{Borrowed, Owned};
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

/// A borrowed `IO.Process.Child`'s process id: its `UInt32` after its three handle fields.
fn pid_of(child: Borrowed<'_>) -> Pid {
    child.ctor_u32(3 * 8) as Pid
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

/// On Windows, `IO.Process.Child` carries only `pid: u32`; keep each spawned child's Win32 process
/// handle here until `wait` / `tryWait` reaps it.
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

#[cfg(windows)]
/// The exit code of the child `pid`, waited for and reaped (its process handle closed).
fn win_child_wait(pid: Pid) -> Result<u32, c_int> {
    let Some(h) = win_handles().lock().unwrap().remove(&pid) else {
        return Err(libc::ECHILD);
    };
    // SAFETY: the child's process handle, which this call took from the table: waited on, then
    // closed once.
    unsafe {
        let res = win_wait_handle(h, true);
        windows_sys::Win32::Foundation::CloseHandle(h as _);
        match res {
            Ok(Some(code)) => Ok(code),
            Ok(None) => Err(libc::EIO),
            Err(e) => Err(e),
        }
    }
}

#[cfg(windows)]
/// The exit code of the child `pid` if it has exited (then reaped: its process handle closed).
fn win_child_try_wait(pid: Pid) -> Result<Option<u32>, c_int> {
    let Some(h) = win_handles().lock().unwrap().get(&pid).copied() else {
        return Err(libc::ECHILD);
    };
    // SAFETY: the child's process handle, still in the table: polled; once it has exited, taken
    // from the table and closed once.
    unsafe {
        let r = win_wait_handle(h, false)?;
        if r.is_some()
            && let Some(h) = win_handles().lock().unwrap().remove(&pid)
        {
            windows_sys::Win32::Foundation::CloseHandle(h as _);
        }
        Ok(r)
    }
}

#[cfg(windows)]
/// The child `pid` terminated (`TerminateProcess`).
fn win_child_kill(pid: Pid) -> Result<(), c_int> {
    use windows_sys::Win32::Foundation::GetLastError;
    use windows_sys::Win32::System::Threading::TerminateProcess;
    let Some(h) = win_handles().lock().unwrap().get(&pid).copied() else {
        return Err(libc::ESRCH);
    };
    // SAFETY: the child's process handle, still in the table.
    if unsafe { TerminateProcess(h as _, 1) } == 0 {
        return Err(crate::io::win32_to_errno(unsafe { GetLastError() }));
    }
    Ok(())
}

/// `IO.Process.Child.wait`: the child's exit code once it exits (bash's `128 + signal` for one a
/// signal killed).
#[abi(frame)]
pub fn lean_io_process_child_wait(_cfg: Borrowed<'_>, child: Borrowed<'_>) -> Owned {
    #[cfg(unix)]
    let code =
        crate::os::wait_child(pid_of(child), true).and_then(|s| s.map(exit_code).ok_or(libc::EIO));
    #[cfg(windows)]
    let code = win_child_wait(pid_of(child));
    match code {
        Ok(code) => Owned::io_ok(Owned::uint32(code)),
        Err(e) => Owned::io_os_error(e, None),
    }
}

/// `IO.Process.Child.tryWait`: `some` exit code once the child has exited, else `none`.
#[abi(frame)]
pub fn lean_io_process_child_try_wait(_cfg: Borrowed<'_>, child: Borrowed<'_>) -> Owned {
    #[cfg(unix)]
    let code = crate::os::wait_child(pid_of(child), false).map(|s| s.map(exit_code));
    #[cfg(windows)]
    let code = win_child_try_wait(pid_of(child));
    match code {
        Ok(Some(code)) => Owned::io_ok(Owned::some(Owned::uint32(code))),
        Ok(None) => Owned::io_ok(Owned::none()),
        Err(e) => Owned::io_os_error(e, None),
    }
}

/// `IO.Process.Child.kill`: `SIGKILL` on Unix (to its process group under `setsid`: the child's
/// `Bool` after its pid), `TerminateProcess` on Windows.
#[abi(frame)]
pub fn lean_io_process_child_kill(_cfg: Borrowed<'_>, child: Borrowed<'_>) -> Owned {
    #[cfg(unix)]
    let r = crate::os::signal_child(pid_of(child), libc::SIGKILL, child.ctor_u8(3 * 8 + 4) != 0);
    #[cfg(windows)]
    let r = win_child_kill(pid_of(child));
    match r {
        Ok(()) => Owned::io_unit(),
        Err(e) => Owned::io_os_error(e, None),
    }
}

#[abi(frame)]
pub fn lean_io_process_child_pid(_cfg: Borrowed<'_>, child: Borrowed<'_>) -> u32 {
    pid_of(child) as u32
}

/// `takeStdin : Child cfg → IO (cfg.stdin.toHandleType × Child {cfg with stdin := .null})`
#[abi(frame)]
pub fn lean_io_process_child_take_stdin(_cfg: Borrowed<'_>, child: Owned) -> Owned {
    let c = child.borrow();
    // the same layout: three handles (the first none now), the pid, the `setsid` flag
    let mut scalars = c.ctor_u32(3 * 8).to_ne_bytes().to_vec();
    scalars.push(c.ctor_u8(3 * 8 + 4));
    let child2 = Owned::ctor(
        0,
        vec![
            Owned::boxed(0),
            c.field(1).to_owned(),
            c.field(2).to_owned(),
        ],
        &scalars,
    );
    let stdin = c.field(0).to_owned();
    Owned::io_ok(Owned::ctor(0, vec![stdin, child2], &[]))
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

/// spec 010 FR50: the environment a child gets: this process's (when `inherit`) with `vars`
/// applied in order (a value set, `None` unset), as the forked child's `setenv`/`unsetenv` apply
/// them; `None` when an entry holds a NUL byte.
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
        // `setenv` and `unsetenv` refuse an empty name and one holding `=`, which Lean's child ignores
        if k.as_bytes().is_empty() || k.as_bytes().contains(&b'=') {
            continue;
        }
        env.retain(|(ek, _)| ek.as_slice() != k.as_bytes());
        if let Some(v) = v {
            env.push((k.as_bytes().to_vec(), v.as_bytes().to_vec()));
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
/// child has them (Lean's: the spawning thread's mask, `SIGPIPE` ignored). `None` when it did not start:
/// a program that cannot run, a directory that cannot be entered, an environment entry with a NUL
/// byte, a session on macOS (no `POSIX_SPAWN_SETSID` there); [`spawn`] then forks a child that
/// reports it, as Lean's runtime does.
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
        // Signals as a forked child has them: the spawning thread's mask, and the dispositions
        // `exec` keeps (an ignored `SIGPIPE`, as Lean's runtime leaves it, stays ignored).
        #[cfg(target_os = "linux")]
        if do_setsid {
            ready &= libc::posix_spawnattr_setflags(&mut attr, libc::POSIX_SPAWN_SETSID) == 0;
        }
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
    // session, then `execvp`s or `_exit`s. The parent closes its pipe ends and wraps the others in
    // fresh handles, and the `Child` cell it returns is fresh, with every field set.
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
        // It cannot reproduce a failed child: a program that does not run, a directory that
        // cannot be entered, or a session it cannot express (macOS): the forked child below
        // reports those as Lean's runtime does.
        let spawned =
            posix_spawn_child(&argv, &env_c, inherit_env, modes, &pipes, &cwd_c, do_setsid);
        let pid = match spawned {
            Some(pid) => pid,
            None => libc::fork(),
        };
        if pid == 0 {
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
                child_fail(&[b"could not change directory to ", dir.as_bytes(), b"\n"]);
            }
            if do_setsid && libc::setsid() < 0 {
                child_fail(&[b"setsid failed\n"]);
            }
            libc::execvp(argv[0], argv.as_ptr());
            child_fail(&[
                b"could not execute external process '",
                argv_c[0].as_bytes(),
                b"'\n",
            ]);
        } else if pid == -1 {
            return Err(errno());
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
                return Err(crate::io::win32_to_errno(
                    e.raw_os_error().unwrap_or(2) as u32
                ));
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
