//! Child processes: `IO.Process.spawn`, `wait`, `tryWait`, `kill`, `takeStdin`, pid. Ported from
//! the POSIX part of `src/runtime/process.cpp` (Lean 4, Apache 2.0): `fork`, then `execvp` in the
//! child after setting up its environment, standard streams, working directory and session.

use crate::abi;
use crate::io::{errno, io_wrap_handle};
use crate::lean::*;
use core::ffi::{c_char, c_int};
use std::ffi::CString;

const PIPED: u8 = 0;
const INHERIT: u8 = 1;
const NUL: u8 = 2;

unsafe extern "C" {
    fn clearenv() -> c_int;
}

unsafe fn pid_of(child: b_lean_obj_arg) -> libc::pid_t {
    unsafe { lean_ctor_get_uint32(child, 3 * 8) as libc::pid_t }
}

/// The exit code, with bash's `128 + signal` convention for a child killed by a signal.
fn exit_code(status: c_int) -> u32 {
    if libc::WIFEXITED(status) {
        libc::WEXITSTATUS(status) as u32
    } else {
        128 + libc::WTERMSIG(status) as u32
    }
}

unsafe fn io_error(err: c_int) -> lean_obj_res {
    unsafe { lean_io_result_mk_error(lean_decode_io_error(err, core::ptr::null_mut())) }
}

/// v4.37's spawn (uv/process.cpp, spec 036 FR3): a command that cannot start is the spawn's error, not a
/// child exiting with 255 after a message; a string with a NUL byte is refused before anything runs.
const V4_37: bool = slean_version::LEAN_MINOR >= 37;

/// The spawn error of a command that could not start (uv/process.cpp's `mk_spawn_error`): about the
/// working directory when it is not a directory (the same `errno` reports a missing directory and a
/// missing executable), else about the command.
unsafe fn spawn_error(err: c_int, cmd: b_lean_obj_arg, cwd: b_lean_obj_arg) -> lean_obj_res {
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
                    let code = e.raw_os_error().unwrap_or(libc::ENOENT);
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

#[abi]
pub unsafe extern "C-unwind" fn lean_io_process_child_wait(
    _: b_lean_obj_arg,
    child: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        let mut status = 0;
        if libc::waitpid(pid_of(child), &mut status, 0) == -1 {
            return io_error(errno());
        }
        lean_io_result_mk_ok(lean_box_uint32(exit_code(status)))
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_process_child_try_wait(
    _: b_lean_obj_arg,
    child: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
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
}

/// Sends `sig` to `child` (to its process group under `setsid`). Under v4.37 a child that has already
/// exited (`ESRCH`: nothing left to signal) is no error (spec 036 FR3).
unsafe fn kill_child(child: b_lean_obj_arg, sig: c_int) -> lean_obj_res {
    unsafe {
        let pid = pid_of(child);
        let setsid = lean_ctor_get_uint8(child, 3 * 8 + 4) != 0;
        let r = if setsid {
            libc::killpg(pid, sig)
        } else {
            libc::kill(pid, sig)
        };
        if r == -1 {
            let e = errno();
            if !(slean_version::LEAN_MINOR >= 37 && e == libc::ESRCH) {
                return io_error(e);
            }
        }
        lean_io_result_mk_ok(lean_box(0))
    }
}

slean_version::if_lt_4_37! {
    /// `IO.Process.Child.kill` (<= v4.36): `SIGKILL`.
    #[abi]
    pub unsafe extern "C-unwind" fn lean_io_process_child_kill(
        _: b_lean_obj_arg,
        child: b_lean_obj_arg,
    ) -> lean_obj_res {
        unsafe { kill_child(child, libc::SIGKILL) }
    }
}

slean_version::if_ge_4_37! {
    /// `IO.Process.Child.kill (force := true)` (v4.37, uv/process.cpp): `SIGKILL`, or `SIGTERM` when not
    /// `force`.
    #[abi]
    pub unsafe extern "C-unwind" fn lean_io_process_child_kill(
        _: b_lean_obj_arg,
        child: b_lean_obj_arg,
        force: u8,
    ) -> lean_obj_res {
        unsafe { kill_child(child, if force != 0 { libc::SIGKILL } else { libc::SIGTERM }) }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_process_child_pid(
    _: b_lean_obj_arg,
    child: b_lean_obj_arg,
) -> u32 {
    unsafe { pid_of(child) as u32 }
}

/// `takeStdin : Child cfg → IO (cfg.stdin.toHandleType × Child {cfg with stdin := .null})`
#[abi]
pub unsafe extern "C-unwind" fn lean_io_process_child_take_stdin(
    _: b_lean_obj_arg,
    child: lean_obj_arg,
) -> lean_obj_res {
    unsafe {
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

struct Pipe {
    read: c_int,
    write: c_int,
}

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
unsafe fn cstring(s: b_lean_obj_arg) -> CString {
    let b = unsafe { lean_string_bytes(s) };
    let end = b.iter().position(|&c| c == 0).unwrap_or(b.len());
    CString::new(&b[..end]).unwrap()
}

/// Writes `msg` to the child's stderr and exits with 255 without running exit handlers. As in
/// Lean, where the message goes through `std::cerr` (tied to `std::cout`, synchronized with C
/// stdio), the inherited stdout buffer is flushed first: whatever the parent had buffered lands in
/// the child's stdout.
unsafe fn child_fail(parts: &[&[u8]]) -> ! {
    unsafe {
        libc::fflush(*(&raw const crate::io::stdout));
        for p in parts {
            libc::write(2, p.as_ptr() as *const libc::c_void, p.len());
        }
        libc::_exit(-1)
    }
}

unsafe fn redirect(mode: u8, pipe: &Option<Pipe>, target: c_int) {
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
            if !inherit_env {
                clearenv();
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
            if let Some(dir) = &cwd_c {
                if libc::chdir(dir.as_ptr()) < 0 {
                    fail(&[b"could not change directory to ", dir.as_bytes(), b"\n"]);
                }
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
        let r = lean_alloc_ctor(0, 3, 4 + 1);
        for (i, h) in handles.into_iter().enumerate() {
            lean_ctor_set(r, i as u32, h);
        }
        lean_ctor_set_uint32(r, 3 * 8, pid as u32);
        lean_ctor_set_uint8(r, 3 * 8 + 4, do_setsid as u8);
        Ok(lean_io_result_mk_ok(r))
    }
}

/// `spawn (args : SpawnArgs) : IO (Child args.toStdioConfig)`
#[abi]
pub unsafe extern "C-unwind" fn lean_io_process_spawn(args: lean_obj_arg) -> lean_obj_res {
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
            libc::fflush(*(&raw const crate::io::stdout));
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
