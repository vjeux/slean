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

unsafe fn pid_of(child: b_lean_obj_arg) -> libc::pid_t {
    // SAFETY: `child` is a borrowed `IO.Process.Child`: three handle fields, then its pid as the
    // `UInt32` at scalar offset 3 * 8.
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
    // SAFETY: a fresh `IO` error result decoded from an errno value, without a file name.
    unsafe { lean_io_result_mk_error(lean_decode_io_error(err, core::ptr::null_mut())) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_io_process_child_wait(
    _: b_lean_obj_arg,
    child: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: `waitpid` on the borrowed child's pid into a local status; the result is fresh.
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
    // SAFETY: a non-blocking `waitpid` on the borrowed child's pid; `some status` is a fresh
    // one-field constructor, set before it is returned.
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

#[abi]
pub unsafe extern "C-unwind" fn lean_io_process_child_kill(
    _: b_lean_obj_arg,
    child: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: reads the borrowed child's pid and its `setsid` flag (the `UInt8` after the pid),
    // then signals that process (group).
    unsafe {
        let pid = pid_of(child);
        let setsid = lean_ctor_get_uint8(child, 3 * 8 + 4) != 0;
        let r = if setsid {
            libc::killpg(pid, libc::SIGKILL)
        } else {
            libc::kill(pid, libc::SIGKILL)
        };
        if r == -1 {
            return io_error(errno());
        }
        lean_io_result_mk_ok(lean_box(0))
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
    // SAFETY: `s` is a borrowed Lean string, whose bytes live as long as the borrow.
    let b = unsafe { lean_string_bytes(s) };
    let end = b.iter().position(|&c| c == 0).unwrap_or(b.len());
    CString::new(&b[..end]).unwrap()
}

/// Writes `msg` to the child's stderr and exits with 255 without running exit handlers. As in
/// Lean, where the message goes through `std::cerr` (tied to `std::cout`, synchronized with C
/// stdio), the inherited stdout buffer is flushed first: whatever the parent had buffered lands in
/// the child's stdout.
unsafe fn child_fail(parts: &[&[u8]]) -> ! {
    // SAFETY: in the forked child: flushes the inherited `stdout` stream, writes the message's
    // byte slices to fd 2, then `_exit`s without running the parent's exit handlers.
    unsafe {
        libc::fflush(*(&raw const crate::io::stdout));
        for p in parts {
            libc::write(2, p.as_ptr() as *const libc::c_void, p.len());
        }
        libc::_exit(-1)
    }
}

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

        let pid = libc::fork();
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
            if let Some(dir) = &cwd_c {
                if libc::chdir(dir.as_ptr()) < 0 {
                    child_fail(&[b"could not change directory to ", dir.as_bytes(), b"\n"]);
                }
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
