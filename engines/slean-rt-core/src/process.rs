//! Child processes: `IO.Process.spawn`, `wait`, `tryWait`, `kill`, `takeStdin`, pid. Ported from
//! `src/runtime/process.cpp` (Lean 4, Apache 2.0): `posix_spawn` on Unix (spec 010 FR50; `fork`
//! and `execvp` for a child that fails, which reports it as Lean's does) and `CreateProcessW` on
//! Windows.

use crate::abi;
use crate::frame::{Borrowed, Owned};
#[cfg(unix)]
use crate::io::io_wrap_handle;
use crate::lean::*;
#[cfg(unix)]
use core::ffi::c_char;
use core::ffi::c_int;
#[cfg(unix)]
use std::ffi::{CStr, CString};

const PIPED: u8 = 0;
const INHERIT: u8 = 1;
#[cfg(unix)]
const NUL: u8 = 2;

#[cfg(unix)]
type Pid = libc::pid_t;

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
#[cfg(unix)]
fn pid_of(child: Borrowed<'_>) -> Pid {
    child.ctor_u32(3 * 8) as Pid
}

/// The exit code, with bash's `128 + signal` convention for a child killed by a signal.
#[cfg(unix)]
fn exit_code(status: c_int) -> u32 {
    if libc::WIFEXITED(status) {
        libc::WEXITSTATUS(status) as u32
    } else {
        slean_base::exit_code::of_signal(libc::WTERMSIG(status)) as u32
    }
}

/// What an `IO.Process.Child` holds on Windows in a fourth field (process.cpp's `wrap_win_handle`): the process's handle, closed with the last `Child` that
/// has it. A process can be asked for its end as often as somebody wants.
#[cfg(windows)]
struct ProcessHandle(std::os::windows::io::OwnedHandle);

#[cfg(windows)]
impl Drop for ProcessHandle {
    fn drop(&mut self) {
        crate::runs::is_let_go(std::os::windows::io::AsRawHandle::as_raw_handle(&self.0));
    }
}

#[cfg(windows)]
impl crate::frame::External for ProcessHandle {
    fn class() -> *mut lean_external_class {
        static CLASS: slean_base::sync::OnceLock<usize> = slean_base::sync::OnceLock::new();
        crate::frame::class_once::<Self>(&CLASS)
    }
}

/// The handle of a borrowed `IO.Process.Child`'s process: open for as long as that lives.
#[cfg(windows)]
fn handle_of(child: Borrowed<'_>) -> windows_sys::Win32::Foundation::HANDLE {
    use std::os::windows::io::AsRawHandle as _;
    let held = child.field(3).external::<ProcessHandle>();
    held.expect("a process's handle").0.as_raw_handle()
}

/// The exit code of the `child`, once it has ended (none before that, unless it's `waited` for), or Windows' number for what went wrong.
#[cfg(windows)]
fn end_of(child: Borrowed<'_>, waited: bool) -> Result<Option<u32>, c_int> {
    use windows_sys::Win32::Foundation::{GetLastError, WAIT_FAILED, WAIT_TIMEOUT};
    use windows_sys::Win32::System::Threading::{
        GetExitCodeProcess, INFINITE, WaitForSingleObject,
    };
    let (handle, at_most) = (handle_of(child), if waited { INFINITE } else { 0 });
    crate::runs::before_reaping(handle, waited);
    let mut code = 0;
    // SAFETY: a process's open handle, and a place for its exit code.
    unsafe {
        match WaitForSingleObject(handle, at_most) {
            WAIT_FAILED => Err(GetLastError() as c_int),
            WAIT_TIMEOUT => Ok(None),
            _ if GetExitCodeProcess(handle, &mut code) == 0 => Err(GetLastError() as c_int),
            _ => Ok(Some(code)),
        }
    }
}

/// `IO.Process.Child.wait`: the child's exit code once it exits (bash's `128 + signal` for one a
/// signal killed).
#[abi(frame)]
pub fn lean_io_process_child_wait(_cfg: Borrowed<'_>, child: Borrowed<'_>) -> Owned {
    // (how it ends is the process's own, whose start was told)
    crate::observe::looks_outside().known();
    #[cfg(unix)]
    let code = crate::task::waiting(|| crate::os::wait_child(pid_of(child), true))
        .and_then(|s| s.map(exit_code).ok_or(libc::EIO));
    #[cfg(windows)]
    let code = crate::task::waiting(|| end_of(child, true)).map(Option::unwrap_or_default);
    match code {
        Ok(code) => Owned::io_ok(Owned::uint32(code)),
        Err(e) => Owned::io_system_error(e, None),
    }
}

/// `IO.Process.Child.tryWait`: `some` exit code once the child has exited, else `none`.
#[abi(frame)]
pub fn lean_io_process_child_try_wait(_cfg: Borrowed<'_>, child: Borrowed<'_>) -> Owned {
    crate::observe::looks_outside();
    #[cfg(unix)]
    let code = crate::os::wait_child(pid_of(child), false).map(|s| s.map(exit_code));
    #[cfg(windows)]
    let code = end_of(child, false);
    match code {
        Ok(Some(code)) => Owned::io_ok(Owned::some(Owned::uint32(code))),
        Ok(None) => Owned::io_ok(Owned::none()),
        Err(e) => Owned::io_system_error(e, None),
    }
}

/// `IO.Process.Child.kill`: `SIGKILL` on Unix (to its process group under `setsid`: the child's
/// `Bool` after its pid), `TerminateProcess` on Windows.
#[abi(frame)]
pub fn lean_io_process_child_kill(_cfg: Borrowed<'_>, child: Borrowed<'_>) -> Owned {
    if let Some(e) = crate::io::refused() {
        return e;
    }
    crate::observe::outside();
    #[cfg(unix)]
    let r = crate::os::signal_child(pid_of(child), libc::SIGKILL, child.ctor_u8(3 * 8 + 4) != 0);
    // SAFETY: a process's open handle; the error's number is read right after.
    #[cfg(windows)]
    let r = unsafe {
        use windows_sys::Win32::Foundation::GetLastError;
        use windows_sys::Win32::System::Threading::TerminateProcess;
        match TerminateProcess(handle_of(child), 1) {
            0 => Err(GetLastError() as c_int),
            _ => Ok(()),
        }
    };
    match r {
        Ok(()) => Owned::io_unit(),
        Err(e) => Owned::io_system_error(e, None),
    }
}

#[abi(frame)]
pub fn lean_io_process_child_pid(_cfg: Borrowed<'_>, child: Borrowed<'_>) -> u32 {
    crate::observe::outside();
    #[cfg(unix)]
    return pid_of(child) as u32;
    // SAFETY: a process's open handle.
    #[cfg(windows)]
    unsafe {
        windows_sys::Win32::System::Threading::GetProcessId(handle_of(child))
    }
}

/// `takeStdin : Child cfg → IO (cfg.stdin.toHandleType × Child {cfg with stdin := .null})`
#[abi(frame)]
pub fn lean_io_process_child_take_stdin(_cfg: Borrowed<'_>, child: Owned) -> Owned {
    crate::observe::outside().known();
    let c = child.borrow();
    // the same layout: three handles (the first none now), the pid, the `setsid` flag. As in Lean, the new `Child` has
    // the flag off: `kill` ends the child then, and nothing it started.
    #[cfg(unix)]
    let (of_it, scalars) = {
        let mut scalars = c.ctor_u32(3 * 8).to_ne_bytes().to_vec();
        scalars.push(0);
        (1..3, scalars)
    };
    // (or, on Windows, the process's handle)
    #[cfg(windows)]
    let (of_it, scalars) = (1..4, Vec::new());
    let of_it = of_it.map(|i| c.field(i).to_owned());
    let fields = std::iter::once(Owned::boxed(0)).chain(of_it).collect();
    let child2 = Owned::ctor(0, fields, &scalars);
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
    for fd in fds {
        crate::open_files::note(fd, core::ptr::null_mut());
    }
    Ok(Some(Pipe {
        read: fds[0],
        write: fds[1],
    }))
}

/// `IO.Process.SpawnArgs` as `spawn` reads it: its stdio config's three modes, the command, its
/// arguments, the working directory, the environment's entries (`none`: the variable unset), and
/// the `inheritEnv` and `setsid` flags. A string is its bytes up to its first NUL: what the C
/// library sees of Lean's `string.data()`.
struct SpawnArgs {
    modes: [u8; 3],
    cmd: Vec<u8>,
    /// Whether that's all of the command: Windows is given one line for it and the arguments, which ends at a NUL.
    #[cfg(windows)]
    whole_cmd: bool,
    args: Vec<Vec<u8>>,
    cwd: Option<Vec<u8>>,
    env: Vec<(Vec<u8>, Option<Vec<u8>>)>,
    inherit_env: bool,
    setsid: bool,
}

impl SpawnArgs {
    /// The `SpawnArgs` object `a`: its five object fields (the stdio config, `cmd`, `args`, `cwd`,
    /// `env`), then its two `Bool`s.
    fn read(a: Borrowed<'_>) -> SpawnArgs {
        let cfg = a.field(0);
        SpawnArgs {
            modes: [cfg.ctor_u8(0), cfg.ctor_u8(1), cfg.ctor_u8(2)],
            cmd: c_text(a.field(1)),
            #[cfg(windows)]
            whole_cmd: a.field(1).c_str().is_some(),
            args: a
                .field(2)
                .array_items()
                .iter()
                .map(|s| c_text(*s))
                .collect(),
            cwd: some(a.field(3)).map(c_text),
            env: a
                .field(4)
                .array_items()
                .iter()
                .map(|kv| (c_text(kv.field(0)), some(kv.field(1)).map(c_text)))
                .collect(),
            inherit_env: a.ctor_u8(5 * 8) != 0,
            setsid: a.ctor_u8(5 * 8 + 1) != 0,
        }
    }
}

/// A `String`'s bytes up to its first NUL.
fn c_text(s: Borrowed<'_>) -> Vec<u8> {
    let b = s.str_bytes().expect("a String");
    b[..b.iter().position(|&c| c == 0).unwrap_or(b.len())].to_vec()
}

/// An `Option`'s value (`none` is a scalar).
fn some(o: Borrowed<'_>) -> Option<Borrowed<'_>> {
    o.ctor_tag().map(|_| o.field(0))
}

/// A NUL-free string's C string.
#[cfg(unix)]
fn cstring(b: &[u8]) -> CString {
    CString::new(b).expect("no NUL (`c_text`)")
}

/// A path as the C string `posix_spawn` and `chdir` take (spec 044 FR8: a session's directory).
#[cfg(unix)]
fn cstring_of_path(p: &std::path::Path) -> CString {
    use std::os::unix::ffi::OsStrExt as _;
    CString::new(p.as_os_str().as_bytes()).unwrap_or_default()
}

/// spec 044 FR7: the standard streams a child inherits from the bound session, each by its C stream;
/// `None` for the process's.
type SessionStreams = [Option<core::ptr::NonNull<libc::FILE>>; 3];

fn session_streams() -> SessionStreams {
    let session = crate::session::current();
    std::array::from_fn(|i| session.as_ref().and_then(|s| s.file(i)))
}

/// Writes `msg` to the child's stderr and exits with 255 without running exit handlers. As in
/// Lean, where the message goes through `std::cerr` (tied to `std::cout`, synchronized with C
/// stdio), the inherited stdout buffer (`own`'s) is flushed first: whatever the parent had buffered
/// lands in the child's stdout.
#[cfg(unix)]
unsafe fn child_fail(own: &SessionStreams, parts: &[&[u8]]) -> ! {
    // SAFETY: in the forked child: flushes the inherited standard output's stream (a session's once
    // its descriptor is the child's standard output), writes the message's byte slices to fd 2,
    // then `_exit`s without running the parent's exit handlers.
    unsafe {
        match own[1] {
            Some(f) => {
                libc::dup2(1, libc::fileno(f.as_ptr()));
                libc::fflush(f.as_ptr());
            }
            None => _ = libc::fflush(crate::io::stdio_out()),
        }
        for p in parts {
            libc::write(2, p.as_ptr() as *const libc::c_void, p.len());
        }
        crate::ending::force_exit(-1)
    }
}

#[cfg(unix)]
unsafe fn redirect(mode: u8, pipe: &Option<Pipe>, own: &SessionStreams, target: c_int) {
    // SAFETY: in the forked child, on descriptors it owns: the pipe ends `spawn` made before the
    // fork, a session's stream, standard descriptor `target`, and `/dev/null` opened here.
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
        } else if let Some(f) = own[target as usize] {
            libc::dup2(libc::fileno(f.as_ptr()), target);
        }
    }
}

/// spec 010 FR50, FR73: the environment a child gets: this process's (when `inherit`) with `vars`
/// applied in order, as the forked child's `setenv` and `unsetenv` apply them: a value set, in the
/// variable's place when there is one, else last; `None` unset; a name that is empty or holds `=`
/// changes nothing. `None` when an entry holds a NUL byte.
#[cfg(unix)]
fn child_environment(inherit: bool, vars: &[(CString, Option<CString>)]) -> Option<Vec<CString>> {
    let mut env: Vec<(Vec<u8>, Vec<u8>)> = if inherit {
        slean_base::env::all()
            .map(|(k, v)| (k.into_encoded_bytes(), v.into_encoded_bytes()))
            .collect()
    } else {
        Vec::new()
    };
    for (k, v) in vars {
        let (k, v) = (k.as_bytes(), v.as_ref().map(|v| v.as_bytes().to_vec()));
        if k.is_empty() || k.contains(&b'=') {
            continue;
        }
        match (v, env.iter_mut().find(|(ek, _)| ek == k)) {
            (Some(v), Some(entry)) => entry.1 = v,
            (Some(v), None) => env.push((k.to_vec(), v)),
            (None, _) => env.retain(|(ek, _)| ek != k),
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

/// The program a child's command names, as `execvp` finds it in the child.
#[cfg(unix)]
enum Program {
    /// The command itself: a path.
    Path,
    /// The first in the directories of `PATH`, which the child has as this process does:
    /// `posix_spawnp` looks there.
    OfPath,
    /// The first in the directories of the child's own `PATH`.
    At(CString),
}

/// spec 010 FR73: the [`Program`] `cmd` names in a child with the environment `env`: `posix_spawnp`
/// looks in this process's `PATH`, `execvp` in the child's. `None` when only the child can tell (no
/// `PATH`, a directory relative to the child's own, no such program).
#[cfg(unix)]
fn program(cmd: &CStr, env: &[CString]) -> Option<Program> {
    use std::os::unix::ffi::OsStrExt as _;
    if cmd.to_bytes().contains(&b'/') {
        return Some(Program::Path);
    }
    let path = env
        .iter()
        .find_map(|e| e.as_bytes().strip_prefix(b"PATH="))?;
    if slean_base::env::PATH
        .in_the_process()
        .is_some_and(|own| own.as_bytes() == path)
    {
        return Some(Program::OfPath);
    }
    for dir in path.split(|&b| b == b':') {
        if !dir.starts_with(b"/") {
            return None;
        }
        let file = CString::new([dir, b"/", cmd.to_bytes()].concat()).ok()?;
        // SAFETY: a question about the file a NUL-terminated path names.
        let runs = unsafe { libc::access(file.as_ptr(), libc::X_OK) } == 0;
        if runs && std::path::Path::new(std::ffi::OsStr::from_bytes(file.to_bytes())).is_file() {
            return Some(Program::At(file));
        }
    }
    None
}

/// `posix_spawn` or `posix_spawnp`.
#[cfg(unix)]
type PosixSpawn = unsafe extern "C" fn(
    *mut Pid,
    *const c_char,
    *const libc::posix_spawn_file_actions_t,
    *const libc::posix_spawnattr_t,
    *const *mut c_char,
    *const *mut c_char,
) -> c_int;

/// `posix_spawn_file_actions_addchdir_np` (glibc 2.29, macOS 10.15), looked up when first needed as
/// Rust's std looks it up: a program linked against an older C library (stock Lean's bundled
/// sysroot) still links, and its children with a directory are forked.
#[cfg(unix)]
type AddChdir = unsafe extern "C" fn(*mut libc::posix_spawn_file_actions_t, *const c_char) -> c_int;

#[cfg(unix)]
fn addchdir_np() -> Option<AddChdir> {
    static F: slean_base::sync::OnceLock<usize> = slean_base::sync::OnceLock::new();
    let find = || slean_os::objects::symbol(c"posix_spawn_file_actions_addchdir_np") as usize;
    let p = *F.get_or_init(find);
    // SAFETY: the C library's function of that name, whose signature is `AddChdir`'s.
    (p != 0).then(|| unsafe { core::mem::transmute::<usize, AddChdir>(p) })
}

/// spec 010 FR50: the child of [`spawn`] started by `posix_spawnp` (glibc: `clone` with
/// `CLONE_VM | CLONE_VFORK`), which copies none of this process's memory, its page tables
/// included: its standard streams, directory, environment, session and signals set up as the forked
/// child has them (Lean's: the spawning thread's mask, `SIGPIPE` ignored). `None` when it did not start:
/// a program that cannot run or that only the child finds ([`program`]), a directory that cannot be
/// entered, an environment entry with a NUL byte, a session on macOS (no `POSIX_SPAWN_SETSID`
/// there); [`spawn`] then forks a child that runs it or reports it, as Lean's runtime does. In a process that has let itself have more files open than it was started with, as `lake` does, the
/// child gets its limit back by [`slean_os::start`], in the same way as glibc's; on macOS it's forked.
#[cfg(unix)]
#[allow(clippy::too_many_arguments)]
unsafe fn posix_spawn_child(
    argv: &[*const c_char],
    env: &[(CString, Option<CString>)],
    inherit_env: bool,
    modes: [u8; 3],
    pipes: &[Option<Pipe>; 3],
    own: &SessionStreams,
    cwd: &Option<CString>,
    do_setsid: bool,
    keeps: Option<c_int>,
) -> Option<Pid> {
    if cfg!(not(target_os = "linux")) && do_setsid {
        return None;
    }
    let envp_c = child_environment(inherit_env, env)?;
    // SAFETY: the command, a NUL-terminated string that outlives the call.
    let program = program(unsafe { CStr::from_ptr(argv[0]) }, &envp_c)?;
    let mut envp: Vec<*mut c_char> = envp_c.iter().map(|c| c.as_ptr() as *mut c_char).collect();
    envp.push(core::ptr::null_mut());
    // (spec 031 FR149: `posix_spawn` would give it this process's limit of open files, which `lake` has raised. And it has no way to let a program have an open file that no other one gets.)
    if keeps.is_some() || slean_os::start::needs_its_limit_back() {
        use slean_os::start::{Start, Stream, start};
        let stream = |target: usize| match (&pipes[target], modes[target], own[target]) {
            (Some(p), ..) => Stream::Of(if target == 0 { p.read } else { p.write }),
            (None, NUL, _) => Stream::Null,
            // SAFETY: the session's own stream, open while the session is bound.
            (None, _, Some(f)) => Stream::Of(unsafe { libc::fileno(f.as_ptr()) }),
            (None, _, None) => Stream::Same,
        };
        let variables: Vec<*const c_char> = envp.iter().map(|v| v.cast_const()).collect();
        let it = Start {
            file: match &program {
                Program::At(file) => file,
                // SAFETY: the command, as above.
                Program::OfPath | Program::Path => unsafe { CStr::from_ptr(argv[0]) },
            },
            args: argv,
            variables: &variables,
            streams: std::array::from_fn(stream),
            directory: cwd.as_deref(),
            leads_a_session: do_setsid,
            keeps,
        };
        // SAFETY: `argv` and `envp` are null-terminated texts that outlive the call, and end with a null.
        return unsafe { start(&it) }.ok();
    }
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
                None => match own[target as usize] {
                    Some(f) => libc::posix_spawn_file_actions_adddup2(
                        &mut fa,
                        libc::fileno(f.as_ptr()),
                        target,
                    ),
                    None => 0,
                },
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
            let (start, file): (PosixSpawn, _) = match &program {
                Program::OfPath => (libc::posix_spawnp, argv[0]),
                Program::Path => (libc::posix_spawn, argv[0]),
                Program::At(file) => (libc::posix_spawn, file.as_ptr()),
            };
            start(
                &mut pid,
                file,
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
fn spawn(a: &SpawnArgs, seen: crate::observe::Outside) -> Result<Owned, c_int> {
    let (modes, inherit_env, do_setsid) = (a.modes, a.inherit_env, a.setsid);
    let own = session_streams();
    // spec 010 FR122: those of a program that isn't started are closed, as nobody else knows of them
    let close = |pipes: &[Option<Pipe>]| {
        for fd in pipes.iter().flatten().flat_map(|p| [p.read, p.write]) {
            crate::open_files::forget(fd);
            // SAFETY: an open descriptor that `setup_stdio` made.
            unsafe { libc::close(fd) };
        }
    };
    let mut pipes = [const { None }; 3];
    for (i, mode) in modes.into_iter().enumerate() {
        pipes[i] = setup_stdio(mode).inspect_err(|_| close(&pipes))?;
    }
    // Everything the child needs is prepared before `fork`.
    let mut argv_c = vec![cstring(&a.cmd)];
    argv_c.extend(a.args.iter().map(|s| cstring(s)));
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
    for (k, v) in &a.env {
        env_c.push((cstring(k), v.as_deref().map(cstring)));
    }
    // spec 044 FR8: the child starts in the bound session's own directory (a relative `cwd`
    // in it), once the session set one
    let cwd_c = match &a.cwd {
        None => crate::session::current_dir().map(|d| cstring_of_path(&d)),
        Some(given) => {
            match crate::session::resolve(std::path::Path::new(&*crate::io::os_str(given))) {
                Some(d) => Some(cstring_of_path(&d)),
                None => Some(cstring(given)),
            }
        }
    };
    // spec 044 FR41: a module's own process notes what it changes outside in the build's table
    let keeps = crate::runs::goes_along(&a.env);
    let argv_b: Vec<&[u8]> = argv_c.iter().map(|s| s.as_bytes()).collect();
    seen.is(|| slean_base::observe::Event::Spawn {
        argv: &argv_b,
        cwd: cwd_c.as_ref().map(|c| c.as_bytes()),
        same_env: inherit_env && env_c.is_empty(),
        prints: modes[1] == INHERIT || modes[2] == INHERIT,
    });
    // SAFETY: every C string and argv pointer is built (above) before `posix_spawnp` or `fork`;
    // a forked child only sets up its signals, environment, descriptors, directory and session,
    // then `execvp`s or `_exit`s. The parent closes its pipe ends and wraps the others in fresh
    // handles, and the `Child` cell it returns is fresh, with every field set.
    unsafe {
        if modes[0] == INHERIT {
            crate::io::flushes(own[1].map_or_else(|| crate::io::stdio_out(), |f| f.as_ptr()));
        }
        // spec 010 FR50: `posix_spawn`, which copies nothing of this process (Lake's gigabytes).
        // It cannot reproduce a failed child: a program that does not run, a directory that
        // cannot be entered, or a session it cannot express (macOS): the forked child below
        // reports those as Lean's runtime does.
        // (spec 010 FR116: where the system refuses one more process, slean's own threads that sleep end for it)
        let start = || {
            let spawned = posix_spawn_child(
                &argv,
                &env_c,
                inherit_env,
                modes,
                &pipes,
                &own,
                &cwd_c,
                do_setsid,
                keeps,
            );
            match spawned.unwrap_or_else(|| libc::fork()) {
                -1 => Err(std::io::Error::last_os_error()),
                pid => Ok(pid),
            }
        };
        // (spec 010 FR121: on macOS while no other thread makes a pipe)
        let started = slean_base::thread::with_room(|| slean_base::starts::alone(start));
        let pid = match started {
            Ok(pid) => pid,
            Err(e) => {
                close(&pipes);
                return Err(e.raw_os_error().unwrap_or(libc::EAGAIN));
            }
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
                let _ = match v {
                    Some(v) => crate::uv::sys::setenv(k, v),
                    None => crate::uv::sys::unsetenv(k),
                };
            }
            redirect(modes[0], &pipes[0], &own, 0);
            redirect(modes[1], &pipes[1], &own, 1);
            redirect(modes[2], &pipes[2], &own, 2);
            if let Some(dir) = &cwd_c
                && libc::chdir(dir.as_ptr()) < 0
            {
                child_fail(
                    &own,
                    &[b"could not change directory to ", dir.as_bytes(), b"\n"],
                );
            }
            if do_setsid && libc::setsid() < 0 {
                child_fail(&own, &[b"setsid failed\n"]);
            }
            if let Some(file) = keeps {
                slean_os::start::goes_along(file);
            }
            // (spec 031 FR149; last of all, as this process has all of its parent's files)
            slean_os::start::give_the_limit_back();
            libc::execvp(argv[0], argv.as_ptr());
            child_fail(
                &own,
                &[
                    b"could not execute external process '",
                    argv_c[0].as_bytes(),
                    b"'\n",
                ],
            );
        }

        if modes[1] == PIPED || modes[2] == PIPED {
            crate::runs::needs(pid);
        }
        let mut handles = [lean_box(0); 3];
        for (i, p) in pipes.iter().enumerate() {
            if let Some(p) = p {
                let (keep, close, mode) = if i == 0 {
                    (p.write, p.read, c"w")
                } else {
                    (p.read, p.write, c"r")
                };
                crate::open_files::forget(close);
                libc::close(close);
                let file = libc::fdopen(keep, mode.as_ptr());
                crate::open_files::note(keep, file);
                handles[i] = io_wrap_handle(file);
            }
        }
        let r = lean_alloc_ctor(0, 3, 4 + 1);
        for (i, h) in handles.into_iter().enumerate() {
            // fits: three handles
            lean_ctor_set(r, i as u32, h);
        }
        lean_ctor_set_uint32(r, 3 * 8, pid as u32);
        lean_ctor_set_uint8(r, 3 * 8 + 4, do_setsid as u8);
        Ok(Owned::from_raw(lean_io_result_mk_ok(r)))
    }
}

/// A program that Windows couldn't start, as Lean's `spawn` reports it there: the system's number for it, and its words.
#[cfg(windows)]
fn not_started(e: &std::io::Error) -> Owned {
    use windows_sys::Win32::Foundation::{ERROR_FILE_NOT_FOUND, ERROR_INVALID_PARAMETER};
    // (what `Command` itself finds wrong before it asks the system has no number: no such program, or none named)
    let code = e.raw_os_error().map_or_else(
        || match e.kind() {
            std::io::ErrorKind::InvalidInput => ERROR_INVALID_PARAMETER,
            _ => ERROR_FILE_NOT_FOUND,
        },
        |code| code as u32,
    );
    let said = std::io::Error::from_raw_os_error(code as i32).to_string();
    let words = said.strip_suffix(&format!(" (os error {code})"));
    let words = crate::frame::OwnedString::new(words.unwrap_or(&said).as_bytes());
    Owned::io_error(crate::io::lean_mk_io_error_other_error(code, words))
}

/// The program `cmd`, a name alone, where it lies in the directory `dir`, unless one lies beside this program: `CreateProcess` looks beside this program, then in the
/// current directory, and only then in the system's directories and along `PATH`. (std's `Command` leaves the current directory out, and a session's own is
/// none of the process's.)
#[cfg(windows)]
fn in_directory(dir: &std::path::Path, cmd: &[u8]) -> Option<std::path::PathBuf> {
    if cmd.is_empty() || cmd.iter().any(|c| b"/\\:".contains(c)) {
        return None;
    }
    let mut name = crate::io::os_str(cmd).into_owned();
    // (a name without a dot is looked for with `.exe` behind it alone: a package's own file `git`, a script for Unix, is no program. Wine takes that one, too.)
    if !cmd.contains(&b'.') {
        name.push(".exe");
    }
    // (a directory is none, either)
    let there = |dir: &std::path::Path| Some(dir.join(&name)).filter(|at| at.is_file());
    match there(std::env::current_exe().ok()?.parent()?) {
        Some(_) => None,
        None => there(dir),
    }
}

/// Whether `cmd` names a batch file, whose arguments `cmd.exe` reads by rules of its own.
#[cfg(windows)]
fn is_a_batch_file(cmd: &[u8]) -> bool {
    let end = cmd.iter().rposition(|c| !b". ".contains(c));
    let name = &cmd[..end.map_or(0, |end| end + 1)];
    let ends = |with: &[u8]| {
        let from = name.len().checked_sub(with.len());
        from.is_some_and(|from| name[from..].eq_ignore_ascii_case(with))
    };
    !cmd.contains(&b'"') && (ends(b".bat") || ends(b".cmd"))
}

/// This process's end of each of a child's three standard streams that is a pipe, and the process.
#[cfg(windows)]
type Started = (
    [Option<std::os::windows::io::OwnedHandle>; 3],
    std::os::windows::io::OwnedHandle,
);

/// The batch file that `a` names, started by std's `Command`, which writes each argument so that the file gets it as it is.
#[cfg(windows)]
fn start_batch_file(
    a: &SpawnArgs,
    own: &SessionStreams,
    dir: Option<&std::ffi::OsStr>,
    variables: Vec<(std::ffi::OsString, std::ffi::OsString)>,
) -> std::io::Result<Started> {
    use std::process::{Command, Stdio};
    let to_stdio = |n: usize| match (a.modes[n], own[n]) {
        (PIPED, _) => Ok(Stdio::piped()),
        (INHERIT, Some(own)) => inherited(own).map(Stdio::from),
        (INHERIT, None) => Ok(Stdio::inherit()),
        _ => Ok(Stdio::null()),
    };
    let here = crate::session::getcwd().ok();
    let there = here.and_then(|here| in_directory(&here, &a.cmd));
    let program = there.unwrap_or_else(|| crate::io::os_str(&a.cmd).into_owned().into());
    let mut c = Command::new(program);
    c.args(a.args.iter().map(|arg| crate::io::os_str(arg)));
    c.env_clear().envs(variables);
    if let Some(dir) = dir {
        c.current_dir(dir);
    }
    c.stdin(to_stdio(0)?)
        .stdout(to_stdio(1)?)
        .stderr(to_stdio(2)?);
    let mut child = slean_base::starts::spawn(&mut c)?;
    let ours = [
        child.stdin.take().map(Into::into),
        child.stdout.take().map(Into::into),
        child.stderr.take().map(Into::into),
    ];
    Ok((ours, child.into()))
}

/// The variables that a child is given: this process's, if it's to have them, but for those that `env` names in the very same letters, and then what `env` gives.
/// (Windows' own names are the same in capitals and small letters. So where `env` says `PATH` and Windows has `Path`, the child has both, and finds the old one.)
#[cfg(windows)]
fn variables(a: &SpawnArgs) -> Vec<(std::ffi::OsString, std::ffi::OsString)> {
    let text = |b: &[u8]| crate::io::os_str(b).into_owned();
    let mut all = Vec::new();
    if a.inherit_env {
        all.extend(slean_base::env::all());
        // spec 044 FR8: the bound session's own changes are changes of this process's.
        for (name, value) in crate::session::current_env_overrides() {
            let name = std::ffi::OsString::from(name);
            all.retain(|(n, _)| !slean_os::is_one_variable(n, &name));
            all.extend(value.map(|value| (name, value.into())));
        }
    }
    let mut given: Vec<(std::ffi::OsString, Option<std::ffi::OsString>)> = Vec::new();
    for (name, value) in &a.env {
        let (name, value) = (text(name), value.as_deref().map(text));
        match given.iter_mut().find(|(n, _)| *n == name) {
            Some((_, had)) => *had = value,
            None => given.push((name, value)),
        }
    }
    all.retain(|(n, _)| !given.iter().any(|(name, _)| name == n));
    all.extend(given.into_iter().filter_map(|(n, value)| Some((n, value?))));
    all
}

/// spec 044 FR7: one of the session's own standard streams, `own`, for a program that's to have it for its own.
#[cfg(windows)]
fn inherited(
    own: core::ptr::NonNull<libc::FILE>,
) -> std::io::Result<std::os::windows::io::OwnedHandle> {
    // SAFETY: a C stream that the session's handle object keeps open while the session lives.
    slean_os::descriptors::to_inherit(unsafe { crate::io::fd_of(own.as_ptr()) })
}

/// One of the child's three standard streams, the `n`th, as `mode` says: what the child gets, which it may inherit, and this process's end where it's a pipe.
/// (A program that has no such stream itself has none to give.)
#[cfg(windows)]
fn stream_of_child(
    n: usize,
    mode: u8,
) -> std::io::Result<[Option<std::os::windows::io::OwnedHandle>; 2]> {
    use core::ptr::{null, null_mut};
    use std::os::windows::io::{AsRawHandle as _, FromRawHandle as _, OwnedHandle};
    use windows_sys::Win32::Foundation::{
        DUPLICATE_SAME_ACCESS, DuplicateHandle, GENERIC_READ, GENERIC_WRITE, HANDLE_FLAG_INHERIT,
        INVALID_HANDLE_VALUE, SetHandleInformation,
    };
    use windows_sys::Win32::Storage::FileSystem::{
        CreateFileW, FILE_ATTRIBUTE_NORMAL, OPEN_EXISTING,
    };
    use windows_sys::Win32::System::Console::{
        GetStdHandle, STD_ERROR_HANDLE, STD_INPUT_HANDLE, STD_OUTPUT_HANDLE,
    };
    use windows_sys::Win32::System::Pipes::CreatePipe;
    use windows_sys::Win32::System::Threading::GetCurrentProcess;
    // SAFETY: each handle that a call makes is owned from there on, and is only asked for once the call has said that it made it.
    unsafe {
        let (theirs, ours) = match mode {
            INHERIT => {
                let own = GetStdHandle([STD_INPUT_HANDLE, STD_OUTPUT_HANDLE, STD_ERROR_HANDLE][n]);
                // (the number of "no such handle" is the one by which a process names itself, too)
                if own == INVALID_HANDLE_VALUE {
                    return Ok([None, None]);
                }
                let (me, mut theirs) = (GetCurrentProcess(), null_mut());
                match DuplicateHandle(me, own, me, &mut theirs, 0, 1, DUPLICATE_SAME_ACCESS) {
                    0 => return Ok([None, None]),
                    _ => return Ok([Some(OwnedHandle::from_raw_handle(theirs)), None]),
                }
            }
            PIPED => {
                let (mut read, mut write) = (null_mut(), null_mut());
                if CreatePipe(&mut read, &mut write, null(), 0) == 0 {
                    return Err(std::io::Error::last_os_error());
                }
                let [read, write] = [read, write].map(|end| OwnedHandle::from_raw_handle(end));
                match n {
                    0 => (read, Some(write)),
                    _ => (write, Some(read)),
                }
            }
            _ => {
                let how = if n == 0 { GENERIC_READ } else { GENERIC_WRITE };
                let name = ['N', 'U', 'L', '\0'].map(|c| c as u16);
                let (name, kind) = (name.as_ptr(), FILE_ATTRIBUTE_NORMAL);
                let nul = CreateFileW(name, how, 0, null(), OPEN_EXISTING, kind, null_mut());
                if nul == INVALID_HANDLE_VALUE {
                    return Err(std::io::Error::last_os_error());
                }
                (OwnedHandle::from_raw_handle(nul), None)
            }
        };
        let (may, of) = (HANDLE_FLAG_INHERIT, theirs.as_raw_handle());
        match SetHandleInformation(of, may, may) {
            0 => Err(std::io::Error::last_os_error()),
            _ => Ok([Some(theirs), ours]),
        }
    }
}

/// `arg` behind the program's `line`, as a program's own start reads it back from there: between quotation marks if it's empty or has a blank, a backslash
/// before each mark in it, and each backslash twice that comes before a mark. (Lean's runtime knows none of the last: DIFFERENCES.md.)
#[cfg(windows)]
fn add_argument(line: &mut Vec<u8>, arg: &[u8]) {
    use core::iter::repeat_n;
    let marks = arg.is_empty() || arg.iter().any(|c| b" \t".contains(c));
    line.extend(if marks { &b" \""[..] } else { b" " });
    let mut backslashes = 0;
    for &c in arg {
        if c == b'"' {
            line.extend(repeat_n(b'\\', backslashes + 1));
        }
        backslashes = if c == b'\\' { backslashes + 1 } else { 0 };
        line.push(c);
    }
    if marks {
        line.extend(repeat_n(b'\\', backslashes));
        line.push(b'"');
    }
}

/// `CreateProcess` as Lean's runtime calls it: `line` is the program and its arguments, and Windows looks for the program, unless it's `at`. The child has `streams`
/// for its own, and no other handle of this process: a pipe ends with the last process that has its end.
#[cfg(windows)]
fn create_process(
    line: &[u8],
    at: Option<&std::path::Path>,
    variables: &[(std::ffi::OsString, std::ffi::OsString)],
    dir: Option<&std::ffi::OsStr>,
    streams: [Option<&std::os::windows::io::OwnedHandle>; 3],
) -> std::io::Result<std::os::windows::io::OwnedHandle> {
    use core::ptr::{null, null_mut};
    use std::os::windows::ffi::OsStrExt as _;
    use std::os::windows::io::{AsRawHandle as _, FromRawHandle as _, OwnedHandle};
    use windows_sys::Win32::System::Threading::*;
    let wide = |s: &std::ffi::OsStr| -> Vec<u16> { s.encode_wide().chain([0]).collect() };
    let mut line = wide(&crate::io::os_str(line));
    let (at, dir) = (at.map(|at| wide(at.as_os_str())), dir.map(wide));
    let block = slean_os::as_one_block(variables.iter().map(|(name, value)| (name, value)));
    let handles = streams.map(|s| s.map_or(null_mut(), |s| s.as_raw_handle()));
    let may: Vec<_> = handles.into_iter().filter(|h| !h.is_null()).collect();
    let mut size = 0;
    // SAFETY: the list of what's inherited is as long as Windows says, and it, the handles in it and every text outlive the call that reads them; both handles
    // that it makes are owned.
    unsafe {
        InitializeProcThreadAttributeList(null_mut(), 1, 0, &mut size);
        let mut list = vec![0usize; size.div_ceil(size_of::<usize>())];
        let list: LPPROC_THREAD_ATTRIBUTE_LIST = list.as_mut_ptr().cast();
        if InitializeProcThreadAttributeList(list, 1, 0, &mut size) == 0 {
            return Err(std::io::Error::last_os_error());
        }
        let what = PROC_THREAD_ATTRIBUTE_HANDLE_LIST as usize;
        let (its, long) = (may.as_ptr().cast(), size_of_val(&may[..]));
        let mut made: PROCESS_INFORMATION = core::mem::zeroed();
        let mut started = may.is_empty()
            || UpdateProcThreadAttribute(list, 0, what, its, long, null_mut(), null()) != 0;
        if started {
            let mut how: STARTUPINFOEXW = core::mem::zeroed();
            how.StartupInfo.cb = size_of::<STARTUPINFOEXW>() as u32;
            how.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
            how.StartupInfo.hStdInput = handles[0];
            how.StartupInfo.hStdOutput = handles[1];
            how.StartupInfo.hStdError = handles[2];
            how.lpAttributeList = list;
            started = CreateProcessW(
                at.as_ref().map_or(null(), |at| at.as_ptr()),
                line.as_mut_ptr(),
                null(),
                null(),
                1,
                CREATE_UNICODE_ENVIRONMENT | EXTENDED_STARTUPINFO_PRESENT,
                block.as_ptr().cast(),
                dir.as_ref().map_or(null(), |dir| dir.as_ptr()),
                (&raw const how).cast(),
                &mut made,
            ) != 0;
        }
        let failed = std::io::Error::last_os_error();
        DeleteProcThreadAttributeList(list);
        if !started {
            return Err(failed);
        }
        drop(OwnedHandle::from_raw_handle(made.hThread));
        Ok(OwnedHandle::from_raw_handle(made.hProcess))
    }
}

/// The program that `a` names, looked for by Windows itself, as for Lean's runtime: beside this program, in this process's directory, in the system's, and along
/// this process's `PATH`, whatever the child is given.
#[cfg(windows)]
fn start_program(
    a: &SpawnArgs,
    own: &SessionStreams,
    dir: Option<&std::ffi::OsStr>,
    variables: &[(std::ffi::OsString, std::ffi::OsString)],
) -> std::io::Result<Started> {
    use std::os::windows::io::OwnedHandle;
    // (One line for the program and its arguments, which ends at a NUL. A quotation mark in the program's name ends it there, and what follows is a line of its
    // own for the program: the way of Lean's tests to run `mklink`, lean4#8547.)
    let mut line = [b"\"", &a.cmd[..]].concat();
    if a.whole_cmd {
        line.push(b'"');
        for arg in &a.args {
            add_argument(&mut line, arg);
        }
    }
    let at = crate::session::current_dir().and_then(|own| in_directory(&own, &a.cmd));
    let start = || {
        let mut streams = [const { [const { None::<OwnedHandle> }; 2] }; 3];
        for (n, stream) in streams.iter_mut().enumerate() {
            *stream = match (a.modes[n], own[n]) {
                (INHERIT, Some(own)) => [Some(inherited(own)?), None],
                (mode, _) => stream_of_child(n, mode)?,
            };
        }
        let theirs = [&streams[0][0], &streams[1][0], &streams[2][0]].map(Option::as_ref);
        let child = create_process(&line, at.as_deref(), variables, dir, theirs)?;
        Ok((streams.map(|[_, ours]| ours), child))
    };
    // (its ends may be inherited until they're closed here, by whatever is started meanwhile; and spec 010 FR116, as on Unix)
    slean_base::thread::with_room(|| slean_base::starts::alone(start))
}

/// process.cpp's `spawn` on Windows.
#[cfg(windows)]
fn spawn(a: &SpawnArgs, seen: crate::observe::Outside) -> Result<Owned, c_int> {
    use slean_os::descriptors::Descriptor;
    // (no plan is kept on Windows, spec 031 FR106; and `setsid` is for Unix alone)
    drop((seen, a.setsid));
    let own = session_streams();
    if a.modes[0] == INHERIT {
        // SAFETY: a stream that's open: the session's, or the C library's own.
        unsafe {
            crate::io::flushes(own[1].map_or_else(|| crate::io::stdio_out(), |f| f.as_ptr()))
        };
    }
    // spec 044 FR8: the child starts in the bound session's own directory (a relative `cwd` in it), once the session set one.
    let given = a.cwd.as_deref().map(|dir| crate::io::os_str(dir));
    let dir = match (given, crate::session::current_dir()) {
        (Some(given), Some(own)) => Some(own.join(&*given).into_os_string()),
        (given, None) => given.map(|dir| dir.into_owned()),
        (None, Some(own)) => Some(own.into_os_string()),
    };
    let (dir, variables) = (dir.as_deref(), variables(a));
    let started = match is_a_batch_file(&a.cmd) {
        true => start_batch_file(a, &own, dir, variables),
        false => start_program(a, &own, dir, &variables),
    };
    let (ours, child) = match started {
        Ok(started) => started,
        Err(e) => return Ok(not_started(&e)),
    };
    if a.modes[1] == PIPED || a.modes[2] == PIPED {
        crate::runs::needs(std::os::windows::io::AsRawHandle::as_raw_handle(&child));
    }
    // (one for which the C library has no room is as none)
    let modes = [c"wb", c"rb", c"rb"].into_iter();
    let handle = |(end, mode): (Option<_>, _)| {
        let handle = crate::io::handle_of(Descriptor::of(end?), mode);
        handle.ok()
    };
    let handles = ours.into_iter().zip(modes).map(handle);
    let mut fields: Vec<Owned> = handles
        .map(|h| h.unwrap_or_else(|| Owned::boxed(0)))
        .collect();
    fields.push(Owned::external(ProcessHandle(child)));
    Ok(Owned::io_ok(Owned::ctor(0, fields, &[])))
}

/// `spawn (args : SpawnArgs) : IO (Child args.toStdioConfig)`
#[abi(frame)]
pub fn lean_io_process_spawn(args: Owned) -> Owned {
    if let Some(e) = crate::io::refused() {
        return e;
    }
    let a = SpawnArgs::read(args.borrow());
    // the command as a path (`io::c_path`'s: none when it holds a NUL byte)
    let cmd = args.borrow().field(1).c_str().map(|c| c.to_bytes());
    if let Some(cmd) = cmd {
        // spec 035 FR21: a program under a build directory being installed waits for it.
        slean_base::fsgate::wait_bytes(cmd);
    }
    let seen = crate::observe::spawn();
    crate::runs::effect();
    let _starting = crate::runs::starting();
    match spawn(&a, seen) {
        Ok(r) => r,
        Err(e) => Owned::io_os_error(e, None),
    }
}
