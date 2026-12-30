//! Child processes: `IO.Process.spawn`, `wait`, `tryWait`, `kill`, `takeStdin`, pid. Ported from
//! `src/runtime/process.cpp` (Lean 4, Apache 2.0): `posix_spawn` on Unix (spec 010 FR50; `fork`
//! and `execvp` for a child that fails, which reports it as Lean's does) and `CreateProcessW` (via
//! `std::process::Command`) on Windows.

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
    crate::observe::outside().known();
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
    crate::observe::outside();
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
#[cfg(unix)]
type SessionStreams = [Option<core::ptr::NonNull<libc::FILE>>; 3];

#[cfg(unix)]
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
/// there); [`spawn`] then forks a child that runs it or reports it, as Lean's runtime does.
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
) -> Option<Pid> {
    if cfg!(not(target_os = "linux")) && do_setsid {
        return None;
    }
    let envp_c = child_environment(inherit_env, env)?;
    // SAFETY: the command, a NUL-terminated string that outlives the call.
    let program = program(unsafe { CStr::from_ptr(argv[0]) }, &envp_c)?;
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
    let pipes = [
        setup_stdio(modes[0])?,
        setup_stdio(modes[1])?,
        setup_stdio(modes[2])?,
    ];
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
            libc::fflush(own[1].map_or_else(|| crate::io::stdio_out(), |f| f.as_ptr()));
        }
        // spec 010 FR50: `posix_spawn`, which copies nothing of this process (Lake's gigabytes).
        // It cannot reproduce a failed child: a program that does not run, a directory that
        // cannot be entered, or a session it cannot express (macOS): the forked child below
        // reports those as Lean's runtime does.
        // (spec 010 FR116: where the system refuses one more process, slean's own threads that sleep end for it)
        let started = slean_base::thread::with_room(|| {
            let spawned = posix_spawn_child(
                &argv,
                &env_c,
                inherit_env,
                modes,
                &pipes,
                &own,
                &cwd_c,
                do_setsid,
            );
            match spawned.unwrap_or_else(|| libc::fork()) {
                -1 => Err(std::io::Error::last_os_error()),
                pid => Ok(pid),
            }
        });
        let pid = match started {
            Ok(pid) => pid,
            Err(e) => return Err(e.raw_os_error().unwrap_or(libc::EAGAIN)),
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

/// The program `cmd`, a name alone, where it lies in the current directory: `CreateProcess`, which Lean's runtime leaves the search to, looks beside this program, then
/// there, and only then in the system's directories and along `PATH`. std's `Command` leaves the current directory out.
#[cfg(windows)]
fn in_current_dir(cmd: &str) -> Option<std::path::PathBuf> {
    if cmd.is_empty() || cmd.contains(['/', '\\', ':']) {
        return None;
    }
    // (a name without a dot is looked for with `.exe` behind it alone: a package's own file `git`, a script for Unix, is no program. Wine takes that one, too.)
    let name = match cmd.contains('.') {
        true => cmd.to_owned(),
        false => format!("{cmd}.exe"),
    };
    // (a directory is none, either)
    let there = |dir: &std::path::Path| Some(dir.join(&name)).filter(|at| at.is_file());
    let own = std::env::current_exe().ok()?;
    match there(own.parent()?) {
        Some(_) => None,
        None => there(&crate::session::getcwd().ok()?),
    }
}

#[cfg(windows)]
fn spawn(a: &SpawnArgs, seen: crate::observe::Outside) -> Result<Owned, c_int> {
    // (no plan is kept on Windows, spec 031 FR106)
    drop(seen);
    use std::os::windows::io::{IntoRawHandle, OwnedHandle};
    use std::os::windows::process::CommandExt;
    use std::process::{Command, Stdio};
    unsafe extern "C" {
        fn _open_osfhandle(osfhandle: isize, flags: c_int) -> c_int;
        fn _fdopen(fd: c_int, mode: *const core::ffi::c_char) -> *mut libc::FILE;
    }
    const O_BINARY: c_int = 0x8000;
    const CREATE_NEW_PROCESS_GROUP: u32 = 0x0000_0200;
    let (modes, inherit_env, do_setsid) = (a.modes, a.inherit_env, a.setsid);
    let to_stdio = |m: u8| match m {
        PIPED => Stdio::piped(),
        INHERIT => Stdio::inherit(),
        _ => Stdio::null(),
    };
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    // SAFETY: spawns via `Command`, wraps owned Win32 pipe handles into UCRT `FILE *` streams, and
    // builds a fresh `Child` object.
    unsafe {
        if modes[0] == INHERIT {
            libc::fflush(crate::io::stdio_out());
        }
        let cmd = text(&a.cmd);
        let mut c = Command::new(in_current_dir(&cmd).unwrap_or_else(|| cmd.into()));
        for arg in &a.args {
            c.arg(text(arg));
        }
        // spec 044 FR8: the child starts in the bound session's own directory (a relative `cwd`
        // in it), once the session set one
        if let Some(given) = &a.cwd {
            let given = text(given);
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
        for (k, v) in &a.env {
            match v {
                Some(v) => {
                    c.env(text(k), text(v));
                }
                None => {
                    c.env_remove(text(k));
                }
            }
        }
        c.stdin(to_stdio(modes[0]))
            .stdout(to_stdio(modes[1]))
            .stderr(to_stdio(modes[2]));
        if do_setsid {
            c.creation_flags(CREATE_NEW_PROCESS_GROUP);
        }
        // (spec 010 FR116, as on Unix)
        let mut child = match slean_base::thread::with_room(|| c.spawn()) {
            Ok(ch) => ch,
            Err(e) => return Ok(not_started(&e)),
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
        let mut fields: Vec<Owned> = handles.map(|h| Owned::from_raw(h)).into();
        fields.push(Owned::external(ProcessHandle(OwnedHandle::from(child))));
        Ok(Owned::io_ok(Owned::ctor(0, fields, &[])))
    }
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
