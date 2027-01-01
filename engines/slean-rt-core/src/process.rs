//! Child processes: `IO.Process.spawn`, `wait`, `tryWait`, `kill`, `takeStdin`, pid. Ported from
//! `src/runtime/uv/process.cpp` (Lean v4.37.0, Apache 2.0): `posix_spawn` on Unix (spec 010 FR50;
//! `fork` and `execvp` for a child that did not start, which says why) and `CreateProcessW` (via
//! `std::process::Command`) on Windows.

use crate::abi;
use crate::frame::{Borrowed, External, Owned, class_once, uv_errno_of};
#[cfg(unix)]
use crate::io::io_wrap_handle;
use crate::lean::*;
#[cfg(unix)]
use core::ffi::c_char;
use core::ffi::c_int;
use slean_base::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError};
#[cfg(unix)]
use std::ffi::{CStr, CString};
use std::sync::atomic::{AtomicU64, Ordering};

const PIPED: u8 = 0;
const INHERIT: u8 = 1;
#[cfg(unix)]
const NUL: u8 = 2;

#[cfg(unix)]
type Pid = libc::pid_t;
#[cfg(windows)]
type Pid = u32;

// (the environment a forked child gets: one made before the fork)
#[cfg(unix)]
unsafe extern "C" {
    static mut environ: *mut *mut c_char;
}

/// v4.37's child process (uv/process.cpp's `lean_uv_process_object`, spec 036 FR3): a thread of its own
/// waits for it and reaps it as soon as it has ended, whether or not anyone asks. So no child lingers as a
/// zombie once its `Child` is dropped (v4.37's `spawn` says so), a second `wait` has the same exit code,
/// and `kill` after the end signals nobody.
struct Proc {
    pid: Pid,
    #[cfg(windows)]
    handle: std::os::windows::io::OwnedHandle,
    /// Whether it leads a session of its own, whose processes `kill` ends together. (Windows ignores
    /// `setsid`.)
    #[cfg(unix)]
    setsid: bool,
    exit: Mutex<Exit>,
    exited: Condvar,
}

/// How many children's ends have been noted: which came before which, for code on the event loop's
/// thread ([`Exit::seen`]).
static ENDS: AtomicU64 = AtomicU64::new(0);

/// [`ENDS`], as it is now.
pub(crate) fn ends_noted() -> u64 {
    ENDS.load(Ordering::SeqCst)
}

/// What is known of a child's end.
struct Exit {
    code: Option<u32>,
    /// With a code: the ends noted up to this one.
    nth: u64,
    /// Whether a thread waits for it. When none started, `wait` does what it would have, and `tryWait` asks
    /// the system.
    watched: bool,
}

impl Exit {
    const RUNNING: Exit = Exit {
        code: None,
        nth: 0,
        watched: true,
    };

    /// Notes the end, unless it is noted already.
    fn note(&mut self, code: Option<u32>) {
        if self.code.is_none() && code.is_some() {
            self.code = code;
            self.nth = ENDS.fetch_add(1, Ordering::SeqCst) + 1;
        }
    }

    /// The exit code as the calling thread may know it. In Lean the event loop's thread notes a child's
    /// end between two callbacks: code that runs there never sees one that came after it began.
    fn seen(&self) -> Option<u32> {
        self.code
            .filter(|_| crate::uv::event_loop::may_know_end(self.nth))
    }
}

/// The process object of a `Child`, its fourth field.
struct Held(Arc<Proc>);

impl External for Held {
    fn class() -> *mut lean_external_class {
        static C: OnceLock<usize> = OnceLock::new();
        class_once::<Self>(&C)
    }
}

/// A borrowed `IO.Process.Child`'s process.
fn proc_of(child: Borrowed<'_>) -> &Proc {
    let held = child.field(3).external::<Held>();
    &held.expect("a Child's process object").0
}

/// (Its handle is closed with it: a program that this process needs is known by that.)
#[cfg(windows)]
impl Drop for Proc {
    fn drop(&mut self) {
        crate::runs::is_let_go(self.known());
    }
}

impl Proc {
    /// What the system knows it by for as long as nobody has asked how it ended: its number.
    #[cfg(unix)]
    fn known(&self) -> slean_os::programs::Known {
        self.pid
    }

    /// What the system knows it by: its handle.
    #[cfg(windows)]
    fn known(&self) -> slean_os::programs::Known {
        std::os::windows::io::AsRawHandle::as_raw_handle(&self.handle)
    }

    fn exit(&self) -> MutexGuard<'_, Exit> {
        self.exit.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The process object of `p`, with the thread that waits for it: one that runs no Lean code, on a
    /// small stack.
    fn watched(p: Proc) -> Owned {
        let p = Arc::new(p);
        let its = p.clone();
        let thread = slean_base::thread::Builder::new()
            .name("child-watch".into())
            .stack_size(256 * 1024)
            .spawn(move || its.watch());
        p.exit().watched = thread.is_ok();
        Owned::external(Held(p))
    }

    /// The body of that thread. The child is reaped with the lock held that `kill` takes: until then its
    /// number is its own.
    #[cfg(unix)]
    fn watch(&self) {
        until_ended(self.pid);
        let mut exit = self.exit();
        if exit.code.is_none() {
            // (somebody else reaped it, a `waitpid(-1)` of the program's: its status is lost)
            exit.note(self.ask(false).ok().flatten().or(Some(255)));
        }
        self.exited.notify_all();
    }

    #[cfg(windows)]
    fn watch(&self) {
        let code = self.ask(true).ok().flatten().or(Some(255));
        self.exit().note(code);
        self.exited.notify_all();
    }

    /// The child's exit code as the system has it, `None` while it runs; with `block`, once it has ended.
    fn ask(&self, block: bool) -> Result<Option<u32>, c_int> {
        #[cfg(unix)]
        return crate::os::wait_child(self.pid, block).map(|s| s.map(exit_code));
        #[cfg(windows)]
        {
            // SAFETY: the child's process handle, open for as long as this object.
            let code = unsafe { win_wait_handle(self.known() as isize, block) };
            // (as `wait_child`: the build's end need not end it any more)
            crate::runs::before_reaping(self.known(), false);
            code
        }
    }
}

/// Waits until the child `pid` has ended, without reaping it.
#[cfg(unix)]
fn until_ended(pid: Pid) {
    // SAFETY: `waitid` writes the local, plain bytes.
    unsafe {
        let mut info: libc::siginfo_t = core::mem::zeroed();
        let flags = libc::WEXITED | libc::WNOWAIT;
        // fits: a process id
        while libc::waitid(libc::P_PID, pid as libc::id_t, &mut info, flags) != 0
            && errno() == libc::EINTR
        {}
    }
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
            return Err(crate::win_errors::uv_errno(GetLastError()));
        }
        let mut code: u32 = 0;
        if GetExitCodeProcess(handle as _, &mut code) == 0 {
            return Err(crate::win_errors::uv_errno(GetLastError()));
        }
        Ok(Some(code))
    }
}

/// `IO.Process.Child.wait`: the child's exit code once it exits (bash's `128 + signal` for one a
/// signal killed).
#[abi(frame)]
pub fn lean_io_process_child_wait(_cfg: Borrowed<'_>, child: Borrowed<'_>) -> Owned {
    // (how it ends is the process's own, whose start was told)
    crate::observe::looks_outside().known();
    let p = proc_of(child);
    let mut exit = p.exit();
    if exit.seen().is_none() {
        // (in Lean that thread notes the exit: a wait there would never end)
        if crate::uv::event_loop::on_loop_thread() {
            return Owned::io_user_error(
                "cannot wait for a child process on the event loop thread",
            );
        }
        // spec 044 FR40: noted with the lock held, so that it is gone once the child is reaped
        crate::runs::needs(p.known());
        let watched = exit.watched;
        drop(exit);
        // (not noted as a wait for a thread of this process, spec 044 FR42: a program may take its
        // time; spec 010 FR77: a module's task gives up its seat meanwhile, holding no lock)
        crate::task::waiting(|| {
            if !watched {
                p.watch();
            }
            drop(p.exited.wait_while(p.exit(), |e| e.code.is_none()));
        });
        exit = p.exit();
    }
    Owned::io_ok(Owned::uint32(exit.code.expect("the child has ended")))
}

/// `IO.Process.Child.tryWait`: `some` exit code once the child has exited, else `none`.
#[abi(frame)]
pub fn lean_io_process_child_try_wait(_cfg: Borrowed<'_>, child: Borrowed<'_>) -> Owned {
    crate::observe::looks_outside();
    let p = proc_of(child);
    let mut exit = p.exit();
    if exit.code.is_none() && !exit.watched {
        match p.ask(false) {
            Ok(code) => exit.note(code),
            Err(e) => return Owned::io_os_error(e, None),
        }
    }
    let code = exit.seen().map(Owned::uint32);
    Owned::io_ok(code.map_or_else(Owned::none, Owned::some))
}

/// `IO.Process.Child.kill (force := true)`: `SIGKILL`, or `SIGTERM` without `force`, to its process group
/// under `setsid`, which outlives the child as long as it has members; `TerminateProcess` on Windows. A
/// child that has ended already is no error.
#[abi(frame)]
pub fn lean_io_process_child_kill(_cfg: Borrowed<'_>, child: Borrowed<'_>, force: u8) -> Owned {
    if let Some(e) = crate::io::refused() {
        return e;
    }
    crate::observe::outside();
    let p = proc_of(child);
    let exit = p.exit();
    #[cfg(unix)]
    let r = if exit.code.is_none() || p.setsid {
        let signal = if force != 0 {
            libc::SIGKILL
        } else {
            libc::SIGTERM
        };
        crate::os::signal_child(p.pid, signal, p.setsid)
    } else {
        Ok(())
    };
    #[cfg(windows)]
    let r = {
        let _ = force;
        if exit.code.is_none() {
            win_child_kill(p)
        } else {
            Ok(())
        }
    };
    match r {
        Ok(()) | Err(libc::ESRCH) => Owned::io_unit(),
        Err(e) => Owned::io_uv_error(-e, None),
    }
}

/// The child `p`, which hadn't ended when it was asked last, terminated.
#[cfg(windows)]
fn win_child_kill(p: &Proc) -> Result<(), c_int> {
    use windows_sys::Win32::Foundation::GetLastError;
    use windows_sys::Win32::System::Threading::TerminateProcess;
    let handle = std::os::windows::io::AsRawHandle::as_raw_handle(&p.handle);
    // SAFETY: the child's process handle, open for as long as `p`; the calling thread's last error.
    let error = unsafe { (TerminateProcess(handle, 1) == 0).then(|| GetLastError()) };
    match error {
        // (refused for one that ended meanwhile)
        Some(e) if p.ask(false).ok().flatten().is_none() => Err(crate::win_errors::uv_errno(e)),
        _ => Ok(()),
    }
}

#[abi(frame)]
pub fn lean_io_process_child_pid(_cfg: Borrowed<'_>, child: Borrowed<'_>) -> u32 {
    crate::observe::outside();
    proc_of(child).pid as u32
}

/// `takeStdin : Child cfg → IO (cfg.stdin.toHandleType × Child {cfg with stdin := .null})`
#[abi(frame)]
pub fn lean_io_process_child_take_stdin(_cfg: Borrowed<'_>, child: Owned) -> Owned {
    crate::observe::outside().known();
    let c = child.borrow();
    // the same three handles, the first none now, and the process object
    let rest = [1, 2, 3].map(|i| c.field(i).to_owned());
    let rest = [Owned::boxed(0)].into_iter().chain(rest).collect();
    let stdin = c.field(0).to_owned();
    Owned::io_ok(Owned::ctor(0, vec![stdin, Owned::ctor(0, rest, &[])], &[]))
}

/// The child's end of a pipe to one of its standard streams, closed here once the child has it.
#[cfg(unix)]
struct End(c_int);

#[cfg(unix)]
impl Drop for End {
    fn drop(&mut self) {
        crate::open_files::forget(self.0);
        // SAFETY: the descriptor `setup_stdio` made, which nothing else closes.
        unsafe { libc::close(self.0) };
    }
}

/// The child's standard stream `fd` in `mode`: for a pipe, the child's end and this process's handle.
#[cfg(unix)]
fn setup_stdio(fd: usize, mode: u8) -> Result<(Option<End>, Owned), c_int> {
    if mode != PIPED {
        return Ok((None, Owned::boxed(0)));
    }
    let mut ends = [0; 2];
    let e = crate::os::pipe_cloexec(&mut ends, false);
    if e != 0 {
        return Err(-e);
    }
    let (its, ours, how) = match fd {
        0 => (ends[0], ends[1], c"w"),
        _ => (ends[1], ends[0], c"r"),
    };
    crate::open_files::note(its, core::ptr::null_mut());
    let its = End(its);
    // SAFETY: a descriptor made above, whose stream the fresh handle closes, or this when there is none.
    unsafe {
        let file = libc::fdopen(ours, how.as_ptr());
        if file.is_null() {
            let e = errno();
            libc::close(ours);
            return Err(e);
        }
        crate::open_files::note(ours, file);
        Ok((Some(its), Owned::from_raw(io_wrap_handle(file))))
    }
}

/// `IO.Process.SpawnArgs` as `spawn` reads it: its stdio config's three modes, the command, its
/// arguments, the working directory, the environment's entries (`none`: the variable unset), and
/// the `inheritEnv` and `setsid` flags.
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
    /// `env`), then its two `Bool`s. The error about its first string with a NUL byte, which no child can
    /// be given (uv/process.cpp's `find_nul`).
    fn read(a: Borrowed<'_>) -> Result<SpawnArgs, Owned> {
        let cfg = a.field(0);
        Ok(SpawnArgs {
            modes: [cfg.ctor_u8(0), cfg.ctor_u8(1), cfg.ctor_u8(2)],
            cmd: text(a.field(1))?,
            args: a
                .field(2)
                .array_items()
                .iter()
                .map(|s| text(*s))
                .collect::<Result<_, _>>()?,
            cwd: some(a.field(3)).map(text).transpose()?,
            env: a
                .field(4)
                .array_items()
                .iter()
                .map(|kv| Ok((text(kv.field(0))?, some(kv.field(1)).map(text).transpose()?)))
                .collect::<Result<_, _>>()?,
            inherit_env: a.ctor_u8(5 * 8) != 0,
            setsid: a.ctor_u8(5 * 8 + 1) != 0,
        })
    }
}

/// A `String`'s bytes, or the error that one of them is NUL.
fn text(s: Borrowed<'_>) -> Result<Vec<u8>, Owned> {
    let b = s.str_bytes().expect("a String");
    if b.contains(&0) {
        return Err(Owned::io_embedded_nul(s));
    }
    Ok(b.to_vec())
}

/// An `Option`'s value (`none` is a scalar).
fn some(o: Borrowed<'_>) -> Option<Borrowed<'_>> {
    o.ctor_tag().map(|_| o.field(0))
}

/// A NUL-free string's C string.
#[cfg(unix)]
fn cstring(b: &[u8]) -> CString {
    CString::new(b).expect("no NUL (`text`)")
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

/// The forked child's standard stream `target` as `mode` asks: a pipe's end, the null device, or the session's own stream
/// (by its number, `own`, asked before the fork: macOS's `fileno` takes the stream's lock); else the one inherited. The
/// null device is opened at the stream's own number, closed first, as libuv's child does, so that it starts where no other
/// descriptor is free too, and no other descriptor of it is left. The `errno` of a step that failed, which the child
/// reports as a spawn that didn't start.
#[cfg(unix)]
unsafe fn redirect(
    mode: u8,
    end: &Option<End>,
    own: Option<c_int>,
    target: c_int,
) -> Result<(), c_int> {
    // SAFETY: in the forked child, on descriptors it owns: a pipe's end made before the fork, a session's
    // stream, standard descriptor `target`, and `/dev/null` opened here. (What the child shall not have is
    // closed as the program starts.)
    unsafe {
        let from = if let Some(end) = end {
            end.0
        } else if mode == NUL {
            libc::close(target);
            let how = if target == 0 {
                libc::O_RDONLY
            } else {
                libc::O_WRONLY
            };
            let fd = libc::open(c"/dev/null".as_ptr(), how);
            if fd < 0 {
                return Err(errno());
            }
            if fd != target {
                if libc::dup2(fd, target) < 0 {
                    let e = errno();
                    libc::close(fd);
                    return Err(e);
                }
                libc::close(fd);
            }
            return Ok(());
        } else if let Some(fd) = own {
            fd
        } else {
            return Ok(());
        };
        if libc::dup2(from, target) < 0 {
            return Err(errno());
        }
        Ok(())
    }
}

/// The signals a child starts with their default action (libuv's `uv__process_child_init`): all but
/// `SIGKILL` and `SIGSTOP`, which have no other.
#[cfg(unix)]
fn defaulted_signals() -> impl Iterator<Item = c_int> {
    (1..32).filter(|&s| s != libc::SIGKILL && s != libc::SIGSTOP)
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
/// child has them (Lean's: every signal at its default action, none blocked). `None` when it did not
/// start: a program that cannot run or that only the child finds ([`program`]), one without a shebang,
/// which `execvp` runs with the shell, a directory that cannot be entered, a session on macOS (no
/// `POSIX_SPAWN_SETSID` there); [`fork_child`] then runs it or says why it can't. In a process that has let itself have
/// more files open than it was started with, as `lake` does, the child gets its limit back by [`slean_os::start`], in the
/// same way as glibc's; on macOS it's forked.
#[cfg(unix)]
#[allow(clippy::too_many_arguments)]
unsafe fn posix_spawn_child(
    argv: &[*const c_char],
    env: &[(CString, Option<CString>)],
    inherit_env: bool,
    modes: [u8; 3],
    ends: &[Option<End>; 3],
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
        let stream = |target: usize| match (&ends[target], modes[target], own[target]) {
            (Some(end), ..) => Stream::Of(end.0),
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
        for (target, (mode, end)) in modes.iter().zip(ends).enumerate() {
            let target = target as c_int;
            let r = match end {
                Some(end) => libc::posix_spawn_file_actions_adddup2(&mut fa, end.0, target),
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
        let mut flags = libc::POSIX_SPAWN_SETSIGDEF | libc::POSIX_SPAWN_SETSIGMASK;
        #[cfg(target_os = "linux")]
        if do_setsid {
            flags |= libc::POSIX_SPAWN_SETSID as c_int;
        }
        let (mut defaults, mut mask): (libc::sigset_t, libc::sigset_t) = core::mem::zeroed();
        libc::sigemptyset(&mut defaults);
        libc::sigemptyset(&mut mask);
        for signal in defaulted_signals() {
            libc::sigaddset(&mut defaults, signal);
        }
        ready &= libc::posix_spawnattr_setsigdefault(&mut attr, &defaults) == 0
            && libc::posix_spawnattr_setsigmask(&mut attr, &mask) == 0
            && libc::posix_spawnattr_setflags(&mut attr, flags as _) == 0;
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

/// The files libuv's child looks for the program `cmd` names in, one after another: `cmd` itself when it
/// has a slash, else one in each directory of the `PATH` in `env`, or of the system's, but for one longer
/// than a path can be. An empty entry is the child's own directory. (`execvp` looks for none of them in
/// `PATH`: each has a slash, or no name at all.)
#[cfg(unix)]
fn program_files(cmd: &[u8], env: &[CString]) -> Vec<CString> {
    if cmd.contains(&b'/') {
        return vec![cstring(cmd)];
    }
    let path = (env.iter()).find_map(|e| e.as_bytes().strip_prefix(b"PATH="));
    let dirs = path.unwrap_or(b"/usr/bin:/bin").split(|&b| b == b':');
    dirs.filter(|dir| dir.len() < libc::PATH_MAX as usize)
        .map(|dir| match dir {
            b"" if cmd.is_empty() => CString::default(),
            b"" => cstring(&[b"./", cmd].concat()),
            _ => cstring(&[dir, b"/", cmd].concat()),
        })
        .collect()
}

/// The child of [`spawn`] by `fork` and `execvp`, which runs a file without a shebang with the shell, as
/// Lean's `retry_spawn_with_shell` does: the `errno` of the step that failed when it did not start (of the
/// search for its program: that a file is refused, if one was), which the child writes to a pipe that
/// `exec` closes. Such a child is reaped here.
#[cfg(unix)]
#[allow(clippy::too_many_arguments)]
unsafe fn fork_child(
    argv: &[*const c_char],
    env: &[(CString, Option<CString>)],
    inherit_env: bool,
    modes: [u8; 3],
    ends: &[Option<End>; 3],
    own: &SessionStreams,
    cwd: &Option<CString>,
    do_setsid: bool,
    keeps: Option<c_int>,
) -> Result<Pid, c_int> {
    // SAFETY: the command, a NUL-terminated string that outlives the call.
    let cmd = unsafe { CStr::from_ptr(argv[0]) }.to_bytes();
    let child_env = child_environment(inherit_env, env).unwrap_or_default();
    let files = program_files(cmd, &child_env);
    // (the child's own, made here: between `fork` and `exec` it may not allocate, as `setenv` does, which
    // waits for ever there for a lock that another thread held at the fork; it changes `environ` alone, as
    // libuv's child does, and only where it doesn't inherit this process's as it is)
    let envp: Option<Vec<*mut c_char>> = (!inherit_env || !env.is_empty()).then(|| {
        (child_env.iter().map(|e| e.as_ptr() as *mut c_char))
            .chain([core::ptr::null_mut()])
            .collect()
    });
    // SAFETY: the session's open streams, asked for their numbers here, in this process.
    let own: [Option<c_int>; 3] =
        core::array::from_fn(|i| own[i].map(|f| unsafe { libc::fileno(f.as_ptr()) }));
    let mut start = [-1; 2];
    let e = crate::os::pipe_cloexec(&mut start, false);
    if e != 0 {
        return Err(-e);
    }
    // SAFETY: the forked child calls only what sets up its signals, environment, descriptors,
    // directory and session, on strings and arrays built before the fork, then `execvp`s or
    // `_exit`s; the parent reads the child's four bytes into a local and closes its own descriptors.
    unsafe {
        let fail = |e: c_int| -> ! {
            libc::write(start[1], (&raw const e).cast(), 4);
            crate::ending::force_exit(127)
        };
        // (spec 010 FR121: on macOS while no other thread makes a pipe)
        let pid = slean_base::starts::alone(|| libc::fork());
        if pid == 0 {
            for signal in defaulted_signals() {
                libc::signal(signal, libc::SIG_DFL);
            }
            let mut mask: libc::sigset_t = core::mem::zeroed();
            libc::sigemptyset(&mut mask);
            libc::sigprocmask(libc::SIG_SETMASK, &mask, core::ptr::null_mut());
            if let Some(envp) = &envp {
                environ = envp.as_ptr() as *mut *mut c_char;
            }
            for (target, (mode, end)) in modes.iter().zip(ends).enumerate() {
                // fits: 0, 1 or 2
                if let Err(e) = redirect(*mode, end, own[target], target as c_int) {
                    fail(e);
                }
            }
            if let Some(dir) = cwd
                && libc::chdir(dir.as_ptr()) < 0
            {
                fail(errno());
            }
            if do_setsid && libc::setsid() < 0 {
                fail(errno());
            }
            if let Some(file) = keeps {
                slean_os::start::goes_along(file);
            }
            // (spec 031 FR149; last of all, as this process has all of its parent's files)
            slean_os::start::give_the_limit_back();
            // (libuv's error where there is nowhere to look)
            let (mut last, mut refused) = (-1, false);
            for file in &files {
                libc::execvp(file.as_ptr(), argv.as_ptr());
                last = errno();
                match last {
                    libc::EACCES => refused = true,
                    libc::ENOENT | libc::ENOTDIR => {}
                    _ => fail(last),
                }
            }
            fail(if refused { libc::EACCES } else { last });
        }
        let mut e = errno();
        libc::close(start[1]);
        // (nothing comes once the program started)
        let failed = pid < 0
            || loop {
                let n = libc::read(start[0], (&raw mut e).cast(), 4);
                if n != -1 || errno() != libc::EINTR {
                    break n == 4;
                }
            };
        libc::close(start[0]);
        if failed {
            if pid > 0 {
                libc::waitpid(pid, core::ptr::null_mut(), 0);
            }
            return Err(e);
        }
        Ok(pid)
    }
}

/// The error of a child that did not start (uv/process.cpp's `mk_spawn_error`): about its directory when that
/// is none (a missing directory and a missing program have the same `errno`), else about its command.
fn spawn_error(e: c_int, a: &SpawnArgs) -> Owned {
    if e == libc::ENOMEM {
        return Owned::io_os_error(e, None);
    }
    if let Some(given) = &a.cwd {
        let path = std::path::PathBuf::from(String::from_utf8_lossy(given).into_owned());
        // spec 044 FR8: a relative directory is in the bound session's own
        let path = crate::session::resolve(&path).unwrap_or(path);
        let e = match std::fs::metadata(path) {
            Ok(m) if m.is_dir() => None,
            Ok(_) => Some(libc::ENOTDIR),
            Err(e) => Some(uv_errno_of(&e)),
        };
        if let Some(e) = e {
            return Owned::io_uv_error(-e, Some(&Owned::string(given)));
        }
    }
    Owned::io_uv_error(-e, Some(&Owned::string(&a.cmd)))
}

/// `SIGCHLD` ignored, as a process may inherit it from whoever started it, has the system reap every child itself, so that
/// nobody can read its exit status (`waitpid` answers `ECHILD`). Official Lean v4.37's children don't meet that: libuv
/// installs its own handler for the signal when it starts its first child. Here "ignored" becomes the default disposition,
/// once: where slean's own programs start (`lean`, `lake`; their children through `std::process::Command` too), and before a
/// compiled program's first child. A handler that the program installed stays; a child starts with every signal at its
/// default anyway.
#[cfg(unix)]
pub fn sigchld_not_ignored() {
    static DONE: OnceLock<()> = OnceLock::new();
    DONE.get_or_init(|| {
        // SAFETY: the process's disposition of one signal, read into a local, then set from one when it's "ignored".
        unsafe {
            let mut now: libc::sigaction = core::mem::zeroed();
            if libc::sigaction(libc::SIGCHLD, core::ptr::null(), &mut now) == 0
                && now.sa_sigaction == libc::SIG_IGN
            {
                let mut default: libc::sigaction = core::mem::zeroed();
                default.sa_sigaction = libc::SIG_DFL;
                libc::sigemptyset(&mut default.sa_mask);
                libc::sigaction(libc::SIGCHLD, &default, core::ptr::null_mut());
            }
        }
    });
}

/// The child that `a` asks for, a `Child` or the error.
#[cfg(unix)]
fn spawn(a: &SpawnArgs, seen: crate::observe::Outside) -> Result<Owned, Owned> {
    sigchld_not_ignored();
    let (modes, inherit_env, do_setsid) = (a.modes, a.inherit_env, a.setsid);
    let own = session_streams();
    let mut ends = [const { None }; 3];
    let mut fields = Vec::with_capacity(4);
    for fd in 0..3 {
        let (end, ours) = setup_stdio(fd, modes[fd]).map_err(|e| Owned::io_os_error(e, None))?;
        ends[fd] = end;
        fields.push(ours);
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
    // SAFETY: every C string and argv pointer is built (above) before `posix_spawnp` or `fork`, and
    // outlives them; the C stream flushed is this process's or its session's.
    let pid = unsafe {
        if modes[0] == INHERIT {
            crate::io::flushes(own[1].map_or_else(|| crate::io::stdio_out(), |f| f.as_ptr()));
        }
        // spec 010 FR50: `posix_spawn`, which copies nothing of this process (Lake's gigabytes). It does
        // not say why a child did not start: the forked child does.
        // (spec 010 FR116: where the system refuses one more process, slean's own threads that sleep end for it)
        let started = slean_base::thread::with_room(|| {
            // (spec 010 FR121: as above)
            let spawned = slean_base::starts::alone(|| {
                posix_spawn_child(
                    &argv,
                    &env_c,
                    inherit_env,
                    modes,
                    &ends,
                    &own,
                    &cwd_c,
                    do_setsid,
                    keeps,
                )
            });
            match spawned {
                Some(pid) => Ok(pid),
                None => fork_child(
                    &argv,
                    &env_c,
                    inherit_env,
                    modes,
                    &ends,
                    &own,
                    &cwd_c,
                    do_setsid,
                    keeps,
                )
                .map_err(std::io::Error::from_raw_os_error),
            }
        });
        started.map_err(|e| spawn_error(e.raw_os_error().unwrap_or(libc::EAGAIN), a))?
    };
    // spec 031 FR106: once it runs: of one that didn't start nothing is known
    let argv_b: Vec<&[u8]> = argv_c.iter().map(|s| s.as_bytes()).collect();
    seen.is(|| slean_base::observe::Event::Spawn {
        argv: &argv_b,
        cwd: cwd_c.as_ref().map(|c| c.as_bytes()),
        same_env: inherit_env && env_c.is_empty(),
        prints: modes[1] == INHERIT || modes[2] == INHERIT,
    });
    drop(ends);
    if modes[1] == PIPED || modes[2] == PIPED {
        crate::runs::needs(pid);
    }
    fields.push(Proc::watched(Proc {
        pid,
        setsid: do_setsid,
        exit: Mutex::new(Exit::RUNNING),
        exited: Condvar::new(),
    }));
    Ok(Owned::io_ok(Owned::ctor(0, fields, &[])))
}

/// uv/process.cpp's `find_command`: the file that a command without a directory names, looked for where
/// `CreateProcess` looks for it (in this program's directory, the working directory and the system's), and
/// only then in `PATH`, with `.exe` added to a name without an extension. `None` for a command with a
/// directory, or when there is none.
#[cfg(windows)]
fn find_command(cmd: &str) -> Option<std::path::PathBuf> {
    use windows_sys::Win32::Storage::FileSystem::SearchPathW;
    if cmd.contains(['/', '\\', ':']) {
        return None;
    }
    let wide = |s: &str| s.encode_utf16().chain([0]).collect::<Vec<u16>>();
    let (name, extension) = (wide(cmd), wide(".exe"));
    let mut buf = vec![0u16; 260];
    loop {
        // SAFETY: `name` and `extension` end with a NUL; `SearchPathW` writes at most `buf.len()` units to
        // `buf`, and returns the length the path and its NUL need when that is more.
        let n = unsafe {
            SearchPathW(
                core::ptr::null(),
                name.as_ptr(),
                extension.as_ptr(),
                // fits: a path's length, which Windows gave as a `u32`
                buf.len() as u32,
                buf.as_mut_ptr(),
                core::ptr::null_mut(),
            )
        } as usize;
        match n {
            0 => return None,
            n if n < buf.len() => return Some(String::from_utf16_lossy(&buf[..n]).into()),
            n => buf.resize(n + 1, 0),
        }
    }
}

/// spec 044 FR7: one of the session's own standard streams, `own`, for a program that's to have it for its own.
#[cfg(windows)]
fn inherited(
    own: core::ptr::NonNull<libc::FILE>,
) -> std::io::Result<std::os::windows::io::OwnedHandle> {
    // SAFETY: a C stream that the session's handle object keeps open while the session lives.
    slean_os::descriptors::to_inherit(unsafe { crate::io::fd_of(own.as_ptr()) })
}

#[cfg(windows)]
fn spawn(a: &SpawnArgs, seen: crate::observe::Outside) -> Result<Owned, Owned> {
    use slean_os::descriptors::Descriptor;
    // (no plan is kept on Windows, spec 031 FR106)
    drop(seen);
    use std::process::{Command, Stdio};
    let (modes, inherit_env) = (a.modes, a.inherit_env);
    let own = session_streams();
    let to_stdio = |n: usize| match (modes[n], own[n]) {
        (PIPED, _) => Ok(Stdio::piped()),
        (INHERIT, Some(own)) => inherited(own).map(Stdio::from),
        (INHERIT, None) => Ok(Stdio::inherit()),
        _ => Ok(Stdio::null()),
    };
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    if modes[0] == INHERIT {
        // SAFETY: a stream that's open: the session's, or the C library's own.
        unsafe {
            crate::io::flushes(own[1].map_or_else(|| crate::io::stdio_out(), |f| f.as_ptr()))
        };
    }
    let cmd = text(&a.cmd);
    let mut c = Command::new(find_command(&cmd).unwrap_or_else(|| cmd.into()));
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
        // (as an entry, such a name would set another variable or none)
        if !std::ffi::CString::new(&k[..]).is_ok_and(|k| crate::io::is_env_var_name(&k)) {
            continue;
        }
        match v {
            Some(v) => {
                c.env(text(k), text(v));
            }
            None => {
                c.env_remove(text(k));
            }
        }
    }
    // (`setsid` is ignored: it would detach the child from the console)
    // (`std` finds no program: an error of its own)
    let error =
        |e: std::io::Error| crate::win_errors::uv_errno(e.raw_os_error().unwrap_or(2) as u32);
    let mut start = || {
        c.stdin(to_stdio(0)?)
            .stdout(to_stdio(1)?)
            .stderr(to_stdio(2)?);
        slean_base::starts::spawn(&mut c)
    };
    let mut child = start().map_err(|e| spawn_error(error(e), a))?;
    let ours = [
        child
            .stdin
            .take()
            .map(std::os::windows::io::OwnedHandle::from),
        child.stdout.take().map(Into::into),
        child.stderr.take().map(Into::into),
    ];
    // (one for which the C library has no room is as none)
    let modes_of = [c"wb", c"rb", c"rb"].into_iter();
    let handle = |(end, mode): (Option<_>, _)| {
        let handle = crate::io::handle_of(Descriptor::of(end?), mode);
        handle.ok()
    };
    let handles = ours.into_iter().zip(modes_of).map(handle);
    let mut fields: Vec<Owned> = handles
        .map(|h| h.unwrap_or_else(|| Owned::boxed(0)))
        .collect();
    let p = Proc {
        pid: child.id(),
        handle: child.into(),
        exit: Mutex::new(Exit::RUNNING),
        exited: Condvar::new(),
    };
    if modes[1] == PIPED || modes[2] == PIPED {
        crate::runs::needs(p.known());
    }
    fields.push(Proc::watched(p));
    Ok(Owned::io_ok(Owned::ctor(0, fields, &[])))
}

/// `spawn (args : SpawnArgs) : IO (Child args.toStdioConfig)`
#[abi(frame)]
pub fn lean_io_process_spawn(args: Owned) -> Owned {
    if let Some(e) = crate::io::refused() {
        return e;
    }
    let a = match SpawnArgs::read(args.borrow()) {
        Ok(a) => a,
        Err(e) => return e,
    };
    // spec 035 FR21: a program under a build directory being installed waits for it.
    slean_base::fsgate::wait_bytes(&a.cmd);
    let seen = crate::observe::spawn();
    crate::runs::effect();
    let _starting = crate::runs::starting();
    spawn(&a, seen).unwrap_or_else(|e| e)
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    /// The process object of `sh -c script`, which its own thread waits for.
    #[allow(clippy::zombie_processes)] // (that thread reaps it)
    fn sh(script: &str) -> Owned {
        let mut c = std::process::Command::new("sh");
        let c = c.args(["-c", script]).spawn().expect("sh");
        // (`std`'s handle reaps nothing when dropped)
        Proc::watched(Proc {
            pid: c.id() as Pid,
            setsid: false,
            exit: Mutex::new(Exit::RUNNING),
            exited: Condvar::new(),
        })
    }

    fn proc(p: &Owned) -> &Proc {
        &p.borrow().external::<Held>().expect("a process object").0
    }

    fn code(p: &Proc) -> Option<u32> {
        let its = p.exited.wait_while(p.exit(), |e| e.code.is_none());
        its.unwrap_or_else(PoisonError::into_inner).seen()
    }

    /// spec 036 FR3: a child is reaped by a thread of its own as soon as it ends: its exit code (bash's
    /// `128 + signal` for a signal) is there for every later `wait`, and one whose process object is dropped
    /// before does not linger as a zombie.
    #[test]
    fn children_are_reaped_as_they_exit() {
        let p = sh("exit 7");
        assert_eq!([code(proc(&p)), code(proc(&p))], [Some(7); 2]);
        let p = sh("kill -9 $$");
        assert_eq!(code(proc(&p)), Some(128 + libc::SIGKILL as u32));
        let p = sh("sleep 0.2");
        let pid = proc(&p).pid;
        drop(p);
        let gone = (0..500).any(|_| {
            std::thread::sleep(std::time::Duration::from_millis(10));
            // SAFETY: signal 0 asks whether the process is there, a zombie included.
            unsafe { libc::kill(pid, 0) != 0 }
        });
        assert!(gone, "the dropped child {pid} was not reaped");
    }

    /// spec 036 FR3: code on the event loop's thread knows of the ends noted before the callback it runs in,
    /// and of no later one; every other thread of each.
    #[test]
    fn the_loops_thread_sees_the_ends_from_before_its_callback() {
        slean_base::thread::spawn(|| {
            crate::uv::event_loop::stands_for_the_loop();
            crate::uv::event_loop::notice_ends();
            let p = sh("exit 3");
            assert_eq!(code(proc(&p)), None);
            crate::uv::event_loop::notice_ends();
            assert_eq!(code(proc(&p)), Some(3));
            let p = sh("exit 4");
            assert_eq!(code(proc(&p)), None);
        })
        .join()
        .unwrap();
    }
}
