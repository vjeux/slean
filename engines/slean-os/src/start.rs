//! How a program is started that is to find what this process found when it was started itself. The one thing that slean changes of itself and that a program inherits is how many files it may
//! have open ([`crate::allow_many_open_files`]); a program sees it (`ulimit -n`), and some go by it: GNU's `ld` keeps an eighth of so many files open, and with 8,192 it took 7 s for what takes
//! 0.6 s with 128 (9,117 object files, Dec 30, 2026). No system has a way to start a program with another limit than one's own, so it's what the new process does last, before it becomes the program.

#[cfg(unix)]
use core::ffi::{CStr, c_char, c_int};
#[cfg(unix)]
use core::sync::atomic::{AtomicUsize, Ordering::Relaxed};

/// This process's standard input, for the caller alone: whoever reads that from now on finds its end at once, code of an import's as well as a program that's started here.
pub fn takes_standard_input() -> std::io::Result<std::fs::File> {
    #[cfg(unix)]
    {
        use std::os::fd::{AsFd as _, AsRawFd as _};
        let its = std::io::stdin().as_fd().try_clone_to_owned()?;
        let none = std::fs::File::open("/dev/null")?;
        // SAFETY: two files that this process has open, by their numbers.
        match unsafe { libc::dup2(none.as_raw_fd(), 0) } {
            0 => Ok(its.into()),
            _ => Err(std::io::Error::last_os_error()),
        }
    }
    #[cfg(windows)]
    {
        use std::os::windows::io::AsHandle as _;
        let its = std::io::stdin().as_handle().try_clone_to_owned()?;
        // SAFETY: a literal, and the C library's numbers of files: it changes the system's own standard input along with its.
        unsafe {
            let none = libc::open(c"NUL".as_ptr(), libc::O_RDONLY);
            if none < 0 || libc::dup2(none, 0) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            libc::close(none);
        }
        Ok(its.into())
    }
}

/// How many files this process was allowed to have open before [`crate::allow_many_open_files`]; 0 where that hasn't been called, or had nothing to do.
#[cfg(unix)]
static FEW_FILES: AtomicUsize = AtomicUsize::new(0);

#[cfg(unix)]
pub(crate) fn was_allowed(files: libc::rlim_t) {
    FEW_FILES.store(files as usize, Relaxed);
}

/// Whether a program that this process starts has to be given its limit of open files back. (On Windows no program inherits one.)
pub fn needs_its_limit_back() -> bool {
    #[cfg(unix)]
    return FEW_FILES.load(Relaxed) != 0;
    #[cfg(windows)]
    return false;
}

/// Gives the calling process the limit of open files back that it had before [`crate::allow_many_open_files`]: for a process that is about to become another program, in the place of this one or as
/// one that this one starts. (A file that it has open above the limit stays open.) It takes no lock and no memory, as what runs between `fork` or `vfork` and `exec` has to.
#[cfg(unix)]
pub fn give_the_limit_back() {
    match FEW_FILES.load(Relaxed) {
        0 => {}
        few => set_limit(few as libc::rlim_t),
    }
}

/// Lets this process have `files` files open.
#[cfg(unix)]
pub(crate) fn set_limit(files: libc::rlim_t) {
    // SAFETY: a plain C struct that's filled in, and read.
    unsafe {
        let mut limit: libc::rlimit = core::mem::zeroed();
        if libc::getrlimit(libc::RLIMIT_NOFILE, &mut limit) == 0 {
            limit.rlim_cur = limit.rlim_max.min(files);
            libc::setrlimit(libc::RLIMIT_NOFILE, &limit);
        }
    }
}

/// The program that takes the calling process's place has this process's open `file`, by the same number. For a new process between `fork` and `exec`, and for a signal's handler.
#[cfg(unix)]
pub fn goes_along(file: c_int) {
    mark(file, 0);
}

/// No program that takes the calling process's place has this process's open `file`: none that it starts, either.
#[cfg(unix)]
pub(crate) fn stays(file: c_int) {
    mark(file, libc::FD_CLOEXEC);
}

#[cfg(unix)]
fn mark(file: c_int, how: c_int) {
    // SAFETY: a mark of this process's own file.
    unsafe { libc::fcntl(file, libc::F_SETFD, how) };
}

/// The program that takes the calling process's place has none of the files that this process has open, from the number `from` on, but those that [go along](goes_along) from now on. For a signal's
/// handler, too.
#[cfg(unix)]
pub fn none_goes_along(from: c_int) {
    #[cfg(target_os = "linux")]
    {
        // (Linux before 5.11 doesn't know that word)
        const CLOEXEC: libc::c_uint = 4;
        // SAFETY: marks of this process's own files.
        if unsafe { libc::syscall(libc::SYS_close_range, from, libc::c_uint::MAX, CLOEXEC) } == 0 {
            return;
        }
    }
    (from..65_536).for_each(stays);
}

/// The files that this process has open, by their numbers.
#[cfg(unix)]
pub fn open_files() -> std::io::Result<Vec<c_int>> {
    let all = match cfg!(target_os = "linux") {
        true => "/proc/self/fd",
        false => "/dev/fd",
    };
    let number = |of: std::fs::DirEntry| of.file_name().to_str()?.parse().ok();
    Ok(std::fs::read_dir(all)?
        .flatten()
        .filter_map(number)
        .collect())
}

/// The program that this process runs, to start it once more. (Linux finds it so even where another file has its name by now.)
pub fn this_program() -> std::path::PathBuf {
    match cfg!(target_os = "linux") {
        true => "/proc/self/exe".into(),
        false => std::env::current_exe().unwrap_or_default(),
    }
}

/// Has `command`'s program find the limit of open files that this process was started with. (Where that's another one than this process has, std makes the process by a `fork`, which copies the
/// tables of all of this one's memory: for what's started a few times. `lake` asks `git` before it raises its limit.)
pub fn with_its_limit_back(command: &mut std::process::Command) {
    #[cfg(unix)]
    if needs_its_limit_back() {
        let give_back = || {
            give_the_limit_back();
            Ok(())
        };
        // SAFETY: two system calls and a word that's read: no lock, no memory taken, whatever the other threads of this process did when it was copied.
        unsafe { std::os::unix::process::CommandExt::pre_exec(command, give_back) };
    }
    #[cfg(windows)]
    let _ = command;
}

/// A program to start, and what it finds.
#[cfg(unix)]
pub struct Start<'a> {
    /// Its file; a name without a `/` is looked for along `PATH`, this process's.
    pub file: &'a CStr,
    /// Its arguments, its own name first; the last one is null.
    pub args: &'a [*const c_char],
    /// Its variables, `NAME=VALUE`; the last one is null.
    pub variables: &'a [*const c_char],
    /// What its standard streams are.
    pub streams: [Stream; 3],
    /// Its directory, or this process's.
    pub directory: Option<&'a CStr>,
    /// Whether it leads a session of its own.
    pub leads_a_session: bool,
    /// An open file of this process's that the program has as well, by the same number ([`goes_along`]): never one of the first three, which `streams` says.
    pub keeps: Option<c_int>,
}

/// What a standard stream of a program is.
#[cfg(unix)]
#[derive(Clone, Copy)]
pub enum Stream {
    /// This process's own.
    Same,
    /// `/dev/null`.
    Null,
    /// The file that this process has open under this number.
    Of(c_int),
}

/// macOS can't make a process that has this one's memory and nothing else of it: whoever asks makes a copy of this one (`fork`).
///
/// # Safety
///
/// As on Linux.
#[cfg(target_vendor = "apple")]
pub unsafe fn start(_: &Start) -> std::io::Result<libc::pid_t> {
    Err(std::io::ErrorKind::Unsupported.into())
}

/// Starts `it`, with the limit of open files that this process was started with, and says the new process's number. Nothing of this process's memory is copied, however much that is: the new one
/// has the same memory until it has become the program, and this thread waits for that (`clone` with `CLONE_VM` and `CLONE_VFORK`, as in glibc's `posix_spawn`). In the program no signal is blocked,
/// and each has its default action, but for the real-time ones that this process ignores: what libuv gives a child, by which Lean starts one since v4.37.0. The error is what the new process couldn't
/// do, and then there's none.
///
/// # Safety
///
/// Each of `args` and `variables` but the last is null-terminated text, and the last is null.
#[cfg(target_os = "linux")]
pub unsafe fn start(it: &Start) -> std::io::Result<libc::pid_t> {
    use core::sync::atomic::{AtomicI32, Ordering::SeqCst};
    use std::io::Error;
    /// What the new process gets, and what it says where it doesn't become the program.
    struct Given<'a> {
        it: &'a Start<'a>,
        failed: AtomicI32,
    }
    extern "C" fn child(given: *mut libc::c_void) -> c_int {
        // SAFETY: `start`'s own, whose thread waits. This process has another table of files, other signal handlers, another directory and another limit than the one whose memory it has, so that
        // each of these calls changes what's its own; none takes a lock or memory.
        unsafe {
            let given = &*(given as *const Given);
            let e = become_it(given.it);
            given.failed.store(e, SeqCst);
            // (the new process ends with that: glibc's `clone` asks the system for it, and runs nothing of what a process has for its end)
            127
        }
    }
    // (glibc's own takes as much for its calls, and `execvp` has all the arguments once more on its stack where the file is a script that says no interpreter)
    let room = 256 << 10;
    let mut stack: Vec<u128> = Vec::with_capacity(room / 16 + it.args.len() / 2 + 2);
    // SAFETY: a stack of its own for `child`, which gets a value that outlives it: this thread goes on once the new process has become the program or ended. While it's of this memory no signal
    // reaches it, and none of the handlers of this process.
    unsafe {
        let mut given = Given {
            it,
            failed: AtomicI32::new(0),
        };
        let (mut all, mut own): (libc::sigset_t, libc::sigset_t) = core::mem::zeroed();
        libc::sigfillset(&mut all);
        libc::pthread_sigmask(libc::SIG_SETMASK, &all, &mut own);
        let end = stack.as_mut_ptr().add(stack.capacity() & !1) as *mut libc::c_void;
        let how = libc::CLONE_VM | libc::CLONE_VFORK | libc::SIGCHLD;
        let pid = libc::clone(child, end, how, &raw mut given as *mut libc::c_void);
        let made = Error::last_os_error();
        let failed = given.failed.load(SeqCst);
        if pid > 0 && failed != 0 {
            while libc::waitpid(pid, core::ptr::null_mut(), 0) < 0
                && Error::last_os_error().raw_os_error() == Some(libc::EINTR)
            {}
        }
        libc::pthread_sigmask(libc::SIG_SETMASK, &own, core::ptr::null_mut());
        match (pid, failed) {
            (-1, _) => Err(made),
            (pid, 0) => Ok(pid),
            (_, e) => Err(Error::from_raw_os_error(e)),
        }
    }
}

/// The new process of [`start`] sets itself up and becomes `it`'s program, or says why it can't.
#[cfg(target_os = "linux")]
unsafe fn become_it(it: &Start) -> c_int {
    // SAFETY: calls of the system with this process's own files, signals and directory, and texts that end in a null (`start`'s contract).
    unsafe {
        let e = || *libc::__errno_location();
        // (what this process does when a signal comes was the other's, whose memory it has: from here on nothing of it)
        for signal in 1..=libc::SIGRTMAX() {
            let mut does: libc::sigaction = core::mem::zeroed();
            let is_known = libc::sigaction(signal, core::ptr::null(), &mut does) == 0;
            let is_kept = [libc::SIG_DFL, libc::SIG_IGN].contains(&does.sa_sigaction);
            // (the first 31: libuv's `uv__process_child_init`)
            if is_known && (!is_kept || signal < 32) {
                does = core::mem::zeroed();
                libc::sigaction(signal, &does, core::ptr::null_mut());
            }
        }
        if it.leads_a_session && libc::setsid() < 0 {
            return e();
        }
        for (target, stream) in it.streams.iter().enumerate() {
            let target = target as c_int;
            let of = match *stream {
                Stream::Same => continue,
                Stream::Of(file) => file,
                Stream::Null => {
                    let how = if target == 0 {
                        libc::O_RDONLY
                    } else {
                        libc::O_WRONLY
                    };
                    libc::open(c"/dev/null".as_ptr(), how | libc::O_CLOEXEC)
                }
            };
            // (one that has the number already is the program's as it is only if it isn't marked to be closed)
            let is_there = match of == target {
                true => libc::fcntl(of, libc::F_SETFD, 0) == 0,
                false => of >= 0 && libc::dup2(of, target) == target,
            };
            if !is_there {
                return e();
            }
        }
        if let Some(directory) = it.directory
            && libc::chdir(directory.as_ptr()) != 0
        {
            return e();
        }
        if let Some(file) = it.keeps {
            goes_along(file);
        }
        // (last of all: with the lower limit this process, which has all of the other's files, could open none)
        give_the_limit_back();
        let mut none: libc::sigset_t = core::mem::zeroed();
        libc::sigemptyset(&mut none);
        libc::pthread_sigmask(libc::SIG_SETMASK, &none, core::ptr::null_mut());
        let variables = it.variables.as_ptr();
        match it.file.to_bytes().contains(&b'/') {
            true => libc::execve(it.file.as_ptr(), it.args.as_ptr(), variables),
            false => libc::execvpe(it.file.as_ptr(), it.args.as_ptr(), variables),
        };
        e()
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use std::ffi::CString;
    use std::io::Read as _;
    use std::os::fd::AsRawFd as _;

    /// What a program says that is started with `args`, `variables` and `others`, and the exit code; the error where there's none.
    fn says(
        args: &[&str],
        variables: &[&str],
        others: impl FnOnce(&mut Start),
    ) -> std::io::Result<(i32, String)> {
        let texts = |all: &[&str]| {
            all.iter()
                .map(|t| CString::new(*t).unwrap())
                .collect::<Vec<_>>()
        };
        let list = |all: &[CString]| {
            let mut list: Vec<_> = all.iter().map(|t| t.as_ptr()).collect();
            list.push(core::ptr::null());
            list
        };
        let (args, variables) = (texts(args), texts(variables));
        let (mut out, own) = std::io::pipe().unwrap();
        let mut it = Start {
            file: &args[0],
            args: &list(&args),
            variables: &list(&variables),
            streams: [Stream::Null, Stream::Of(own.as_raw_fd()), Stream::Same],
            directory: None,
            leads_a_session: false,
            keeps: None,
        };
        others(&mut it);
        // SAFETY: both lists as made above.
        let pid = unsafe { start(&it) }?;
        drop(own);
        let (mut said, mut status) = (String::new(), 0);
        out.read_to_string(&mut said).unwrap();
        // SAFETY: this process's own child, which nobody else waits for.
        assert_eq!(unsafe { libc::waitpid(pid, &mut status, 0) }, pid);
        Ok((libc::WEXITSTATUS(status), said))
    }

    /// spec 031 FR149: a program that this process starts finds the limit of open files that this one was started with, after this one has raised its own; its variables, streams, directory and session
    /// are what's asked for; a signal that this process ignores or handles has its default action there, and none is blocked, as with libuv (spec 036 FR3). This process keeps its own signals, limit and
    /// directory. What can't be started is an error, and leaves no process.
    #[test]
    fn a_program_finds_what_this_process_found() {
        // (it asks for children of its process that nobody waits for)
        if !crate::tests::goes_on_alone("start::tests::a_program_finds_what_this_process_found") {
            return;
        }
        // SAFETY: a plain C struct, filled in and read.
        let limit = || unsafe {
            let mut limit: libc::rlimit = core::mem::zeroed();
            assert_eq!(libc::getrlimit(libc::RLIMIT_NOFILE, &mut limit), 0);
            limit
        };
        let mut few = limit();
        few.rlim_cur = few.rlim_max.min(777);
        // SAFETY: as above.
        assert_eq!(unsafe { libc::setrlimit(libc::RLIMIT_NOFILE, &few) }, 0);
        assert!(!needs_its_limit_back());
        crate::allow_many_open_files();
        let many = limit().rlim_cur;
        assert_eq!(many, few.rlim_max.min(65_536));
        assert!(needs_its_limit_back());

        let sh = |script: &str, others: fn(&mut Start)| {
            says(&["/bin/sh", "-c", script], &["A=1"], others).unwrap()
        };
        assert_eq!(
            sh("ulimit -n; exit 3", |_| ()),
            (3, format!("{}\n", few.rlim_cur))
        );
        assert_eq!(limit().rlim_cur, many, "this process keeps its own");
        assert_eq!(
            sh("pwd; echo $A $B; cat", |it| it.directory = Some(c"/")),
            (0, "/\n1\n".into())
        );
        let leads = r#"set -- $(cat /proc/$$/stat); [ "$6" = "$1" ] && echo leader; echo end"#;
        assert_eq!(sh(leads, |_| ()).1, "end\n");
        assert_eq!(sh(leads, |it| it.leads_a_session = true).1, "leader\nend\n");
        // (by a name alone, along this process's `PATH`)
        let by_name = says(&["sh", "-c", "echo there"], &["PATH=/nowhere"], |_| ());
        assert_eq!(by_name.unwrap(), (0, "there\n".into()));

        extern "C" fn handles(_: c_int) {}
        let signals = || sh("grep -E '^Sig(Blk|Ign|Cgt)' /proc/self/status", |_| ()).1;
        let before = signals();
        // SAFETY: two signals that nobody else here uses, one ignored, one with a handler that does nothing; and a mask that's put back.
        unsafe {
            libc::signal(libc::SIGUSR1, libc::SIG_IGN);
            libc::signal(libc::SIGUSR2, handles as *const () as libc::sighandler_t);
        }
        let field = |said: &str, name: &str| {
            let of = said.lines().find_map(|l| l.strip_prefix(name)).unwrap();
            u64::from_str_radix(of.trim(), 16).unwrap()
        };
        let after = signals();
        // (each of the first 31 has its default action there, `SIGPIPE` too, which Rust's own start ignores)
        assert_eq!(field(&after, "SigIgn:") & 0x7fff_ffff, 0, "{after}");
        assert_eq!(
            field(&after, "SigIgn:"),
            field(&before, "SigIgn:"),
            "{after}"
        );
        assert_eq!(
            field(&after, "SigCgt:"),
            field(&before, "SigCgt:"),
            "{after}"
        );
        assert_eq!(field(&after, "SigBlk:"), 0, "{after}");
        // SAFETY: a question about this process's own handler.
        unsafe {
            let mut does: libc::sigaction = core::mem::zeroed();
            assert_eq!(
                libc::sigaction(libc::SIGUSR2, core::ptr::null(), &mut does),
                0
            );
            assert_eq!(
                does.sa_sigaction,
                handles as *const () as libc::sighandler_t
            );
        }

        // (one of this process's own files, by its number, if it's to have it)
        let own = std::fs::File::open("/dev/null").unwrap().as_raw_fd();
        let there = &format!("[ -e /proc/self/fd/{own} ]");
        assert_eq!(sh(there, |_| ()).0, 1);
        let kept = says(&["/bin/sh", "-c", there], &[], |it| it.keeps = Some(own));
        assert_eq!(kept.unwrap().0, 0);

        let missing = says(&["/nowhere/sh"], &[], |_| ()).unwrap_err();
        assert_eq!(missing.raw_os_error(), Some(libc::ENOENT));
        let missing = says(&["/bin/sh"], &[], |it| it.directory = Some(c"/nowhere")).unwrap_err();
        assert_eq!(missing.raw_os_error(), Some(libc::ENOENT));
        // SAFETY: a question about this process's children.
        let left = unsafe { libc::waitpid(-1, core::ptr::null_mut(), libc::WNOHANG) };
        assert_eq!(
            (left, std::io::Error::last_os_error().raw_os_error()),
            (-1, Some(libc::ECHILD))
        );

        // and by std's own
        let mut asked = std::process::Command::new("/bin/sh");
        with_its_limit_back(asked.args(["-c", "ulimit -n"]));
        let said = asked.output().unwrap().stdout;
        assert_eq!(
            String::from_utf8(said).unwrap(),
            format!("{}\n", few.rlim_cur)
        );
    }
}
