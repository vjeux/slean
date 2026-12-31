//! `Std.Internal.UV.System`: process and system information, ported from
//! `src/runtime/uv/system.cpp` (Lean 4, Apache 2.0) over the libuv ports of `sys.rs`. Every entry
//! is safe Rust over `crate::frame` (`#[abi(frame)]`, spec 003 FR19).

use super::sys;
use super::{UV_E2BIG, UV_EINVAL, UV_ENOBUFS, UV_ENOENT};
use crate::abi;
use crate::frame::{Borrowed, Owned};
use slean_base::sync::Mutex;

/// An `IO` result of a string (or of a libuv error).
fn ok_string(r: Result<Vec<u8>, i32>) -> Owned {
    match r {
        Ok(s) => Owned::io_ok(Owned::string(&s)),
        Err(e) => Owned::io_uv_error(e, None),
    }
}

/// An `IO` result of a `UInt64`.
fn ok_u64(v: u64) -> Owned {
    Owned::io_ok(Owned::uint64(v))
}

/// An `IO` result of `()` (or of a libuv error).
fn ok_unit(r: Result<(), i32>) -> Owned {
    match r {
        Ok(()) => Owned::io_unit(),
        Err(e) => Owned::io_uv_error(e, None),
    }
}

/// `Std.Internal.UV.System.getProcessTitle : IO String`
#[abi(frame)]
pub fn lean_uv_get_process_title() -> Owned {
    crate::observe::outside();
    ok_string(title())
}

/// The title of the caller's process. (Lean has place for 511 bytes.)
fn title() -> Result<Vec<u8>, i32> {
    let title = of_the_title(sys::get_process_title)?;
    match title.len() {
        ..512 => Ok(title),
        _ => Err(UV_ENOBUFS),
    }
}

/// `f` on the title of the caller's process. spec 044 FR8: where a session stands for that one it's the session's, whatever program runs it. So on Linux and macOS there is none, as in stock
/// Lean's `lean`, which never tells libuv its arguments.
fn of_the_title<T>(f: impl FnOnce(&Mutex<Option<sys::Title>>) -> T) -> T {
    match crate::session::of_a_process() {
        Some(session) => f(&session.title),
        None => f(&sys::TITLE),
    }
}

/// `Std.Internal.UV.System.setProcessTitle : @& String → IO Unit`
#[abi(frame)]
pub fn lean_uv_set_process_title(title: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    match title.c_str() {
        Some(t) => ok_unit(of_the_title(|title| sys::set_process_title(title, t))),
        None => Owned::io_embedded_nul(title),
    }
}

/// `Std.Internal.UV.System.uptime : IO UInt64`
#[abi(frame)]
pub fn lean_uv_uptime() -> Owned {
    crate::observe::outside();
    match sys::uptime() {
        Ok(u) => ok_u64(u as u64),
        Err(e) => Owned::io_uv_error(e, None),
    }
}

/// `Std.Internal.UV.System.osGetPid : IO UInt64`
#[abi(frame)]
pub fn lean_uv_os_getpid() -> Owned {
    crate::observe::outside();
    ok_u64(u64::from(crate::own_pid::id()))
}

/// `Std.Internal.UV.System.osGetPpid : IO UInt64`
#[abi(frame)]
pub fn lean_uv_os_getppid() -> Owned {
    crate::observe::outside();
    // spec 044 FR49: a run that shares a process is one that process would have started
    let shared = crate::session::shares_process();
    ok_u64(match shared {
        true => u64::from(std::process::id()),
        false => sys::getppid(),
    })
}

/// `Std.Internal.UV.System.cpuInfo : IO (Array CPUInfo)`
#[abi(frame)]
pub fn lean_uv_cpu_info() -> Owned {
    crate::observe::outside();
    let infos = match sys::cpu_info() {
        Ok(i) => i,
        Err(e) => return Owned::io_uv_error(e, None),
    };
    let infos = infos
        .iter()
        .map(|c| {
            // `CPUTimes`: five `UInt64`s
            let times: Vec<u8> = [c.user, c.nice, c.sys, c.idle, c.irq]
                .iter()
                .flat_map(|t| t.to_ne_bytes())
                .collect();
            let times = Owned::ctor(0, Vec::new(), &times);
            // `CPUInfo`: the model, the times and the speed
            Owned::ctor(
                0,
                vec![Owned::string(&c.model), times],
                &c.speed.to_ne_bytes(),
            )
        })
        .collect();
    Owned::io_ok(Owned::array(infos))
}

/// `Std.Internal.UV.System.cwd : IO String`
#[abi(frame)]
pub fn lean_uv_cwd() -> Owned {
    crate::observe::outside();
    ok_string(sys::cwd())
}

/// `Std.Internal.UV.System.chdir : @& String → IO Unit`
#[abi(frame)]
pub fn lean_uv_chdir(path: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    let Some(p) = path.c_str() else {
        return Owned::io_embedded_nul(path);
    };
    match sys::chdir(p) {
        Ok(()) => Owned::io_unit(),
        Err(e) => Owned::io_uv_error(e, Some(&path)),
    }
}

/// `Std.Internal.UV.System.osHomedir : IO String`
#[abi(frame)]
pub fn lean_uv_os_homedir() -> Owned {
    crate::observe::outside();
    ok_string(sys::homedir())
}

/// `Std.Internal.UV.System.osTmpdir : IO String`
#[abi(frame)]
pub fn lean_uv_os_tmpdir() -> Owned {
    crate::observe::outside();
    ok_string(sys::tmpdir())
}

/// `Std.Internal.UV.System.osGetPasswd : IO PasswdInfo`
#[abi(frame)]
pub fn lean_uv_os_get_passwd() -> Owned {
    crate::observe::outside();
    let p = match sys::get_passwd() {
        Ok(p) => p,
        Err(e) => return Owned::io_uv_error(e, None),
    };
    // uv/system.cpp: each id is `none` when libuv reports it unknown (`-1`)
    let opt = |v: u64| {
        if v != u64::MAX {
            Owned::some(Owned::uint64(v))
        } else {
            Owned::none()
        }
    };
    let info = Owned::ctor(
        0,
        vec![
            Owned::string(&p.username),
            opt(p.uid),
            opt(p.gid),
            p.shell
                .map_or_else(Owned::none, |s| Owned::some(Owned::string(&s))),
            Owned::some(Owned::string(&p.homedir)),
        ],
        &[],
    );
    Owned::io_ok(info)
}

/// The group `gid` as `osGetGroup` returns it.
#[cfg(not(windows))]
fn get_group(gid: sys::Gid) -> Owned {
    let g = match sys::get_group(gid) {
        Ok(g) => g,
        Err(e) if e == UV_ENOENT => return Owned::io_ok(Owned::none()),
        Err(e) => return Owned::io_uv_error(e, None),
    };
    let members = Owned::array(g.members.iter().map(|m| Owned::string(m)).collect());
    let info = Owned::ctor(
        0,
        vec![Owned::string(&g.name), members],
        &g.gid.to_ne_bytes(),
    );
    Owned::io_ok(Owned::some(info))
}

/// `Std.Internal.UV.System.osGetGroup : Nat → IO (Option GroupInfo)` (`lean_uv_os_get_group`, Lean
/// v4.37's uv/system.cpp): an id past a group id's range is an error, checked before converting
/// (which would wrap it around to another group).
pub fn get_group_of_nat(gid: Borrowed<'_>) -> Owned {
    // uv/system.cpp: no group lookup on Windows, whatever the id
    #[cfg(windows)]
    {
        let _ = gid;
        Owned::io_unsupported_operation(libc::ENOTSUP, "group lookup is not supported on Windows")
    }
    #[cfg(not(windows))]
    match gid.small_nat() {
        Some(g) if g <= sys::Gid::MAX as usize => get_group(g as sys::Gid),
        _ => Owned::io_invalid_argument("group id out of range"),
    }
}

/// `Std.Internal.UV.System.osGetGroup : Nat → IO (Option GroupInfo)` (v4.37): [`get_group_of_nat`].
#[abi(frame)]
pub fn lean_uv_os_get_group(gid: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    get_group_of_nat(gid)
}

/// `Std.Internal.UV.System.osEnviron : IO (Array (String × String))`
#[abi(frame)]
pub fn lean_uv_os_environ() -> Owned {
    crate::observe::outside();
    let pairs = session_environ(sys::environ_items())
        .into_iter()
        .map(|(k, v)| Owned::ctor(0, vec![Owned::string(&k), Owned::string(&v)], &[]))
        .collect();
    Owned::io_ok(Owned::array(pairs))
}

/// spec 044 FR8: the process's variables `items` as the bound session sees them: its overrides
/// set (in place, or added) and unset (removed), as `osGetenv` reads them.
fn session_environ(mut items: Vec<(Vec<u8>, Vec<u8>)>) -> Vec<(Vec<u8>, Vec<u8>)> {
    for (k, v) in crate::session::current_env_overrides() {
        let its = crate::io::os_str(k.as_bytes());
        items.retain(|(ik, _)| !slean_os::is_one_variable(&crate::io::os_str(ik), &its));
        if let Some(v) = v {
            items.push((k.into_bytes(), v.into_bytes()));
        }
    }
    items
}

/// The variables that the bound session's `osSetenv` and `osUnsetenv` have changed on Windows, each as it was before. Lean's `IO.getEnv`
/// asks the C library, which has a list of its own there from when the program began, and libuv changes the system's alone.
#[cfg(windows)]
static AS_BEGUN: crate::session::SessionLocal<
    slean_base::sync::Mutex<Vec<(std::ffi::OsString, Option<std::ffi::OsString>)>>,
> = crate::session::SessionLocal::new();

/// Remembers, before it's changed, what the variable `name` is.
#[cfg(windows)]
fn keep_as_begun(name: &core::ffi::CStr) {
    let name = crate::io::os_str(name.to_bytes()).into_owned();
    let now = slean_base::env::any(&name);
    AS_BEGUN.with(|had| {
        let mut had = had.lock().unwrap_or_else(|e| e.into_inner());
        if !had.iter().any(|(n, _)| slean_os::is_one_variable(n, &name)) {
            had.push((name, now));
        }
    });
}
#[cfg(not(windows))]
fn keep_as_begun(_name: &core::ffi::CStr) {}

/// What the program began with as the variable `name`, if it has changed that since.
#[cfg(windows)]
pub(crate) fn as_begun(name: &std::ffi::OsStr) -> Option<Option<std::ffi::OsString>> {
    AS_BEGUN.with(|had| {
        let had = had.lock().unwrap_or_else(|e| e.into_inner());
        let its = had.iter().find(|(n, _)| slean_os::is_one_variable(n, name));
        its.map(|(_, was)| was.clone())
    })
}

/// `Std.Internal.UV.System.osGetenv : @& String → IO (Option String)`
#[abi(frame)]
pub fn lean_uv_os_getenv(name: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    let Some(n) = name.c_str() else {
        return Owned::io_ok(Owned::none());
    };
    // uv/system.cpp: a name that cannot be a variable's has none
    if !crate::io::is_env_var_name(n) {
        return Owned::io_ok(Owned::none());
    }
    match sys::getenv(n) {
        Ok(v) => Owned::io_ok(Owned::some(Owned::string(&v))),
        Err(e) if e == UV_ENOENT => Owned::io_ok(Owned::none()),
        Err(e) => Owned::io_uv_error(e, None),
    }
}

/// Whether the system has variables called `name`, the bound session's own among them: none is without a letter or has a `=` in it, but for the first letter
/// on Windows, which keeps each drive's directory by such a name (`=C:`).
fn names_a_variable(name: &core::ffi::CStr) -> bool {
    let name = name.to_bytes();
    let from = usize::from(cfg!(windows));
    !name.is_empty() && !name[from..].contains(&b'=')
}

/// `Std.Internal.UV.System.osSetenv : @& String → @& String → IO Unit`
#[abi(frame)]
pub fn lean_uv_os_setenv(name: Borrowed<'_>, value: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    let Some(n) = name.c_str() else {
        return Owned::io_embedded_nul(name);
    };
    let Some(v) = value.c_str() else {
        return Owned::io_embedded_nul(value);
    };
    if !names_a_variable(n) {
        return Owned::io_uv_error(UV_EINVAL, None);
    }
    keep_as_begun(n);
    if let (Ok(ns), Ok(vs)) = (n.to_str(), v.to_str())
        && crate::session::set_current_env(ns.to_owned(), Some(vs.to_owned()))
    {
        return Owned::io_unit();
    }
    ok_unit(sys::setenv(n, v))
}

/// `Std.Internal.UV.System.osUnsetenv : @& String → IO Unit`
#[abi(frame)]
pub fn lean_uv_os_unsetenv(name: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    match name.c_str() {
        Some(n) if !names_a_variable(n) => Owned::io_uv_error(UV_EINVAL, None),
        Some(n) => {
            keep_as_begun(n);
            if let Ok(ns) = n.to_str()
                && crate::session::set_current_env(ns.to_owned(), None)
            {
                return Owned::io_unit();
            }
            ok_unit(sys::unsetenv(n))
        }
        None => Owned::io_embedded_nul(name),
    }
}

/// `Std.Internal.UV.System.osGetHostname : IO String`
#[abi(frame)]
pub fn lean_uv_os_gethostname() -> Owned {
    crate::observe::outside();
    ok_string(sys::gethostname())
}

/// uv/system.cpp: a process id past `pid_t`'s range is refused (not truncated to another
/// process's).
fn pid_range_error(pid: u64) -> Option<Owned> {
    (pid > sys::Pid::MAX as u64).then(|| Owned::io_invalid_argument("process id out of range"))
}

/// `Std.Internal.UV.System.osGetPriority : UInt64 → IO Int64`
#[abi(frame)]
pub fn lean_uv_os_getpriority(pid: u64) -> Owned {
    crate::observe::outside();
    if let Some(e) = pid_range_error(pid) {
        return e;
    }
    match priority_of(pid) {
        Ok(p) => ok_u64(p as i64 as u64),
        Err(e) => Owned::io_uv_error(e, None),
    }
}

/// `Std.Internal.UV.System.osSetPriority : UInt64 → Int64 → IO Unit`
#[abi(frame)]
pub fn lean_uv_os_setpriority(pid: u64, priority: i64) -> Owned {
    crate::observe::outside();
    if let Some(e) = pid_range_error(pid) {
        return e;
    }
    let Ok(priority) = i32::try_from(priority) else {
        return Owned::io_invalid_argument("priority out of range");
    };
    if let Some(e) = crate::io::refused() {
        return e;
    }
    ok_unit(set_priority_of(pid, priority))
}

/// spec 044 FR8: what has a priority, of what a run has itself that shares its process with others.
enum Own {
    /// The process that stands for its own ([`crate::own_pid`]).
    Process,
    /// The calling thread, of this id.
    Thread(u64),
}

/// What `pid` names of the run's own, if it's one that shares its process: its process, by the id that it was told, and with 0 the calling thread on Linux, where a priority is a
/// thread's (and a process's its main thread's), elsewhere its process, too.
fn own(pid: u64) -> Option<Own> {
    if !crate::session::shares_process() {
        return None;
    }
    match pid {
        0 if cfg!(target_os = "linux") => Some(Own::Thread(crate::io::thread_id())),
        0 => Some(Own::Process),
        _ => (crate::own_pid::told().map(u64::from) == Some(pid)).then_some(Own::Process),
    }
}

/// The priority of the process `pid`.
fn priority_of(pid: u64) -> Result<i32, i32> {
    match own(pid) {
        // (before the run has asked for its process there's none, and it would have the priority of the one that they share, which would have started it)
        Some(Own::Process) => sys::getpriority(crate::own_pid::told().unwrap_or(0) as i32),
        Some(Own::Thread(id)) if let Some(p) = crate::session::priority(id) => Ok(p),
        _ => sys::getpriority(pid as i32),
    }
}

/// Gives the process `pid` the priority `priority`.
fn set_priority_of(pid: u64, priority: i32) -> Result<(), i32> {
    let id = match own(pid) {
        Some(Own::Process) => {
            return match crate::own_pid::id() {
                // (the run is over: it has left for a process of its own, or could be given none)
                0 => Err(UV_EINVAL),
                id => sys::setpriority(id as i32, priority),
            };
        }
        Some(Own::Thread(id)) => id,
        None => {
            crate::runs::effect();
            return sys::setpriority(pid as i32, priority);
        }
    };
    // The system is asked on a thread that ends here, and the session keeps the answer: this one does others' work later, and couldn't take the number back.
    let own = crate::session::priority(id);
    slean_base::thread::spawn(move || {
        if let Some(p) = own {
            sys::setpriority(0, p)?;
        }
        sys::setpriority(0, priority)
    })
    .join()
    .unwrap_or(Err(UV_EINVAL))?;
    crate::session::set_priority(id, priority);
    Ok(())
}

/// `Std.Internal.UV.System.osUname : IO UnameInfo`
#[abi(frame)]
pub fn lean_uv_os_uname() -> Owned {
    crate::observe::outside();
    let u = match sys::uname() {
        Ok(u) => u,
        Err(e) => return Owned::io_uv_error(e, None),
    };
    let fields = [&u.sysname, &u.release, &u.version, &u.machine]
        .into_iter()
        .map(|s| Owned::string(s))
        .collect();
    Owned::io_ok(Owned::ctor(0, fields, &[]))
}

/// `Std.Internal.UV.System.hrtime : IO UInt64`
#[abi(frame)]
pub fn lean_uv_hrtime() -> Owned {
    crate::observe::outside();
    ok_u64(sys::hrtime())
}

/// `Std.Internal.UV.System.random : UInt64 → IO (IO.Promise (Except IO.Error ByteArray))`: the
/// bytes are produced right away (libuv produces them on its thread pool).
#[abi(frame)]
pub fn lean_uv_random(size: u64) -> Owned {
    crate::observe::outside();
    // libuv rejects larger requests with `UV_E2BIG`
    if size > 0x7FFF_FFFF {
        return Owned::io_uv_error(UV_E2BIG, None);
    }
    let mut buf = vec![0u8; size as usize];
    let res = match sys::random(&mut buf) {
        // `Except.ok`
        Ok(()) => Owned::ctor(1, vec![Owned::byte_array(&buf)], &[]),
        // `Except.error`
        Err(e) => Owned::ctor(0, vec![Owned::uv_error(e, None)], &[]),
    };
    Owned::io_ok(Owned::resolved_promise(res))
}

/// `Std.Internal.UV.System.getrusage : IO RUsage`
#[abi(frame)]
pub fn lean_uv_getrusage() -> Owned {
    crate::observe::outside();
    let fields = match sys::getrusage() {
        Ok(u) => u,
        Err(e) => return Owned::io_uv_error(e, None),
    };
    // sixteen `UInt64`s
    let scalars: Vec<u8> = fields.iter().flat_map(|v| v.to_ne_bytes()).collect();
    Owned::io_ok(Owned::ctor(0, Vec::new(), &scalars))
}

/// `Std.Internal.UV.System.exePath : IO String`
#[abi(frame)]
pub fn lean_uv_exepath() -> Owned {
    let seen = crate::observe::outside();
    let path = sys::exepath();
    if let Ok(path) = &path {
        seen.is(|| slean_base::observe::Event::AppPath { path: Some(path) });
    }
    ok_string(path)
}

/// `Std.Internal.UV.System.freeMemory : IO UInt64`
#[abi(frame)]
pub fn lean_uv_get_free_memory() -> Owned {
    crate::observe::outside();
    ok_u64(slean_base::mem::as_libuv::free())
}

/// `Std.Internal.UV.System.totalMemory : IO UInt64`
#[abi(frame)]
pub fn lean_uv_get_total_memory() -> Owned {
    crate::observe::outside();
    ok_u64(slean_base::mem::as_libuv::total())
}

/// `Std.Internal.UV.System.constrainedMemory : IO UInt64`
#[abi(frame)]
pub fn lean_uv_get_constrained_memory() -> Owned {
    crate::observe::outside();
    ok_u64(slean_base::mem::as_libuv::constrained())
}

/// `Std.Internal.UV.System.availableMemory : IO UInt64`
#[abi(frame)]
pub fn lean_uv_get_available_memory() -> Owned {
    crate::observe::outside();
    ok_u64(slean_base::mem::as_libuv::available())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 044 FR8: a session's title isn't this process's, and another session's isn't either: on Linux and macOS there's none, as in stock Lean's `lean`, and on Windows it's the
    /// program's path until the session sets one.
    #[test]
    fn a_session_s_title_is_its_own() {
        let new = crate::session::Session::new;
        let own = title();
        let sets = || of_the_title(|title| sys::set_process_title(title, c"mine"));
        let set = || (title(), sets(), title());
        let (before, was_set, after) = new().run(set).unwrap();
        match (cfg!(unix), &was_set) {
            (true, _) => assert_eq!([before, after], [Err(UV_ENOBUFS), Err(UV_ENOBUFS)]),
            // (without a console, as wine has none for a program of a shell's, nobody can set it)
            (false, Err(_)) => assert_eq!([before, after], [sys::exepath(), sys::exepath()]),
            (false, Ok(())) => assert_eq!([before, after], [sys::exepath(), Ok(b"mine".into())]),
        }
        let other = new().run(title).unwrap();
        assert_ne!(other, Ok(b"mine".to_vec()));
        assert_eq!(title(), own);
    }

    /// spec 044 FR8: `osHomedir` and `osTmpdir` read the bound session's environment, what it unset
    /// included, as `osGetenv` does (they once read the process's).
    #[test]
    fn a_session_s_directories_are_those_it_set() {
        let s = crate::session::Session::new();
        s.set_env([("TMPDIR".to_string(), "/of the session/".to_string())]);
        s.set_env([("TMP".to_string(), "/tmp of the session".to_string())]);
        #[cfg(unix)]
        {
            s.set_env([("HOME".to_string(), "/home of the session".to_string())]);
            let ask = || (sys::homedir().unwrap(), sys::tmpdir().unwrap());
            let (home, tmp) = s.run(ask).unwrap();
            assert_eq!(home, b"/home of the session");
            assert_eq!(tmp, b"/of the session");
            s.unset_env("TMPDIR");
            assert_eq!(s.run(ask).unwrap().1, b"/tmp of the session");
        }
        let get = |k: &core::ffi::CStr| s.run(|| sys::getenv(k)).unwrap();
        assert_eq!(get(c"TMP"), Ok(b"/tmp of the session".to_vec()));
    }

    /// spec 044 FR8: `osEnviron` lists the bound session's environment: its overrides set in
    /// place of the process's values, its unset variables left out; the process's without a
    /// session.
    #[test]
    fn a_session_s_environment_lists_its_overrides() {
        let s = crate::session::Session::new();
        s.set_env([("FR8_ENVIRON_A".to_string(), "session".to_string())]);
        s.unset_env("FR8_ENVIRON_B");
        let process = vec![
            (b"FR8_ENVIRON_A".to_vec(), b"process".to_vec()),
            (b"FR8_ENVIRON_B".to_vec(), b"b".to_vec()),
            (b"FR8_ENVIRON_C".to_vec(), b"c".to_vec()),
        ];
        let seen = s.run(|| session_environ(process.clone())).unwrap();
        assert_eq!(
            seen,
            vec![
                (b"FR8_ENVIRON_C".to_vec(), b"c".to_vec()),
                (b"FR8_ENVIRON_A".to_vec(), b"session".to_vec()),
            ]
        );
        assert_eq!(
            session_environ(process.clone()),
            process,
            "no session bound"
        );
    }
}
