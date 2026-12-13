//! The libuv system-information functions that Lean's bindings use, ported to Rust from libuv
//! 1.48.0 (`src/unix/core.c`, `linux.c`, `proctitle.c`, `procfs-exepath.c`,
//! `random-getrandom.c`; MIT license, see `LICENSE-libuv`). Results and error codes follow libuv's.

use super::{UV_E2BIG, UV_EINVAL, UV_ENOENT, uv_errno};
use core::ffi::{CStr, c_char, c_int};
use std::sync::Mutex;

/// # Safety
/// `p` is null or a NUL-terminated string.
unsafe fn cstr_bytes(p: *const c_char) -> Vec<u8> {
    if p.is_null() {
        Vec::new()
    } else {
        unsafe { CStr::from_ptr(p) }.to_bytes().to_vec()
    }
}

/// The bytes of a C string buffer up to its first NUL (all of it without one).
fn bytes_until_nul(s: &[c_char]) -> Vec<u8> {
    s.iter()
        .take_while(|&&c| c != 0)
        .map(|&c| c as u8)
        .collect()
}

/// `uv__slurp`: up to `len - 1` bytes of a file.
#[cfg(target_os = "linux")]
fn slurp(path: &CStr, len: usize) -> Result<Vec<u8>, c_int> {
    // SAFETY: `path` is NUL-terminated, `buf` has `len - 1` writable bytes, and `fd` is closed
    // once.
    unsafe {
        let fd = libc::open(path.as_ptr(), libc::O_RDONLY | libc::O_CLOEXEC);
        if fd < 0 {
            return Err(uv_errno());
        }
        let mut buf = vec![0u8; len - 1];
        let n = loop {
            let n = libc::read(fd, buf.as_mut_ptr() as *mut libc::c_void, len - 1);
            if !(n == -1 && crate::io::errno() == libc::EINTR) {
                break n;
            }
        };
        let e = uv_errno();
        libc::close(fd);
        if n < 0 {
            return Err(e);
        }
        buf.truncate(n as usize);
        Ok(buf)
    }
}

/// `uv_cwd`: without a trailing slash (except for `/`).
pub fn cwd() -> Result<Vec<u8>, c_int> {
    let mut buf = vec![0u8; libc::PATH_MAX as usize + 1];
    // SAFETY: `buf` holds `buf.len()` writable bytes, which `getcwd` NUL-terminates on success.
    unsafe {
        if libc::getcwd(buf.as_mut_ptr() as *mut c_char, buf.len()).is_null() {
            return Err(uv_errno());
        }
    }
    let n = buf.iter().position(|&c| c == 0).unwrap_or(buf.len());
    let mut s = buf[..n].to_vec();
    if s.len() > 1 && s.last() == Some(&b'/') {
        s.pop();
    }
    Ok(s)
}

pub fn chdir(dir: &CStr) -> Result<(), c_int> {
    // SAFETY: `dir` is NUL-terminated.
    if unsafe { libc::chdir(dir.as_ptr()) } != 0 {
        Err(uv_errno())
    } else {
        Ok(())
    }
}

/// `uv_os_getenv`
pub fn getenv(name: &CStr) -> Result<Vec<u8>, c_int> {
    // SAFETY: `name` is NUL-terminated, and `getenv`'s result is null or a NUL-terminated string,
    // copied at once. Like libuv's, the environment functions here take no lock against a
    // concurrent `setenv` (Lean's `IO.getEnv` / `IO.setEnv` have the same contract).
    unsafe {
        let v = libc::getenv(name.as_ptr());
        if v.is_null() {
            Err(UV_ENOENT)
        } else {
            Ok(cstr_bytes(v))
        }
    }
}

pub fn setenv(name: &CStr, value: &CStr) -> Result<(), c_int> {
    // SAFETY: `name` and `value` are NUL-terminated (on concurrency, see `getenv`).
    if unsafe { libc::setenv(name.as_ptr(), value.as_ptr(), 1) } != 0 {
        Err(uv_errno())
    } else {
        Ok(())
    }
}

pub fn unsetenv(name: &CStr) -> Result<(), c_int> {
    // SAFETY: `name` is NUL-terminated (on concurrency, see `getenv`).
    if unsafe { libc::unsetenv(name.as_ptr()) } != 0 {
        Err(uv_errno())
    } else {
        Ok(())
    }
}

unsafe extern "C" {
    static environ: *const *const c_char;
}

/// `uv_os_environ`: `NAME=value` entries, skipping those without `=`.
pub fn environ_items() -> Vec<(Vec<u8>, Vec<u8>)> {
    let mut out = Vec::new();
    // SAFETY: `environ` is a null-terminated array of NUL-terminated strings, read without change
    // (on concurrency, see `getenv`).
    unsafe {
        let mut p = environ;
        while !p.is_null() && !(*p).is_null() {
            let e = cstr_bytes(*p);
            if let Some(i) = e.iter().position(|&c| c == b'=') {
                out.push((e[..i].to_vec(), e[i + 1..].to_vec()));
            }
            p = p.add(1);
        }
    }
    out
}

pub struct Passwd {
    pub username: Vec<u8>,
    pub uid: u64,
    pub gid: u64,
    pub shell: Vec<u8>,
    pub homedir: Vec<u8>,
}

/// `uv__getpwuid_r`
fn getpwuid(uid: libc::uid_t) -> Result<Passwd, c_int> {
    let mut bufsize = 2000;
    loop {
        let mut buf = vec![0 as c_char; bufsize];
        let mut pw: libc::passwd = crate::os::zeroed();
        let mut result: *mut libc::passwd = core::ptr::null_mut();
        // SAFETY: `pw`, `buf` (`bufsize` bytes) and `result` are writable for the call; on success
        // the entry's strings are NUL-terminated in `buf`, copied while it lives.
        unsafe {
            let r = loop {
                let r = libc::getpwuid_r(uid, &mut pw, buf.as_mut_ptr(), bufsize, &mut result);
                if r != libc::EINTR {
                    break r;
                }
            };
            if r == libc::ERANGE {
                bufsize *= 2;
                continue;
            }
            if r != 0 {
                return Err(-r);
            }
            if result.is_null() {
                return Err(UV_ENOENT);
            }
            return Ok(Passwd {
                username: cstr_bytes(pw.pw_name),
                uid: pw.pw_uid as u64,
                gid: pw.pw_gid as u64,
                shell: cstr_bytes(pw.pw_shell),
                homedir: cstr_bytes(pw.pw_dir),
            });
        }
    }
}

/// `uv_os_get_passwd`: the effective user.
pub fn get_passwd() -> Result<Passwd, c_int> {
    // SAFETY: `geteuid` has no preconditions.
    getpwuid(unsafe { libc::geteuid() })
}

pub struct Group {
    pub name: Vec<u8>,
    pub gid: u64,
    pub members: Vec<Vec<u8>>,
}

/// `uv_os_get_group`
pub fn get_group(gid: libc::gid_t) -> Result<Group, c_int> {
    let mut bufsize = 2000;
    loop {
        let mut buf = vec![0 as c_char; bufsize];
        let mut gr: libc::group = crate::os::zeroed();
        let mut result: *mut libc::group = core::ptr::null_mut();
        // SAFETY: `gr`, `buf` (`bufsize` bytes) and `result` are writable for the call; on success
        // the entry's name and its null-terminated member array are NUL-terminated strings in
        // `buf`, copied while it lives.
        unsafe {
            let r = loop {
                let r = libc::getgrgid_r(gid, &mut gr, buf.as_mut_ptr(), bufsize, &mut result);
                if r != libc::EINTR {
                    break r;
                }
            };
            if r == libc::ERANGE {
                bufsize *= 2;
                continue;
            }
            if r != 0 {
                return Err(-r);
            }
            if result.is_null() {
                return Err(UV_ENOENT);
            }
            let mut members = Vec::new();
            let mut m = gr.gr_mem;
            while !(*m).is_null() {
                members.push(cstr_bytes(*m));
                m = m.add(1);
            }
            return Ok(Group {
                name: cstr_bytes(gr.gr_name),
                gid: gr.gr_gid as u64,
                members,
            });
        }
    }
}

/// `uv_os_homedir`: `$HOME`, else the user database.
pub fn homedir() -> Result<Vec<u8>, c_int> {
    match getenv(c"HOME") {
        Err(e) if e == UV_ENOENT => get_passwd().map(|p| p.homedir),
        r => r,
    }
}

/// `uv_os_tmpdir`: `$TMPDIR`, `$TMP`, `$TEMP`, `$TEMPDIR`, else `/tmp`, without a trailing slash.
pub fn tmpdir() -> Vec<u8> {
    let mut v = [c"TMPDIR", c"TMP", c"TEMP", c"TEMPDIR"]
        .iter()
        .find_map(|n| getenv(n).ok())
        .unwrap_or_else(|| b"/tmp".to_vec());
    if v.len() > 1 && v.last() == Some(&b'/') {
        v.pop();
    }
    v
}

/// `uv_os_gethostname`
pub fn gethostname() -> Result<Vec<u8>, c_int> {
    // UV_MAXHOSTNAMESIZE: `HOST_NAME_MAX + 1` on Linux, `MAXHOSTNAMELEN + 1` on Darwin
    #[cfg(target_os = "linux")]
    const SIZE: usize = libc::HOST_NAME_MAX as usize + 1;
    #[cfg(target_os = "macos")]
    const SIZE: usize = 256 + 1;
    let mut buf = [0 as c_char; SIZE];
    // SAFETY: `buf` holds `buf.len()` writable bytes.
    if unsafe { libc::gethostname(buf.as_mut_ptr(), buf.len()) } != 0 {
        return Err(uv_errno());
    }
    let n = buf.len();
    buf[n - 1] = 0;
    Ok(bytes_until_nul(&buf))
}

/// `uv_os_getpriority`
pub fn getpriority(pid: i32) -> Result<i32, c_int> {
    // SAFETY: `errno` is this thread's; `getpriority` takes no pointers.
    unsafe {
        *crate::os::errno_location() = 0;
        let r = libc::getpriority(libc::PRIO_PROCESS, pid as libc::id_t);
        if r == -1 && crate::io::errno() != 0 {
            return Err(uv_errno());
        }
        Ok(r)
    }
}

/// `uv_os_setpriority`: between `UV_PRIORITY_HIGHEST` (-20) and `UV_PRIORITY_LOW` (19).
pub fn setpriority(pid: i32, priority: i32) -> Result<(), c_int> {
    if !(-20..=19).contains(&priority) {
        return Err(UV_EINVAL);
    }
    // SAFETY: `setpriority` takes no pointers.
    if unsafe { libc::setpriority(libc::PRIO_PROCESS, pid as libc::id_t, priority) } != 0 {
        return Err(uv_errno());
    }
    Ok(())
}

pub struct Uname {
    pub sysname: Vec<u8>,
    pub release: Vec<u8>,
    pub version: Vec<u8>,
    pub machine: Vec<u8>,
}

/// `uv_os_uname`: fields longer than libuv's 256-byte buffers fail with `UV_E2BIG`.
pub fn uname() -> Result<Uname, c_int> {
    let mut u: libc::utsname = crate::os::zeroed();
    // SAFETY: `u` is writable.
    if unsafe { libc::uname(&mut u) } == -1 {
        return Err(uv_errno());
    }
    let f = |s: &[c_char]| -> Result<Vec<u8>, c_int> {
        let b = bytes_until_nul(s);
        if b.len() >= 256 { Err(UV_E2BIG) } else { Ok(b) }
    };
    Ok(Uname {
        sysname: f(&u.sysname)?,
        release: f(&u.release)?,
        version: f(&u.version)?,
        machine: f(&u.machine)?,
    })
}

/// `uv_hrtime`: `CLOCK_MONOTONIC` in nanoseconds.
pub fn hrtime() -> u64 {
    let mut t = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: `t` is writable.
    if unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut t) } != 0 {
        std::process::abort();
    }
    t.tv_sec as u64 * 1_000_000_000 + t.tv_nsec as u64
}

/// `uv_uptime`: on Linux `/proc/uptime`, else `CLOCK_BOOTTIME`; on Darwin `CLOCK_MONOTONIC`,
/// which counts from boot, sleep included (libuv reads `kern.boottime`, the same span).
pub fn uptime() -> Result<f64, c_int> {
    #[cfg(target_os = "linux")]
    if let Ok(b) = slurp(c"/proc/uptime", 128) {
        let s = String::from_utf8_lossy(&b);
        if let Some(v) = s
            .split_whitespace()
            .next()
            .and_then(|t| t.parse::<f64>().ok())
        {
            return Ok(v);
        }
    }
    #[cfg(target_os = "linux")]
    let clock = libc::CLOCK_BOOTTIME;
    #[cfg(target_os = "macos")]
    let clock = libc::CLOCK_MONOTONIC;
    let mut t = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: `t` is writable.
    if unsafe { libc::clock_gettime(clock, &mut t) } != 0 {
        return Err(uv_errno());
    }
    Ok(t.tv_sec as f64)
}

/// `uv_getrusage`
pub fn getrusage() -> Result<libc::rusage, c_int> {
    let mut u: libc::rusage = crate::os::zeroed();
    // SAFETY: `u` is writable.
    if unsafe { libc::getrusage(libc::RUSAGE_SELF, &mut u) } != 0 {
        return Err(uv_errno());
    }
    Ok(u)
}

/// `uv_exepath` with a `PATH_MAX` buffer: `/proc/self/exe` on Linux; on Darwin
/// `_NSGetExecutablePath` resolved to its real path, as libuv's (through `std::env::current_exe`).
pub fn exepath() -> Result<Vec<u8>, c_int> {
    #[cfg(target_os = "macos")]
    {
        use std::os::unix::ffi::OsStringExt as _;
        let p = std::env::current_exe().map_err(|e| -e.raw_os_error().unwrap_or(libc::EIO))?;
        let mut b = p.into_os_string().into_vec();
        b.truncate(libc::PATH_MAX as usize - 1);
        Ok(b)
    }
    #[cfg(target_os = "linux")]
    {
        let mut buf = vec![0u8; libc::PATH_MAX as usize];
        // SAFETY: the path is NUL-terminated and `buf` has `buf.len() - 1` writable bytes.
        let n = unsafe {
            libc::readlink(
                c"/proc/self/exe".as_ptr(),
                buf.as_mut_ptr() as *mut c_char,
                buf.len() - 1,
            )
        };
        if n == -1 {
            return Err(uv_errno());
        }
        buf.truncate(n as usize);
        Ok(buf)
    }
}

pub struct CpuInfo {
    pub model: Vec<u8>,
    pub speed: u64,
    pub user: u64,
    pub nice: u64,
    pub sys: u64,
    pub idle: u64,
    pub irq: u64,
}

/// `uv_cpu_info` (x86 flavor): times from `/proc/stat`, models from `/proc/cpuinfo` (with libuv's
/// model table, in which every CPU gets the first model name seen), speeds from cpufreq.
#[cfg(target_os = "linux")]
pub fn cpu_info() -> Result<Vec<CpuInfo>, c_int> {
    const MAX: usize = 8192;
    #[derive(Clone, Default)]
    struct Cpu {
        freq: u64,
        user: u64,
        nice: u64,
        sys: u64,
        idle: u64,
        irq: u64,
        model: usize,
    }
    let stat = std::fs::read("/proc/stat").map_err(|e| -e.raw_os_error().unwrap_or(libc::EIO))?;
    let mut cpus: Vec<Option<Cpu>> = vec![None; MAX];
    let mut maxcpu = 0;
    for line in stat.split(|&c| c == b'\n').skip(1) {
        let line = String::from_utf8_lossy(line);
        let Some(rest) = line.strip_prefix("cpu") else {
            break;
        };
        let mut it = rest.split_whitespace();
        let Some(cpu) = it.next().and_then(|t| t.parse::<usize>().ok()) else {
            break;
        };
        let v: Vec<u64> = it.take(6).filter_map(|t| t.parse().ok()).collect();
        if v.len() != 6 {
            break;
        }
        if cpu >= MAX {
            continue;
        }
        cpus[cpu] = Some(Cpu {
            user: v[0],
            nice: v[1],
            sys: v[2],
            idle: v[3],
            irq: v[5],
            ..Default::default()
        });
        maxcpu = maxcpu.max(cpu + 1);
    }
    let mut models: Vec<Vec<u8>> = vec![Vec::new(); 8];
    models[0] = b"unknown".to_vec();
    if let Ok(info) = std::fs::read("/proc/cpuinfo") {
        const MARKER: &[u8] = b"model name\t: ";
        let mut cur: Option<usize> = None;
        for line in info.split(|&c| c == b'\n') {
            if let Some(n) = line.strip_prefix(b"processor\t: ") {
                cur = String::from_utf8_lossy(n).trim().parse().ok();
            } else if let (Some(cpu), Some(p)) = (cur, line.strip_prefix(MARKER)) {
                // libuv's table lookup: a model starting like an entry matches it, and the empty
                // second entry matches anything (then the pointer has moved on to the third)
                let mut k = 0;
                let mut found = false;
                while !found && k < 8 {
                    found = p.starts_with(&models[k]);
                    k += 1;
                }
                if found && k < 8 {
                    if models[k].is_empty() {
                        models[k] = p.iter().copied().take(63).collect();
                    }
                    if cpu < maxcpu {
                        if let Some(c) = cpus[cpu].as_mut() {
                            c.model = k;
                        }
                    }
                }
                cur = None;
            } else if line.is_empty() {
                cur = None;
            }
        }
    }
    let mut out = Vec::new();
    for (i, c) in cpus.iter_mut().enumerate().take(maxcpu) {
        let Some(c) = c else { continue };
        let path = format!("/sys/devices/system/cpu/cpu{i}/cpufreq/scaling_cur_freq");
        if let Ok(s) = std::fs::read_to_string(&path) {
            c.freq = s.trim().parse().unwrap_or(0);
        }
        out.push(CpuInfo {
            model: models[c.model].clone(),
            speed: c.freq / 1000,
            user: 10 * c.user,
            nice: 10 * c.nice,
            sys: 10 * c.sys,
            idle: 10 * c.idle,
            irq: 10 * c.irq,
        });
    }
    Ok(out)
}

/// `uv__read_proc_meminfo`: a `/proc/meminfo` field in bytes, 0 if unavailable.
#[cfg(target_os = "linux")]
fn read_proc_meminfo(what: &str) -> u64 {
    let Ok(b) = slurp(c"/proc/meminfo", 4096) else {
        return 0;
    };
    let s = String::from_utf8_lossy(&b);
    let Some(i) = s.find(what) else { return 0 };
    let rest = s[i + what.len()..].trim_start();
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse::<u64>().unwrap_or(0) * 1024
}

#[cfg(target_os = "linux")]
fn sysinfo() -> Option<libc::sysinfo> {
    let mut info: libc::sysinfo = crate::os::zeroed();
    // SAFETY: `info` is writable.
    (unsafe { libc::sysinfo(&mut info) } == 0).then_some(info)
}

#[cfg(target_os = "linux")]
pub fn get_free_memory() -> u64 {
    match read_proc_meminfo("MemAvailable:") {
        0 => sysinfo()
            .map(|i| i.freeram as u64 * i.mem_unit as u64)
            .unwrap_or(0),
        r => r,
    }
}

#[cfg(target_os = "linux")]
pub fn get_total_memory() -> u64 {
    match read_proc_meminfo("MemTotal:") {
        0 => sysinfo()
            .map(|i| i.totalram as u64 * i.mem_unit as u64)
            .unwrap_or(0),
        r => r,
    }
}

/// `uv__read_uint64`: a number, or `max` as `u64::MAX`; 0 if unreadable.
#[cfg(target_os = "linux")]
fn read_uint64(path: &str) -> u64 {
    let Ok(c) = std::ffi::CString::new(path) else {
        return 0;
    };
    let Ok(b) = slurp(&c, 32) else { return 0 };
    let s = String::from_utf8_lossy(&b);
    let digits: String = s
        .trim_start()
        .chars()
        .take_while(|c| c.is_ascii_digit())
        .collect();
    match digits.parse::<u64>() {
        Ok(v) => v,
        Err(_) if s == "max\n" => u64::MAX,
        Err(_) => 0,
    }
}

/// The mount path of the cgroup1 memory controller in `/proc/self/cgroup` (without its leading
/// slash), if any: the line whose first colon starts `:memory:`.
#[cfg(target_os = "linux")]
fn cgroup1_memory_controller(buf: &str) -> Option<&str> {
    let mut p = buf.find(':');
    while let Some(i) = p {
        if buf[i..].starts_with(":memory:") {
            break;
        }
        p = buf[i..]
            .find('\n')
            .map(|j| i + j)
            .and_then(|j| buf[j..].find(':').map(|k| j + k));
    }
    let i = p?;
    let rest = buf.get(i + ":memory:/".len()..).unwrap_or("");
    Some(rest.split('\n').next().unwrap_or(""))
}

#[cfg(target_os = "linux")]
fn cgroup_memory_limits(buf: &str) -> (u64, u64) {
    if let Some(p) = buf.strip_prefix("0::/") {
        let p = p.split('\n').next().unwrap_or("");
        let max = read_uint64(&format!("/sys/fs/cgroup/{p}/memory.max"));
        let high = read_uint64(&format!("/sys/fs/cgroup/{p}/memory.high"));
        return (high, max);
    }
    let (mut high, mut max) = (0, 0);
    let mut found = false;
    if let Some(p) = cgroup1_memory_controller(buf) {
        high = read_uint64(&format!(
            "/sys/fs/cgroup/memory/{p}/memory.soft_limit_in_bytes"
        ));
        max = read_uint64(&format!("/sys/fs/cgroup/memory/{p}/memory.limit_in_bytes"));
        found = high != 0 && max != 0;
    }
    if !found {
        high = read_uint64("/sys/fs/cgroup/memory/memory.soft_limit_in_bytes");
        max = read_uint64("/sys/fs/cgroup/memory/memory.limit_in_bytes");
    }
    // SAFETY: `sysconf` takes no pointers.
    let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as u64;
    let cgroup1_max = (i64::MAX as u64) & !(page - 1);
    if high == cgroup1_max {
        high = u64::MAX;
    }
    if max == cgroup1_max {
        max = u64::MAX;
    }
    (high, max)
}

#[cfg(target_os = "linux")]
fn cgroup_constrained_memory(buf: &str) -> u64 {
    let (high, max) = cgroup_memory_limits(buf);
    if high == 0 || max == 0 {
        0
    } else {
        high.min(max)
    }
}

#[cfg(target_os = "linux")]
pub fn get_constrained_memory() -> u64 {
    match slurp(c"/proc/self/cgroup", 1024) {
        Ok(b) => cgroup_constrained_memory(&String::from_utf8_lossy(&b)),
        Err(_) => 0,
    }
}

#[cfg(target_os = "linux")]
pub fn get_available_memory() -> u64 {
    let Ok(b) = slurp(c"/proc/self/cgroup", 1024) else {
        return 0;
    };
    let buf = String::from_utf8_lossy(&b);
    let constrained = cgroup_constrained_memory(&buf);
    if constrained == 0 || constrained > get_total_memory() {
        return get_free_memory();
    }
    let current = if let Some(p) = buf.strip_prefix("0::/") {
        let p = p.split('\n').next().unwrap_or("");
        read_uint64(&format!("/sys/fs/cgroup/{p}/memory.current"))
    } else {
        let mut cur = 0;
        if let Some(p) = cgroup1_memory_controller(&buf) {
            cur = read_uint64(&format!("/sys/fs/cgroup/memory/{p}/memory.usage_in_bytes"));
        }
        if cur == 0 {
            cur = read_uint64("/sys/fs/cgroup/memory/memory.usage_in_bytes");
        }
        cur
    };
    constrained.saturating_sub(current)
}

/// Darwin's processor and memory figures (libuv's `darwin.c`), from `sysctl` and the host's
/// processor load.
#[cfg(target_os = "macos")]
mod darwin {
    use super::CpuInfo;
    use core::ffi::{CStr, c_int, c_void};

    /// `sysctlbyname(name)` into `buf`: the length read.
    fn sysctl(name: &CStr, buf: &mut [u8]) -> Option<usize> {
        let mut len: libc::size_t = buf.len();
        // SAFETY: `buf` holds `len` writable bytes; no new value is written.
        let r = unsafe {
            libc::sysctlbyname(
                name.as_ptr(),
                buf.as_mut_ptr() as *mut c_void,
                &mut len,
                core::ptr::null_mut(),
                0,
            )
        };
        (r == 0).then_some(len)
    }

    /// A numeric `sysctl` (4 or 8 bytes).
    fn sysctl_u64(name: &CStr) -> Option<u64> {
        let mut b = [0u8; 8];
        match sysctl(name, &mut b)? {
            8 => Some(u64::from_ne_bytes(b)),
            4 => Some(u64::from(u32::from_ne_bytes([b[0], b[1], b[2], b[3]]))),
            _ => None,
        }
    }

    /// A string `sysctl`, without its terminating NUL.
    fn sysctl_bytes(name: &CStr) -> Option<Vec<u8>> {
        let mut b = [0u8; 512];
        let n = sysctl(name, &mut b)?;
        let s = &b[..n];
        Some(s[..s.iter().position(|&c| c == 0).unwrap_or(s.len())].to_vec())
    }

    /// `uv_cpu_info`: the model from `machdep.cpu.brand_string`, the speed in MHz from
    /// `hw.cpufrequency` (0 where it is absent, as on Apple silicon), each processor's ticks
    /// from `host_processor_info` in milliseconds (`CLK_TCK` is 100).
    #[allow(deprecated)]
    pub fn cpu_info() -> Result<Vec<CpuInfo>, c_int> {
        let model =
            sysctl_bytes(c"machdep.cpu.brand_string").unwrap_or_else(|| b"unknown".to_vec());
        let speed = sysctl_u64(c"hw.cpufrequency").unwrap_or(0) / 1_000_000;
        let mut count: libc::natural_t = 0;
        let mut info: libc::processor_info_array_t = core::ptr::null_mut();
        let mut words: libc::mach_msg_type_number_t = 0;
        // SAFETY: `host_processor_info` returns `count` load records in `words` integers the
        // kernel allocated in this task, read and then deallocated.
        unsafe {
            if libc::host_processor_info(
                libc::mach_host_self(),
                libc::PROCESSOR_CPU_LOAD_INFO,
                &mut count,
                &mut info,
                &mut words,
            ) != libc::KERN_SUCCESS
            {
                return Err(super::super::UV_EINVAL);
            }
            let loads = core::slice::from_raw_parts(
                info as *const libc::processor_cpu_load_info,
                count as usize,
            );
            let ms = |l: &libc::processor_cpu_load_info, s: c_int| {
                u64::from(l.cpu_ticks[s as usize]) * 10
            };
            let out = loads
                .iter()
                .map(|l| CpuInfo {
                    model: model.clone(),
                    speed,
                    user: ms(l, libc::CPU_STATE_USER),
                    nice: ms(l, libc::CPU_STATE_NICE),
                    sys: ms(l, libc::CPU_STATE_SYSTEM),
                    idle: ms(l, libc::CPU_STATE_IDLE),
                    irq: 0,
                })
                .collect();
            libc::vm_deallocate(
                libc::mach_task_self(),
                info as libc::vm_address_t,
                words as usize * core::mem::size_of::<libc::integer_t>(),
            );
            Ok(out)
        }
    }

    /// `uv_get_free_memory`: the free pages (`host_statistics`' `free_count`, as `sysctl`
    /// reports it) times the page size.
    pub fn get_free_memory() -> u64 {
        sysctl_u64(c"vm.page_free_count").unwrap_or(0) * sysctl_u64(c"hw.pagesize").unwrap_or(0)
    }

    /// `uv_get_total_memory`: `hw.memsize`.
    pub fn get_total_memory() -> u64 {
        sysctl_u64(c"hw.memsize").unwrap_or(0)
    }

    /// `uv_get_constrained_memory`: no control groups on Darwin.
    pub fn get_constrained_memory() -> u64 {
        0
    }

    /// `uv_get_available_memory`: the free memory.
    pub fn get_available_memory() -> u64 {
        get_free_memory()
    }
}
#[cfg(target_os = "macos")]
pub use darwin::{
    cpu_info, get_available_memory, get_constrained_memory, get_free_memory, get_total_memory,
};

pub struct InterfaceAddress {
    pub name: Vec<u8>,
    pub phys_addr: [u8; 6],
    pub is_internal: bool,
    /// `AF_INET` (4 bytes) or `AF_INET6` (16 bytes).
    pub family: c_int,
    pub address: Vec<u8>,
    pub netmask: Vec<u8>,
}

/// # Safety
/// `sa` points to a `sockaddr_in6` when its family is `AF_INET6`, else to a `sockaddr_in`.
unsafe fn sockaddr_ip(sa: *const libc::sockaddr) -> (c_int, Vec<u8>) {
    unsafe {
        if (*sa).sa_family as c_int == libc::AF_INET6 {
            let a = &*(sa as *const libc::sockaddr_in6);
            (libc::AF_INET6, a.sin6_addr.s6_addr.to_vec())
        } else {
            let a = &*(sa as *const libc::sockaddr_in);
            (libc::AF_INET, a.sin_addr.s_addr.to_ne_bytes().to_vec())
        }
    }
}

/// `uv_interface_addresses`: up and running interfaces with an address (not a link-layer entry:
/// `AF_PACKET` on Linux, `AF_LINK` on Darwin), and their hardware addresses from the link-layer
/// entries (aliases `name:n` share them).
pub fn interface_addresses() -> Result<Vec<InterfaceAddress>, c_int> {
    #[cfg(target_os = "linux")]
    const LINK: c_int = libc::AF_PACKET;
    #[cfg(target_os = "macos")]
    const LINK: c_int = libc::AF_LINK;
    // SAFETY: `getifaddrs` returns a list whose entries have NUL-terminated names and addresses
    // (when not null) matching their families (a link-layer one holds a `sockaddr_ll` /
    // `sockaddr_dl`), read and then freed once.
    unsafe {
        let mut addrs: *mut libc::ifaddrs = core::ptr::null_mut();
        if libc::getifaddrs(&mut addrs) != 0 {
            return Err(uv_errno());
        }
        let up = |e: &libc::ifaddrs| {
            (e.ifa_flags & libc::IFF_UP as u32 != 0)
                && (e.ifa_flags & libc::IFF_RUNNING as u32 != 0)
                && !e.ifa_addr.is_null()
        };
        let mut out = Vec::new();
        let mut ent = addrs;
        while !ent.is_null() {
            let e = &*ent;
            if up(e) && (*e.ifa_addr).sa_family as c_int != LINK {
                let (family, address) = sockaddr_ip(e.ifa_addr);
                let (_, netmask) = sockaddr_ip(e.ifa_netmask);
                out.push(InterfaceAddress {
                    name: cstr_bytes(e.ifa_name),
                    phys_addr: [0; 6],
                    is_internal: e.ifa_flags & libc::IFF_LOOPBACK as u32 != 0,
                    family,
                    address,
                    netmask,
                });
            }
            ent = e.ifa_next;
        }
        let mut ent = addrs;
        while !ent.is_null() {
            let e = &*ent;
            if up(e) && (*e.ifa_addr).sa_family as c_int == LINK {
                let name = cstr_bytes(e.ifa_name);
                // the hardware address: `sll_addr`, or Darwin's `LLADDR(sdl)` (past the name in
                // `sdl_data`; 6 bytes when it has them)
                #[cfg(target_os = "linux")]
                let mac: [u8; 6] = {
                    let sll = &*(e.ifa_addr as *const libc::sockaddr_ll);
                    let mut m = [0; 6];
                    m.copy_from_slice(&sll.sll_addr[..6]);
                    m
                };
                #[cfg(target_os = "macos")]
                let mac: [u8; 6] = {
                    let sdl = e.ifa_addr as *const libc::sockaddr_dl;
                    let mut m = [0; 6];
                    if (*sdl).sdl_alen as usize >= 6 {
                        let p = ((&raw const (*sdl).sdl_data) as *const u8)
                            .add((*sdl).sdl_nlen as usize);
                        core::ptr::copy_nonoverlapping(p, m.as_mut_ptr(), 6);
                    }
                    m
                };
                for a in out.iter_mut() {
                    if a.name.starts_with(&name)
                        && matches!(a.name.get(name.len()), None | Some(b':'))
                    {
                        a.phys_addr = mac;
                    }
                }
            }
            ent = e.ifa_next;
        }
        libc::freeifaddrs(addrs);
        Ok(out)
    }
}

// ---------------------------------------------------------------------------------------------
// Process title (`proctitle.c`): `uv_setup_args` moves the arguments elsewhere so that the title
// can overwrite the original argument memory.

struct ProcessTitle {
    str: usize,
    len: usize,
    cap: usize,
}

static PROCESS_TITLE: Mutex<Option<ProcessTitle>> = Mutex::new(None);

/// `uv_setup_args`: returns a copy of `argv`; the original strings become the process title.
///
/// # Safety
/// Called once, at startup: `argv` holds `argc` NUL-terminated strings, laid out contiguously as the
/// kernel passes them, which the process gives up (they become the title's storage).
pub unsafe fn setup_args(argc: c_int, argv: *mut *mut c_char) -> *mut *mut c_char {
    unsafe {
        if argc <= 0 {
            return argv;
        }
        let argc = argc as usize;
        let lens: Vec<usize> = (0..argc).map(|i| libc::strlen(*argv.add(i)) + 1).collect();
        let size = lens.iter().sum::<usize>() + (argc + 1) * core::mem::size_of::<*mut c_char>();
        let new_argv = libc::malloc(size) as *mut *mut c_char;
        if new_argv.is_null() {
            return argv;
        }
        let mut s = new_argv.add(argc + 1) as *mut c_char;
        for (i, &len) in lens.iter().enumerate() {
            core::ptr::copy_nonoverlapping(*argv.add(i), s, len);
            *new_argv.add(i) = s;
            s = s.add(len);
        }
        *new_argv.add(argc) = core::ptr::null_mut();
        let first = *argv as usize;
        let cap = (*argv.add(argc - 1) as usize + lens[argc - 1]) - first;
        *PROCESS_TITLE.lock().unwrap() = Some(ProcessTitle {
            str: first,
            len: lens[0] - 1,
            cap,
        });
        new_argv
    }
}

/// `uv_get_process_title`
pub fn get_process_title() -> Result<Vec<u8>, c_int> {
    let g = PROCESS_TITLE.lock().unwrap();
    let Some(pt) = g.as_ref() else {
        return Err(super::UV_ENOBUFS);
    };
    // SAFETY: `PROCESS_TITLE` (held) names the original argument memory, `len` bytes of it set.
    Ok(unsafe { core::slice::from_raw_parts(pt.str as *const u8, pt.len) }.to_vec())
}

/// `uv_set_process_title`: truncated to the original arguments' space; also the thread name.
pub fn set_process_title(title: &CStr) -> Result<(), c_int> {
    let mut g = PROCESS_TITLE.lock().unwrap();
    let Some(pt) = g.as_mut() else {
        return Err(super::UV_ENOBUFS);
    };
    let t = title.to_bytes();
    let mut len = t.len();
    if len >= pt.cap {
        len = pt.cap.saturating_sub(1);
    }
    // SAFETY: `PROCESS_TITLE` (held) names `cap` writable bytes of the original argument memory,
    // which `setup_args` took over; `len < cap` leaves room for the NUL.
    unsafe {
        core::ptr::copy_nonoverlapping(t.as_ptr(), pt.str as *mut u8, len);
        core::ptr::write_bytes((pt.str as *mut u8).add(len), 0, pt.cap - len);
        pt.len = len;
        // the calling thread's name, as libuv's `uv__set_process_title` (Darwin can name
        // only the calling thread)
        #[cfg(target_os = "linux")]
        libc::prctl(libc::PR_SET_NAME, pt.str as libc::c_ulong, 0, 0, 0);
        #[cfg(target_os = "macos")]
        libc::pthread_setname_np(pt.str as *const c_char);
    }
    Ok(())
}

/// `uv_random`: `getrandom(2)` on Linux, `getentropy` on Darwin (at most 256 bytes a call,
/// libuv's `random-getentropy.c`), retried on `EINTR`.
pub fn random(buf: &mut [u8]) -> Result<(), c_int> {
    let mut done = 0;
    while done < buf.len() {
        // SAFETY: `buf[done..]` holds `buf.len() - done` writable bytes (Darwin's call writes at
        // most 256).
        let n = unsafe {
            #[cfg(target_os = "linux")]
            let n = libc::getrandom(
                buf[done..].as_mut_ptr() as *mut libc::c_void,
                buf.len() - done,
                0,
            );
            #[cfg(target_os = "macos")]
            let n = {
                let k = (buf.len() - done).min(256);
                if libc::getentropy(buf[done..].as_mut_ptr() as *mut libc::c_void, k) == 0 {
                    k as isize
                } else {
                    -1
                }
            };
            n
        };
        if n == -1 {
            if crate::io::errno() == libc::EINTR {
                continue;
            }
            return Err(uv_errno());
        }
        done += n as usize;
    }
    Ok(())
}
