//! The libuv system-information functions that Lean's bindings use, ported to Rust from libuv
//! 1.53.0 (`src/unix/core.c`, `linux.c`, `darwin.c`, `proctitle.c`, `procfs-exepath.c`,
//! `random-getrandom.c`, `src/win/util.c`; MIT license, see `LICENSE-libuv`). Results and error
//! codes follow libuv's.

use super::UV_ENOENT;
use core::ffi::{CStr, c_int};

#[cfg(unix)]
pub type Gid = libc::gid_t;
#[cfg(windows)]
pub type Gid = u32;

#[cfg(unix)]
pub type Pid = libc::pid_t;
#[cfg(windows)]
pub type Pid = i32;

pub struct Passwd {
    pub username: Vec<u8>,
    pub uid: u64,
    pub gid: u64,
    pub shell: Vec<u8>,
    pub homedir: Vec<u8>,
}

pub struct Group {
    pub name: Vec<u8>,
    pub gid: u64,
    pub members: Vec<Vec<u8>>,
}

pub struct Uname {
    pub sysname: Vec<u8>,
    pub release: Vec<u8>,
    pub version: Vec<u8>,
    pub machine: Vec<u8>,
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

pub struct InterfaceAddress {
    pub name: Vec<u8>,
    pub phys_addr: [u8; 6],
    pub is_internal: bool,
    /// `AF_INET` (4 bytes) or `AF_INET6` (16 bytes).
    pub family: c_int,
    pub address: Vec<u8>,
    pub netmask: Vec<u8>,
}

#[cfg(unix)]
mod unix_imp {
    use super::*;
    use crate::uv::{UV_E2BIG, UV_EINVAL, uv_errno};
    use core::ffi::c_char;
    use slean_base::sync::Mutex;

    /// # Safety
    /// `p` is null or a NUL-terminated string.
    unsafe fn cstr_bytes(p: *const c_char) -> Vec<u8> {
        if p.is_null() {
            Vec::new()
        } else {
            unsafe { CStr::from_ptr(p) }.to_bytes().to_vec()
        }
    }

    fn bytes_until_nul(s: &[c_char]) -> Vec<u8> {
        s.iter()
            .take_while(|&&c| c != 0)
            .map(|&c| c as u8)
            .collect()
    }

    pub fn getppid() -> u64 {
        // SAFETY: `getppid` has no preconditions.
        unsafe { libc::getppid() as u64 }
    }

    #[cfg(target_os = "linux")]
    fn slurp(path: &CStr, len: usize) -> Result<Vec<u8>, c_int> {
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

    pub fn cwd() -> Result<Vec<u8>, c_int> {
        // spec 044 FR8: the bound session's own directory, once it set one
        if crate::session::current_dir().is_some() {
            use std::os::unix::ffi::OsStringExt as _;
            let d = crate::session::getcwd().map_err(|e| -e.raw_os_error().unwrap_or(libc::EIO))?;
            return Ok(d.into_os_string().into_vec());
        }
        let mut buf = vec![0u8; libc::PATH_MAX as usize + 1];
        // SAFETY: `buf` is writable for `buf.len()` bytes.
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
        // spec 044 FR8: a session moves its own directory, never the process's
        if let Some(r) = crate::session::change_dir(dir.to_bytes()) {
            return r.map_err(|errno| -errno);
        }
        // SAFETY: `dir` is a valid NUL-terminated path.
        if unsafe { libc::chdir(dir.as_ptr()) } != 0 {
            Err(uv_errno())
        } else {
            Ok(())
        }
    }

    pub fn getenv(name: &CStr) -> Result<Vec<u8>, c_int> {
        // spec 044 FR8: what the bound session set, or unset, wins
        if let Some(own) = name.to_str().ok().and_then(crate::session::env_var) {
            return own.map(String::into_bytes).ok_or(UV_ENOENT);
        }
        // SAFETY: `name` is NUL-terminated; the returned pointer is copied immediately.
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
        // SAFETY: `name` and `value` are valid NUL-terminated C strings.
        if unsafe { libc::setenv(name.as_ptr(), value.as_ptr(), 1) } != 0 {
            Err(uv_errno())
        } else {
            Ok(())
        }
    }

    pub fn unsetenv(name: &CStr) -> Result<(), c_int> {
        // SAFETY: `name` is a valid NUL-terminated C string.
        if unsafe { libc::unsetenv(name.as_ptr()) } != 0 {
            Err(uv_errno())
        } else {
            Ok(())
        }
    }

    unsafe extern "C" {
        static environ: *const *const c_char;
    }

    pub fn environ_items() -> Vec<(Vec<u8>, Vec<u8>)> {
        let mut out = Vec::new();
        // SAFETY: walks the NULL-terminated `environ` array of NUL-terminated `K=V` C strings.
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

    fn getpwuid(uid: libc::uid_t) -> Result<Passwd, c_int> {
        let mut bufsize = 2000;
        loop {
            let mut buf = vec![0 as c_char; bufsize];
            let mut pw: libc::passwd = crate::os::zeroed();
            let mut result: *mut libc::passwd = core::ptr::null_mut();
            // SAFETY: reentrant `getpwuid_r` writes into our owned `pw` and `buf`.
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

    pub fn get_passwd() -> Result<Passwd, c_int> {
        // SAFETY: `geteuid` has no preconditions.
        getpwuid(unsafe { libc::geteuid() })
    }

    pub fn get_group(gid: Gid) -> Result<Group, c_int> {
        let mut bufsize = 2000;
        loop {
            let mut buf = vec![0 as c_char; bufsize];
            let mut gr: libc::group = crate::os::zeroed();
            let mut result: *mut libc::group = core::ptr::null_mut();
            // SAFETY: reentrant `getgrgid_r` writes into our owned `gr` and `buf`.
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

    pub fn gethostname() -> Result<Vec<u8>, c_int> {
        #[cfg(target_os = "linux")]
        const SIZE: usize = libc::HOST_NAME_MAX as usize + 1;
        #[cfg(target_os = "macos")]
        const SIZE: usize = 256 + 1;
        let mut buf = [0 as c_char; SIZE];
        // SAFETY: `buf` is writable for `buf.len()` bytes.
        if unsafe { libc::gethostname(buf.as_mut_ptr(), buf.len()) } != 0 {
            return Err(uv_errno());
        }
        let n = buf.len();
        buf[n - 1] = 0;
        Ok(bytes_until_nul(&buf))
    }

    pub fn getpriority(pid: i32) -> Result<i32, c_int> {
        // SAFETY: clears thread-local `errno` before querying `getpriority`.
        unsafe {
            *crate::os::errno_location() = 0;
            let r = libc::getpriority(libc::PRIO_PROCESS, pid as libc::id_t);
            if r == -1 && crate::io::errno() != 0 {
                return Err(uv_errno());
            }
            Ok(r)
        }
    }

    pub fn setpriority(pid: i32, priority: i32) -> Result<(), c_int> {
        if !(-20..=19).contains(&priority) {
            return Err(UV_EINVAL);
        }
        // SAFETY: `setpriority` on `pid` with a validated priority.
        if unsafe { libc::setpriority(libc::PRIO_PROCESS, pid as libc::id_t, priority) } != 0 {
            return Err(uv_errno());
        }
        Ok(())
    }

    pub fn uname() -> Result<Uname, c_int> {
        let mut u: libc::utsname = crate::os::zeroed();
        // SAFETY: `u` is a valid writable `utsname`.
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

    pub fn hrtime() -> u64 {
        let mut t = libc::timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        // SAFETY: `t` is writable for `clock_gettime`.
        if unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut t) } != 0 {
            std::process::abort();
        }
        t.tv_sec as u64 * 1_000_000_000 + t.tv_nsec as u64
    }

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
        // SAFETY: `t` is writable for `clock_gettime`.
        if unsafe { libc::clock_gettime(clock, &mut t) } != 0 {
            return Err(uv_errno());
        }
        Ok(t.tv_sec as f64)
    }

    pub fn getrusage() -> Result<[u64; 16], c_int> {
        let mut u: libc::rusage = crate::os::zeroed();
        // SAFETY: `u` is writable for `getrusage`.
        if unsafe { libc::getrusage(libc::RUSAGE_SELF, &mut u) } != 0 {
            return Err(uv_errno());
        }
        let ms = |t: libc::timeval| t.tv_sec as u64 * 1000 + t.tv_usec as u64 / 1000;
        Ok([
            ms(u.ru_utime),
            ms(u.ru_stime),
            u.ru_maxrss as u64,
            u.ru_ixrss as u64,
            u.ru_idrss as u64,
            u.ru_isrss as u64,
            u.ru_minflt as u64,
            u.ru_majflt as u64,
            u.ru_nswap as u64,
            u.ru_inblock as u64,
            u.ru_oublock as u64,
            u.ru_msgsnd as u64,
            u.ru_msgrcv as u64,
            u.ru_nsignals as u64,
            u.ru_nvcsw as u64,
            u.ru_nivcsw as u64,
        ])
    }

    pub fn exepath() -> Result<Vec<u8>, c_int> {
        #[cfg(target_os = "macos")]
        {
            use std::os::unix::ffi::OsStringExt as _;
            let p = std::env::current_exe().map_err(|e| -e.raw_os_error().unwrap_or(libc::EIO))?;
            let mut b = crate::io::program_path(p).into_os_string().into_vec();
            b.truncate(libc::PATH_MAX as usize - 1);
            Ok(b)
        }
        #[cfg(target_os = "linux")]
        {
            let mut buf = vec![0u8; libc::PATH_MAX as usize];
            // SAFETY: `buf` is writable for `buf.len() - 1` bytes.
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
            use std::os::unix::ffi::OsStringExt as _;
            let exe = std::ffi::OsString::from_vec(buf).into();
            Ok(crate::io::program_path(exe).into_os_string().into_vec())
        }
    }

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
        let stat =
            std::fs::read("/proc/stat").map_err(|e| -e.raw_os_error().unwrap_or(libc::EIO))?;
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
                        if cpu < maxcpu
                            && let Some(c) = cpus[cpu].as_mut()
                        {
                            c.model = k;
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
        // SAFETY: `info` is writable for `libc::sysinfo`.
        (unsafe { libc::sysinfo(&mut info) } == 0).then_some(info)
    }

    #[cfg(target_os = "linux")]
    pub fn get_free_memory() -> u64 {
        match read_proc_meminfo("MemAvailable:") {
            0 => sysinfo()
                .map(|i| i.freeram * i.mem_unit as u64)
                .unwrap_or(0),
            r => r,
        }
    }

    #[cfg(target_os = "linux")]
    pub fn get_total_memory() -> u64 {
        match read_proc_meminfo("MemTotal:") {
            0 => sysinfo()
                .map(|i| i.totalram * i.mem_unit as u64)
                .unwrap_or(0),
            r => r,
        }
    }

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
        // SAFETY: `sysconf(_SC_PAGESIZE)` has no preconditions.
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

    #[cfg(target_os = "macos")]
    mod darwin {
        use super::CpuInfo;
        use core::ffi::{CStr, c_int, c_void};

        fn sysctl(name: &CStr, buf: &mut [u8]) -> Option<usize> {
            let mut len: libc::size_t = buf.len();
            // SAFETY: `name` is NUL-terminated and `buf` is writable for `len` bytes.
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

        fn sysctl_u64(name: &CStr) -> Option<u64> {
            let mut b = [0u8; 8];
            match sysctl(name, &mut b)? {
                8 => Some(u64::from_ne_bytes(b)),
                4 => Some(u64::from(u32::from_ne_bytes([b[0], b[1], b[2], b[3]]))),
                _ => None,
            }
        }

        fn sysctl_bytes(name: &CStr) -> Option<Vec<u8>> {
            let mut b = [0u8; 512];
            let n = sysctl(name, &mut b)?;
            let s = &b[..n];
            Some(s[..s.iter().position(|&c| c == 0).unwrap_or(s.len())].to_vec())
        }

        #[allow(deprecated)]
        pub fn cpu_info() -> Result<Vec<CpuInfo>, c_int> {
            let model =
                sysctl_bytes(c"machdep.cpu.brand_string").unwrap_or_else(|| b"unknown".to_vec());
            let speed = sysctl_u64(c"hw.cpufrequency").unwrap_or(0) / 1_000_000;
            let mut count: libc::natural_t = 0;
            let mut info: libc::processor_info_array_t = core::ptr::null_mut();
            let mut words: libc::mach_msg_type_number_t = 0;
            // SAFETY: `host_processor_info` allocates `info` which we release with `vm_deallocate`.
            unsafe {
                if libc::host_processor_info(
                    libc::mach_host_self(),
                    libc::PROCESSOR_CPU_LOAD_INFO,
                    &mut count,
                    &mut info,
                    &mut words,
                ) != libc::KERN_SUCCESS
                {
                    return Err(crate::uv::UV_EINVAL);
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

        pub fn get_free_memory() -> u64 {
            sysctl_u64(c"vm.page_free_count").unwrap_or(0) * sysctl_u64(c"hw.pagesize").unwrap_or(0)
        }

        pub fn get_total_memory() -> u64 {
            sysctl_u64(c"hw.memsize").unwrap_or(0)
        }

        pub fn get_constrained_memory() -> u64 {
            0
        }

        pub fn get_available_memory() -> u64 {
            get_free_memory()
        }
    }
    #[cfg(target_os = "macos")]
    pub use darwin::{
        cpu_info, get_available_memory, get_constrained_memory, get_free_memory, get_total_memory,
    };

    unsafe fn sockaddr_ip(sa: *const libc::sockaddr) -> (c_int, Vec<u8>) {
        // SAFETY: `sa` is a valid non-null IPv4 or IPv6 sockaddr from `getifaddrs`.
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

    pub fn interface_addresses() -> Result<Vec<InterfaceAddress>, c_int> {
        #[cfg(target_os = "linux")]
        const LINK: c_int = libc::AF_PACKET;
        #[cfg(target_os = "macos")]
        const LINK: c_int = libc::AF_LINK;
        // SAFETY: `getifaddrs` returns a linked list freed with `freeifaddrs` before return.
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
                    // an interface without one (Darwin's tunnels) has zeros, as libuv gives it
                    let netmask = if e.ifa_netmask.is_null() {
                        vec![0; address.len()]
                    } else {
                        sockaddr_ip(e.ifa_netmask).1
                    };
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

    struct ProcessTitle {
        str: usize,
        len: usize,
        cap: usize,
    }

    static PROCESS_TITLE: Mutex<Option<ProcessTitle>> = Mutex::new(None);

    pub unsafe fn setup_args(argc: c_int, argv: *mut *mut c_char) -> *mut *mut c_char {
        // SAFETY: `argv` points to `argc` NUL-terminated strings copied into one heap buffer.
        unsafe {
            if argc <= 0 {
                return argv;
            }
            let argc = argc as usize;
            let lens: Vec<usize> = (0..argc).map(|i| libc::strlen(*argv.add(i)) + 1).collect();
            let size =
                lens.iter().sum::<usize>() + (argc + 1) * core::mem::size_of::<*mut c_char>();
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

    pub fn get_process_title() -> Result<Vec<u8>, c_int> {
        let g = PROCESS_TITLE.lock().unwrap();
        let Some(pt) = g.as_ref() else {
            return Err(crate::uv::UV_ENOBUFS);
        };
        // SAFETY: `pt.str..pt.str+pt.len` is the process argv buffer owned by `PROCESS_TITLE`.
        Ok(unsafe { core::slice::from_raw_parts(pt.str as *const u8, pt.len) }.to_vec())
    }

    pub fn set_process_title(title: &CStr) -> Result<(), c_int> {
        let mut g = PROCESS_TITLE.lock().unwrap();
        let Some(pt) = g.as_mut() else {
            return Err(crate::uv::UV_ENOBUFS);
        };
        let t = title.to_bytes();
        let mut len = t.len();
        if len >= pt.cap {
            len = pt.cap.saturating_sub(1);
        }
        // SAFETY: writes at most `pt.cap - 1` bytes + NUL padding into the argv buffer.
        unsafe {
            core::ptr::copy_nonoverlapping(t.as_ptr(), pt.str as *mut u8, len);
            core::ptr::write_bytes((pt.str as *mut u8).add(len), 0, pt.cap - len);
            pt.len = len;
            #[cfg(target_os = "linux")]
            libc::prctl(libc::PR_SET_NAME, pt.str as libc::c_ulong, 0, 0, 0);
            #[cfg(target_os = "macos")]
            libc::pthread_setname_np(pt.str as *const c_char);
        }
        Ok(())
    }

    pub fn random(buf: &mut [u8]) -> Result<(), c_int> {
        let mut done = 0;
        while done < buf.len() {
            // SAFETY: fills `buf[done..]` from the OS CSPRNG (`getrandom` / `getentropy`).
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
}

#[cfg(windows)]
mod win_imp {
    use super::*;
    use crate::io::win32_to_errno;
    use crate::uv::{UV_EINVAL, UV_ENOSPC};
    use core::ffi::c_char;
    use slean_base::sync::Mutex;

    fn err_of(e: std::io::Error) -> c_int {
        -win32_to_errno(e.raw_os_error().unwrap_or(0) as u32)
    }

    pub fn getppid() -> u64 {
        // Windows has no direct POSIX `getppid()`; libuv uses `NtQueryInformationProcess` or 0.
        0
    }

    pub fn cwd() -> Result<Vec<u8>, c_int> {
        // spec 044 FR8: the bound session's own directory, once it set one
        let p = crate::session::getcwd().map_err(err_of)?;
        let mut s = p.to_string_lossy().into_owned().into_bytes();
        if s.len() > 3 && matches!(s.last(), Some(b'\\') | Some(b'/')) {
            s.pop();
        }
        Ok(s)
    }

    pub fn chdir(dir: &CStr) -> Result<(), c_int> {
        // spec 044 FR8: a session moves its own directory, never the process's
        if let Some(r) = crate::session::change_dir(dir.to_bytes()) {
            return r.map_err(|errno| -errno);
        }
        let s = String::from_utf8_lossy(dir.to_bytes());
        std::env::set_current_dir(s.as_ref()).map_err(err_of)
    }

    pub fn getenv(name: &CStr) -> Result<Vec<u8>, c_int> {
        let k = String::from_utf8_lossy(name.to_bytes());
        // spec 044 FR8: what the bound session set, or unset, wins
        if let Some(own) = crate::session::env_var(&k) {
            return own.map(String::into_bytes).ok_or(UV_ENOENT);
        }
        match std::env::var(k.as_ref()) {
            Ok(v) => Ok(v.into_bytes()),
            Err(_) => Err(UV_ENOENT),
        }
    }

    pub fn setenv(name: &CStr, value: &CStr) -> Result<(), c_int> {
        if !crate::io::is_env_var_name(name) {
            return Err(UV_EINVAL);
        }
        let k = String::from_utf8_lossy(name.to_bytes());
        let v = String::from_utf8_lossy(value.to_bytes());
        // SAFETY: matches Lean's `IO.setEnv` concurrency contract (no concurrent env mutation).
        unsafe { std::env::set_var(k.as_ref(), v.as_ref()) };
        Ok(())
    }

    pub fn unsetenv(name: &CStr) -> Result<(), c_int> {
        if !crate::io::is_env_var_name(name) {
            return Err(UV_EINVAL);
        }
        let k = String::from_utf8_lossy(name.to_bytes());
        // SAFETY: matches Lean's `IO.setEnv` concurrency contract.
        unsafe { std::env::remove_var(k.as_ref()) };
        Ok(())
    }

    pub fn environ_items() -> Vec<(Vec<u8>, Vec<u8>)> {
        std::env::vars()
            .map(|(k, v)| (k.into_bytes(), v.into_bytes()))
            .collect()
    }

    pub fn get_passwd() -> Result<Passwd, c_int> {
        let username = std::env::var("USERNAME").unwrap_or_default().into_bytes();
        let homedir = homedir().unwrap_or_default();
        Ok(Passwd {
            username,
            uid: u64::MAX,
            gid: u64::MAX,
            shell: Vec::new(),
            homedir,
        })
    }

    pub fn get_group(_gid: Gid) -> Result<Group, c_int> {
        // libuv returns `UV_ENOSYS` on Windows for `uv_os_get_group`.
        Err(-libc::ENOSYS)
    }

    pub fn homedir() -> Result<Vec<u8>, c_int> {
        [c"USERPROFILE", c"HOME"]
            .iter()
            .find_map(|k| getenv(k).ok().filter(|v| !v.is_empty()))
            .ok_or(UV_ENOENT)
    }

    pub fn tmpdir() -> Vec<u8> {
        let mut s = std::env::temp_dir()
            .to_string_lossy()
            .into_owned()
            .into_bytes();
        if s.len() > 3 && matches!(s.last(), Some(b'\\') | Some(b'/')) {
            s.pop();
        }
        s
    }

    pub fn gethostname() -> Result<Vec<u8>, c_int> {
        use windows_sys::Win32::Foundation::GetLastError;
        use windows_sys::Win32::System::SystemInformation::{
            ComputerNameDnsHostname, GetComputerNameExW,
        };
        let mut len: u32 = 256;
        let mut buf = vec![0u16; len as usize];
        // SAFETY: `buf` has `len` writable `u16` elements.
        let ok = unsafe { GetComputerNameExW(ComputerNameDnsHostname, buf.as_mut_ptr(), &mut len) };
        if ok == 0 {
            return Err(-win32_to_errno(unsafe { GetLastError() }));
        }
        buf.truncate(len as usize);
        Ok(String::from_utf16_lossy(&buf).into_bytes())
    }

    pub fn getpriority(pid: i32) -> Result<i32, c_int> {
        use windows_sys::Win32::Foundation::{CloseHandle, GetLastError};
        use windows_sys::Win32::System::Threading::{
            ABOVE_NORMAL_PRIORITY_CLASS, BELOW_NORMAL_PRIORITY_CLASS, GetCurrentProcess,
            GetPriorityClass, HIGH_PRIORITY_CLASS, IDLE_PRIORITY_CLASS, NORMAL_PRIORITY_CLASS,
            OpenProcess, PROCESS_QUERY_LIMITED_INFORMATION, REALTIME_PRIORITY_CLASS,
        };
        // SAFETY: queries priority class of current or opened process handle, closing opened handles.
        unsafe {
            let (h, owned) = if pid == 0 {
                (GetCurrentProcess(), false)
            } else {
                let h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, 0, pid as u32);
                if h.is_null() {
                    return Err(-win32_to_errno(GetLastError()));
                }
                (h, true)
            };
            let cls = GetPriorityClass(h);
            let err = if cls == 0 { GetLastError() } else { 0 };
            if owned {
                CloseHandle(h);
            }
            if cls == 0 {
                return Err(-win32_to_errno(err));
            }
            Ok(match cls {
                REALTIME_PRIORITY_CLASS => -20,
                HIGH_PRIORITY_CLASS => -14,
                ABOVE_NORMAL_PRIORITY_CLASS => -7,
                NORMAL_PRIORITY_CLASS => 0,
                BELOW_NORMAL_PRIORITY_CLASS => 10,
                IDLE_PRIORITY_CLASS => 19,
                _ => 0,
            })
        }
    }

    pub fn setpriority(pid: i32, priority: i32) -> Result<(), c_int> {
        use windows_sys::Win32::Foundation::{CloseHandle, GetLastError};
        use windows_sys::Win32::System::Threading::{
            ABOVE_NORMAL_PRIORITY_CLASS, BELOW_NORMAL_PRIORITY_CLASS, GetCurrentProcess,
            HIGH_PRIORITY_CLASS, IDLE_PRIORITY_CLASS, NORMAL_PRIORITY_CLASS, OpenProcess,
            PROCESS_SET_INFORMATION, REALTIME_PRIORITY_CLASS, SetPriorityClass,
        };
        if !(-20..=19).contains(&priority) {
            return Err(UV_EINVAL);
        }
        let cls = if priority < -14 {
            REALTIME_PRIORITY_CLASS
        } else if priority < -7 {
            HIGH_PRIORITY_CLASS
        } else if priority < 0 {
            ABOVE_NORMAL_PRIORITY_CLASS
        } else if priority == 0 {
            NORMAL_PRIORITY_CLASS
        } else if priority < 19 {
            BELOW_NORMAL_PRIORITY_CLASS
        } else {
            IDLE_PRIORITY_CLASS
        };
        // SAFETY: updates priority class of current or opened process handle.
        unsafe {
            let (h, owned) = if pid == 0 {
                (GetCurrentProcess(), false)
            } else {
                let h = OpenProcess(PROCESS_SET_INFORMATION, 0, pid as u32);
                if h.is_null() {
                    return Err(-win32_to_errno(GetLastError()));
                }
                (h, true)
            };
            let ok = SetPriorityClass(h, cls);
            let err = if ok == 0 { GetLastError() } else { 0 };
            if owned {
                CloseHandle(h);
            }
            if ok == 0 {
                return Err(-win32_to_errno(err));
            }
            Ok(())
        }
    }

    pub fn uname() -> Result<Uname, c_int> {
        Ok(Uname {
            sysname: b"Windows_NT".to_vec(),
            release: b"10.0".to_vec(),
            version: b"Windows".to_vec(),
            machine: b"x86_64".to_vec(),
        })
    }

    pub fn hrtime() -> u64 {
        use windows_sys::Win32::System::Performance::{
            QueryPerformanceCounter, QueryPerformanceFrequency,
        };
        let (mut c, mut f) = (0i64, 0i64);
        // SAFETY: local `i64` out-parameters.
        unsafe {
            QueryPerformanceFrequency(&mut f);
            QueryPerformanceCounter(&mut c);
        }
        if f > 0 {
            ((c as u128) * 1_000_000_000 / (f as u128)) as u64
        } else {
            0
        }
    }

    pub fn uptime() -> Result<f64, c_int> {
        // SAFETY: `GetTickCount64` takes no arguments.
        let ms = unsafe { windows_sys::Win32::System::SystemInformation::GetTickCount64() };
        Ok(ms as f64 / 1000.0)
    }

    pub fn getrusage() -> Result<[u64; 16], c_int> {
        use windows_sys::Win32::Foundation::{FILETIME, GetLastError};
        use windows_sys::Win32::System::ProcessStatus::{
            GetProcessMemoryInfo, PROCESS_MEMORY_COUNTERS,
        };
        use windows_sys::Win32::System::Threading::{GetCurrentProcess, GetProcessTimes};
        let ft_ms = |ft: FILETIME| -> u64 {
            let v = ((ft.dwHighDateTime as u64) << 32) | (ft.dwLowDateTime as u64);
            v / 10_000
        };
        // SAFETY: queries times and memory counters of current process into zeroed local structs.
        unsafe {
            let proc = GetCurrentProcess();
            let (mut create, mut exit, mut kernel, mut user): (
                FILETIME,
                FILETIME,
                FILETIME,
                FILETIME,
            ) = core::mem::zeroed();
            if GetProcessTimes(proc, &mut create, &mut exit, &mut kernel, &mut user) == 0 {
                return Err(-win32_to_errno(GetLastError()));
            }
            let mut pmc: PROCESS_MEMORY_COUNTERS = core::mem::zeroed();
            pmc.cb = core::mem::size_of::<PROCESS_MEMORY_COUNTERS>() as u32;
            let (maxrss, majflt) = if GetProcessMemoryInfo(proc, &mut pmc, pmc.cb) != 0 {
                (
                    (pmc.PeakWorkingSetSize / 1024) as u64,
                    pmc.PageFaultCount as u64,
                )
            } else {
                (0, 0)
            };
            Ok([
                ft_ms(user),
                ft_ms(kernel),
                maxrss,
                0,
                0,
                0,
                0,
                majflt,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
            ])
        }
    }

    pub fn exepath() -> Result<Vec<u8>, c_int> {
        let p = crate::io::program_path(std::env::current_exe().map_err(err_of)?);
        Ok(p.to_string_lossy().into_owned().into_bytes())
    }

    pub fn cpu_info() -> Result<Vec<CpuInfo>, c_int> {
        use windows_sys::Win32::System::SystemInformation::{GetSystemInfo, SYSTEM_INFO};
        // SAFETY: `SYSTEM_INFO` is a plain C struct; `GetSystemInfo` initializes it.
        let mut si: SYSTEM_INFO = unsafe { core::mem::zeroed() };
        // SAFETY: `si` is writable.
        unsafe { GetSystemInfo(&mut si) };
        let count = si.dwNumberOfProcessors.max(1) as usize;
        let model = std::env::var("PROCESSOR_IDENTIFIER")
            .unwrap_or_else(|_| "unknown".to_string())
            .into_bytes();
        Ok((0..count)
            .map(|_| CpuInfo {
                model: model.clone(),
                speed: 0,
                user: 0,
                nice: 0,
                sys: 0,
                idle: 0,
                irq: 0,
            })
            .collect())
    }

    fn mem_status() -> windows_sys::Win32::System::SystemInformation::MEMORYSTATUSEX {
        use windows_sys::Win32::System::SystemInformation::{GlobalMemoryStatusEx, MEMORYSTATUSEX};
        // SAFETY: initializes `dwLength` as required by `GlobalMemoryStatusEx`.
        unsafe {
            let mut ms: MEMORYSTATUSEX = core::mem::zeroed();
            ms.dwLength = core::mem::size_of::<MEMORYSTATUSEX>() as u32;
            GlobalMemoryStatusEx(&mut ms);
            ms
        }
    }

    pub fn get_free_memory() -> u64 {
        mem_status().ullAvailPhys
    }

    pub fn get_total_memory() -> u64 {
        mem_status().ullTotalPhys
    }

    pub fn get_constrained_memory() -> u64 {
        0
    }

    pub fn get_available_memory() -> u64 {
        get_free_memory()
    }

    pub fn interface_addresses() -> Result<Vec<InterfaceAddress>, c_int> {
        use windows_sys::Win32::Foundation::ERROR_BUFFER_OVERFLOW;
        use windows_sys::Win32::NetworkManagement::IpHelper::{
            GAA_FLAG_INCLUDE_PREFIX, GetAdaptersAddresses, IP_ADAPTER_ADDRESSES_LH,
        };
        use windows_sys::Win32::NetworkManagement::Ndis::IfOperStatusUp;
        use windows_sys::Win32::Networking::WinSock::{
            AF_INET, AF_INET6, AF_UNSPEC, SOCKADDR_IN, SOCKADDR_IN6,
        };
        // SAFETY: calls `GetAdaptersAddresses` into a sized buffer, walks linked adapter & unicast
        // lists inside that buffer while alive.
        unsafe {
            let mut size: u32 = 16 * 1024;
            let mut buf = vec![0u8; size as usize];
            let mut rc = GetAdaptersAddresses(
                AF_UNSPEC as u32,
                GAA_FLAG_INCLUDE_PREFIX,
                core::ptr::null(),
                buf.as_mut_ptr() as *mut IP_ADAPTER_ADDRESSES_LH,
                &mut size,
            );
            if rc == ERROR_BUFFER_OVERFLOW {
                buf.resize(size as usize, 0);
                rc = GetAdaptersAddresses(
                    AF_UNSPEC as u32,
                    GAA_FLAG_INCLUDE_PREFIX,
                    core::ptr::null(),
                    buf.as_mut_ptr() as *mut IP_ADAPTER_ADDRESSES_LH,
                    &mut size,
                );
            }
            if rc != 0 {
                return Err(-win32_to_errno(rc));
            }
            let mut out = Vec::new();
            let mut ad = buf.as_ptr() as *const IP_ADAPTER_ADDRESSES_LH;
            while !ad.is_null() {
                let a = &*ad;
                if a.OperStatus == IfOperStatusUp {
                    let mut mac = [0u8; 6];
                    if a.PhysicalAddressLength >= 6 {
                        mac.copy_from_slice(&a.PhysicalAddress[..6]);
                    }
                    let name = if !a.FriendlyName.is_null() {
                        let mut len = 0;
                        while *a.FriendlyName.add(len) != 0 {
                            len += 1;
                        }
                        String::from_utf16_lossy(core::slice::from_raw_parts(a.FriendlyName, len))
                            .into_bytes()
                    } else {
                        Vec::new()
                    };
                    let is_internal = a.IfType == 24; // IF_TYPE_SOFTWARE_LOOPBACK
                    let mut ua = a.FirstUnicastAddress;
                    while !ua.is_null() {
                        let u = &*ua;
                        if !u.Address.lpSockaddr.is_null() {
                            let fam = (*u.Address.lpSockaddr).sa_family;
                            let plen = u.OnLinkPrefixLength;
                            if fam == AF_INET {
                                let sa = &*(u.Address.lpSockaddr as *const SOCKADDR_IN);
                                let mask = if plen == 0 {
                                    0u32
                                } else {
                                    (!0u32).checked_shl(32 - plen.min(32) as u32).unwrap_or(0)
                                };
                                out.push(InterfaceAddress {
                                    name: name.clone(),
                                    phys_addr: mac,
                                    is_internal,
                                    family: AF_INET as c_int,
                                    address: sa.sin_addr.S_un.S_addr.to_ne_bytes().to_vec(),
                                    netmask: mask.to_be_bytes().to_vec(),
                                });
                            } else if fam == AF_INET6 {
                                let sa = &*(u.Address.lpSockaddr as *const SOCKADDR_IN6);
                                let mask = if plen == 0 {
                                    0u128
                                } else {
                                    (!0u128)
                                        .checked_shl(128 - plen.min(128) as u32)
                                        .unwrap_or(0)
                                };
                                out.push(InterfaceAddress {
                                    name: name.clone(),
                                    phys_addr: mac,
                                    is_internal,
                                    family: AF_INET6 as c_int,
                                    address: sa.sin6_addr.u.Byte.to_vec(),
                                    netmask: mask.to_be_bytes().to_vec(),
                                });
                            }
                        }
                        ua = u.Next;
                    }
                }
                ad = a.Next;
            }
            Ok(out)
        }
    }

    static WIN_TITLE: Mutex<Option<Vec<u8>>> = Mutex::new(None);

    pub unsafe fn setup_args(_argc: c_int, argv: *mut *mut c_char) -> *mut *mut c_char {
        argv
    }

    pub fn get_process_title() -> Result<Vec<u8>, c_int> {
        if let Some(t) = WIN_TITLE.lock().unwrap().as_ref() {
            return Ok(t.clone());
        }
        use windows_sys::Win32::System::Console::GetConsoleTitleW;
<<<<<<< branch
        Ok(super::title_from_console(|buf| {
            // SAFETY: `buf` holds `buf.len()` writable `u16` elements.
            unsafe { GetConsoleTitleW(buf.as_mut_ptr(), buf.len() as u32) as usize }
        }))
||||||| base
        let mut buf = vec![0u16; 512];
        // SAFETY: `buf` holds `buf.len()` writable `u16` elements.
        let n = unsafe { GetConsoleTitleW(buf.as_mut_ptr(), buf.len() as u32) } as usize;
        if n == 0 {
            return Ok(Vec::new());
        }
        buf.truncate(n);
        Ok(String::from_utf16_lossy(&buf).into_bytes())
=======
        let mut buf = vec![0u16; 512];
        // SAFETY: `buf` holds `buf.len()` writable `u16` elements.
        // fits: 512 characters
        let n = unsafe { GetConsoleTitleW(buf.as_mut_ptr(), buf.len() as u32) } as usize;
        if n == 0 {
            return Ok(Vec::new());
        }
        buf.truncate(n);
        Ok(String::from_utf16_lossy(&buf).into_bytes())
>>>>>>> main
    }

    pub fn set_process_title(title: &CStr) -> Result<(), c_int> {
        let bytes = title.to_bytes().to_vec();
        let wide = crate::io::utf16_path(&bytes);
        *WIN_TITLE.lock().unwrap() = Some(bytes);
        // SAFETY: `wide` is NUL-terminated UTF-16.
        let _ = unsafe { windows_sys::Win32::System::Console::SetConsoleTitleW(wide.as_ptr()) };
        Ok(())
    }

    pub fn random(buf: &mut [u8]) -> Result<(), c_int> {
        use windows_sys::Win32::Security::Cryptography::{
            BCRYPT_USE_SYSTEM_PREFERRED_RNG, BCryptGenRandom,
        };
        let mut done = 0;
        while done < buf.len() {
            let k = (buf.len() - done).min(u32::MAX as usize);
            // SAFETY: writes `k` random bytes into `buf[done..done + k]`.
            let st = unsafe {
                BCryptGenRandom(
                    core::ptr::null_mut(),
                    buf[done..].as_mut_ptr(),
                    // fits: clipped to `u32::MAX` above
                    k as u32,
                    BCRYPT_USE_SYSTEM_PREFERRED_RNG,
                )
            };
            if st != 0 {
                return Err(UV_ENOSPC);
            }
            done += k;
        }
        Ok(())
    }
}

#[cfg(unix)]
pub use unix_imp::*;
#[cfg(windows)]
pub use win_imp::*;

/// libuv's `MAX_TITLE_LENGTH` (`src/win/util.c`): how much of the console's title, in UTF-16
/// units, libuv reads as the process title.
#[cfg_attr(not(windows), allow(dead_code))]
const MAX_TITLE_LENGTH: usize = 8192;

/// The process title on Windows before any is set: the console's title as `read` writes it into a
/// buffer of [`MAX_TITLE_LENGTH`] units, returning its length (0 when there is none), in UTF-8.
/// v4.37's `getProcessTitle` grows its buffer until the title fits (uv/system.cpp), so all that
/// libuv read comes back, where a fixed 512-unit buffer cut a longer title.
#[cfg_attr(not(windows), allow(dead_code))]
fn title_from_console(read: impl FnOnce(&mut [u16]) -> usize) -> Vec<u8> {
    let mut buf = vec![0u16; MAX_TITLE_LENGTH];
    let n = read(&mut buf).min(buf.len());
    String::from_utf16_lossy(&buf[..n]).into_bytes()
}

#[cfg(test)]
mod tests {
    /// spec 036 FR3: v4.37's `getProcessTitle` returns the whole title libuv reads (on Windows, up
    /// to 8192 units of the console's title), not the first 512 units.
    #[test]
    fn long_console_titles_are_read_whole() {
        let title: Vec<u16> = "λ".repeat(3000).encode_utf16().collect();
        let got = super::title_from_console(|buf| {
            buf[..title.len()].copy_from_slice(&title);
            title.len()
        });
        assert_eq!(got, "λ".repeat(3000).into_bytes());
        assert!(super::title_from_console(|_| 0).is_empty());
    }
}
