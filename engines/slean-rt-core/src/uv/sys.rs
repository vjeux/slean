//! The libuv system-information functions that Lean's bindings use, ported to Rust from libuv
//! 1.53.0 (`src/unix/core.c`, `linux.c`, `darwin.c`, `proctitle.c`, `procfs-exepath.c`,
//! `random-getrandom.c`, `src/win/util.c`; MIT license, see `LICENSE-libuv`). Results and error
//! codes follow libuv's.

use super::UV_ENOENT;
use core::ffi::{CStr, c_int};
use slean_base::sync::Mutex;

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
    pub shell: Option<Vec<u8>>,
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

/// The process's title, once there is one.
pub static TITLE: Mutex<Option<Title>> = Mutex::new(None);

/// The priority that Windows has for `priority`: it knows six classes, for each of which libuv has one number (`uv_os_setpriority`, `uv_os_getpriority`).
#[cfg(any(windows, test))]
fn of_its_class(priority: i32) -> i32 {
    match priority {
        ..-14 => -20,
        ..-7 => -14,
        ..0 => -7,
        ..10 => 0,
        ..19 => 10,
        _ => 19,
    }
}

#[cfg(unix)]
mod unix_imp {
    use super::*;
    use crate::uv::{UV_E2BIG, UV_EINVAL, uv_errno};
    use core::ffi::c_char;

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
        use std::os::unix::ffi::OsStrExt as _;
        let value = slean_base::env::any(std::ffi::OsStr::from_bytes(name.to_bytes()));
        let bytes = std::ffi::OsString::into_encoded_bytes;
        value.map(bytes).ok_or(UV_ENOENT)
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
                    shell: Some(cstr_bytes(pw.pw_shell)),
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
    pub fn tmpdir() -> Result<Vec<u8>, c_int> {
        let mut v = tmpdir_variable();
        if v.len() > 1 && v.last() == Some(&b'/') {
            v.pop();
        }
        Ok(v)
    }

    /// [`tmpdir`] as its variable has it.
    fn tmpdir_variable() -> Vec<u8> {
        [c"TMPDIR", c"TMP", c"TEMP", c"TEMPDIR"]
            .iter()
            .find_map(|n| getenv(n).ok())
            .unwrap_or_else(|| b"/tmp".to_vec())
    }

    /// [`tmpdir`] into a buffer of `size` bytes, which is too small for its variable and the NUL after it, or isn't.
    pub fn tmpdir_within(size: usize) -> Result<Vec<u8>, c_int> {
        match tmpdir_variable().len() < size {
            true => tmpdir(),
            false => Err(crate::uv::UV_ENOBUFS),
        }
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
            slean_os::abort();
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

        pub fn cpu_info() -> Result<Vec<CpuInfo>, c_int> {
            let model =
                sysctl_bytes(c"machdep.cpu.brand_string").unwrap_or_else(|| b"unknown".to_vec());
            let speed = sysctl_u64(c"hw.cpufrequency").unwrap_or(0) / 1_000_000;
            let each = slean_os::each_processor().ok_or(crate::uv::UV_EINVAL)?;
            let of = |p: [u32; 4]| {
                let ms = |state: c_int| u64::from(p[state as usize]) * 10;
                CpuInfo {
                    model: model.clone(),
                    speed,
                    user: ms(libc::CPU_STATE_USER),
                    nice: ms(libc::CPU_STATE_NICE),
                    sys: ms(libc::CPU_STATE_SYSTEM),
                    idle: ms(libc::CPU_STATE_IDLE),
                    irq: 0,
                }
            };
            Ok(each.into_iter().map(of).collect())
        }
    }
    #[cfg(target_os = "macos")]
    pub use darwin::cpu_info;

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

    /// The process's title: where the system had the command line, as much of it as is one now, and its room.
    pub struct Title {
        str: usize,
        len: usize,
        cap: usize,
    }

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
            *TITLE.lock().unwrap() = Some(Title {
                str: first,
                len: lens[0] - 1,
                cap,
            });
            new_argv
        }
    }

    pub fn get_process_title(title: &Mutex<Option<Title>>) -> Result<Vec<u8>, c_int> {
        let g = title.lock().unwrap();
        let Some(pt) = g.as_ref() else {
            return Err(crate::uv::UV_ENOBUFS);
        };
        // SAFETY: `pt.str..pt.str+pt.len` is the process argv buffer owned by `title`.
        Ok(unsafe { core::slice::from_raw_parts(pt.str as *const u8, pt.len) }.to_vec())
    }

    pub fn set_process_title(title: &Mutex<Option<Title>>, to: &CStr) -> Result<(), c_int> {
        let mut g = title.lock().unwrap();
        let Some(pt) = g.as_mut() else {
            return Err(crate::uv::UV_ENOBUFS);
        };
        let t = to.to_bytes();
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
    use crate::uv::{UV_EINVAL, UV_ENOSPC};
    use crate::win_errors::uv_errno;
    use core::ffi::c_char;

    fn err_of(e: std::io::Error) -> c_int {
        -crate::frame::uv_errno_of(&e)
    }

    /// libuv's `uv_os_getppid` there: what the kernel says of this process, all ones where it says nothing.
    pub fn getppid() -> u64 {
        use windows_sys::Wdk::System::Threading::{
            NtQueryInformationProcess, ProcessBasicInformation,
        };
        use windows_sys::Win32::System::Threading::{GetCurrentProcess, PROCESS_BASIC_INFORMATION};
        let mut of = PROCESS_BASIC_INFORMATION::default();
        // fits: a structure of 48 bytes
        let size = size_of_val(&of) as u32;
        // SAFETY: the kernel writes at most `size` bytes to `of`, which has them.
        let status = unsafe {
            NtQueryInformationProcess(
                GetCurrentProcess(),
                ProcessBasicInformation,
                (&raw mut of).cast(),
                size,
                core::ptr::null_mut(),
            )
        };
        match status >= 0 {
            // (a process's number has 32 bits)
            true => of.InheritedFromUniqueProcessId as u32 as u64,
            false => u64::MAX,
        }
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
            return r.map_err(|code| -uv_errno(code as u32));
        }
        std::env::set_current_dir(in_utf16(dir)?).map_err(err_of)?;
        // (Windows keeps each drive's directory as a variable, and leaves it to programs to say it there)
        let now = cwd()?;
        if let [letter, b':', ..] = now[..]
            && letter.is_ascii_alphabetic()
            && let Ok(now) = std::ffi::CString::new(now)
        {
            let drive = [b'=', letter.to_ascii_uppercase(), b':', 0];
            let drive = CStr::from_bytes_with_nul(&drive).expect("its only zero");
            let _ = setenv(drive, &now);
        }
        Ok(())
    }

    /// `text` as libuv reads it for Windows.
    fn in_utf16(text: &CStr) -> Result<std::ffi::OsString, c_int> {
        use std::os::windows::ffi::OsStringExt as _;
        let units = slean_base::utf8::wtf8(text.to_bytes()).ok_or(UV_EINVAL)?;
        Ok(std::ffi::OsString::from_wide(&units))
    }

    pub fn getenv(name: &CStr) -> Result<Vec<u8>, c_int> {
        let value = slean_base::env::any(&in_utf16(name)?);
        let bytes = std::ffi::OsString::into_encoded_bytes;
        value.map(bytes).ok_or(UV_ENOENT)
    }

    pub fn setenv(name: &CStr, value: &CStr) -> Result<(), c_int> {
        set_variable(name, Some(value))
    }

    pub fn unsetenv(name: &CStr) -> Result<(), c_int> {
        set_variable(name, None)
    }

    /// (std would end the program where Windows refuses a name)
    fn set_variable(name: &CStr, value: Option<&CStr>) -> Result<(), c_int> {
        use std::os::windows::ffi::OsStrExt as _;
        let units = |text: &CStr| -> Result<Vec<u16>, c_int> {
            Ok(in_utf16(text)?.encode_wide().chain([0]).collect())
        };
        let (name, value) = (units(name)?, value.map(units).transpose()?);
        let value = value.as_ref().map_or(core::ptr::null(), |v| v.as_ptr());
        // SAFETY: each ends with a zero; Windows lets one thread at a time at its variables.
        unsafe {
            use windows_sys::Win32::System::Environment::SetEnvironmentVariableW;
            match SetEnvironmentVariableW(name.as_ptr(), value) {
                0 => Err(-uv_errno(windows_sys::Win32::Foundation::GetLastError())),
                _ => Ok(()),
            }
        }
    }

    pub fn environ_items() -> Vec<(Vec<u8>, Vec<u8>)> {
        slean_base::env::all()
            .map(|(k, v)| (k.into_encoded_bytes(), v.into_encoded_bytes()))
            .collect()
    }

    /// `uv_os_get_passwd`: what Windows has of the user, whatever the variables say.
    pub fn get_passwd() -> Result<Passwd, c_int> {
        use std::os::windows::io::{AsRawHandle as _, FromRawHandle as _, OwnedHandle};
        use windows_sys::Win32::Foundation::GetLastError;
        use windows_sys::Win32::Security::TOKEN_READ;
        use windows_sys::Win32::System::Threading::{GetCurrentProcess, OpenProcessToken};
        use windows_sys::Win32::System::WindowsProgramming::GetUserNameW;
        use windows_sys::Win32::UI::Shell::GetUserProfileDirectoryW;
        // SAFETY: the token is owned once it's made, and each text is written to a buffer of the length that's said.
        let (homedir, username) = unsafe {
            let failed = || Err(-uv_errno(GetLastError()));
            let mut token = core::ptr::null_mut();
            if OpenProcessToken(GetCurrentProcess(), TOKEN_READ, &mut token) == 0 {
                return failed();
            }
            let token = OwnedHandle::from_raw_handle(token);
            let (token, mut size) = (token.as_raw_handle(), 0);
            GetUserProfileDirectoryW(token, core::ptr::null_mut(), &mut size);
            let mut dir = vec![0; size as usize];
            if GetUserProfileDirectoryW(token, dir.as_mut_ptr(), &mut size) == 0 {
                return failed();
            }
            // (`UNLEN`, and a zero)
            let (mut name, mut size) = ([0; 257], 257);
            if GetUserNameW(name.as_mut_ptr(), &mut size) == 0 {
                return failed();
            }
            (text(&dir), text(&name))
        };
        Ok(Passwd {
            username: username.into_bytes(),
            uid: u64::MAX,
            gid: u64::MAX,
            shell: None,
            homedir: homedir.into_bytes(),
        })
    }

    pub fn get_group(_gid: Gid) -> Result<Group, c_int> {
        // libuv returns `UV_ENOTSUP` on Windows for `uv_os_get_group`.
        Err(-libc::ENOTSUP)
    }

    /// `uv_os_homedir`: `%USERPROFILE%`, which is none if it's shorter than a drive's name, or what Windows has.
    pub fn homedir() -> Result<Vec<u8>, c_int> {
        match getenv(c"USERPROFILE") {
            Err(UV_ENOENT) => get_passwd().map(|p| p.homedir),
            Ok(dir) if dir.len() < 3 => Err(UV_ENOENT),
            dir => dir,
        }
    }

    /// `uv_os_tmpdir`, by `GetTempPathW` as there. (std asks `GetTempPath2W`, which has another directory for the system's own programs.)
    pub fn tmpdir() -> Result<Vec<u8>, c_int> {
        // (as long as such a path can be, and a zero)
        let mut path = [0; 262];
        // SAFETY: a place for that many letters.
        let len = unsafe {
            windows_sys::Win32::Storage::FileSystem::GetTempPathW(262, path.as_mut_ptr())
        };
        if len == 0 {
            // SAFETY: nothing is asked of the caller.
            return Err(-uv_errno(unsafe {
                windows_sys::Win32::Foundation::GetLastError()
            }));
        }
        let mut s = text(&path).into_bytes();
        if s.len() != 3 && s.last() == Some(&b'\\') {
            s.pop();
        }
        Ok(s)
    }

    pub fn gethostname() -> Result<Vec<u8>, c_int> {
        super::super::net_os::ensure_winsock();
        // (`UV_MAXHOSTNAMESIZE`)
        let mut name = [0; 257];
        // SAFETY: a place for that many letters.
        let r = unsafe {
            windows_sys::Win32::Networking::WinSock::GetHostNameW(name.as_mut_ptr(), 257)
        };
        match r {
            0 => Ok(text(&name).into_bytes()),
            _ => Err(super::super::net_os::uv_sock_errno()),
        }
    }

    /// The error of a process that `OpenProcess` gives no handle of, for `why`: there's none by that id where Windows calls its argument wrong
    /// (`uv__get_handle`).
    fn no_process(why: u32) -> c_int {
        match why {
            windows_sys::Win32::Foundation::ERROR_INVALID_PARAMETER => -libc::ESRCH,
            _ => -uv_errno(why),
        }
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
                    return Err(no_process(GetLastError()));
                }
                (h, true)
            };
            let cls = GetPriorityClass(h);
            let err = if cls == 0 { GetLastError() } else { 0 };
            if owned {
                CloseHandle(h);
            }
            if cls == 0 {
                return Err(-uv_errno(err));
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
        let cls = match super::of_its_class(priority) {
            -20 => REALTIME_PRIORITY_CLASS,
            -14 => HIGH_PRIORITY_CLASS,
            -7 => ABOVE_NORMAL_PRIORITY_CLASS,
            0 => NORMAL_PRIORITY_CLASS,
            10 => BELOW_NORMAL_PRIORITY_CLASS,
            _ => IDLE_PRIORITY_CLASS,
        };
        // SAFETY: updates priority class of current or opened process handle.
        unsafe {
            let (h, owned) = if pid == 0 {
                (GetCurrentProcess(), false)
            } else {
                let h = OpenProcess(PROCESS_SET_INFORMATION, 0, pid as u32);
                if h.is_null() {
                    return Err(no_process(GetLastError()));
                }
                (h, true)
            };
            let ok = SetPriorityClass(h, cls);
            let err = if ok == 0 { GetLastError() } else { 0 };
            if owned {
                CloseHandle(h);
            }
            if ok == 0 {
                return Err(-uv_errno(err));
            }
            Ok(())
        }
    }

    /// `wide` up to its zero, as a string.
    fn text(wide: &[u16]) -> String {
        let end = wide.iter().position(|&c| c == 0).unwrap_or(wide.len());
        String::from_utf16_lossy(&wide[..end])
    }

    /// What the key `key` of this machine's has in the registry under the name `value`, a string or a number (`kind`), written into `to`; or Windows' number for
    /// the error.
    fn registered<T>(key: &str, value: &str, kind: u32, to: &mut [T]) -> Result<(), u32> {
        use windows_sys::Win32::System::Registry::{HKEY_LOCAL_MACHINE, RegGetValueW};
        let (key, value) = (
            crate::io::utf16_path(key.as_bytes()),
            crate::io::utf16_path(value.as_bytes()),
        );
        // fits: a few hundred bytes
        let mut size = size_of_val(to) as u32;
        // SAFETY: two strings with a zero at their ends, and a place of `size` bytes, for numbers of which any bytes are one.
        let r = unsafe {
            RegGetValueW(
                HKEY_LOCAL_MACHINE,
                key.as_ptr(),
                value.as_ptr(),
                kind,
                core::ptr::null_mut(),
                to.as_mut_ptr().cast(),
                &mut size,
            )
        };
        if r == 0 { Ok(()) } else { Err(r) }
    }

    /// `uv_os_uname` of libuv's win/util.c, compiled by MinGW, as official Lean's is.
    pub fn uname() -> Result<Uname, c_int> {
        use windows_sys::Win32::System::Registry::RRF_RT_REG_SZ;
        use windows_sys::Win32::System::SystemInformation::OSVERSIONINFOW;
        let mut of = OSVERSIONINFOW {
            // fits: the size of a structure
            dwOSVersionInfoSize: size_of::<OSVERSIONINFOW>() as u32,
            ..Default::default()
        };
        // SAFETY: a structure that has its own size in it.
        unsafe { windows_sys::Wdk::System::SystemServices::RtlGetVersion(&mut of) };
        let (major, minor, build) = (of.dwMajorVersion, of.dwMinorVersion, of.dwBuildNumber);
        let mut name = [0; 256];
        let key = r"SOFTWARE\Microsoft\Windows NT\CurrentVersion";
        let mut version = match registered(key, "ProductName", RRF_RT_REG_SZ, &mut name) {
            Ok(()) => text(&name),
            Err(_) => String::new(),
        };
        // (Windows 11 calls itself 10 there)
        if (major, build >= 22000) == (10, true)
            && let Some(rest) = version.strip_prefix("Windows 10")
        {
            version = format!("Windows 11{rest}");
        }
        let pack = text(&of.szCSDVersion);
        if !pack.is_empty() {
            let between = if version.is_empty() { "" } else { " " };
            version = format!("{version}{between}{pack}");
        }
        Ok(Uname {
            sysname: format!("MINGW32_NT-{major}.{minor}").into_bytes(),
            release: format!("{major}.{minor}.{build}").into_bytes(),
            version: version.into_bytes(),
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
        use windows_sys::Win32::System::Threading::{
            GetCurrentProcess, GetProcessIoCounters, GetProcessTimes, IO_COUNTERS,
        };
        let ft_ms = |ft: FILETIME| -> u64 {
            let v = ((ft.dwHighDateTime as u64) << 32) | (ft.dwLowDateTime as u64);
            // (libuv takes the hours of a day out of it, and leaves the days)
            v / 10_000 % 86_400_000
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
                return Err(-uv_errno(GetLastError()));
            }
            let mut pmc: PROCESS_MEMORY_COUNTERS = core::mem::zeroed();
            pmc.cb = core::mem::size_of::<PROCESS_MEMORY_COUNTERS>() as u32;
            let mut io = IO_COUNTERS::default();
            if GetProcessMemoryInfo(proc, &mut pmc, pmc.cb) == 0
                || GetProcessIoCounters(proc, &mut io) == 0
            {
                return Err(-uv_errno(GetLastError()));
            }
            let maxrss = (pmc.PeakWorkingSetSize / 1024) as u64;
            let majflt = pmc.PageFaultCount as u64;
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
                io.ReadOperationCount,
                io.WriteOperationCount,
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

    /// `uv_cpu_info`: the processors of this process's group, their speed and name by the registry, and what each has done by the kernel.
    pub fn cpu_info() -> Result<Vec<CpuInfo>, c_int> {
        use windows_sys::Wdk::System::SystemInformation::{
            NtQuerySystemInformation, SystemProcessorPerformanceInformation,
        };
        use windows_sys::Win32::Foundation::RtlNtStatusToDosError;
        use windows_sys::Win32::System::Registry::{RRF_RT_REG_DWORD, RRF_RT_REG_SZ};
        use windows_sys::Win32::System::WindowsProgramming::SYSTEM_PROCESSOR_PERFORMANCE_INFORMATION;
        // (a group has 64 at most)
        let mut done = vec![SYSTEM_PROCESSOR_PERFORMANCE_INFORMATION::default(); 64];
        // fits: 64 times 48 bytes
        let (size, mut had) = (size_of_val(&done[..]) as u32, 0);
        // SAFETY: a place of that size, which the kernel writes at most.
        unsafe {
            let (what, to) = (
                SystemProcessorPerformanceInformation,
                done.as_mut_ptr().cast(),
            );
            let status = NtQuerySystemInformation(what, to, size, &mut had);
            if status < 0 {
                return Err(-uv_errno(RtlNtStatusToDosError(status)));
            }
        }
        done.truncate(had as usize / size_of_val(&done[0]));
        // (from parts of 100 ns to milliseconds)
        let ms = |of: i64| of.cast_unsigned() / 10_000;
        let of = |(i, done): (usize, &SYSTEM_PROCESSOR_PERFORMANCE_INFORMATION)| {
            let key = format!(r"HARDWARE\DESCRIPTION\System\CentralProcessor\{i}");
            let (mut speed, mut name) = ([0u32], [0; 256]);
            registered(&key, "~MHz", RRF_RT_REG_DWORD, &mut speed)?;
            registered(&key, "ProcessorNameString", RRF_RT_REG_SZ, &mut name)?;
            Ok(CpuInfo {
                model: text(&name).into_bytes(),
                speed: u64::from(speed[0]),
                user: ms(done.UserTime),
                nice: 0,
                // (the kernel's time has the idle one in it)
                sys: ms(done.KernelTime.wrapping_sub(done.IdleTime)),
                idle: ms(done.IdleTime),
                irq: ms(done.Reserved1[1]),
            })
        };
        let all: Result<Vec<CpuInfo>, u32> = done.iter().enumerate().map(of).collect();
        all.map_err(|why| -uv_errno(why))
    }

    pub fn interface_addresses() -> Result<Vec<InterfaceAddress>, c_int> {
        use windows_sys::Win32::Foundation::{
            ERROR_ADDRESS_NOT_ASSOCIATED, ERROR_BUFFER_OVERFLOW, ERROR_INVALID_PARAMETER,
            ERROR_NO_DATA,
        };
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
            match rc {
                0 => {}
                // (no adapter: no address)
                ERROR_NO_DATA => return Ok(Vec::new()),
                ERROR_ADDRESS_NOT_ASSOCIATED => return Err(-libc::EAGAIN),
                ERROR_INVALID_PARAMETER => return Err(crate::uv::UV_ENOBUFS),
                _ => return Err(-uv_errno(rc)),
            }
            let mut out = Vec::new();
            let mut ad = buf.as_ptr() as *const IP_ADAPTER_ADDRESSES_LH;
            while !ad.is_null() {
                let a = &*ad;
                if a.OperStatus == IfOperStatusUp {
                    let mut mac = [0u8; 6];
                    if a.PhysicalAddressLength == 6 {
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

    /// The process's title, as it was set.
    pub type Title = Vec<u8>;

    pub unsafe fn setup_args(_argc: c_int, argv: *mut *mut c_char) -> *mut *mut c_char {
        argv
    }

    /// `uv_get_process_title`: the title that was set, or the program's path, whatever title the console has. (Lean v4.37 asks with more room until it fits, `uv/system.cpp`; before, it had 512 bytes.)
    pub fn get_process_title(title: &Mutex<Option<Title>>) -> Result<Vec<u8>, c_int> {
        let set = title.lock().unwrap().clone();
        set.map_or_else(exepath, Ok)
    }

    pub fn set_process_title(title: &Mutex<Option<Title>>, to: &CStr) -> Result<(), c_int> {
        use std::os::windows::ffi::OsStrExt as _;
        // (Windows has so many letters of it at most, `MAX_TITLE_LENGTH`)
        let letters = in_utf16(to)?;
        let units: Vec<u16> = letters.encode_wide().take(8191).chain([0]).collect();
        // SAFETY: it ends with a zero.
        if unsafe { windows_sys::Win32::System::Console::SetConsoleTitleW(units.as_ptr()) } == 0 {
            return Err(err_of(std::io::Error::last_os_error()));
        }
        *title.lock().unwrap() = Some(to.to_bytes().to_vec());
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

#[cfg(test)]
mod tests {
    /// spec 010 FR1: Windows has six classes of priority. libuv makes one of each of Unix' forty numbers and says one number for each class (libuv 1.48.0,
    /// `src/win/util.c`, with `UV_PRIORITY_HIGHEST` = -20, `HIGH` = -14, `ABOVE_NORMAL` = -7, `NORMAL` = 0, `BELOW_NORMAL` = 10 and `LOW` = 19).
    #[test]
    fn windows_has_six_priorities() {
        let classes = [
            (-20..=-15, -20),
            (-14..=-8, -14),
            (-7..=-1, -7),
            (0..=9, 0),
            (10..=18, 10),
            (19..=19, 19),
        ];
        assert_eq!(
            classes
                .iter()
                .map(|(of, _)| of.clone().count())
                .sum::<usize>(),
            40
        );
        for (of, says) in classes {
            for priority in of {
                assert_eq!(super::of_its_class(priority), says, "{priority}");
            }
        }
    }
}
