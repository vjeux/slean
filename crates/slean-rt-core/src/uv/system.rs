//! `Std.Internal.UV.System`: process and system information, ported from
//! `src/runtime/uv/system.cpp` (Lean 4, Apache 2.0) over the libuv ports of `sys.rs`.

use super::sys;
use super::{
    UV_E2BIG, UV_EINVAL, UV_ENOENT, c_str, io_result_mk_uv_error, mk_except_err, mk_except_ok,
    mk_mt_promise, mk_option_some,
};
use crate::abi;
use crate::lean::*;
use crate::string::mk_string_from_bytes;

/// # Safety
/// The runtime's allocator is set up.
unsafe fn ok_string(r: Result<Vec<u8>, i32>) -> lean_obj_res {
    unsafe {
        match r {
            Ok(s) => lean_io_result_mk_ok(mk_string_from_bytes(&s)),
            Err(e) => io_result_mk_uv_error(e),
        }
    }
}

/// # Safety
/// The runtime's allocator is set up.
unsafe fn ok_u64(v: u64) -> lean_obj_res {
    unsafe { lean_io_result_mk_ok(lean_box_uint64(v)) }
}

/// `Std.Internal.UV.System.getProcessTitle : IO String`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_get_process_title() -> lean_obj_res {
    unsafe { ok_string(sys::get_process_title()) }
}

/// `Std.Internal.UV.System.setProcessTitle : @& String → IO Unit`
///
/// # Safety
/// `title` is a live string object (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_set_process_title(title: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        let Some(t) = c_str(title) else {
            return crate::io::embedded_nul_error(title);
        };
        match sys::set_process_title(t) {
            Ok(()) => lean_io_result_mk_ok(lean_box(0)),
            Err(e) => io_result_mk_uv_error(e),
        }
    }
}

/// `Std.Internal.UV.System.uptime : IO UInt64`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_uptime() -> lean_obj_res {
    unsafe {
        match sys::uptime() {
            Ok(u) => ok_u64(u as u64),
            Err(e) => io_result_mk_uv_error(e),
        }
    }
}

/// `Std.Internal.UV.System.osGetPid : IO UInt64`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_os_getpid() -> lean_obj_res {
    unsafe { ok_u64(libc::getpid() as u64) }
}

/// `Std.Internal.UV.System.osGetPpid : IO UInt64`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_os_getppid() -> lean_obj_res {
    unsafe { ok_u64(libc::getppid() as u64) }
}

/// `Std.Internal.UV.System.cpuInfo : IO (Array CPUInfo)`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_cpu_info() -> lean_obj_res {
    unsafe {
        let infos = match sys::cpu_info() {
            Ok(i) => i,
            Err(e) => return io_result_mk_uv_error(e),
        };
        let arr = lean_alloc_array(infos.len(), infos.len());
        for (i, c) in infos.iter().enumerate() {
            let times = lean_alloc_ctor(0, 0, 40);
            lean_ctor_set_uint64(times, 0, c.user);
            lean_ctor_set_uint64(times, 8, c.nice);
            lean_ctor_set_uint64(times, 16, c.sys);
            lean_ctor_set_uint64(times, 24, c.idle);
            lean_ctor_set_uint64(times, 32, c.irq);
            let info = lean_alloc_ctor(0, 2, 8);
            lean_ctor_set(info, 0, mk_string_from_bytes(&c.model));
            lean_ctor_set(info, 1, times);
            lean_ctor_set_uint64(info, 16, c.speed);
            lean_array_set_core(arr, i, info);
        }
        lean_io_result_mk_ok(arr)
    }
}

/// `Std.Internal.UV.System.cwd : IO String`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_cwd() -> lean_obj_res {
    unsafe { ok_string(sys::cwd()) }
}

/// `Std.Internal.UV.System.chdir : @& String → IO Unit`
///
/// # Safety
/// `path` is a live string object (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_chdir(path: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        let Some(p) = c_str(path) else {
            return crate::io::embedded_nul_error(path);
        };
        match sys::chdir(p) {
            Ok(()) => lean_io_result_mk_ok(lean_box(0)),
            Err(e) => lean_io_result_mk_error(crate::io::lean_decode_uv_error(e, path)),
        }
    }
}

/// `Std.Internal.UV.System.osHomedir : IO String`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_os_homedir() -> lean_obj_res {
    unsafe { ok_string(sys::homedir()) }
}

/// `Std.Internal.UV.System.osTmpdir : IO String`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_os_tmpdir() -> lean_obj_res {
    unsafe { ok_string(Ok(sys::tmpdir())) }
}

/// `Std.Internal.UV.System.osGetPasswd : IO PasswdInfo`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_os_get_passwd() -> lean_obj_res {
    unsafe {
        let p = match sys::get_passwd() {
            Ok(p) => p,
            Err(e) => return io_result_mk_uv_error(e),
        };
        // Lean tests the uid for both ids
        let known = p.uid != u64::MAX;
        let opt = |v: u64| {
            if known {
                mk_option_some(lean_box_uint64(v))
            } else {
                lean_box(0)
            }
        };
        let info = lean_alloc_ctor(0, 5, 0);
        lean_ctor_set(info, 0, mk_string_from_bytes(&p.username));
        lean_ctor_set(info, 1, opt(p.uid));
        lean_ctor_set(info, 2, opt(p.gid));
        lean_ctor_set(info, 3, mk_option_some(mk_string_from_bytes(&p.shell)));
        lean_ctor_set(info, 4, mk_option_some(mk_string_from_bytes(&p.homedir)));
        lean_io_result_mk_ok(info)
    }
}

/// The group `gid` as `osGetGroup` returns it.
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
unsafe fn get_group(gid: libc::gid_t) -> lean_obj_res {
    unsafe {
        let g = match sys::get_group(gid) {
            Ok(g) => g,
            Err(e) if e == UV_ENOENT => return lean_io_result_mk_ok(lean_box(0)),
            Err(e) => return io_result_mk_uv_error(e),
        };
        let mut members = lean_alloc_array(0, 0);
        for m in &g.members {
            members = lean_array_push(members, mk_string_from_bytes(m));
        }
        let info = lean_alloc_ctor(0, 2, 8);
        lean_ctor_set(info, 0, mk_string_from_bytes(&g.name));
        lean_ctor_set(info, 1, members);
        lean_ctor_set_uint64(info, 16, g.gid);
        lean_io_result_mk_ok(mk_option_some(info))
    }
}

slean_version::if_lt_4_37! {
    /// `Std.Internal.UV.System.osGetGroup : UInt64 → IO (Option GroupInfo)` (<= v4.36)
    #[abi]
    pub unsafe extern "C-unwind" fn lean_uv_os_get_group(gid: u64) -> lean_obj_res {
        // SAFETY: `get_group` queries POSIX group info by numeric gid and returns a new IO result.
        unsafe { get_group(gid as libc::gid_t) }
    }
}

/// `Std.Internal.UV.System.osGetGroup : Nat → IO (Option GroupInfo)` (`lean_uv_os_get_group`, Lean
/// v4.37's uv/system.cpp): an id past a group id's range is an error, checked before converting
/// (which would wrap it around to another group).
///
/// # Safety
/// `gid` is a live `Nat` (borrowed).
pub unsafe fn get_group_of_nat(gid: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if !lean_is_scalar(gid) || lean_unbox(gid) > libc::gid_t::MAX as usize {
            return lean_io_result_mk_error(crate::io::lean_mk_io_error_invalid_argument(
                libc::EINVAL as u32,
                crate::string::mk_string("group id out of range"),
            ));
        }
        get_group(lean_unbox(gid) as libc::gid_t)
    }
}

slean_version::if_ge_4_37! {
    /// `Std.Internal.UV.System.osGetGroup : Nat → IO (Option GroupInfo)` (v4.37): [`get_group_of_nat`].
    #[abi]
    pub unsafe extern "C-unwind" fn lean_uv_os_get_group(gid: b_lean_obj_arg) -> lean_obj_res {
        // SAFETY: Lean's C ABI guarantees `gid` is a valid borrowed `Nat` object.
        unsafe { get_group_of_nat(gid) }
    }
}

/// `Std.Internal.UV.System.osEnviron : IO (Array (String × String))`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_os_environ() -> lean_obj_res {
    unsafe {
        let mut arr = lean_alloc_array(0, 0);
        for (k, v) in sys::environ_items() {
            let pair = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(pair, 0, mk_string_from_bytes(&k));
            lean_ctor_set(pair, 1, mk_string_from_bytes(&v));
            arr = lean_array_push(arr, pair);
        }
        lean_io_result_mk_ok(arr)
    }
}

/// `Std.Internal.UV.System.osGetenv : @& String → IO (Option String)`
///
/// # Safety
/// `name` is a live string object (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_os_getenv(name: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        let Some(n) = c_str(name) else {
            return lean_io_result_mk_ok(lean_box(0));
        };
        match sys::getenv(n) {
            Ok(v) => lean_io_result_mk_ok(mk_option_some(mk_string_from_bytes(&v))),
            Err(e) if e == UV_ENOENT => lean_io_result_mk_ok(lean_box(0)),
            Err(e) => io_result_mk_uv_error(e),
        }
    }
}

/// `Std.Internal.UV.System.osSetenv : @& String → @& String → IO Unit`
///
/// # Safety
/// `name` and `value` are live string objects (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_os_setenv(
    name: b_lean_obj_arg,
    value: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        let Some(n) = c_str(name) else {
            return crate::io::embedded_nul_error(name);
        };
        let Some(v) = c_str(value) else {
            return crate::io::embedded_nul_error(value);
        };
        match sys::setenv(n, v) {
            Ok(()) => lean_io_result_mk_ok(lean_box(0)),
            Err(e) => io_result_mk_uv_error(e),
        }
    }
}

/// `Std.Internal.UV.System.osUnsetenv : @& String → IO Unit`
///
/// # Safety
/// `name` is a live string object (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_os_unsetenv(name: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        let Some(n) = c_str(name) else {
            return crate::io::embedded_nul_error(name);
        };
        match sys::unsetenv(n) {
            Ok(()) => lean_io_result_mk_ok(lean_box(0)),
            Err(e) => io_result_mk_uv_error(e),
        }
    }
}

/// `Std.Internal.UV.System.osGetHostname : IO String`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_os_gethostname() -> lean_obj_res {
    unsafe { ok_string(sys::gethostname()) }
}

/// An invalid-argument error (`EINVAL`) with its own message.
unsafe fn invalid_argument(msg: &str) -> lean_obj_res {
    // SAFETY: allocates a fresh Lean `String` and `IO.Error.invalidArgument` result.
    unsafe {
        lean_io_result_mk_error(crate::io::lean_mk_io_error_invalid_argument(
            libc::EINVAL as u32,
            crate::string::mk_string(msg),
        ))
    }
}

/// v4.37 (uv/system.cpp; spec 036 FR3): a process id past `pid_t`'s range is refused, where v4.36
/// truncated it to another process's.
unsafe fn pid_range_error(pid: u64) -> Option<lean_obj_res> {
    if slean_version::LEAN_MINOR >= 37 && pid > libc::pid_t::MAX as u64 {
        // SAFETY: allocates the error.
        return Some(unsafe { invalid_argument("process id out of range") });
    }
    None
}

/// `Std.Internal.UV.System.osGetPriority : UInt64 → IO Int64`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_os_getpriority(pid: u64) -> lean_obj_res {
    unsafe {
        if let Some(e) = pid_range_error(pid) {
            return e;
        }
        match sys::getpriority(pid as i32) {
            Ok(p) => ok_u64(p as i64 as u64),
            Err(e) => io_result_mk_uv_error(e),
        }
    }
}

/// `Std.Internal.UV.System.osSetPriority : UInt64 → Int64 → IO Unit`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_os_setpriority(pid: u64, priority: i64) -> lean_obj_res {
    unsafe {
        if let Some(e) = pid_range_error(pid) {
            return e;
        }
        if priority < i32::MIN as i64 || priority > i32::MAX as i64 {
            if slean_version::LEAN_MINOR >= 37 {
                return invalid_argument("priority out of range");
            }
            return io_result_mk_uv_error(UV_EINVAL);
        }
        match sys::setpriority(pid as i32, priority as i32) {
            Ok(()) => lean_io_result_mk_ok(lean_box(0)),
            Err(e) => io_result_mk_uv_error(e),
        }
    }
}

/// `Std.Internal.UV.System.osUname : IO UnameInfo`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_os_uname() -> lean_obj_res {
    unsafe {
        let u = match sys::uname() {
            Ok(u) => u,
            Err(e) => return io_result_mk_uv_error(e),
        };
        let r = lean_alloc_ctor(0, 4, 0);
        lean_ctor_set(r, 0, mk_string_from_bytes(&u.sysname));
        lean_ctor_set(r, 1, mk_string_from_bytes(&u.release));
        lean_ctor_set(r, 2, mk_string_from_bytes(&u.version));
        lean_ctor_set(r, 3, mk_string_from_bytes(&u.machine));
        lean_io_result_mk_ok(r)
    }
}

/// `Std.Internal.UV.System.hrtime : IO UInt64`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_hrtime() -> lean_obj_res {
    unsafe { ok_u64(sys::hrtime()) }
}

/// `Std.Internal.UV.System.random : UInt64 → IO (IO.Promise (Except IO.Error ByteArray))`: the
/// bytes are produced right away (libuv produces them on its thread pool).
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_random(size: u64) -> lean_obj_res {
    unsafe {
        // libuv rejects larger requests with `UV_E2BIG`
        if size > 0x7FFF_FFFF {
            return io_result_mk_uv_error(UV_E2BIG);
        }
        let promise = mk_mt_promise();
        let arr = lean_alloc_sarray(1, 0, size as usize);
        let buf = core::slice::from_raw_parts_mut(lean_sarray_cptr(arr), size as usize);
        let res = match sys::random(buf) {
            Ok(()) => {
                lean_sarray_set_size(arr, size as usize);
                mk_except_ok(arr)
            }
            Err(e) => {
                lean_dec(arr);
                mk_except_err(crate::io::lean_decode_uv_error(e, core::ptr::null_mut()))
            }
        };
        super::promise_resolve(res, promise);
        lean_io_result_mk_ok(promise)
    }
}

/// `Std.Internal.UV.System.getrusage : IO RUsage`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_getrusage() -> lean_obj_res {
    unsafe {
        let u = match sys::getrusage() {
            Ok(u) => u,
            Err(e) => return io_result_mk_uv_error(e),
        };
        let ms = |t: libc::timeval| t.tv_sec as u64 * 1000 + t.tv_usec as u64 / 1000;
        let fields = [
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
        ];
        let r = lean_alloc_ctor(0, 0, 16 * 8);
        for (i, v) in fields.into_iter().enumerate() {
            lean_ctor_set_uint64(r, (i * 8) as u32, v);
        }
        lean_io_result_mk_ok(r)
    }
}

/// `Std.Internal.UV.System.exePath : IO String`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_exepath() -> lean_obj_res {
    unsafe { ok_string(sys::exepath()) }
}

/// `Std.Internal.UV.System.freeMemory : IO UInt64`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_get_free_memory() -> lean_obj_res {
    unsafe { ok_u64(sys::get_free_memory()) }
}

/// `Std.Internal.UV.System.totalMemory : IO UInt64`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_get_total_memory() -> lean_obj_res {
    unsafe { ok_u64(sys::get_total_memory()) }
}

/// `Std.Internal.UV.System.constrainedMemory : IO UInt64`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_get_constrained_memory() -> lean_obj_res {
    unsafe { ok_u64(sys::get_constrained_memory()) }
}

/// `Std.Internal.UV.System.availableMemory : IO UInt64`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_get_available_memory() -> lean_obj_res {
    unsafe { ok_u64(sys::get_available_memory()) }
}
