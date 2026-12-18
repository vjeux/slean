//! What differs between the systems the runtime runs on (Linux, Darwin/macOS, Windows): the calling
//! thread's `errno` cell, descriptors made close-on-exec and non-blocking, process-wide dynamic
//! symbol lookup, and zero-initialized C structs.

use core::ffi::{CStr, c_int, c_void};

/// The calling thread's `errno` cell (`__errno_location` on Linux, `__error` on Darwin, `_errno`
/// on Windows UCRT).
#[cfg(target_os = "linux")]
pub(crate) use libc::__errno_location as errno_location;
#[cfg(target_os = "macos")]
pub(crate) use libc::__error as errno_location;
#[cfg(target_os = "windows")]
unsafe extern "C" {
    #[link_name = "_errno"]
    pub(crate) fn errno_location() -> *mut c_int;
}

/// `mkostemp(template, flags)`: in Darwin's libc (since macOS 10.12) but not in the `libc`
/// crate's Darwin bindings.
#[cfg(target_os = "linux")]
pub(crate) use libc::mkostemp;
#[cfg(target_os = "macos")]
unsafe extern "C" {
    pub(crate) fn mkostemp(template: *mut core::ffi::c_char, flags: c_int) -> c_int;
}

/// Whether no process with `pid` is currently running on this machine.
pub fn process_exited(pid: u32) -> bool {
    if pid == 0 {
        return true;
    }
    #[cfg(unix)]
    // SAFETY: `kill(pid, 0)` checks process existence without sending a signal.
    unsafe {
        match i32::try_from(pid) {
            Ok(p) if p > 0 => libc::kill(p, 0) == -1 && crate::io::errno() == libc::ESRCH,
            _ => true,
        }
    }
    #[cfg(windows)]
    // SAFETY: queries `pid`'s exit code via `OpenProcess` + `GetExitCodeProcess` and closes the handle.
    unsafe {
        use windows_sys::Win32::Foundation::{CloseHandle, ERROR_INVALID_PARAMETER, GetLastError};
        use windows_sys::Win32::System::Threading::{
            GetExitCodeProcess, OpenProcess, PROCESS_QUERY_LIMITED_INFORMATION,
        };
        const STILL_ACTIVE: u32 = 259;
        let h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, 0, pid);
        if h.is_null() {
            return GetLastError() == ERROR_INVALID_PARAMETER;
        }
        let mut code: u32 = 0;
        let ok = GetExitCodeProcess(h, &mut code) != 0;
        CloseHandle(h);
        ok && code != STILL_ACTIVE
    }
}

/// Process-wide dynamic symbol lookup (`dlsym(RTLD_DEFAULT, name)` on Unix; `GetProcAddress` on
/// the current executable and loaded modules on Windows, spec 035 FR11).
///
/// # Safety
/// `name` is a valid NUL-terminated C symbol name.
pub unsafe fn lookup_process_symbol(name: &CStr) -> *mut c_void {
    #[cfg(unix)]
    // SAFETY: a lookup of a NUL-terminated name in the global scope.
    unsafe {
        libc::dlsym(libc::RTLD_DEFAULT, name.as_ptr())
    }
    #[cfg(windows)]
    // SAFETY: queries slean's in-process Windows symbol table (`slean_win_symtab_lookup`, spec 035
    // FR11) first, then the current process's executable and loaded module handles with `name`;
    // the table's module is found from an address in its image (FROM_ADDRESS), without a
    // reference to release (UNCHANGED_REFCOUNT).
    unsafe {
        use std::sync::OnceLock;
        use windows_sys::Win32::System::LibraryLoader::{
            GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS, GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT,
            GetModuleHandleExW, GetModuleHandleW, GetProcAddress,
        };
        use windows_sys::Win32::System::ProcessStatus::EnumProcessModules;
        use windows_sys::Win32::System::Threading::GetCurrentProcess;
        type WinSymtabLookup = unsafe extern "C" fn(*const std::ffi::c_char) -> *mut c_void;
        static SYMTAB: OnceLock<Option<WinSymtabLookup>> = OnceLock::new();
        // The table is in the image that holds this code: the executable, or slean's
        // libleanshared.dll in a program that imports Lean (spec 035 FR10).
        let lookup = *SYMTAB.get_or_init(|| {
            let mut own = core::ptr::null_mut();
            let at = lookup_process_symbol as *const ();
            let flags = GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS
                | GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT;
            if GetModuleHandleExW(flags, at.cast(), &mut own) == 0 || own.is_null() {
                return None;
            }
            GetProcAddress(own, c"slean_win_symtab_lookup".as_ptr().cast())
                .map(|p| core::mem::transmute::<_, WinSymtabLookup>(p))
        });
        if let Some(f) = lookup {
            let p = f(name.as_ptr());
            if !p.is_null() {
                return p;
            }
        }
        let main = GetModuleHandleW(core::ptr::null());
        if !main.is_null() {
            if let Some(p) = GetProcAddress(main, name.as_ptr().cast()) {
                return p as *mut c_void;
            }
        }
        let proc = GetCurrentProcess();
        let mut mods = [core::ptr::null_mut(); 256];
        let mut needed: u32 = 0;
        if EnumProcessModules(
            proc,
            mods.as_mut_ptr(),
            core::mem::size_of_val(&mods) as u32,
            &mut needed,
        ) != 0
        {
            let count = (needed as usize / core::mem::size_of::<*mut c_void>()).min(mods.len());
            for &m in &mods[..count] {
                if !m.is_null() {
                    if let Some(p) = GetProcAddress(m, name.as_ptr().cast()) {
                        return p as *mut c_void;
                    }
                }
            }
        }
        core::ptr::null_mut()
    }
}

/// spec 011 FR33 (Windows): every entry of slean's in-process symbol table (spec 035 FR11), its
/// run-time address, name and whether it lies in a writable data section of its image (an object
/// global's slot, spec 011 FR34), for the image that holds this code: the executable, or slean's
/// libleanshared.dll in a program that imports Lean (spec 035 FR10). Empty when that image has no
/// table (`slean_win_symtab_all`, beside the lookup [`lookup_process_symbol`] calls).
#[cfg(windows)]
pub fn process_symbol_table() -> Vec<(usize, String, bool)> {
    #[repr(C)]
    struct Entry {
        name: *const core::ffi::c_char,
        addr: *mut c_void,
    }
    type WinSymtabAll = unsafe extern "C" fn(*mut usize) -> *const Entry;
    // SAFETY: the table's module is found from an address in its image (FROM_ADDRESS) without a
    // reference to release (UNCHANGED_REFCOUNT); its first page, which the loader maps with the
    // image's headers at the module's base, is copied; `slean_win_symtab_all` (xtask's
    // `win_symtab_source`) writes the length of `slean_win_syms` and returns it, a constant array
    // of that many entries of a NUL-terminated name and an address, read within it.
    unsafe {
        use windows_sys::Win32::System::LibraryLoader::{
            GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS, GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT,
            GetModuleHandleExW, GetProcAddress,
        };
        let mut own = core::ptr::null_mut();
        let at = process_symbol_table as *const ();
        let flags =
            GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS | GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT;
        if GetModuleHandleExW(flags, at.cast(), &mut own) == 0 || own.is_null() {
            return Vec::new();
        }
        let base = own as usize;
        let data = pe_data_ranges(core::slice::from_raw_parts(own as *const u8, 4096));
        let Some(all) = GetProcAddress(own, c"slean_win_symtab_all".as_ptr().cast()) else {
            return Vec::new();
        };
        let all = core::mem::transmute::<_, WinSymtabAll>(all);
        let mut n = 0usize;
        let table = all(&mut n);
        if table.is_null() {
            return Vec::new();
        }
        core::slice::from_raw_parts(table, n)
            .iter()
            .map(|e| {
                let name = CStr::from_ptr(e.name).to_string_lossy().into_owned();
                let addr = e.addr as usize;
                let rva = addr.wrapping_sub(base);
                (
                    addr,
                    name,
                    data.iter().any(|&(lo, hi)| (lo..hi).contains(&rva)),
                )
            })
            .collect()
    }
}

/// spec 011 FR34: the writable sections that hold no code (`IMAGE_SCN_MEM_WRITE` without
/// `IMAGE_SCN_MEM_EXECUTE`: `.data`, `.bss`) of the PE image whose first page is `page`, as
/// ranges of addresses relative to its base; none when the headers are not a PE image's or do not
/// fit the page.
#[cfg(any(windows, test))]
pub(crate) fn pe_data_ranges(page: &[u8]) -> Vec<(usize, usize)> {
    const EXECUTE: u32 = 0x2000_0000;
    const WRITE: u32 = 0x8000_0000;
    let u16_at = |o: usize| Some(u16::from_le_bytes(page.get(o..o + 2)?.try_into().ok()?));
    let u32_at = |o: usize| Some(u32::from_le_bytes(page.get(o..o + 4)?.try_into().ok()?));
    let sections = || -> Option<Vec<(usize, usize)>> {
        // `e_lfanew`, then the NT headers: "PE\0\0", the file header (its section count at 2,
        // its optional header's size at 16), the optional header, the section headers (40 bytes:
        // the virtual size at 8, the address at 12, the characteristics at 36)
        let nt = u32_at(0x3c)? as usize;
        if page.get(nt..nt + 4)? != b"PE\0\0" {
            return None;
        }
        let (count, optional) = (u16_at(nt + 6)? as usize, u16_at(nt + 20)? as usize);
        let first = nt + 24 + optional;
        let mut out = Vec::new();
        for i in 0..count {
            let s = first + i * 40;
            let (size, rva, flags) = (u32_at(s + 8)?, u32_at(s + 12)?, u32_at(s + 36)?);
            if flags & WRITE != 0 && flags & EXECUTE == 0 {
                out.push((rva as usize, rva as usize + size as usize));
            }
        }
        Some(out)
    };
    sections().unwrap_or_default()
}

/// C structs whose all-zero bit pattern is a valid value: integers, arrays of them and raw
/// pointers, which the C call then fills in.
///
/// # Safety
///
/// Implement it only for such types.
pub(crate) unsafe trait Zeroable: Sized {}

// SAFETY: integers, `c_char` arrays and raw pointers only.
#[cfg(unix)]
unsafe impl Zeroable for libc::passwd {}
// SAFETY: integers and raw pointers only.
#[cfg(unix)]
unsafe impl Zeroable for libc::group {}
// SAFETY: `c_char` arrays only.
#[cfg(unix)]
unsafe impl Zeroable for libc::utsname {}
// SAFETY: integers and `timeval`s only.
#[cfg(unix)]
unsafe impl Zeroable for libc::rusage {}
// SAFETY: integers and byte arrays only.
#[cfg(unix)]
unsafe impl Zeroable for libc::sockaddr_storage {}
// SAFETY: integers and byte arrays only.
#[cfg(windows)]
unsafe impl Zeroable for windows_sys::Win32::Networking::WinSock::SOCKADDR_STORAGE {}
// SAFETY: integers and an integer array only.
#[cfg(target_os = "linux")]
unsafe impl Zeroable for libc::sysinfo {}

/// A zero-initialized C struct (`memset(&s, 0, sizeof s)`).
pub(crate) fn zeroed<T: Zeroable>() -> T {
    // SAFETY: an all-zero `T` is a valid value (`Zeroable`).
    unsafe { core::mem::zeroed() }
}

/// `pipe2(fds, O_CLOEXEC | O_NONBLOCK?)`: on Darwin, which has no `pipe2`, a `pipe` whose ends
/// then get the flags. Returns 0 or `-errno`.
#[cfg(unix)]
pub(crate) fn pipe_cloexec(fds: &mut [c_int; 2], nonblock: bool) -> c_int {
    // SAFETY: `fds` holds the two descriptors `pipe` writes; on failure both are closed.
    unsafe {
        #[cfg(target_os = "linux")]
        {
            let flags = libc::O_CLOEXEC | if nonblock { libc::O_NONBLOCK } else { 0 };
            if libc::pipe2(fds.as_mut_ptr(), flags) != 0 {
                return -crate::io::errno();
            }
        }
        #[cfg(target_os = "macos")]
        {
            if libc::pipe(fds.as_mut_ptr()) != 0 {
                return -crate::io::errno();
            }
            for i in 0..2 {
                let e = set_cloexec_nonblock(fds[i], nonblock);
                if e != 0 {
                    libc::close(fds[0]);
                    libc::close(fds[1]);
                    return e;
                }
            }
        }
    }
    0
}

/// Makes `fd` close-on-exec, and non-blocking when `nonblock`, as Linux's `SOCK_CLOEXEC |
/// SOCK_NONBLOCK` and `O_CLOEXEC | O_NONBLOCK` do at creation (libuv's `uv__cloexec` and
/// `uv__nonblock` on Darwin). Returns 0 or `-errno`.
#[cfg(target_os = "macos")]
pub(crate) fn set_cloexec_nonblock(fd: c_int, nonblock: bool) -> c_int {
    // SAFETY: `fcntl` on a descriptor the caller owns.
    let ok = unsafe {
        libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC) != -1
            && (!nonblock || {
                let fl = libc::fcntl(fd, libc::F_GETFL);
                fl != -1 && libc::fcntl(fd, libc::F_SETFL, fl | libc::O_NONBLOCK) != -1
            })
    };
    if ok { 0 } else { -crate::io::errno() }
}

#[cfg(test)]
mod pe_tests {
    /// spec 011 FR34: of a PE image's sections, only the writable ones without code hold object
    /// globals' slots (`.data`, `.bss`; not `.text`, nor the read-only `.rdata`); headers that are
    /// not a PE image's give none.
    #[test]
    fn only_writable_data_sections_hold_slots() {
        let mut page = vec![0u8; 4096];
        page[..2].copy_from_slice(b"MZ");
        let nt = 0x80usize;
        page[0x3c..0x40].copy_from_slice(&(nt as u32).to_le_bytes());
        page[nt..nt + 4].copy_from_slice(b"PE\0\0");
        let optional = 240usize;
        page[nt + 6..nt + 8].copy_from_slice(&4u16.to_le_bytes());
        page[nt + 20..nt + 22].copy_from_slice(&(optional as u16).to_le_bytes());
        // (name, virtual size, address, characteristics)
        let sections: [(&[u8], u32, u32, u32); 4] = [
            (b".text", 0x5000, 0x1000, 0x6000_0020),
            (b".rdata", 0x2000, 0x6000, 0x4000_0040),
            (b".data", 0x800, 0x8000, 0xc000_0040),
            (b".bss", 0x300, 0x9000, 0xc000_0080),
        ];
        for (i, (name, size, rva, flags)) in sections.iter().enumerate() {
            let s = nt + 24 + optional + i * 40;
            page[s..s + name.len()].copy_from_slice(name);
            page[s + 8..s + 12].copy_from_slice(&size.to_le_bytes());
            page[s + 12..s + 16].copy_from_slice(&rva.to_le_bytes());
            page[s + 36..s + 40].copy_from_slice(&flags.to_le_bytes());
        }
        assert_eq!(
            super::pe_data_ranges(&page),
            [(0x8000, 0x8800), (0x9000, 0x9300)]
        );
        page[nt] = b'X';
        assert!(super::pe_data_ranges(&page).is_empty());
        assert!(super::pe_data_ranges(&page[..0x40]).is_empty());
    }
}
