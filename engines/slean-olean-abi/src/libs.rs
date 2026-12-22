//! The libraries loaded in this process, for closure code pointers (`get_loaded_libs`, lean4
//! `src/runtime/compact.cpp`).

use slean_base::stamp::Stamp;

/// A loaded library: its load address, where it ends and the loader's name for it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LibInfo {
    pub base_addr: usize,
    /// The address past its last segment; `usize::MAX` where the loader doesn't say (only `dl_iterate_phdr`
    /// is asked).
    pub end: usize,
    pub id: String,
}

/// Every loaded library, sorted by load address.
pub fn loaded_libs() -> Vec<LibInfo> {
    let mut libs = loaded_libs_unsorted();
    libs.sort_by_key(|l| l.base_addr);
    libs
}

/// macOS: dyld's images, each at its Mach-O header's address (compact.cpp's `__APPLE__` branch).
#[cfg(target_os = "macos")]
fn loaded_libs_unsorted() -> Vec<LibInfo> {
    unsafe extern "C" {
        fn _dyld_image_count() -> u32;
        fn _dyld_get_image_header(image_index: u32) -> *const libc::c_void;
        fn _dyld_get_image_name(image_index: u32) -> *const libc::c_char;
    }
    // SAFETY: dyld's image list; an index below `_dyld_image_count` names a loaded image, whose
    // header and NUL-terminated name dyld keeps while it is loaded (the name may be null).
    unsafe {
        (0.._dyld_image_count())
            .map(|i| {
                let name = _dyld_get_image_name(i);
                let id = if name.is_null() {
                    String::new()
                } else {
                    std::ffi::CStr::from_ptr(name)
                        .to_string_lossy()
                        .into_owned()
                };
                LibInfo {
                    base_addr: _dyld_get_image_header(i) as usize,
                    end: usize::MAX,
                    id,
                }
            })
            .collect()
    }
}

#[cfg(all(unix, not(target_os = "macos")))]
fn loaded_libs_unsorted() -> Vec<LibInfo> {
    unsafe extern "C" fn cb(
        info: *mut libc::dl_phdr_info,
        _: libc::size_t,
        data: *mut libc::c_void,
    ) -> libc::c_int {
        // SAFETY: called by `dl_iterate_phdr` with a valid entry and our vector.
        unsafe {
            let libs = &mut *(data as *mut Vec<LibInfo>);
            let name = (*info).dlpi_name;
            let id = if name.is_null() {
                String::new()
            } else {
                std::ffi::CStr::from_ptr(name)
                    .to_string_lossy()
                    .into_owned()
            };
            let base_addr = (*info).dlpi_addr as usize;
            let segments = std::slice::from_raw_parts((*info).dlpi_phdr, (*info).dlpi_phnum.into());
            let end = segments
                .iter()
                .filter(|s| s.p_type == libc::PT_LOAD)
                .map(|s| base_addr + s.p_vaddr as usize + s.p_memsz as usize)
                .max();
            libs.push(LibInfo {
                base_addr,
                end: end.unwrap_or(base_addr),
                id,
            });
        }
        0
    }
    let mut libs: Vec<LibInfo> = Vec::new();
    // SAFETY: the callback only appends to `libs`.
    unsafe {
        libc::dl_iterate_phdr(
            Some(cb),
            &mut libs as *mut Vec<LibInfo> as *mut libc::c_void,
        )
    };
    libs
}

#[cfg(windows)]
fn loaded_libs_unsorted() -> Vec<LibInfo> {
    use windows_sys::Win32::System::LibraryLoader::GetModuleFileNameW;
    use windows_sys::Win32::System::ProcessStatus::EnumProcessModules;
    use windows_sys::Win32::System::Threading::GetCurrentProcess;
    let mut libs = Vec::new();
    // SAFETY: enumerates current process's loaded modules into a local buffer and queries each
    // module handle's base address (the HMODULE value itself on Windows) and UTF-16 path.
    unsafe {
        let proc = GetCurrentProcess();
        let mut mods = vec![core::ptr::null_mut(); 256];
        let mut needed: u32 = 0;
        if EnumProcessModules(
            proc,
            mods.as_mut_ptr(),
            (mods.len() * core::mem::size_of::<*mut core::ffi::c_void>()) as u32,
            &mut needed,
        ) == 0
        {
            return libs;
        }
        let count = needed as usize / core::mem::size_of::<*mut core::ffi::c_void>();
        if count > mods.len() {
            mods.resize(count, core::ptr::null_mut());
            if EnumProcessModules(
                proc,
                mods.as_mut_ptr(),
                (mods.len() * core::mem::size_of::<*mut core::ffi::c_void>()) as u32,
                &mut needed,
            ) == 0
            {
                return libs;
            }
        }
        let count =
            (needed as usize / core::mem::size_of::<*mut core::ffi::c_void>()).min(mods.len());
        let mut name_buf = vec![0u16; 1024];
        for &m in &mods[..count] {
            if m.is_null() {
                continue;
            }
            let n = GetModuleFileNameW(m, name_buf.as_mut_ptr(), name_buf.len() as u32) as usize;
            let id = if n > 0 && n < name_buf.len() {
                String::from_utf16_lossy(&name_buf[..n])
            } else {
                String::new()
            };
            libs.push(LibInfo {
                base_addr: m as usize,
                end: usize::MAX,
                id,
            });
        }
    }
    libs
}

/// The libraries (of `libs`, sorted) containing the code pointers `funs` (`used_libs`).
/// spec 043 FR10: what a region's library table records beside a library's name, its file's
/// identity: length, modification time and (on Unix) inode. A library linked again at the same
/// path, such as a package's ahead-of-time library after an edit (spec 015), then refuses a region
/// saved against the one before: its closures' code moved by the base address alone would land
/// elsewhere in the new code. The program itself (an empty name) is the running executable: a
/// snapshot saved by another build of slean is refused rather than read with its closures pointing
/// into other code (it crashed `--incr-load`). A library's file is the one this process loaded, and the
/// program's the one that runs, not what is at their paths by now. None for a file that cannot be read.
pub fn library_identity(id: &str) -> Option<String> {
    let file = if !id.is_empty() {
        slean_base::natives::library_file(id)
    } else if cfg!(target_os = "linux") {
        // (the running file, also once another was moved to its path)
        Stamp::at(std::path::Path::new("/proc/self/exe"), true)
    } else {
        Stamp::at(&std::env::current_exe().ok()?, true)
    }?;
    let Stamp {
        size, mtime, ino, ..
    } = file;
    Some(format!("{size}:{mtime}.{:09}:{ino}", file.mtime_nsec))
}

/// The identity a region's table gives a library whose own is not known ([`library_identity`]): no
/// library's, so that a read of the region is refused.
pub const UNKNOWN_IDENTITY: &str = "?";

/// A library table's name ([`library_identity`]): the library's path, then, for a region saved
/// since spec 043 FR10, a NUL and its identity.
pub fn split_library_id(id: &str) -> (&str, Option<&str>) {
    match id.split_once('\0') {
        Some((path, identity)) => (path, Some(identity)),
        None => (id, None),
    }
}

pub fn used_libs(
    libs: &[LibInfo],
    funs: impl Iterator<Item = usize>,
) -> Result<Vec<LibInfo>, String> {
    let mut used = vec![false; libs.len()];
    for f in funs {
        let i = libs.partition_point(|l| l.base_addr <= f);
        if i == 0 || f >= libs[i - 1].end {
            return Err("closure function pointer does not belong to any loaded library".into());
        }
        used[i - 1] = true;
    }
    Ok(libs
        .iter()
        .zip(used)
        .filter(|(_, u)| *u)
        .map(|(l, _)| l.clone())
        .collect())
}
