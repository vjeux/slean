//! The libraries loaded in this process, for closure code pointers (`get_loaded_libs`, lean4
//! `src/runtime/compact.cpp`).

/// A loaded library: its load address and the loader's name for it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LibInfo {
    pub base_addr: usize,
    pub id: String,
}

/// Every loaded library, sorted by load address.
pub fn loaded_libs() -> Vec<LibInfo> {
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
            libs.push(LibInfo {
                base_addr: (*info).dlpi_addr as usize,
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
    libs.sort_by_key(|l| l.base_addr);
    libs
}

/// The libraries (of `libs`, sorted) containing the code pointers `funs` (`used_libs`).
pub fn used_libs(
    libs: &[LibInfo],
    funs: impl Iterator<Item = usize>,
) -> Result<Vec<LibInfo>, String> {
    let mut used = vec![false; libs.len()];
    for f in funs {
        let i = libs.partition_point(|l| l.base_addr <= f);
        if i == 0 {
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
