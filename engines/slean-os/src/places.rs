//! Windows: addresses that are taken with nothing there (what it calls a placeholder). A file's view goes into them and out of them again, and all the while
//! nobody else gets them.

use windows_sys::Win32::Foundation::{CloseHandle, HANDLE};
use windows_sys::Win32::System::Memory::{
    CreateFileMappingW, MEM_PRESERVE_PLACEHOLDER, MEM_RELEASE, MEM_REPLACE_PLACEHOLDER,
    MEM_RESERVE, MEM_RESERVE_PLACEHOLDER, MEMORY_MAPPED_VIEW_ADDRESS, MapViewOfFile3,
    PAGE_NOACCESS, PAGE_WRITECOPY, UnmapViewOfFile2, VirtualAlloc2, VirtualFree,
};
use windows_sys::Win32::System::Threading::GetCurrentProcess;

/// Takes the addresses that a view of `len` bytes needs: from `at` on, or, for 0, wherever there's room. None where somebody has them.
pub fn take(at: usize, len: usize) -> Option<usize> {
    let whole = len.next_multiple_of(crate::page_size());
    // SAFETY: takes addresses alone, and none that anybody has.
    let place = unsafe {
        VirtualAlloc2(
            GetCurrentProcess(),
            at as *const _,
            whole,
            MEM_RESERVE | MEM_RESERVE_PLACEHOLDER,
            PAGE_NOACCESS,
            core::ptr::null_mut(),
            0,
        )
    };
    (!place.is_null()).then_some(place as usize)
}

/// Puts a view of `len` bytes of `file` from `offset` on into the place at `at`: whether it's there. What's written into it stays with this process.
///
/// # Safety
/// [`take`] took the place for `len` bytes, nothing is there, and `file` is an open file.
pub unsafe fn fill(at: usize, file: HANDLE, offset: u64, len: usize) -> bool {
    // SAFETY: the caller's place gets a view of the file, by a handle of ours that's closed again.
    unsafe {
        let section = CreateFileMappingW(
            file,
            core::ptr::null(),
            PAGE_WRITECOPY,
            0,
            0,
            core::ptr::null(),
        );
        if section.is_null() {
            return false;
        }
        // (its own length, not whole pages: a view can't be longer than the file)
        let view = MapViewOfFile3(
            section,
            GetCurrentProcess(),
            at as *const _,
            offset,
            len,
            MEM_REPLACE_PLACEHOLDER,
            PAGE_WRITECOPY,
            core::ptr::null_mut(),
            0,
        );
        CloseHandle(section);
        !view.Value.is_null()
    }
}

/// Takes the view at `at` out again: whether it's gone. The addresses stay taken.
///
/// # Safety
/// [`fill`] put it there, and nobody reads there any more.
pub unsafe fn empty(at: usize) -> bool {
    let view = MEMORY_MAPPED_VIEW_ADDRESS {
        Value: at as *mut _,
    };
    // SAFETY: the caller's view.
    unsafe { UnmapViewOfFile2(GetCurrentProcess(), view, MEM_PRESERVE_PLACEHOLDER) != 0 }
}

/// Gives the place at `at` back.
///
/// # Safety
/// [`take`] took it, and nothing is there.
pub unsafe fn leave(at: usize) {
    // SAFETY: the caller's place.
    let done = unsafe { VirtualFree(at as *mut _, 0, MEM_RELEASE) };
    assert!(done != 0, "a place that nothing is in can be given back");
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::windows::io::AsRawHandle;

    /// spec 003 FR17: a file's view goes into a place and out of it, whatever the file's length, and nobody else gets the place meanwhile. Once it's
    /// out the file is anybody's to shorten.
    #[test]
    fn a_place_stays_taken_while_a_view_comes_and_goes() {
        // (once it's given back another test's memory may come there)
        let test = "places::tests::a_place_stays_taken_while_a_view_comes_and_goes";
        if !crate::tests::goes_on_alone(test) {
            return;
        }
        let dir = std::env::temp_dir().join(format!("slean-places-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for size in [96, 4096, 10_000, 65_536, 70_001] {
            let path = dir.join(size.to_string());
            let bytes: Vec<u8> = (0..size).map(|i| (i % 251) as u8).collect();
            std::fs::write(&path, &bytes).unwrap();
            let shorten = || std::fs::write(&path, "short");
            let at = take(0, size).unwrap();
            assert_eq!(take(at, size), None);
            for _ in 0..2 {
                let file = std::fs::File::open(&path).unwrap();
                // SAFETY: a place of ours, and what's in it is read while it's there.
                unsafe {
                    assert!(fill(at, file.as_raw_handle(), 0, size), "{size}");
                    assert_eq!(std::slice::from_raw_parts(at as *const u8, size), bytes);
                    drop(file);
                    assert!(shorten().is_err());
                    assert!(empty(at));
                }
                assert_eq!(take(at, size), None);
                shorten().unwrap();
                std::fs::write(&path, &bytes).unwrap();
            }
            // SAFETY: nothing is there.
            unsafe { leave(at) };
            assert_eq!(take(at, size), Some(at));
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
