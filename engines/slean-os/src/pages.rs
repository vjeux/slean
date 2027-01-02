//! Memory that the system gives in whole pages, or addresses alone: what differs between the systems is here, and whoever wants some asks for it the same way on each.

use core::ffi::c_void;

/// `len` bytes of new addresses, from a page's start on, where nobody can read or write: no memory is below them. `None` where the system has no room, or a limit is in the way.
pub fn reserve(len: usize) -> Option<usize> {
    #[cfg(unix)]
    {
        // (nothing of it is promised to anybody: a system that counts what it has promised doesn't count this)
        map(0, len, libc::PROT_NONE, ALONE | libc::MAP_NORESERVE, -1)
    }
    #[cfg(windows)]
    {
        use windows_sys::Win32::System::Memory as mem;
        allocate(0, len, mem::MEM_RESERVE, mem::PAGE_NOACCESS)
    }
}

/// `len` bytes of new memory from a page's start on, zeros, which take memory where somebody writes. `None` where the system has no room, or a limit is in the way.
pub fn new(len: usize) -> Option<usize> {
    #[cfg(unix)]
    {
        map(0, len, BOTH, ALONE, -1)
    }
    #[cfg(windows)]
    {
        use windows_sys::Win32::System::Memory as mem;
        allocate(
            0,
            len,
            mem::MEM_RESERVE | mem::MEM_COMMIT,
            mem::PAGE_READWRITE,
        )
    }
}

/// Makes the `len` bytes at `at` memory that can be read and written, zeros at first. Whether the system did.
///
/// # Safety
/// Whole pages of what [`reserve`] gave the caller, and nobody has them yet.
pub unsafe fn let_write(at: usize, len: usize) -> bool {
    #[cfg(unix)]
    // SAFETY: the caller's contract.
    unsafe {
        libc::mprotect(at as *mut c_void, len, libc::PROT_READ | libc::PROT_WRITE) == 0
    }
    #[cfg(windows)]
    {
        use windows_sys::Win32::System::Memory as mem;
        allocate(at, len, mem::MEM_COMMIT, mem::PAGE_READWRITE).is_some()
    }
}

/// Gives the memory of `len` bytes at `at` back to the system, and nobody has to ask for it again, as after [`crate::give_back`]: there's new memory for whoever writes there next. For a signal's
/// handler, too.
///
/// # Safety
/// Whole pages of memory that this process has got for itself, no file's, that can be written, and whose bytes nobody wants any more.
#[cfg(unix)]
pub unsafe fn anew(at: usize, len: usize) {
    #[cfg(not(target_vendor = "apple"))]
    // SAFETY: the caller's contract.
    unsafe {
        crate::give_back(at, len)
    };
    // (there the pages wouldn't count as this process's any more once somebody writes on them again: so new ones take their place)
    #[cfg(target_vendor = "apple")]
    // SAFETY: the caller's contract.
    unsafe {
        in_place(at, len, None, Access::Writes)
    };
}

/// Few of the `len` bytes at `at` are ever written, far from each other: they take a page each, and none of the large ones that the system may give else.
pub fn is_sparse(at: usize, len: usize) {
    #[cfg(target_os = "linux")]
    advise(at, len, libc::MADV_NOHUGEPAGE);
    // (the other two give a page by itself wherever nobody asks for more)
    #[cfg(not(target_os = "linux"))]
    let _ = (at, len);
}

/// Splits the large page that `at` lies on, if the system has given one there. That's for whoever gives a part of it back next, and this page of the system's with it: Linux takes such a part
/// out of what the process holds, but keeps the large page whole until memory gets short. So nobody had the memory, and the machine had it no more.
///
/// # Safety
/// As for [`crate::give_back`], of the page of the system's that begins at `at`.
pub unsafe fn split_large_page(at: usize) {
    // (Linux splits a large page where somebody says of a part of it that it may go)
    #[cfg(target_os = "linux")]
    advise(at, crate::page_size(), libc::MADV_FREE);
    // (the other two give none that nobody has asked for)
    #[cfg(not(target_os = "linux"))]
    let _ = at;
}

/// The `len` bytes at `at` are to lie on the large pages that the system may give: many give such only to who asks.
pub fn on_huge_pages(at: usize, len: usize) {
    #[cfg(target_os = "linux")]
    advise(at, len, libc::MADV_HUGEPAGE);
    // (the other two have no such word)
    #[cfg(not(target_os = "linux"))]
    let _ = (at, len);
}

/// A dump of the process leaves the `len` bytes at `at` out: whoever writes one would read all of them.
pub fn is_in_no_dump(at: usize, len: usize) {
    #[cfg(target_os = "linux")]
    advise(at, len, libc::MADV_DONTDUMP);
    // (the other two leave out by themselves what has no memory)
    #[cfg(not(target_os = "linux"))]
    let _ = (at, len);
}

/// Gives the `len` bytes at `at` back to the system, and their addresses, where anything else can be from then on. ([`crate::give_back`] keeps the addresses.)
///
/// # Safety
/// They're all that one call of [`reserve`] or [`new`] gave, and nobody uses them any more.
pub unsafe fn free(at: usize, len: usize) {
    #[cfg(unix)]
    // SAFETY: the caller's contract.
    unsafe {
        libc::munmap(at as *mut c_void, len)
    };
    #[cfg(windows)]
    // SAFETY: the caller's contract. (All that one call gave goes together there.)
    unsafe {
        use windows_sys::Win32::System::Memory as mem;
        let _ = len;
        mem::VirtualFree(at as *mut c_void, 0, mem::MEM_RELEASE)
    };
}

/// The first `len` bytes of the open `file`, whole pages, at new addresses: what somebody writes there is there for all who have them. They can be read, and written if `writes` says so. `None` as
/// with [`new`].
#[cfg(unix)]
pub(crate) fn of_file(file: libc::c_int, len: usize, writes: bool) -> Option<usize> {
    map(
        0,
        len,
        if writes { BOTH } else { libc::PROT_READ },
        libc::MAP_SHARED,
        file,
    )
}

/// What may be done with pages.
#[cfg(unix)]
#[derive(Clone, Copy)]
pub(crate) enum Access {
    /// Nothing, for now.
    Nobody,
    Reads,
    /// And reads.
    Writes,
}

/// The same in place of the pages at `at`; where there's no `file`, new memory of the process's own, zeros. Whether the system did.
///
/// # Safety
/// Whole pages of the caller's, of which nobody uses what's there now.
#[cfg(unix)]
pub(crate) unsafe fn in_place(
    at: usize,
    len: usize,
    file: Option<libc::c_int>,
    access: Access,
) -> bool {
    let access = match access {
        Access::Nobody => libc::PROT_NONE,
        Access::Reads => libc::PROT_READ,
        Access::Writes => BOTH,
    };
    let how = if file.is_some() {
        libc::MAP_SHARED
    } else {
        ALONE
    };
    map(at, len, access, how | libc::MAP_FIXED, file.unwrap_or(-1)).is_some()
}

/// Nobody asks for the `len` bytes at `at` for a while ([`crate::twice`]): the process has them no longer, until somebody does. What was written stays, since it's the file's.
///
/// # Safety
/// Whole pages of a file, at addresses where what's written goes to that ([`of_file`]). (Memory in no file loses what it has: it's zeros afterwards.)
pub(crate) unsafe fn rest(at: usize, len: usize) {
    #[cfg(unix)]
    advise(at, len, libc::MADV_DONTNEED);
    // (that's what it does with pages which aren't locked)
    #[cfg(windows)]
    // SAFETY: a word about pages, whose bytes stay what they are.
    unsafe {
        windows_sys::Win32::System::Memory::VirtualUnlock(at as *mut c_void, len)
    };
}

#[cfg(unix)]
const BOTH: i32 = libc::PROT_READ | libc::PROT_WRITE;
/// Memory of the process's own, in no file.
#[cfg(unix)]
const ALONE: i32 = libc::MAP_PRIVATE | libc::MAP_ANON;

/// (`at`: 0 where the system may choose. Else it's the caller's, and `how` says that it's to be there: [`in_place`].)
#[cfg(unix)]
fn map(at: usize, len: usize, access: i32, how: i32, file: i32) -> Option<usize> {
    // SAFETY: new addresses, wherever the system has them, or the caller's.
    let at = unsafe { libc::mmap(at as *mut c_void, len, access, how, file, 0) };
    (at != libc::MAP_FAILED).then_some(at as usize)
}

/// Tells the system `what` of the `len` bytes at `at`, whole pages. (By [`rest`]'s and [`split_large_page`]'s words some would lose their bytes: who may say them is written there. By the others none does.)
#[cfg(unix)]
fn advise(at: usize, len: usize, what: i32) {
    // SAFETY: as above.
    unsafe { libc::madvise(at as *mut c_void, len, what) };
}

#[cfg(windows)]
fn allocate(at: usize, len: usize, how: u32, access: u32) -> Option<usize> {
    // SAFETY: new addresses, wherever the system has them, or memory for some that the caller has: nobody's bytes change.
    let at = unsafe {
        windows_sys::Win32::System::Memory::VirtualAlloc(at as *const c_void, len, how, access)
    };
    (!at.is_null()).then_some(at as usize)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What's given are zeros that can be written, from a page's start on, and addresses alone become such a page by page.
    #[test]
    fn memory_is_zeros_that_can_be_written() {
        let page = crate::page_size();
        let is_whole = |at: usize| at.is_multiple_of(page);
        let all_zero_then_ones = |at: usize, len: usize| {
            // SAFETY: memory of this test's own that can be written.
            let bytes = unsafe { core::slice::from_raw_parts_mut(at as *mut u8, len) };
            assert!(bytes.iter().all(|&b| b == 0));
            bytes.fill(1);
        };
        let at = new(3 * page).unwrap();
        assert!(is_whole(at));
        is_sparse(at, 3 * page);
        all_zero_then_ones(at, 3 * page);
        // (far more than a machine has)
        let far = 1 << 40;
        let addresses = reserve(far).unwrap();
        is_in_no_dump(addresses, far);
        assert!(is_whole(addresses));
        for place in [0, 7, 1 << 20] {
            let its = addresses + place * page;
            // SAFETY: a page of the addresses above, which nobody has yet.
            assert!(unsafe { let_write(its, page) });
            all_zero_then_ones(its, page);
        }
        // SAFETY: both are this test's, and done with.
        unsafe {
            free(at, 3 * page);
            free(addresses, far);
        }
    }

    /// Where there's no room nobody is given any.
    #[test]
    fn more_than_all_addresses_is_nothing() {
        assert_eq!([reserve(1 << 60), new(1 << 60)], [None, None]);
    }
}
