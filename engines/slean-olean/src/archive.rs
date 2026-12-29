//! Files mapped into memory: at a region's base address ([`map_at`]), or anywhere, to read or to write.

// System calls: mappings.
#![allow(unsafe_code)]

use slean_base::file::Place;
use std::path::{Path, PathBuf};

/// Platform file handle accepted by [`map_at`]: `RawFd` on Unix (`< 0` for anonymous memory) or
/// Win32 `HANDLE` as `isize` on Windows (`< 0` for anonymous memory).
#[cfg(unix)]
pub type RawFile = std::os::fd::RawFd;
#[cfg(windows)]
pub type RawFile = isize;

/// The `mmap` flag that maps at the requested address only if it is free: Linux's
/// `MAP_FIXED_NOREPLACE`. Elsewhere (Darwin, spec 035 FR7) the address is only a hint, which the
/// kernel honors when the range is free; [`map_at`] checks the address either way.
#[cfg(target_os = "linux")]
const AT_BASE: libc::c_int = libc::MAP_FIXED_NOREPLACE;
#[cfg(all(unix, not(target_os = "linux")))]
const AT_BASE: libc::c_int = 0;

/// How many mappings of files the process has: regions ([`map_at`]) and whole files ([`map_file`]).
static MAPPED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// How many it may have (spec 010 FR93): Linux gives a process `vm.max_map_count` mappings in all, 65,530
/// where nobody raised it, and one that has them all gets no memory for its heap or a thread's stack
/// either. A quarter is left for those and for terms that are made late (`import Mathlib` from `.olean` files has 45,300
/// for its files): what's read past that lies in memory (a region that a program frees stays mapped, spec 003 FR17).
#[cfg(target_os = "linux")]
fn most_mapped() -> usize {
    static MOST: slean_base::sync::OnceLock<usize> = slean_base::sync::OnceLock::new();
    *MOST.get_or_init(|| most_mapped_of(slean_base::mem::most_mappings()))
}

/// [`most_mapped`] where a process may have `all` mappings.
#[cfg(target_os = "linux")]
fn most_mapped_of(all: usize) -> usize {
    all / 4 * 3
}

/// Whether the process has as many mappings of files as it may.
fn is_full() -> bool {
    #[cfg(target_os = "linux")]
    return MAPPED.load(std::sync::atomic::Ordering::Relaxed) >= most_mapped();
    #[cfg(not(target_os = "linux"))]
    false
}

/// Maps `len` bytes of the file `fd` from `offset`, read-only until [`let_write`] says otherwise, or
/// anonymous memory to be written, with `fd` negative, at the address `at` exactly, as Lean's region
/// reader maps a region at its base address, or, `anywhere`, else where the kernel puts it (the caller
/// relocates its pointers): `None` when neither can be had, or the process has as many as it may
/// ([`most_mapped`]). Release with [`unmap_at`].
pub fn map_at(fd: RawFile, offset: u64, len: usize, at: u64, anywhere: bool) -> Option<*mut u8> {
    if is_full() {
        return None;
    }
    let mapped = map_at_(fd, offset, len, at, anywhere);
    if mapped.is_some() {
        MAPPED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }
    mapped
}

fn map_at_(fd: RawFile, offset: u64, len: usize, at: u64, anywhere: bool) -> Option<*mut u8> {
    #[cfg(unix)]
    {
        let (anon, offset) = if fd < 0 {
            (libc::MAP_ANONYMOUS, 0)
        } else {
            (0, offset as libc::off_t)
        };
        let flags = libc::MAP_PRIVATE | anon;
        let rw = match fd < 0 {
            true => libc::PROT_READ | libc::PROT_WRITE,
            false => libc::PROT_READ,
        };
        // SAFETY: fresh private mappings (of the file, or anonymous) at ranges no mapping holds:
        // `AT_BASE` never replaces one, one the kernel placed elsewhere is unmapped at once, and the
        // fallback lets the kernel choose.
        unsafe {
            let p = libc::mmap(
                at as *mut libc::c_void,
                len,
                rw,
                flags | AT_BASE,
                fd,
                offset,
            );
            if p != libc::MAP_FAILED && p as u64 == at {
                return Some(p as *mut u8);
            }
            if p != libc::MAP_FAILED {
                libc::munmap(p, len);
            }
            if !anywhere {
                return None;
            }
            let p = libc::mmap(std::ptr::null_mut(), len, rw, flags, fd, offset);
            (p != libc::MAP_FAILED).then_some(p as *mut u8)
        }
    }
    #[cfg(windows)]
    {
        use slean_os::places;
        use windows_sys::Win32::System::Memory::{
            MEM_COMMIT, MEM_RESERVE, PAGE_READWRITE, VirtualAlloc,
        };
        // SAFETY: allocates private RW memory (`VirtualAlloc`), or puts a view of the file into a place that was just taken for it.
        unsafe {
            if fd < 0 {
                let p = VirtualAlloc(
                    at as *mut core::ffi::c_void,
                    len,
                    MEM_RESERVE | MEM_COMMIT,
                    PAGE_READWRITE,
                );
                if !p.is_null() && p as u64 == at {
                    return Some(p as *mut u8);
                }
                if !p.is_null() {
                    windows_sys::Win32::System::Memory::VirtualFree(
                        p,
                        0,
                        windows_sys::Win32::System::Memory::MEM_RELEASE,
                    );
                }
                if !anywhere {
                    return None;
                }
                let p = VirtualAlloc(
                    core::ptr::null_mut(),
                    len,
                    MEM_RESERVE | MEM_COMMIT,
                    PAGE_READWRITE,
                );
                return (!p.is_null()).then_some(p as *mut u8);
            }
            let elsewhere = || anywhere.then(|| places::take(0, len)).flatten();
            let place = places::take(at as usize, len).or_else(elsewhere)?;
            let there = fill(place, fd, offset, len);
            if !there {
                places::leave(place);
            }
            there.then_some(place as *mut u8)
        }
    }
}

/// Windows: `len` bytes of the file `fd` from `offset` on, read-only as [`map_at`]'s, in the place at `at`: whether they're there.
///
/// # Safety
/// `slean_os::places` took the place for `len` bytes, and nothing is there.
#[cfg(windows)]
unsafe fn fill(at: usize, fd: RawFile, offset: u64, len: usize) -> bool {
    // SAFETY: the caller's place, and a view that nobody has yet. (One that can be made writable is mapped so.)
    unsafe {
        let there = slean_os::places::fill(at, fd as _, offset, len);
        let right = there && let_write(at as *mut u8, len, false).is_ok();
        if there && !right {
            slean_os::places::empty(at);
        }
        right
    }
}

/// Windows: takes the file out of the region at `ptr`, which [`map_at`] mapped from it. Its place stays taken, with nothing there ([`put_back`]).
///
/// # Safety
/// Nothing reads there any more.
#[cfg(windows)]
pub unsafe fn take_out(ptr: *mut u8) {
    MAPPED.fetch_sub(1, std::sync::atomic::Ordering::Relaxed);
    // SAFETY: the caller's.
    let gone = unsafe { slean_os::places::empty(ptr as usize) };
    assert!(gone, "a region's file can be taken out of its place");
}

/// Windows: the `len` bytes of the file `fd` in the place at `ptr`, as [`map_at`] had them there: whether they're there.
///
/// # Safety
/// [`take_out`] left nothing there of a region of `len` bytes, and nobody else has the place.
#[cfg(windows)]
pub unsafe fn put_back(fd: RawFile, len: usize, ptr: *mut u8) -> bool {
    // SAFETY: the caller's.
    let there = unsafe { fill(ptr as usize, fd, 0, len) };
    MAPPED.fetch_add(usize::from(there), std::sync::atomic::Ordering::Relaxed);
    there
}

/// Whether the `len` bytes at `ptr`, mapped by [`map_at`], may be written from now on: a file's while a region's pointers are
/// fixed, and for as long as it lives where Lean's code writes into it (a snapshot's `IO.Ref`s). Whatever else writes there
/// would change what a module says (spec 003 FR32).
///
/// # Safety
/// `ptr` and `len` came from one [`map_at`] call, of a file where `may` is true; where it's false, nothing writes there any
/// more.
pub unsafe fn let_write(ptr: *mut u8, len: usize, may: bool) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        let prot = match may {
            true => libc::PROT_READ | libc::PROT_WRITE,
            false => libc::PROT_READ,
        };
        // SAFETY: the whole of one private mapping of ours.
        match unsafe { libc::mprotect(ptr as *mut libc::c_void, len, prot) } {
            0 => Ok(()),
            _ => Err(std::io::Error::last_os_error()),
        }
    }
    #[cfg(windows)]
    {
        use windows_sys::Win32::System::Memory::{PAGE_READONLY, PAGE_WRITECOPY, VirtualProtect};
        let to = if may { PAGE_WRITECOPY } else { PAGE_READONLY };
        let mut was = 0;
        // SAFETY: the whole of one view of ours.
        match unsafe { VirtualProtect(ptr as *const core::ffi::c_void, len, to, &mut was) } {
            0 => Err(std::io::Error::last_os_error()),
            _ => Ok(()),
        }
    }
}

/// Nothing can read the `len` bytes at `ptr` any more, mapped by [`map_at`], which stay taken: for tests, where a program freed them.
///
/// # Safety
/// `ptr` and `len` came from one [`map_at`] call, and whoever reads there may end the process.
#[cfg(unix)]
pub unsafe fn close(ptr: *mut u8, len: usize) -> std::io::Result<()> {
    // SAFETY: the whole of one private mapping of ours.
    match unsafe { libc::mprotect(ptr as *mut libc::c_void, len, libc::PROT_NONE) } {
        0 => Ok(()),
        _ => Err(std::io::Error::last_os_error()),
    }
}

/// Releases a region mapped by [`map_at`].
///
/// # Safety
/// `ptr` and `len` came from one [`map_at`] call and nothing references the region afterward.
pub unsafe fn unmap_at(ptr: *mut u8, len: usize) {
    MAPPED.fetch_sub(1, std::sync::atomic::Ordering::Relaxed);
    #[cfg(unix)]
    // SAFETY: releases the exact `mmap` mapping returned by `map_at`.
    unsafe {
        let r = libc::munmap(ptr as *mut libc::c_void, len);
        assert!(r == 0, "munmap of a compacted region failed");
    }
    #[cfg(windows)]
    // SAFETY: queries whether `ptr` is `MEM_PRIVATE` (`VirtualAlloc`) or a file's view, and releases it, a view with its place, with the
    // matching Win32 call.
    unsafe {
        let _ = len;
        use windows_sys::Win32::System::Memory::{
            MEM_PRIVATE, MEM_RELEASE, MEMORY_BASIC_INFORMATION, MEMORY_MAPPED_VIEW_ADDRESS,
            UnmapViewOfFile, VirtualFree, VirtualQuery,
        };
        let mut mbi: MEMORY_BASIC_INFORMATION = core::mem::zeroed();
        let q = VirtualQuery(
            ptr as *const core::ffi::c_void,
            &mut mbi,
            core::mem::size_of::<MEMORY_BASIC_INFORMATION>(),
        );
        if q != 0 && mbi.Type == MEM_PRIVATE {
            let r = VirtualFree(ptr as *mut core::ffi::c_void, 0, MEM_RELEASE);
            assert!(r != 0, "VirtualFree of a compacted region failed");
        } else {
            let r = UnmapViewOfFile(MEMORY_MAPPED_VIEW_ADDRESS {
                Value: ptr as *mut core::ffi::c_void,
            });
            assert!(r != 0, "UnmapViewOfFile of a compacted region failed");
        }
    }
}

/// A whole file, read-only ([`map_readonly`]): its bytes, and which file it is.
pub struct ReadOnlyMap(Bytes, Place);

enum Bytes {
    Mapped(memmap2::Mmap),
    /// Read into memory, as the process has as many mappings of files as it may.
    Read(Box<[u8]>),
}

impl Drop for Bytes {
    fn drop(&mut self) {
        if let Bytes::Mapped(_) = self {
            MAPPED.fetch_sub(1, std::sync::atomic::Ordering::Relaxed);
        }
    }
}

impl ReadOnlyMap {
    /// The file mapped (asked of what was opened, not of its path).
    pub fn place(&self) -> Place {
        self.1
    }

    /// Whether it's mapped, and not read into memory.
    pub fn is_mapped(&self) -> bool {
        matches!(self.0, Bytes::Mapped(_))
    }
}

impl std::ops::Deref for ReadOnlyMap {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        match &self.0 {
            Bytes::Mapped(map) => map,
            Bytes::Read(bytes) => bytes,
        }
    }
}

impl AsRef<[u8]> for ReadOnlyMap {
    fn as_ref(&self) -> &[u8] {
        self
    }
}

/// The file at `path` mapped read-only, whole (`None` when it cannot be opened or mapped, or is
/// empty), for a file its writers replace only by renaming a new one into place: spec 017 FR22's
/// validated-record index, read by every process, binary-searched over a few of its pages.
pub fn map_readonly(path: &Path) -> Option<ReadOnlyMap> {
    let file = std::fs::File::open(path).ok()?;
    let place = crate::file::place_of(&file, &file.metadata().ok()?).ok()?;
    map_file(&file, place).ok()
}

/// The open file `file`, which is at `place`, mapped read-only, whole; an error when it's empty. (Where the process has as many mappings of files as
/// it may, or the system gives it none more, it's read into memory: what it says is the same. But not one of 64 MiB or more: there are few of these, a
/// package's pack above all, and none is worth its memory.)
pub(crate) fn map_file(file: &std::fs::File, place: Place) -> std::io::Result<ReadOnlyMap> {
    let len = file.metadata()?.len();
    if len == 0 {
        return Err(std::io::ErrorKind::UnexpectedEof.into());
    }
    let read = || {
        let mut bytes = vec![0; len as usize].into_boxed_slice();
        crate::file::read_whole_at(file, &mut bytes, 0)?;
        Ok(ReadOnlyMap(Bytes::Read(bytes), place))
    };
    let may_read = len < 64 << 20;
    if is_full() && may_read {
        return read();
    }
    // SAFETY: a read-only private mapping (MAP_PRIVATE, PROT_READ) of the whole file; the files
    // mapped so are written to a temporary file and renamed into place, never modified or
    // truncated under readers (a mapping keeps the replaced file's pages).
    let map = match unsafe { memmap2::MmapOptions::new().map_copy_read_only(file) } {
        Err(e) if e.kind() == std::io::ErrorKind::OutOfMemory && may_read => return read(),
        Err(e) => {
            return Err(std::io::Error::new(
                e.kind(),
                slean_base::mem::why_not_mapped(&e),
            ));
        }
        Ok(map) => map,
    };
    MAPPED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    Ok(ReadOnlyMap(Bytes::Mapped(map), place))
}

/// A whole file mapped shared and writable ([`map_writable`]): its bytes, written through to the
/// file.
pub struct WritableMap(memmap2::MmapMut);

impl std::ops::Deref for WritableMap {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.0
    }
}

impl std::ops::DerefMut for WritableMap {
    fn deref_mut(&mut self) -> &mut [u8] {
        &mut self.0
    }
}

impl AsRef<[u8]> for WritableMap {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl AsMut<[u8]> for WritableMap {
    fn as_mut(&mut self) -> &mut [u8] {
        &mut self.0
    }
}

impl WritableMap {
    /// Writes the mapping's changed pages back to its file and waits for them.
    pub fn flush(&self) -> std::io::Result<()> {
        self.0.flush()
    }
}

/// Makes `file`, new and opened to write, `len` bytes long, all of them its own on the disk: a write
/// through a mapping ([`map_writable`]) finds no disk full, which would end the process.
pub fn set_len_reserved(file: &std::fs::File, len: u64) -> std::io::Result<()> {
    file.set_len(len)?;
    #[cfg(target_os = "linux")]
    if let Ok(n) = i64::try_from(len)
        && n > 0
    {
        nix::fcntl::posix_fallocate(file, 0, n)?;
    }
    Ok(())
}

/// Whether this user can write in the directory `dir`, which is made when it is missing.
pub fn writable_dir(dir: &Path) -> bool {
    #[cfg(unix)]
    let may = |dir| nix::unistd::access(dir, nix::unistd::AccessFlags::W_OK).is_ok();
    #[cfg(not(unix))]
    let may = |_: &Path| true;
    std::fs::create_dir_all(dir).is_ok() && may(dir)
}

/// Where `cache` is for a user without a home (spec 007 FR11): the directory `slean-<its name>-<user>` in the system's
/// directory for temporary files, this user's alone: made now, or found so (no link, no other user's, open to no one
/// else). `None` where there is none to have.
pub fn own_temp_dir(cache: slean_base::Cache) -> Option<PathBuf> {
    let temp = slean_base::env::temp_dir();
    own_dir_in(&temp, &format!("slean-{}", cache.name())).filter(|d| d.is_absolute())
}

fn own_dir_in(temp: &Path, name: &str) -> Option<PathBuf> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::{DirBuilderExt as _, MetadataExt as _};
        let me = nix::unistd::geteuid().as_raw();
        let dir = temp.join(format!("{name}-{me}"));
        let _ = std::fs::DirBuilder::new().mode(0o700).create(&dir);
        let found = std::fs::symlink_metadata(&dir).ok()?;
        (found.is_dir() && found.uid() == me && found.mode() & 0o077 == 0).then_some(dir)
    }
    #[cfg(not(unix))]
    {
        // (each user has a directory for temporary files)
        let dir = temp.join(name);
        std::fs::create_dir_all(&dir).ok()?;
        Some(dir)
    }
}

/// A new directory among the temporary files that nobody but this user can open, which goes with all that's in it when
/// this value does.
pub struct PrivateDir(PathBuf);

impl PrivateDir {
    pub fn new() -> std::io::Result<PrivateDir> {
        use std::hash::BuildHasher as _;
        let ours = std::hash::RandomState::new();
        let name = |n: u32| format!("slean-{:016x}", ours.hash_one((std::process::id(), n)));
        #[allow(unused_mut)]
        let mut builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
        let mut n = 0;
        loop {
            // (never one that is there: somebody else may have made it)
            let dir = slean_base::env::temp_dir().join(name(n));
            match builder.create(&dir) {
                Ok(()) => return Ok(PrivateDir(dir)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists && n < 16 => n += 1,
                Err(e) => return Err(e),
            }
        }
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for PrivateDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A new empty file in memory, opened to read and write, which goes with its last descriptor.
#[cfg(target_os = "linux")]
pub fn memory_file() -> std::io::Result<std::fs::File> {
    use nix::sys::memfd::{MFdFlags, memfd_create};
    Ok(memfd_create("slean", MFdFlags::MFD_CLOEXEC)?.into())
}

/// `file` mapped shared and writable, whole: a file this process created under a name of its own,
/// opened to read and write and already of the length mapped, renamed into place only once the
/// mapping is dropped (spec 017 FR67: a compact pack decoded into the file it is unpacked to, its
/// raw bytes the page cache's to write back rather than the process's memory).
pub fn map_writable(file: &std::fs::File) -> std::io::Result<WritableMap> {
    // SAFETY: a shared writable mapping (MAP_SHARED, PROT_READ | PROT_WRITE) of the whole file. Its
    // callers create the file new under a name no other process uses and rename it into place
    // only after dropping the mapping, so nothing else writes or truncates it while it is mapped:
    // the bytes read through the mapping are the ones written through it.
    let map = unsafe { memmap2::MmapOptions::new().map_mut(file) }?;
    // Its pages made writable at once, on this thread (Linux 5.14's MADV_POPULATE_WRITE; an older
    // kernel declines, and each page then faults on its first write): a decode writing the mapping
    // on many threads otherwise takes each page's first write as a fault of its own, all of them
    // contending for the file's locks (spec 017 FR67: a 2.6 GB pack on 176 threads spent 236 s of
    // system time in them, 1.7 s of wall time; 5 s and 0.2 s once populated).
    #[cfg(target_os = "linux")]
    let _ = map.advise(memmap2::Advice::PopulateWrite);
    Ok(WritableMap(map))
}

/// Windows boot identifier (seconds since epoch minus uptime, bucketed to 10s, matching macOS).
#[cfg(windows)]
pub(crate) fn win_boot_id() -> String {
    // SAFETY: `GetTickCount64` takes no arguments.
    let since_boot =
        unsafe { windows_sys::Win32::System::SystemInformation::GetTickCount64() } / 1000;
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    if since_boot > 0 && now > since_boot {
        return format!("win-{}", (now - since_boot) / 10);
    }
    String::new()
}

/// Whether no Windows process with `pid` is currently running.
#[cfg(windows)]
pub fn win_process_exited(pid: u32) -> bool {
    use windows_sys::Win32::Foundation::{CloseHandle, ERROR_INVALID_PARAMETER, GetLastError};
    use windows_sys::Win32::System::Threading::{
        GetExitCodeProcess, OpenProcess, PROCESS_QUERY_LIMITED_INFORMATION,
    };
    const STILL_ACTIVE: u32 = 259;
    if pid == 0 {
        return true;
    }
    // SAFETY: opens `pid` with query-only rights, checks its exit code, and closes the handle.
    unsafe {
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

#[cfg(test)]
mod map_tests {
    use super::*;

    /// spec 017 FR52: the user's directory among the temporary files is made for the user alone and found
    /// again; one that others may write, or a link in its place, is not taken.
    #[cfg(unix)]
    #[test]
    fn the_users_own_temporary_directory_is_no_one_elses() {
        use std::os::unix::fs::PermissionsExt as _;
        let temp = std::env::temp_dir().join(format!("slean-own-dir-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&temp);
        std::fs::create_dir_all(&temp).unwrap();
        let mode = |m| std::fs::Permissions::from_mode(m);
        let dir = own_dir_in(&temp, "packs").unwrap();
        assert_eq!(
            std::fs::metadata(&dir).unwrap().permissions().mode() & 0o777,
            0o700
        );
        assert_eq!(own_dir_in(&temp, "packs").as_ref(), Some(&dir));
        std::fs::set_permissions(&dir, mode(0o770)).unwrap();
        assert_eq!(own_dir_in(&temp, "packs"), None);
        std::fs::set_permissions(&dir, mode(0o700)).unwrap();
        let moved = temp.join("moved");
        std::fs::rename(&dir, &moved).unwrap();
        std::os::unix::fs::symlink(&moved, &dir).unwrap();
        assert_eq!(own_dir_in(&temp, "packs"), None);
        assert_eq!(own_dir_in(&temp.join("missing"), "packs"), None);
        std::fs::remove_dir_all(&temp).unwrap();
    }

    /// spec 017 FR22: the validated-record index is mapped, not read: `map_readonly` gives the
    /// file's bytes, and keeps them when a new file is renamed into its place (how the index is
    /// replaced); a missing or empty file gives none.
    #[test]
    fn a_mapped_file_keeps_its_bytes_when_replaced() {
        let dir = std::env::temp_dir().join(format!("slean-map-ro-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("index");
        std::fs::write(&path, b"first version").unwrap();
        let map = map_readonly(&path).unwrap();
        assert_eq!(&map[..], b"first version");
        let next = dir.join("index.tmp");
        std::fs::write(&next, b"second, longer version").unwrap();
        std::fs::rename(&next, &path).unwrap();
        assert_eq!(&map[..], b"first version");
        assert_eq!(&map_readonly(&path).unwrap()[..], b"second, longer version");
        assert!(map_readonly(&dir.join("missing")).is_none());
        std::fs::write(dir.join("empty"), b"").unwrap();
        assert!(map_readonly(&dir.join("empty")).is_none());
        drop(map);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

/// A file path's key in the process's map of the region files it read (slean-olean-abi's shared
/// regions): a 128-bit hash of its bytes ([`key_of`]), so that no map
/// keeps a copy of each path (an `import Mathlib` from its loose files reads 55,625 of them, each
/// path a hundred bytes and a block of the heap per map).
pub fn path_key(path: &[u8]) -> u128 {
    key_of(path)
}

/// The key of `bytes` in a map of this process that keeps no copy of them: XXH3's 128-bit hash
/// under a seed drawn when the process starts using it, so that no file can be named, sized or
/// dated to collide with another in it.
pub fn key_of(bytes: &[u8]) -> u128 {
    static SEED: slean_base::sync::OnceLock<u64> = slean_base::sync::OnceLock::new();
    let seed = *SEED.get_or_init(|| {
        use std::hash::{BuildHasher as _, Hasher as _};
        let mut h = std::collections::hash_map::RandomState::new().build_hasher();
        h.write_u32(std::process::id());
        h.finish()
    });
    xxhash_rust::xxh3::xxh3_128_with_seed(bytes, seed)
}

#[cfg(test)]
mod mapping_tests {
    use super::*;

    /// spec 003 FR17, spec 010 FR93: files are given three quarters of the mappings that a process may have.
    #[test]
    #[cfg(target_os = "linux")]
    fn some_mappings_are_left_for_the_heap() {
        assert_eq!(most_mapped_of(65_530), 49_146);
        assert_eq!(most_mapped_of(1 << 20), 786_432);
    }

    /// spec 010 FR93: a file past those is read, whole files and regions alike, and what's let go of makes room again.
    #[test]
    #[cfg(target_os = "linux")]
    fn a_file_past_the_limit_is_read() {
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "archive::mapping_tests::child_opens_many",
                "--exact",
                "--ignored",
            ])
            .env("SLEAN_TUNE", "mappings-allowed=400")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{said}");
    }

    #[test]
    #[cfg(target_os = "linux")]
    #[ignore = "a_file_past_the_limit_is_read starts it"]
    fn child_opens_many() {
        let dir = std::env::temp_dir().join(format!("slean-many-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let text = |i: usize| format!("file {i}").repeat(1000);
        let open = |i: usize| {
            let path = dir.join(i.to_string());
            std::fs::write(&path, text(i)).unwrap();
            map_readonly(&path).unwrap()
        };
        let mapped = || {
            let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
            maps.lines().filter(|l| l.contains("slean-many-")).count()
        };
        let mut all: Vec<_> = (0..500).map(open).collect();
        assert_eq!(mapped(), 300);
        assert!((0..500).all(|i| all[i][..] == *text(i).as_bytes()));
        assert_eq!(map_at(-1, 0, 4096, 1 << 40, true), None);
        all.drain(100..200);
        assert_eq!(mapped(), 200);
        all.extend((500..700).map(open));
        assert_eq!(mapped(), 300);
        assert!((500..700).all(|i| all[i - 100][..] == *text(i).as_bytes()));
        std::fs::remove_dir_all(dir).unwrap();
    }
}
