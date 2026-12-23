//! A file's identity, what it tells of the file's later changes ([`FileId`], [`told`]), and files mapped into memory:
//! at a region's base address ([`map_at`]), or anywhere, to read or to write.

// System calls: files' leases, and mappings.
#![allow(unsafe_code)]

use std::borrow::Cow;
use std::ffi::OsStr;
#[cfg(unix)]
use std::os::unix::ffi::OsStrExt;
#[cfg(unix)]
use std::os::unix::io::AsRawFd;
#[cfg(windows)]
use std::os::windows::io::AsRawHandle;
use std::path::{Path, PathBuf};

/// Platform file handle accepted by [`map_at`]: `RawFd` on Unix (`< 0` for anonymous memory) or
/// Win32 `HANDLE` as `isize` on Windows (`< 0` for anonymous memory).
#[cfg(unix)]
pub type RawFile = std::os::fd::RawFd;
#[cfg(windows)]
pub type RawFile = isize;

#[inline]
fn os_from_bytes(b: &[u8]) -> Cow<'_, OsStr> {
    #[cfg(unix)]
    {
        Cow::Borrowed(OsStr::from_bytes(b))
    }
    #[cfg(windows)]
    {
        match std::str::from_utf8(b) {
            Ok(s) => Cow::Borrowed(OsStr::new(s)),
            Err(_) => Cow::Owned(std::ffi::OsString::from(
                String::from_utf8_lossy(b).into_owned(),
            )),
        }
    }
}

/// A file's identity: what changes when the file is rewritten or replaced.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct FileId {
    pub size: u64,
    pub mtime: i64,
    pub mtime_ns: u64,
    pub ctime: i64,
    pub ctime_ns: u64,
    pub dev: u64,
    pub ino: u64,
}

impl FileId {
    /// The identity in `st` (a `stat` the caller made: slean-olean-abi's reader keeps its file
    /// open through C calls).
    #[cfg(unix)]
    pub fn of_stat(st: &libc::stat) -> FileId {
        FileId {
            size: st.st_size as u64,
            mtime: st.st_mtime,
            mtime_ns: st.st_mtime_nsec as u64,
            ctime: st.st_ctime,
            ctime_ns: st.st_ctime_nsec as u64,
            // `dev_t` is `i32` on Darwin (spec 035 FR7).
            #[allow(clippy::unnecessary_cast)]
            dev: st.st_dev as u64,
            ino: st.st_ino,
        }
    }

    /// The identity in `m`.
    pub fn of_metadata(m: &std::fs::Metadata) -> FileId {
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            FileId {
                size: m.size(),
                mtime: m.mtime(),
                mtime_ns: m.mtime_nsec() as u64,
                ctime: m.ctime(),
                ctime_ns: m.ctime_nsec() as u64,
                dev: m.dev(),
                ino: m.ino(),
            }
        }
        #[cfg(windows)]
        {
            use std::os::windows::fs::MetadataExt;
            const EPOCH_DIFF_100NS: i128 = 116_444_736_000_000_000;
            let split = |ft: u64| -> (i64, u64) {
                let d = ft as i128 - EPOCH_DIFF_100NS;
                (
                    d.div_euclid(10_000_000) as i64,
                    (d.rem_euclid(10_000_000) * 100) as u64,
                )
            };
            let (mtime, mtime_ns) = split(m.last_write_time());
            let (ctime, ctime_ns) = split(m.creation_time());
            FileId {
                size: m.file_size(),
                mtime,
                mtime_ns,
                ctime,
                ctime_ns,
                dev: 0,
                ino: 0,
            }
        }
    }

    /// Whether the file, of this identity, last changed more than [`SETTLED`] before `now`.
    fn settled(&self, now: std::time::SystemTime) -> bool {
        let changed = (self.mtime, self.mtime_ns).max((self.ctime, self.ctime_ns));
        now.duration_since(std::time::UNIX_EPOCH)
            .ok()
            .and_then(|now| now.checked_sub(SETTLED))
            .is_some_and(|t| (t.as_secs() as i64, u64::from(t.subsec_nanos())) > changed)
    }

    /// Whether the file, of this identity, last changed before the step `now` (seconds, nanoseconds)
    /// of the clock that dates its changes: the next one has another time.
    #[cfg_attr(not(target_os = "linux"), allow(dead_code))]
    fn changed_before(&self, now: (i64, u64)) -> bool {
        match self.ctime_ns {
            // (a file system may keep whole seconds)
            0 => now.0 > self.ctime,
            ns => now > (self.ctime, ns),
        }
    }

    /// The identity of the file `path` (`stat(path)`), or `None` if it fails.
    pub fn of_path(path: &[u8]) -> Option<FileId> {
        let md = std::fs::metadata(&*os_from_bytes(path));
        // spec 031 FR106: a file's identity is what a recorded `lake build` read of it.
        if slean_base::observe::on() {
            slean_base::observe::emit(&slean_base::observe::Event::Stat {
                path,
                follow: true,
                stamp: md.as_ref().ok().map(slean_base::observe::Stamp::of),
            });
        }
        md.ok().map(|m| FileId::of_metadata(&m))
    }
}

/// How long before a read a file must have changed last for its identity to tell most of its later
/// changes ([`Told::Most`]).
pub const SETTLED: std::time::Duration = std::time::Duration::from_secs(3);

/// What a file's identity ([`FileId`]) tells of the changes made to it from now on ([`told`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Told {
    /// All: it has another after any, so that the file holds what it holds now for as long as it has
    /// this one.
    All,
    /// Most: it changed a while ago last, but somebody may be writing it, or a later change may not be
    /// dated. Enough for what is recorded of the file for other processes, which have nothing else to go
    /// by; what this process knows of its bytes goes by the bytes.
    Most,
    /// It may be changing, or change again and keep it.
    None,
}

/// spec 011 FR32: what the identity `id` of the file `path` tells of its later changes. Asked before
/// the file's bytes are read, it holds for them.
///
/// The times of a file alone can't say that it holds what it held. A write has the time it began at, and
/// may go on for seconds after. A store through a memory mapping has the time of the first one to its page
/// since that was last written back. The kernel can say it, on Linux and some file systems ([`leases_tell`]):
/// it grants a read lease on a file only while no process has it open for writing, or mapped so that stores
/// reach it (such a mapping keeps it open), and dates the first change after by a clock whose present
/// step is past the file's last change. The lease of another user's file is refused.
///
/// It takes 4 us a file: the file is opened for it and closed again. (Asked by the descriptor that a
/// mapping was made of, the kernel kept its record of who asked for as long as the mapping, and the
/// one measured refuses the 256th.)
pub fn told(path: &[u8], id: &FileId) -> Told {
    let now = std::time::SystemTime::now();
    #[cfg(target_os = "linux")]
    let step = clock_step();
    let Ok(file) = std::fs::File::open(&*os_from_bytes(path)) else {
        return Told::None;
    };
    if file.metadata().ok().map(|m| FileId::of_metadata(&m)) != Some(*id) {
        return Told::None;
    }
    #[cfg(target_os = "linux")]
    if leases_tell(file.as_raw_fd()) {
        match lease(&file) {
            Some(true) if id.changed_before(step) => return Told::All,
            Some(_) => return Told::None,
            None => {}
        }
    }
    match id.settled(now) {
        true => Told::Most,
        false => Told::None,
    }
}

/// Whether [`told`] may ever say of a file, open as `fd` and the user `uid`'s, that its identity tells all: on
/// another file system, or of another user's file, the kernel won't.
#[cfg(unix)]
pub fn may_tell_all(fd: RawFile, uid: u32) -> bool {
    #[cfg(target_os = "linux")]
    {
        // SAFETY: `geteuid` reads the process's user.
        let me = unsafe { libc::geteuid() };
        (uid == me || me == 0) && leases_tell(fd)
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (fd, uid);
        false
    }
}

/// Whether, on the file system that the open file `fd` is on, a read lease says that nobody can change a
/// file, by a descriptor or a mapping, and the change time dates every change after ([`told`]).
///
/// Not an overlay, though it grants leases: a mapping keeps the file below it open, not its own, so
/// that a program that closed the file goes on writing through its mapping, and the stores to a page that is
/// not written back yet are not dated. Nor tmpfs, which never writes a page back, and dates its first store
/// alone. (soundness-redteam, Dec 22, 2026: on both, the kernel accepted `x = 111` where the module's file
/// said 211 by then.) Everywhere else nothing was measured: a file is known by its bytes.
#[cfg(target_os = "linux")]
fn leases_tell(fd: RawFile) -> bool {
    const EXT: u64 = 0xef53;
    const XFS: u64 = 0x5846_5342;
    const BTRFS: u64 = 0x9123_683e;
    // SAFETY: a plain structure, which `fstatfs` fills before it returns 0.
    let kind = unsafe {
        let mut fs: libc::statfs = std::mem::zeroed();
        (libc::fstatfs(fd, &mut fs) == 0).then_some(fs.f_type as u64)
    };
    matches!(kind, Some(EXT | XFS | BTRFS))
}

/// The present step (seconds, nanoseconds) of the clock Linux dates changes by, which moves once a
/// tick.
#[cfg(target_os = "linux")]
fn clock_step() -> (i64, u64) {
    let mut t = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: `t` is the calling thread's, written by the call; as it was made, if that fails.
    unsafe { libc::clock_gettime(libc::CLOCK_REALTIME_COARSE, &mut t) };
    (t.tv_sec as i64, t.tv_nsec as u64)
}

/// Whether nobody can write the file that `file`, open for reading, is of: the kernel grants a read
/// lease on it, given back at once. `None`: it doesn't say (another user's file). Whoever opens the
/// file for writing meanwhile waits those microseconds; this process would be sent a signal, one that
/// does nothing by itself.
#[cfg(target_os = "linux")]
fn lease(file: &std::fs::File) -> Option<bool> {
    use libc::c_int;
    /// Linux's, the same everywhere (`fcntl.h`).
    const F_SETSIG: c_int = 10;
    // SAFETY: `fcntl` on the caller's descriptor, with integers.
    let ask = |what: c_int, arg: c_int| unsafe { libc::fcntl(file.as_raw_fd(), what, arg) } == 0;
    // (without it, SIGIO, which ends the process)
    if !ask(F_SETSIG, libc::SIGURG) {
        return None;
    }
    if ask(libc::F_SETLEASE, c_int::from(libc::F_RDLCK)) {
        return ask(libc::F_SETLEASE, c_int::from(libc::F_UNLCK)).then_some(true);
    }
    let refused = std::io::Error::last_os_error().kind();
    (refused == std::io::ErrorKind::WouldBlock).then_some(false)
}

/// Waits until nobody can write the file at `path`, once its writer is closed here: a child that another
/// test's thread is just starting has all that this process had open or mapped, until it runs its program.
#[cfg(all(test, target_os = "linux"))]
fn until_closed(path: &Path) {
    let end = std::time::Instant::now() + std::time::Duration::from_secs(30);
    while lease(&std::fs::File::open(path).unwrap()) == Some(false) {
        assert!(
            std::time::Instant::now() < end,
            "{}: still open",
            path.display()
        );
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
}

/// The `mmap` flag that maps at the requested address only if it is free: Linux's
/// `MAP_FIXED_NOREPLACE`. Elsewhere (Darwin, spec 035 FR7) the address is only a hint, which the
/// kernel honors when the range is free; [`map_at`] checks the address either way.
#[cfg(target_os = "linux")]
const AT_BASE: libc::c_int = libc::MAP_FIXED_NOREPLACE;
#[cfg(all(unix, not(target_os = "linux")))]
const AT_BASE: libc::c_int = 0;

/// How many of [`map_at`]'s mappings the process has.
static MAPPED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// How many [`map_at`] may make: Linux gives a process `vm.max_map_count` mappings in all, 65,530
/// where nobody raised it, and one that has them all gets no memory for its heap or a thread's stack
/// either. A quarter is left for those (a heap of 1 GB has some 170): a region past that is read into
/// memory (one a program frees stays mapped, spec 003 FR17).
#[cfg(target_os = "linux")]
fn most_mapped() -> usize {
    static MOST: slean_base::sync::OnceLock<usize> = slean_base::sync::OnceLock::new();
    *MOST.get_or_init(|| {
        let max = std::fs::read_to_string("/proc/sys/vm/max_map_count");
        most_mapped_of(max.ok().as_deref())
    })
}

/// [`most_mapped`] where `/proc/sys/vm/max_map_count` reads `max`.
#[cfg(target_os = "linux")]
fn most_mapped_of(max: Option<&str>) -> usize {
    let max: Option<usize> = max.and_then(|m| m.trim().parse().ok());
    max.unwrap_or(65_530) / 4 * 3
}

/// Maps `len` bytes of the file `fd` from `offset` (or anonymous memory, with `fd` negative)
/// copy-on-write at the address `at` exactly, as Lean's region reader maps a region at its base
/// address, or, `anywhere`, else where the kernel puts it (the caller relocates its pointers).
/// When neither can be had, the error number of the `mmap` that failed, `ENOMEM` where the process has
/// as many mappings as it may ([`most_mapped`]) (0 when the kernel placed the mapping elsewhere and it
/// was released, and on Windows): Lean v4.37's reader names it when the region's buffer cannot be
/// allocated either. Release with [`unmap_at`].
pub fn map_at(
    fd: RawFile,
    offset: u64,
    len: usize,
    at: u64,
    anywhere: bool,
) -> Result<*mut u8, i32> {
    use std::sync::atomic::Ordering::Relaxed;
    #[cfg(target_os = "linux")]
    if MAPPED.load(Relaxed) >= most_mapped() {
        return Err(libc::ENOMEM);
    }
    let mapped = map_at_(fd, offset, len, at, anywhere);
    if mapped.is_ok() {
        MAPPED.fetch_add(1, Relaxed);
    }
    mapped
}

fn map_at_(fd: RawFile, offset: u64, len: usize, at: u64, anywhere: bool) -> Result<*mut u8, i32> {
    #[cfg(unix)]
    {
        let (anon, offset) = if fd < 0 {
            (libc::MAP_ANONYMOUS, 0)
        } else {
            (0, offset as libc::off_t)
        };
        let flags = libc::MAP_PRIVATE | anon;
        let rw = libc::PROT_READ | libc::PROT_WRITE;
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
                return Ok(p as *mut u8);
            }
            let errno = if p == libc::MAP_FAILED {
                std::io::Error::last_os_error().raw_os_error().unwrap_or(0)
            } else {
                libc::munmap(p, len);
                0
            };
            if !anywhere {
                return Err(errno);
            }
            let p = libc::mmap(std::ptr::null_mut(), len, rw, flags, fd, offset);
            if p == libc::MAP_FAILED {
                return Err(std::io::Error::last_os_error().raw_os_error().unwrap_or(0));
            }
            Ok(p as *mut u8)
        }
    }
    #[cfg(windows)]
    {
        use windows_sys::Win32::Foundation::CloseHandle;
        use windows_sys::Win32::System::Memory::{
            CreateFileMappingW, FILE_MAP_COPY, MEM_COMMIT, MEM_RESERVE, MapViewOfFileEx,
            PAGE_READWRITE, PAGE_WRITECOPY, VirtualAlloc,
        };
        // SAFETY: allocates private RW memory (`VirtualAlloc`) or a copy-on-write file view
        // (`CreateFileMappingW` + `MapViewOfFileEx`, closing the mapping handle once mapped).
        unsafe {
            if fd < 0 {
                let p = VirtualAlloc(
                    at as *mut core::ffi::c_void,
                    len,
                    MEM_RESERVE | MEM_COMMIT,
                    PAGE_READWRITE,
                );
                if !p.is_null() && p as u64 == at {
                    return Ok(p as *mut u8);
                }
                if !p.is_null() {
                    windows_sys::Win32::System::Memory::VirtualFree(
                        p,
                        0,
                        windows_sys::Win32::System::Memory::MEM_RELEASE,
                    );
                }
                if !anywhere {
                    return Err(0);
                }
                let p = VirtualAlloc(
                    core::ptr::null_mut(),
                    len,
                    MEM_RESERVE | MEM_COMMIT,
                    PAGE_READWRITE,
                );
                return if p.is_null() {
                    Err(0)
                } else {
                    Ok(p as *mut u8)
                };
            }
            let hmap = CreateFileMappingW(
                fd as _,
                core::ptr::null(),
                PAGE_WRITECOPY,
                0,
                0,
                core::ptr::null(),
            );
            if hmap.is_null() {
                return Err(0);
            }
            let hi = (offset >> 32) as u32;
            let lo = offset as u32;
            let mut view = MapViewOfFileEx(
                hmap,
                FILE_MAP_COPY,
                hi,
                lo,
                len,
                at as *mut core::ffi::c_void,
            );
            if view.Value.is_null() && anywhere {
                view = MapViewOfFileEx(hmap, FILE_MAP_COPY, hi, lo, len, core::ptr::null_mut());
            }
            CloseHandle(hmap);
            if view.Value.is_null() {
                Err(0)
            } else {
                Ok(view.Value as *mut u8)
            }
        }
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
    // SAFETY: queries whether `ptr` is `MEM_PRIVATE` (`VirtualAlloc`) or a mapped file view
    // (`MapViewOfFileEx`), and releases it with the matching Win32 call.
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

/// Which file one is, whatever is written into it since and whatever paths lead to it: its device, its
/// number there and when it was made (a file's number is given to another once it is gone).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Place {
    device: u64,
    number: u64,
    made: Option<std::time::SystemTime>,
}

impl Place {
    /// The open file `file`'s.
    pub fn of(file: &std::fs::File) -> std::io::Result<Place> {
        let meta = file.metadata()?;
        #[cfg(unix)]
        let (device, number) = {
            use std::os::unix::fs::MetadataExt as _;
            (meta.dev(), meta.ino())
        };
        #[cfg(windows)]
        let (device, number) = numbers_of(file)?;
        let made = meta.created().ok();
        Ok(Place {
            device,
            number,
            made,
        })
    }
}

/// The open file `file`'s volume and its number there.
#[cfg(windows)]
fn numbers_of(file: &std::fs::File) -> std::io::Result<(u64, u64)> {
    use windows_sys::Win32::Storage::FileSystem::{
        BY_HANDLE_FILE_INFORMATION, GetFileInformationByHandle,
    };
    let mut info = std::mem::MaybeUninit::<BY_HANDLE_FILE_INFORMATION>::zeroed();
    // SAFETY: the handle is open for the call, and the call writes the structure it is given; all of its
    // fields are integers, which zeros are values of.
    let info = unsafe {
        if GetFileInformationByHandle(file.as_raw_handle(), info.as_mut_ptr()) == 0 {
            return Err(std::io::Error::last_os_error());
        }
        info.assume_init()
    };
    let number = u64::from(info.nFileIndexHigh) << 32 | u64::from(info.nFileIndexLow);
    Ok((u64::from(info.dwVolumeSerialNumber), number))
}

/// A whole file mapped read-only ([`map_readonly`]): its bytes, and which file it is.
pub struct ReadOnlyMap(memmap2::Mmap, Place);

impl ReadOnlyMap {
    /// The file mapped (asked of what was opened, not of its path).
    pub fn place(&self) -> Place {
        self.1
    }
}

impl std::ops::Deref for ReadOnlyMap {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.0
    }
}

impl AsRef<[u8]> for ReadOnlyMap {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

/// The file at `path` mapped read-only, whole (`None` when it cannot be opened or mapped, or is
/// empty), for a file its writers replace only by renaming a new one into place: spec 017 FR22's
/// validated-record index, read by every process, binary-searched over a few of its pages.
pub fn map_readonly(path: &Path) -> Option<ReadOnlyMap> {
    let file = std::fs::File::open(path).ok()?;
    if file.metadata().ok()?.len() == 0 {
        return None;
    }
    let place = Place::of(&file).ok()?;
    // SAFETY: a read-only private mapping (MAP_PRIVATE, PROT_READ) of the whole file; the files
    // mapped so are written to a temporary file and renamed into place, never modified or
    // truncated under readers (a mapping keeps the replaced file's pages).
    let map = unsafe { memmap2::MmapOptions::new().map_copy_read_only(&file) }.ok()?;
    Some(ReadOnlyMap(map, place))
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

/// The directory `<name>-<user>` in the system's directory for temporary files, this user's alone: made
/// now, or found so (no link, no other user's, open to no one else). `None` where there is none to
/// have.
pub fn own_temp_dir(name: &str) -> Option<PathBuf> {
    let temp = std::env::temp_dir();
    own_dir_in(&temp, name).filter(|d| d.is_absolute())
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

/// The IR region files mapped at their base address (`.ir`, `.ir.sig`), by where each starts: where
/// it ends, its path and the identity of its bytes. slean-ir's declaration lookups find an IR
/// entries array's file by the array's address (spec 017 FR27, `IrDecls`). A Mathlib import maps
/// 22,000 IR regions and looks a few hundred up: the regions noted are sorted at the first lookup
/// after them (a map insert and a path allocation per region cost 15 M instructions of an `import
/// Mathlib` image hit). None is forgotten: a region stays for the process's life (spec 003 FR17).
#[derive(Default)]
struct IrRegions {
    /// The regions: start, end, their path's range in `paths`, identity.
    regions: Vec<(usize, usize, u32, u32, FileId)>,
    /// How many of them are in order, the first ones.
    sorted: usize,
    /// The paths of the regions, one after the other.
    paths: Vec<u8>,
}

fn ir_regions() -> &'static slean_base::sync::Mutex<IrRegions> {
    static R: slean_base::sync::OnceLock<slean_base::sync::Mutex<IrRegions>> =
        slean_base::sync::OnceLock::new();
    R.get_or_init(Default::default)
}

/// Notes the IR region file `path` of identity `id`, mapped at `start` for `size` bytes.
pub fn note_ir_region(start: usize, size: usize, path: &[u8], id: FileId) {
    let mut r = ir_regions().lock().unwrap();
    let off = r.paths.len() as u32;
    r.paths.extend_from_slice(path);
    r.regions.push((
        start,
        start.saturating_add(size),
        off,
        path.len() as u32,
        id,
    ));
}

/// What the IR regions' map holds, in bytes (`SLEAN_LOG=import-census`).
pub fn ir_regions_footprint() -> usize {
    let r = ir_regions().lock().unwrap();
    r.regions.capacity() * std::mem::size_of::<(usize, usize, u32, u32, FileId)>()
        + r.paths.capacity()
}

/// The path and identity of the IR region file whose mapping holds `addr`.
pub fn ir_region_of(addr: usize) -> Option<(Box<[u8]>, FileId)> {
    let mut r = ir_regions().lock().unwrap();
    if r.sorted != r.regions.len() {
        r.regions.sort_unstable_by_key(|x| x.0);
        r.regions.shrink_to_fit();
        r.sorted = r.regions.len();
    }
    let i = r.regions.partition_point(|x| x.0 <= addr).checked_sub(1)?;
    let (_, end, off, len, id) = r.regions[i];
    (addr < end).then(|| {
        (
            r.paths[off as usize..off as usize + len as usize].into(),
            id,
        )
    })
}

#[cfg(test)]
mod ir_region_tests {
    use super::*;

    /// spec 017 FR27: an IR entries array's file is found by an address inside its mapping, among
    /// the regions noted before and since the last lookup.
    #[test]
    fn an_ir_region_is_found_by_an_address_inside_it() {
        let id = |ino: u64| FileId {
            size: 100,
            mtime: 1,
            mtime_ns: 0,
            ctime: 1,
            ctime_ns: 0,
            dev: 9,
            ino,
        };
        // Addresses no real mapping uses here (the registry is process-global).
        let base = 0x7ab0_0000_0000usize;
        note_ir_region(base + 0x2_0000, 0x1000, b"/l/B.ir", id(2));
        note_ir_region(base, 0x1000, b"/l/A.ir", id(1));
        assert_eq!(ir_region_of(base + 0x10).map(|r| r.1.ino), Some(1));
        assert_eq!(ir_region_of(base + 0x2_0fff).map(|r| r.1.ino), Some(2));
        assert_eq!(ir_region_of(base + 0x1000), None, "past A");
        note_ir_region(base + 0x1_0000, 0x800, b"/l/C.ir", id(3));
        assert_eq!(
            ir_region_of(base + 0x1_0010),
            Some((b"/l/C.ir".to_vec().into_boxed_slice(), id(3)))
        );
        assert_eq!(ir_region_of(base + 0x10).map(|r| r.1.ino), Some(1));
        assert_eq!(ir_region_of(base + 0x1_0800), None, "past C");
    }

    /// spec 003 FR17: regions are given three quarters of the mappings a process may have.
    #[test]
    #[cfg(target_os = "linux")]
    fn some_mappings_are_left_for_the_heap() {
        assert_eq!(most_mapped_of(Some("65530\n")), 49_146);
        assert_eq!(most_mapped_of(None), 49_146);
        assert_eq!(most_mapped_of(Some("1048576")), 786_432);
    }

    /// spec 011 FR32: a file's identity tells most of its later changes once its last one is a while back.
    #[test]
    fn a_file_just_changed_is_not_known_by_its_identity() {
        use std::time::{Duration, UNIX_EPOCH};
        let id = |mtime, ctime, ctime_ns| FileId {
            mtime,
            ctime,
            ctime_ns,
            ..FileId::default()
        };
        let at = |ms| UNIX_EPOCH + Duration::from_millis(ms);
        let changed = id(1000, 1000, 500_000_000);
        assert!(!changed.settled(at(1_000_500)), "at once");
        assert!(!changed.settled(at(1_003_400)), "less than 3 s after");
        assert!(changed.settled(at(1_003_600)));
        // the modification time put back: the change time tells; set to come: never
        assert!(!id(10, 1000, 500_000_000).settled(at(1_003_400)));
        assert!(!id(2000, 1000, 500_000_000).settled(at(1_003_600)));
        // times in whole seconds
        assert!(!id(1000, 1000, 0).settled(at(1_002_999)));
        assert!(!id(0, 1000, 0).changed_before((1000, 999_999_999)));
        assert!(id(0, 1000, 0).changed_before((1001, 0)));
        assert!(!id(0, 1000, 7).changed_before((1000, 7)));
        assert!(id(0, 1000, 7).changed_before((1000, 8)));
    }

    /// spec 011 FR32: a file's identity tells all of its later changes only while nobody can write it, by a
    /// descriptor or a mapping, where the kernel says so.
    #[test]
    #[cfg(target_os = "linux")]
    fn an_identity_tells_all_only_while_nobody_can_write_the_file() {
        use std::io::Write as _;
        let path = std::env::temp_dir().join(format!("slean-told-{}", std::process::id()));
        std::fs::write(&path, [7; 4096]).unwrap();
        let name = path.as_os_str().as_encoded_bytes();
        let told_now = || {
            let id = FileId::of_path(&name).unwrap();
            (told(&name, &id), id)
        };
        if !leases_tell(std::fs::File::open(&path).unwrap().as_raw_fd()) {
            assert_eq!(told_now().0, Told::None, "just written");
            return std::fs::remove_file(&path).unwrap();
        }
        // past the clock's step
        std::thread::sleep(std::time::Duration::from_millis(1100));
        let (told, id) = told_now();
        assert_eq!(told, Told::All);
        let mut writer = std::fs::File::options().write(true).open(&path).unwrap();
        assert_eq!(told_now(), (Told::None, id), "open for writing");
        writer.write_all(&[8]).unwrap();
        drop(writer);
        assert_ne!(told_now().1, id, "written: another identity");
        std::thread::sleep(std::time::Duration::from_millis(1100));
        let (told, id) = told_now();
        assert_eq!(told, Told::All);
        assert_eq!(
            super::told(&name, &FileId::default()),
            Told::None,
            "another"
        );
        // nothing is left of the lease: a writer that would not wait is let in
        use std::os::unix::fs::OpenOptionsExt as _;
        std::fs::File::options()
            .write(true)
            .custom_flags(libc::O_NONBLOCK)
            .open(&path)
            .expect("no lease left");
        // through a mapping
        let writer = std::fs::File::options()
            .read(true)
            .write(true)
            .open(&path)
            .unwrap();
        // SAFETY: a file of this test's own.
        let mut map = unsafe { memmap2::MmapMut::map_mut(&writer) }.unwrap();
        drop(writer);
        map[0] = 9;
        assert_ne!(told_now().1, id, "stored: another identity");
        // which keeps the file open for writing, though the program closed it
        std::thread::sleep(std::time::Duration::from_millis(1100));
        assert_eq!(told_now().0, Told::None, "mapped for writing");
        drop(map);
        super::until_closed(&path);
        assert_eq!(told_now().0, Told::All);
        std::fs::remove_file(&path).unwrap();
    }

    /// spec 011 FR32: a file whose lease is refused (another user's: the toolchain's in a container), and one
    /// on a file system that isn't known to date every change (an overlay, `/proc`), never tells all.
    #[test]
    #[cfg(target_os = "linux")]
    fn no_identity_tells_all_without_a_lease() {
        for name in ["/proc/self/limits", "/etc/passwd", "/usr/bin/env"] {
            let file = std::fs::File::open(name).unwrap();
            let id = FileId::of_metadata(&file.metadata().unwrap());
            if !leases_tell(file.as_raw_fd()) || lease(&file).is_none() {
                assert_ne!(told(name.as_bytes(), &id), Told::All, "{name}");
            }
        }
    }
}
