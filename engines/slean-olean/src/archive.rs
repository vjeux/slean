//! Region archives: one file per library directory holding the region files under it (`.olean`,
//! `.olean.server`, `.olean.private`, `.ir`, `.ir.sig`), so that importing maps each region from
//! one open file instead of opening, stat-ing, reading and closing every region file (55,625 files
//! for `import Mathlib`, ≈80% of the import's kernel time).
//!
//! The archive is `<dir>/.slean-regions`. Each region's bytes are stored unchanged at a
//! page-aligned offset (copied with `copy_file_range`, which shares the blocks on filesystems with
//! reflinks), so `slean_olean_abi::reader::read_file` maps them at their base address exactly as from the
//! file and validates the same header. Every entry records its source file's identity (size,
//! modification and change times, device, inode); a region whose file no longer has that identity
//! (Lake rebuilt the module) is read from the file instead, so one rebuilt module never disables
//! the rest of the archive. Archives are written to a temporary file and renamed into place, never
//! updated under readers.
//!
//! Building is explicit for now (`cargo xtask regions-archive DIR...`): an archive of Mathlib's
//! library is 6 GB, which doubles the disk it uses where `copy_file_range` cannot share blocks
//! (ext4), and a cold build takes minutes, too long to run lazily inside someone's `import`. The
//! plan is a Lake post-build step that rebuilds the archive of the library directory it just
//! wrote, only when the filesystem shares blocks (`FICLONE` succeeds) or the user opts in
//! (`SLEAN_TUNE=region-archives=build`).
//!
//! Layout (little-endian): a page-sized header (4096 bytes; 16 KiB on Apple Silicon): `"SLREGION"`,
//! version (u32), entry count (u32),
//! offset and size of the record table, offset and size of the name table; the region data; then
//! the records, sorted by path relative to the directory, 80 bytes each: name offset (u32), name
//! length (u32), size, base address, data offset, mtime (s, ns), ctime (s, ns), device, inode
//! (u64 each, times as i64 seconds and u64 nanoseconds); then the names.

// System calls: the tables' mapping, regions mapped at their base addresses, `copy_file_range`,
// `FICLONE`.
#![allow(unsafe_code)]

use std::borrow::Cow;
use std::ffi::OsStr;
use std::io::Write;
#[cfg(unix)]
use std::os::unix::ffi::OsStrExt;
#[cfg(unix)]
use std::os::unix::fs::FileExt;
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

/// The open file `f`'s [`RawFile`].
#[inline]
pub fn raw_file_of(f: &std::fs::File) -> RawFile {
    #[cfg(unix)]
    {
        f.as_raw_fd()
    }
    #[cfg(windows)]
    {
        f.as_raw_handle() as isize
    }
}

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

#[inline]
fn os_as_bytes(s: &OsStr) -> Cow<'_, [u8]> {
    #[cfg(unix)]
    {
        Cow::Borrowed(s.as_bytes())
    }
    #[cfg(windows)]
    {
        match s.to_str() {
            Some(t) => Cow::Borrowed(t.as_bytes()),
            None => Cow::Owned(s.to_string_lossy().into_owned().into_bytes()),
        }
    }
}

#[cfg(any(test, not(target_os = "linux")))]
fn file_read_at(file: &std::fs::File, buf: &mut [u8], offset: u64) -> std::io::Result<usize> {
    #[cfg(unix)]
    {
        file.read_at(buf, offset)
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::FileExt as _;
        file.seek_read(buf, offset)
    }
}

#[allow(unused_mut)]
fn file_read_exact_at(
    file: &std::fs::File,
    mut buf: &mut [u8],
    mut offset: u64,
) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        file.read_exact_at(buf, offset)
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::FileExt as _;
        while !buf.is_empty() {
            let n = file.seek_read(buf, offset)?;
            if n == 0 {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::UnexpectedEof,
                    "failed to fill whole buffer",
                ));
            }
            buf = &mut buf[n..];
            offset += n as u64;
        }
        Ok(())
    }
}

#[allow(unused_mut)]
fn file_write_all_at(file: &std::fs::File, mut buf: &[u8], mut offset: u64) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        file.write_all_at(buf, offset)
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::FileExt as _;
        while !buf.is_empty() {
            let n = file.seek_write(buf, offset)?;
            if n == 0 {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::WriteZero,
                    "failed to write whole buffer",
                ));
            }
            buf = &buf[n..];
            offset += n as u64;
        }
        Ok(())
    }
}

pub const FILE_NAME: &str = ".slean-regions";
const MAGIC: &[u8; 8] = b"SLREGION";
const VERSION: u32 = 1;
const HEADER: usize = PAGE as usize;
const RECORD: usize = 80;
/// The archives with at least this many regions look their names up through a hash index
/// ([`Archive::find`]).
const INDEXED: usize = 64;
/// A name hash two of an archive's names share, in its index: those are found by binary search.
const COLLIDED: u32 = u32::MAX;

/// The hash of a region's name in an archive's index.
fn name_hash(name: &[u8]) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = rustc_hash::FxHasher::default();
    name.hash(&mut h);
    h.finish()
}
/// The page/allocation granularity the regions and tables are aligned to, so that each maps at
/// its offset: Apple Silicon's 16 KiB (spec 035 FR7), Windows' 64 KiB `MapViewOfFileEx`
/// granularity (spec 035 FR11), 4096 bytes elsewhere. Lean aligns region base addresses to 64 KiB
/// (`library/module.cpp`), so they map at all three.
const PAGE: u64 = if cfg!(all(target_vendor = "apple", target_arch = "aarch64")) {
    16 << 10
} else if cfg!(windows) {
    64 << 10
} else {
    4096
};
/// The region file kinds (`readModuleDataPartsOfMod`, `readIRPartsOfMod`).
const EXTENSIONS: [&str; 5] = [
    ".olean",
    ".olean.server",
    ".olean.private",
    ".ir",
    ".ir.sig",
];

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
        // spec 031 FR106: a file's identity is what a recorded `lake build` read of it (an import
        // image's key files, a region archive's sources).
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

/// Whether a copy made of the open file `file` (`path`, of the identity `id`) from now on is what the file
/// holds for as long as it has that identity ([`told`]). Waits for a file changed in the clock's present step
/// to be past it. Where the kernel can't say so, it's as the caller asked: a build makes no archive there
/// ([`refresh`]).
fn copy_lasts(path: &Path, file: &std::fs::File, id: &FileId) -> bool {
    #[cfg(target_os = "linux")]
    if leases_tell(file.as_raw_fd()) {
        for _ in 0..20 {
            if id.changed_before(clock_step()) {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
        return told(&os_as_bytes(path.as_os_str()), id) == Told::All;
    }
    let _ = (path, file, id);
    true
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

/// An archived region: where its bytes are in the archive and where they go in memory.
#[derive(Clone, Copy, Debug)]
pub struct Entry {
    pub size: u64,
    pub base_addr: u64,
    pub offset: u64,
    pub source: FileId,
}

/// An open archive: its file (kept open for mapping) and its mapped record and name tables.
pub struct Archive {
    /// The archive file, open while a region may still be mapped from it.
    file: std::fs::File,
    tables: Tables,
    count: usize,
    records: usize,
    names: usize,
    /// The archive file's own identity.
    id: FileId,
    /// Where its regions end (its tables start): a record whose region would pass it (a damaged
    /// table) maps nothing, rather than pages past the end of the file.
    regions_end: u64,
    /// The hash index of a large archive's names ([`Self::find`]): a name's hash to its record, or
    /// [`COLLIDED`] for a hash two names share.
    index: slean_base::sync::OnceLock<rustc_hash::FxHashMap<u64, u32>>,
}

/// An archive's record and name tables: mapped, or read (an empty archive's).
enum Tables {
    Mapped(memmap2::Mmap),
    Read(Vec<u8>),
}

fn u32_at(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes(b[o..o + 4].try_into().unwrap())
}
fn u64_at(b: &[u8], o: usize) -> u64 {
    u64::from_le_bytes(b[o..o + 8].try_into().unwrap())
}

impl Archive {
    /// Opens `<dir>/.slean-regions`, or `None` if it is missing or not a valid archive.
    pub fn open(dir: &Path) -> Option<Archive> {
        let path = dir.join(FILE_NAME);
        let file = std::fs::File::open(&path);
        // spec 031 FR106: an archive (or its absence) is what a recorded `lake build` read.
        slean_base::observe::read_file(&path, file.as_ref().ok());
        let file = file.ok()?;
        let meta = file.metadata().ok()?;
        let len = meta.len();
        let mut header = [0u8; 52];
        file_read_exact_at(&file, &mut header, 0).ok()?;
        if &header[..8] != MAGIC || u32_at(&header, 8) != VERSION {
            return None;
        }
        let count = u32_at(&header, 12) as usize;
        let (rec_off, rec_len) = (u64_at(&header, 16), u64_at(&header, 24));
        let (names_off, names_len) = (u64_at(&header, 32), u64_at(&header, 40));
        if rec_len != (count * RECORD) as u64
            || rec_off.checked_add(rec_len) != Some(names_off)
            || names_off.checked_add(names_len)? > len
            || rec_off % PAGE != 0
        {
            return None;
        }
        let tables_len = (rec_len + names_len) as usize;
        let tables = if tables_len == 0 {
            Tables::Read(Vec::new())
        } else {
            // SAFETY: a read-only private mapping (MAP_PRIVATE, PROT_READ) of the tables, inside
            // the file (checked above); archives are written to a temporary file and renamed into
            // place, never modified under readers.
            Tables::Mapped(
                unsafe {
                    memmap2::MmapOptions::new()
                        .offset(rec_off)
                        .len(tables_len.max(1))
                        .map_copy_read_only(&file)
                }
                .ok()?,
            )
        };
        Some(Archive {
            id: FileId::of_metadata(&meta),
            file,
            tables,
            count,
            records: 0,
            names: rec_len as usize,
            regions_end: rec_off,
            index: slean_base::sync::OnceLock::new(),
        })
    }

    /// Whether the entry `e`'s region lies inside the archive's regions.
    fn inside(&self, e: &Entry) -> bool {
        e.offset
            .checked_add(e.size)
            .is_some_and(|end| end <= self.regions_end)
    }

    fn tables(&self) -> &[u8] {
        match &self.tables {
            Tables::Mapped(m) => m,
            Tables::Read(b) => b,
        }
    }

    /// The `i`th record's name; empty when the range its record gives lies outside the names table
    /// (a damaged archive, spec 017 FR49: the name matches nothing, and the module is read from its
    /// file instead of a panic).
    fn name(&self, i: usize) -> &[u8] {
        let t = self.tables();
        let r = self.records + i * RECORD;
        let (o, l) = (u32_at(t, r) as usize, u32_at(t, r + 4) as usize);
        let start = self.names + o;
        t.get(start..start + l).unwrap_or(&[])
    }

    fn entry(&self, i: usize) -> Entry {
        let t = self.tables();
        let r = self.records + i * RECORD;
        Entry {
            size: u64_at(t, r + 8),
            base_addr: u64_at(t, r + 16),
            offset: u64_at(t, r + 24),
            source: FileId {
                mtime: u64_at(t, r + 32) as i64,
                mtime_ns: u64_at(t, r + 40),
                ctime: u64_at(t, r + 48) as i64,
                ctime_ns: u64_at(t, r + 56),
                dev: u64_at(t, r + 64),
                ino: u64_at(t, r + 72),
                size: u64_at(t, r + 8),
            },
        }
    }

    /// The archive file's own identity, when it was opened.
    pub fn id(&self) -> FileId {
        self.id
    }

    /// The entry of `rel` (a path relative to the archive's directory). A large archive (a library
    /// directory's: Mathlib's holds 44,000 regions, each looked up by an import) answers through a
    /// hash index of its names built on its first lookup (the binary search was 2.6% of an `import
    /// Mathlib` image hit, the name comparisons more); a small one by binary search.
    pub fn find(&self, rel: &[u8]) -> Option<Entry> {
        if self.count < INDEXED {
            return self.find_sorted(rel);
        }
        let index = self.index.get_or_init(|| {
            let mut m =
                rustc_hash::FxHashMap::with_capacity_and_hasher(self.count, Default::default());
            for i in 0..self.count {
                m.entry(name_hash(self.name(i)))
                    .and_modify(|v| *v = COLLIDED)
                    .or_insert(i as u32);
            }
            m
        });
        match index.get(&name_hash(rel)) {
            Some(&COLLIDED) => self.find_sorted(rel),
            Some(&i) => (self.name(i as usize) == rel).then(|| self.entry(i as usize)),
            None => None,
        }
    }

    /// [`Self::find`] by binary search of the names (sorted when the archive was written).
    fn find_sorted(&self, rel: &[u8]) -> Option<Entry> {
        let (mut lo, mut hi) = (0usize, self.count);
        while lo < hi {
            let mid = (lo + hi) / 2;
            match self.name(mid).cmp(rel) {
                std::cmp::Ordering::Less => lo = mid + 1,
                std::cmp::Ordering::Greater => hi = mid,
                std::cmp::Ordering::Equal => return Some(self.entry(mid)),
            }
        }
        None
    }

    pub fn len(&self) -> usize {
        self.count
    }

    /// Every entry, in the order of their names.
    pub fn entries(&self) -> Vec<Entry> {
        (0..self.count).map(|i| self.entry(i)).collect()
    }

    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// Maps the region of `e` at its base address (copy-on-write, as the reader maps files), or
    /// `None` when that address range is taken.
    /// Maps `e`'s region at its base address (`None` when that address is taken).
    pub fn map(&self, e: &Entry) -> Option<*mut u8> {
        self.map_with(e, false)
    }

    /// Maps `e`'s region at its base address, or else where the kernel puts it (the reader then
    /// relocates its pointers, as for a region read into a buffer).
    /// Reads `buf.len()` bytes of entry `e`'s region, from its byte `at` on, from the archive file
    /// rather than a mapping (spec 017 FR26: the reader's header and root slot, so that loading a
    /// region touches none of its mapped pages): whether all of them were read.
    pub fn read_region_bytes(&self, e: &Entry, at: u64, buf: &mut [u8]) -> bool {
        if !self.inside(e) || at.saturating_add(buf.len() as u64) > e.size {
            return false;
        }
        file_read_exact_at(&self.file, buf, e.offset + at).is_ok()
    }

    pub fn map_anywhere(&self, e: &Entry) -> Option<*mut u8> {
        self.map_with(e, true)
    }

    fn map_with(&self, e: &Entry, anywhere: bool) -> Option<*mut u8> {
        if !self.inside(e) {
            return None;
        }
        // At its base address, or (`anywhere`: its base address taken, the region read again while
        // still mapped, or unavailable) where the kernel puts it, its pointers relocated by the
        // reader as for a region read into a buffer.
        map_at(
            raw_file_of(&self.file),
            e.offset,
            e.size as usize,
            e.base_addr,
            anywhere,
        )
    }

    /// The `len` bytes of `e`'s region at `off`, read from the archive's file (a positioned read,
    /// without mapping the region), or `None` past its end.
    pub fn read_at(&self, e: &Entry, off: u64, len: usize) -> Option<Vec<u8>> {
        if off.checked_add(len as u64)? > e.size || !self.inside(e) {
            return None;
        }
        let mut b = vec![0u8; len];
        file_read_exact_at(&self.file, &mut b, e.offset + off).ok()?;
        Some(b)
    }
}

/// Copies up to `len` bytes of `src` at `off_in` to `out` at `off_out`, advancing both offsets:
/// Linux's `copy_file_range`, which shares the blocks where the filesystem can, or elsewhere
/// (Darwin, spec 035 FR7) a positioned read and write through a buffer.
#[cfg(target_os = "linux")]
fn copy_range(
    src: &std::fs::File,
    off_in: &mut i64,
    out: &std::fs::File,
    off_out: &mut i64,
    len: usize,
) -> std::io::Result<usize> {
    // SAFETY: both descriptors are open files we own; the offsets are ours.
    let r =
        unsafe { libc::copy_file_range(src.as_raw_fd(), off_in, out.as_raw_fd(), off_out, len, 0) };
    if r < 0 {
        return Err(std::io::Error::last_os_error());
    }
    Ok(r as usize)
}

#[cfg(not(target_os = "linux"))]
fn copy_range(
    src: &std::fs::File,
    off_in: &mut i64,
    out: &std::fs::File,
    off_out: &mut i64,
    len: usize,
) -> std::io::Result<usize> {
    copy_range_buffered(src, off_in, out, off_out, len)
}

/// The positioned copy through a buffer (Darwin's [`copy_range`]; compiled for tests on Linux too).
#[cfg(any(test, not(target_os = "linux")))]
fn copy_range_buffered(
    src: &std::fs::File,
    off_in: &mut i64,
    out: &std::fs::File,
    off_out: &mut i64,
    len: usize,
) -> std::io::Result<usize> {
    let mut buf = vec![0u8; len.min(1 << 20)];
    let n = file_read_at(src, &mut buf, *off_in as u64)?;
    file_write_all_at(out, &buf[..n], *off_out as u64)?;
    *off_in += n as i64;
    *off_out += n as i64;
    Ok(n)
}

/// The `mmap` flag that maps at the requested address only if it is free: Linux's
/// `MAP_FIXED_NOREPLACE`. Elsewhere (Darwin, spec 035 FR7) the address is only a hint, which the
/// kernel honors when the range is free; [`Archive::map`] checks the address either way.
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
/// address, or, `anywhere`, else where the kernel puts it (the caller relocates its pointers):
/// `None` when neither can be had, or the process has as many as it may ([`most_mapped`]). Release
/// with [`unmap_at`].
pub fn map_at(fd: RawFile, offset: u64, len: usize, at: u64, anywhere: bool) -> Option<*mut u8> {
    use std::sync::atomic::Ordering::Relaxed;
    #[cfg(target_os = "linux")]
    if MAPPED.load(Relaxed) >= most_mapped() {
        return None;
    }
    let mapped = map_at_(fd, offset, len, at, anywhere);
    if mapped.is_some() {
        MAPPED.fetch_add(1, Relaxed);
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
            let hmap = CreateFileMappingW(
                fd as _,
                core::ptr::null(),
                PAGE_WRITECOPY,
                0,
                0,
                core::ptr::null(),
            );
            if hmap.is_null() {
                return None;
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
            (!view.Value.is_null()).then_some(view.Value as *mut u8)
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

/// What [`build`] wrote.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct BuildStats {
    pub regions: usize,
    pub bytes: u64,
    pub skipped: usize,
    /// Regions kept from the previous archive ([`refresh`]).
    pub reused: usize,
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for e in std::fs::read_dir(dir)? {
        let e = e?;
        let t = e.file_type()?;
        let p = e.path();
        if t.is_dir() {
            walk(&p, out)?;
        } else if t.is_file() {
            let name = p.file_name().map(os_as_bytes).unwrap_or(Cow::Borrowed(&[]));
            if EXTENSIONS.iter().any(|x| name.ends_with(x.as_bytes())) {
                out.push(p);
            }
        }
    }
    Ok(())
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

/// Writes `<dir>/.slean-regions` with every region file under `dir` (a temporary file renamed
/// into place). Files that are not regions (wrong magic) are skipped.
pub fn build(dir: &Path) -> Result<BuildStats, String> {
    build_with(dir, None)
}

/// [`build`], starting from a clone of `base` (the directory's current archive, cloned whole with
/// `FICLONE`) whose regions are kept where their source files did not change: only new and
/// changed regions are copied, after the old archive's end. Fails when cloning fails, or when
/// dead regions would make up more than half of the result.
fn build_with(dir: &Path, base: Option<&Archive>) -> Result<BuildStats, String> {
    let err = |e: std::io::Error| format!("{}: {e}", dir.display());
    let mut files = Vec::new();
    walk(dir, &mut files).map_err(err)?;
    let mut items: Vec<(Vec<u8>, PathBuf)> = files
        .into_iter()
        .filter_map(|f| {
            #[allow(unused_mut)]
            let mut rel = os_as_bytes(f.strip_prefix(dir).ok()?.as_os_str()).into_owned();
            #[cfg(windows)]
            for b in &mut rel {
                if *b == b'\\' {
                    *b = b'/';
                }
            }
            Some((rel, f))
        })
        .collect();
    items.sort();
    let tmp = dir.join(format!("{FILE_NAME}.tmp.{}", std::process::id()));
    let result = (|| -> Result<BuildStats, String> {
        let mut out = std::fs::File::create(&tmp).map_err(err)?;
        let mut stats = BuildStats::default();
        let mut records: Vec<u8> = Vec::new();
        let mut names: Vec<u8> = Vec::new();
        let mut pos = HEADER as u64;
        if let Some(b) = base {
            #[cfg(target_os = "linux")]
            let cloned = {
                const FICLONE: libc::c_ulong = 0x4004_9409;
                // SAFETY: both descriptors are ours.
                Some(unsafe { libc::ioctl(out.as_raw_fd(), FICLONE, b.file.as_raw_fd()) } == 0)
            };
            #[cfg(not(target_os = "linux"))]
            let cloned: Option<bool> = {
                let _ = b;
                Some(false)
            };
            if cloned != Some(true) {
                return Err(format!("{}: cannot clone the archive", dir.display()));
            }
            pos = out.metadata().map_err(err)?.len().div_ceil(PAGE) * PAGE;
        }
        out.set_len(pos).map_err(err)?;
        let mut count = 0u32;
        let mut live = HEADER as u64;
        for (rel, f) in &items {
            if let Some(e) = base.and_then(|b| b.find(rel))
                && FileId::of_path(&os_as_bytes(f.as_os_str())) == Some(e.source)
            {
                let id = e.source;
                records.extend_from_slice(&(names.len() as u32).to_le_bytes());
                records.extend_from_slice(&(rel.len() as u32).to_le_bytes());
                for w in [
                    id.size,
                    e.base_addr,
                    e.offset,
                    id.mtime as u64,
                    id.mtime_ns,
                    id.ctime as u64,
                    id.ctime_ns,
                    id.dev,
                    id.ino,
                ] {
                    records.extend_from_slice(&w.to_le_bytes());
                }
                names.extend_from_slice(rel);
                count += 1;
                stats.regions += 1;
                stats.reused += 1;
                stats.bytes += id.size;
                live += id.size.div_ceil(PAGE) * PAGE;
                continue;
            }
            let Ok(src) = std::fs::File::open(f) else {
                stats.skipped += 1;
                continue;
            };
            let Ok(meta) = src.metadata() else {
                stats.skipped += 1;
                continue;
            };
            let id = FileId::of_metadata(&meta);
            let mut header = [0u8; crate::header::HEADER_SIZE];
            if file_read_exact_at(&src, &mut header, 0).is_err() || &header[..5] != b"olean" {
                stats.skipped += 1;
                continue;
            }
            let base = u64_at(&header, 80);
            // (a file being written is left to its own readers)
            if !base.is_multiple_of(PAGE) || !copy_lasts(f, &src, &id) {
                stats.skipped += 1;
                continue;
            }
            // copy the region (shares blocks where the filesystem can)
            let mut off_in: i64 = 0;
            let mut off_out: i64 = pos as i64;
            // Clone the whole blocks; write the last partial block (zero-padded) ourselves. Cloning
            // a partial block made btrfs copy it, and extending the file past it made btrfs wait
            // for that write, region after region.
            let tail = (id.size % PAGE) as usize;
            let mut left = id.size as usize - tail;
            while left > 0 {
                match copy_range(&src, &mut off_in, &out, &mut off_out, left) {
                    Ok(r) if r > 0 => left -= r,
                    Ok(_) => return Err(format!("{}: copy failed: end of file", f.display())),
                    Err(e) => return Err(format!("{}: copy failed: {e}", f.display())),
                }
            }
            if tail > 0 {
                let mut block = vec![0u8; PAGE as usize];
                file_read_exact_at(&src, &mut block[..tail], off_in as u64)
                    .and_then(|()| file_write_all_at(&out, &block, off_out as u64))
                    .map_err(|e| format!("{}: copy failed: {e}", f.display()))?;
            }
            records.extend_from_slice(&(names.len() as u32).to_le_bytes());
            records.extend_from_slice(&(rel.len() as u32).to_le_bytes());
            for w in [
                id.size,
                base,
                pos,
                id.mtime as u64,
                id.mtime_ns,
                id.ctime as u64,
                id.ctime_ns,
                id.dev,
                id.ino,
            ] {
                records.extend_from_slice(&w.to_le_bytes());
            }
            names.extend_from_slice(rel);
            count += 1;
            stats.regions += 1;
            stats.bytes += id.size;
            live += id.size.div_ceil(PAGE) * PAGE;
            // No `set_len` per region: `copy_file_range` beyond the end leaves a hole, and resizing
            // the file after every clone made btrfs wait on each one (40 s instead of 1 s for the
            // toolchain's 12,943 regions).
            pos = (pos + id.size).div_ceil(PAGE) * PAGE;
        }
        if base.is_some() && pos > 2 * live {
            return Err(format!("{}: mostly dead regions", dir.display()));
        }
        let rec_off = pos;
        let names_off = rec_off + records.len() as u64;
        let w = |b: &[u8], at: u64| -> Result<(), String> {
            file_write_all_at(&out, b, at).map_err(|_| format!("{}: write failed", tmp.display()))
        };
        w(&records, rec_off)?;
        w(&names, names_off)?;
        let mut h = Vec::with_capacity(48);
        h.extend_from_slice(MAGIC);
        h.extend_from_slice(&VERSION.to_le_bytes());
        h.extend_from_slice(&count.to_le_bytes());
        for v in [rec_off, records.len() as u64, names_off, names.len() as u64] {
            h.extend_from_slice(&v.to_le_bytes());
        }
        w(&h, 0)?;
        out.flush().map_err(err)?;
        out.sync_data().map_err(err)?;
        drop(out);
        std::fs::rename(&tmp, dir.join(FILE_NAME)).map_err(err)?;
        Ok(stats)
    })();
    if result.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    result
}

type SharedMemo = rustc_hash::FxHashMap<Vec<u8>, Option<std::sync::Arc<Archive>>>;

fn shared_memo() -> &'static slean_base::sync::Mutex<SharedMemo> {
    static BY_DIR: slean_base::sync::OnceLock<slean_base::sync::Mutex<SharedMemo>> =
        slean_base::sync::OnceLock::new();
    BY_DIR.get_or_init(Default::default)
}

/// The archive of the directory `dir` ([`Archive::open`]), opened once per process and shared by
/// its readers (slean-olean-abi's region reader): `None`, remembered too, when the directory has
/// none.
pub fn shared(dir: &[u8]) -> Option<std::sync::Arc<Archive>> {
    use std::sync::Arc;
    let memo = shared_memo();
    if let Some(a) = memo.lock().unwrap_or_else(|e| e.into_inner()).get(dir) {
        return a.clone();
    }
    let a = Archive::open(Path::new(&*os_from_bytes(dir))).map(Arc::new);
    let mut memo = memo.lock().unwrap_or_else(|e| e.into_inner());
    memo.entry(dir.to_vec()).or_insert(a).clone()
}

/// When [`refresh`] may write an archive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Policy {
    /// Only when it is cheap: the filesystem shares blocks between files (a `FICLONE` probe in
    /// the directory succeeds), or the user opted in with `SLEAN_TUNE=region-archives=build`.
    WhenCheap,
    /// Whenever the archive is missing or stale.
    Always,
}

/// Brings `<dir>/.slean-regions` up to date, for a build that just wrote `dir` (a toolchain's or
/// a package's library directory). `Ok(None)` when the policy declines, the archive is current,
/// or another process is writing it. The archive is a file Lake never reads, so a refresh changes
/// no trace and no `.olean`.
pub fn refresh(dir: &Path, policy: Policy) -> Result<Option<BuildStats>, String> {
    let opted_in = slean_base::tune::<String>("region-archives").is_some_and(|v| v == "build");
    if policy == Policy::WhenCheap && !opted_in && !shares_blocks(dir) {
        return Ok(None);
    }
    // A copy stands for its file for as long as that has the identity it had: only where this tells of
    // every change.
    #[cfg(target_os = "linux")]
    let tells = std::fs::File::open(dir).is_ok_and(|d| leases_tell(d.as_raw_fd()));
    #[cfg(not(target_os = "linux"))]
    let tells = false;
    if !tells {
        return Ok(None);
    }
    if is_current(dir) {
        return Ok(None);
    }
    // One writer at a time; a lock left by a crashed writer expires after an hour.
    let lock = dir.join(format!("{FILE_NAME}.lock"));
    if let Ok(m) = std::fs::metadata(&lock)
        && m.modified()
            .ok()
            .and_then(|t| t.elapsed().ok())
            .is_some_and(|age| age.as_secs() > 3600)
    {
        let _ = std::fs::remove_file(&lock);
    }
    if std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&lock)
        .is_err()
    {
        return Ok(None);
    }
    // Incremental when the old archive can be cloned; a full build otherwise.
    let r = match Archive::open(dir) {
        Some(old) => build_with(dir, Some(&old)).or_else(|_| build(dir)),
        None => build(dir),
    };
    let _ = std::fs::remove_file(&lock);
    r.map(Some)
}

/// spec 017 FR49: whether a region file under `dir` was modified at `since` or later: a build that
/// started then wrote some of the directory's region files, so the directory's archive is that
/// build's to bring up to date. A directory the build did not write (a dependency built before, or
/// Mathlib's downloaded `.olean` files, copied with their times) answers no, after one look at
/// each file's time.
pub fn written_since(dir: &Path, since: std::time::SystemTime) -> bool {
    let mut files = Vec::new();
    if walk(dir, &mut files).is_err() {
        return false;
    }
    files.iter().any(|f| {
        std::fs::metadata(f)
            .and_then(|m| m.modified())
            .is_ok_and(|t| t >= since)
    })
}

/// Whether `<dir>/.slean-regions` holds every region file under `dir` with its current identity.
/// Entries of deleted files do not matter: nothing looks them up.
pub fn is_current(dir: &Path) -> bool {
    let Some(a) = Archive::open(dir) else {
        return false;
    };
    let mut files = Vec::new();
    if walk(dir, &mut files).is_err() {
        return false;
    }
    files.iter().all(|f| {
        let Ok(rel) = f.strip_prefix(dir) else {
            return false;
        };
        #[allow(unused_mut)]
        let mut rel_b = os_as_bytes(rel.as_os_str()).into_owned();
        #[cfg(windows)]
        for b in &mut rel_b {
            if *b == b'\\' {
                *b = b'/';
            }
        }
        a.find(&rel_b)
            .is_some_and(|e| FileId::of_path(&os_as_bytes(f.as_os_str())) == Some(e.source))
    })
}

/// Whether `dir`'s filesystem shares blocks between files (`FICLONE` on two temporary files),
/// which makes an archive nearly free in disk and time.
pub fn shares_blocks(dir: &Path) -> bool {
    #[cfg(target_os = "linux")]
    {
        const FICLONE: libc::c_ulong = 0x4004_9409;
        let src = dir.join(format!("{FILE_NAME}.probe-src.{}", std::process::id()));
        let dst = dir.join(format!("{FILE_NAME}.probe-dst.{}", std::process::id()));
        let shares = (|| -> std::io::Result<bool> {
            std::fs::write(&src, [0u8; 4096])?;
            let s = std::fs::File::open(&src)?;
            let d = std::fs::File::create(&dst)?;
            // SAFETY: FICLONE takes two open file descriptors, both owned by this closure.
            Ok(unsafe { libc::ioctl(d.as_raw_fd(), FICLONE, s.as_raw_fd()) } == 0)
        })()
        .unwrap_or(false);
        let _ = std::fs::remove_file(&src);
        let _ = std::fs::remove_file(&dst);
        shares
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = dir;
        false
    }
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
mod refresh_tests {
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

    /// spec 017 FR49: a directory is written since a time when one of its region files was modified
    /// at that time or later; files that are not regions, and region files from before, do not count.
    #[test]
    fn a_directory_is_written_since_a_time_by_its_region_files() {
        let dir =
            std::env::temp_dir().join(format!("slean-archive-written-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("M")).unwrap();
        let old = std::time::SystemTime::UNIX_EPOCH + std::time::Duration::from_secs(1 << 30);
        let file = |name: &str| {
            let p = dir.join(name);
            std::fs::write(&p, b"olean").unwrap();
            p
        };
        let set = |p: &Path, t: std::time::SystemTime| {
            std::fs::File::options()
                .write(true)
                .open(p)
                .unwrap()
                .set_modified(t)
                .unwrap()
        };
        set(&file("M/A.olean"), old);
        set(&file("M/A.ilean"), old);
        let since = old + std::time::Duration::from_secs(60);
        assert!(!written_since(&dir, since));
        // A newer file that is not a region (Lake's trace, the module's .ilean) does not count.
        file("M/A.trace");
        assert!(!written_since(&dir, since));
        // A region file modified at the time or after it does.
        set(&file("M/B.olean.server"), since);
        assert!(written_since(&dir, since));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn empty_directory() {
        let dir = std::env::temp_dir().join(format!("slean-archive-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        assert!(!is_current(&dir));
        let built = refresh(&dir, Policy::Always).unwrap();
        assert_eq!(built.map(|s| s.regions), Some(0));
        assert!(is_current(&dir));
        assert_eq!(refresh(&dir, Policy::Always).unwrap(), None);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// A fake region: an olean header with a page-aligned base address, then `fill`.
    fn region(path: &Path, base: u64, fill: u8, len: usize) {
        let mut b = vec![fill; len];
        b[..5].copy_from_slice(b"olean");
        b[80..88].copy_from_slice(&base.to_le_bytes());
        std::fs::write(path, b).unwrap();
    }

    #[test]
    fn refresh_keeps_unchanged_regions() {
        let dir = std::env::temp_dir().join(format!("slean-archive-inc-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("M")).unwrap();
        region(&dir.join("A.olean"), 1 << 40, 1, 10_000);
        region(&dir.join("M/B.olean"), 2 << 40, 2, 5_000);
        assert_eq!(
            refresh(&dir, Policy::Always).unwrap().map(|s| s.regions),
            Some(2)
        );
        std::thread::sleep(std::time::Duration::from_millis(10));
        region(&dir.join("M/B.olean"), 2 << 40, 3, 6_000);
        region(&dir.join("C.olean.server"), 3 << 40, 4, 100);
        let s = refresh(&dir, Policy::Always).unwrap().unwrap();
        assert_eq!(s.regions, 3);
        // Cloned where the filesystem shares blocks, rebuilt otherwise.
        assert!(s.reused == 1 || s.reused == 0);
        assert!(is_current(&dir));
        let a = Archive::open(&dir).unwrap();
        for (rel, fill, len) in [
            ("A.olean", 1u8, 10_000usize),
            ("M/B.olean", 3, 6_000),
            ("C.olean.server", 4, 100),
        ] {
            let e = a.find(rel.as_bytes()).unwrap();
            assert_eq!(e.size, len as u64);
            let b = a.read_at(&e, 0, len).unwrap();
            assert_eq!(b[len - 1], fill, "{rel}");
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 017 FR49: a large archive finds each of its regions by name through its hash index, the
    /// same entries the binary search finds, and no entry for a name it does not hold.
    #[test]
    fn a_large_archive_finds_its_regions_by_name() {
        let dir = std::env::temp_dir().join(format!("slean-archive-index-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("Sub")).unwrap();
        let n = INDEXED as u64 * 2 + 3;
        for i in 0..n {
            let rel = if i % 2 == 0 {
                format!("M{i}.olean")
            } else {
                format!("Sub/M{i}.ir")
            };
            region(&dir.join(rel), (i + 1) << 32, i as u8, 200 + i as usize);
        }
        assert_eq!(
            refresh(&dir, Policy::Always).unwrap().map(|s| s.regions),
            Some(n as usize)
        );
        let a = Archive::open(&dir).unwrap();
        assert!(a.len() >= INDEXED);
        for i in 0..n {
            let rel = if i % 2 == 0 {
                format!("M{i}.olean")
            } else {
                format!("Sub/M{i}.ir")
            };
            let e = a
                .find(rel.as_bytes())
                .unwrap_or_else(|| panic!("{rel} not found"));
            assert_eq!(e.base_addr, (i + 1) << 32, "{rel}");
            assert_eq!(e.size, 200 + i, "{rel}");
            assert_eq!(
                e.base_addr,
                a.find_sorted(rel.as_bytes()).unwrap().base_addr
            );
        }
        assert!(a.find(b"Missing.olean").is_none());
        assert!(a.find(b"Sub/M0.olean").is_none());
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

#[cfg(test)]
mod copy_tests {
    use super::*;

    /// spec 035 FR7: the buffered copy Darwin uses writes what `copy_file_range` writes: a range of
    /// several buffers' worth, at an offset into the output, both offsets advanced.
    #[test]
    fn buffered_copy_matches_copy_file_range() {
        let dir = std::env::temp_dir().join(format!("slean-olean-copy-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let data: Vec<u8> = (0..(3 << 20) + 123)
            .map(|i: u32| (i * 7 % 251) as u8)
            .collect();
        std::fs::write(dir.join("src"), &data).unwrap();
        let src = std::fs::File::open(dir.join("src")).unwrap();
        let mut outputs = Vec::new();
        type Copy =
            fn(&std::fs::File, &mut i64, &std::fs::File, &mut i64, usize) -> std::io::Result<usize>;
        for (name, copy) in [
            ("native", copy_range as Copy),
            ("buffered", copy_range_buffered as Copy),
        ] {
            let path = dir.join(name);
            let out = std::fs::File::create(&path).unwrap();
            let (mut off_in, mut off_out) = (4096i64, 8192i64);
            let mut left = data.len() - 4096;
            while left > 0 {
                let n = copy(&src, &mut off_in, &out, &mut off_out, left).unwrap();
                assert!(n > 0, "{name}");
                left -= n;
            }
            assert_eq!(
                (off_in as usize, off_out as usize),
                (data.len(), data.len() + 4096),
                "{name}"
            );
            drop(out);
            let written = std::fs::read(&path).unwrap();
            assert_eq!(&written[8192..], &data[4096..], "{name}");
            outputs.push(written);
        }
        assert_eq!(outputs[0], outputs[1]);
        let _ = std::fs::remove_dir_all(dir);
    }
}

#[cfg(test)]
mod map_tests {
    use super::*;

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

#[cfg(test)]
mod damaged_tests {
    use super::*;

    /// A fake region: an olean header with a page-aligned base address, then `fill`.
    fn region(base: u64, fill: u8, len: usize) -> Vec<u8> {
        let mut b = vec![fill; len];
        b[..5].copy_from_slice(b"olean");
        b[80..88].copy_from_slice(&base.to_le_bytes());
        b
    }

    /// spec 017 FR49: a record whose region would pass the archive's regions (a damaged table)
    /// reads and maps nothing, rather than pages past the end of the file; a record whose name
    /// lies past the names table matches nothing, rather than panicking.
    #[test]
    fn a_damaged_archive_reads_and_maps_nothing_past_its_regions() {
        let dir =
            std::env::temp_dir().join(format!("slean-archive-damaged-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let a = region(1 << 40, 1, 10_000);
        std::fs::write(dir.join("m.olean"), &a).unwrap();
        build(&dir).unwrap();
        let ar = Archive::open(&dir).unwrap();
        let e = ar.find(b"m.olean").unwrap();
        assert_eq!(ar.read_at(&e, 0, a.len()).unwrap(), a);
        let past = Entry {
            offset: ar.regions_end,
            ..e
        };
        assert_eq!(ar.read_at(&past, 0, 8), None);
        assert!(ar.map_anywhere(&past).is_none());
        let wrapped = Entry {
            size: u64::MAX,
            ..e
        };
        assert_eq!(ar.read_at(&wrapped, 0, 8), None);
        assert!(ar.map_anywhere(&wrapped).is_none());
        let path = dir.join(FILE_NAME);
        let mut bytes = std::fs::read(&path).unwrap();
        let rec_off = u64_at(&bytes, 16) as usize;
        bytes[rec_off..rec_off + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        std::fs::write(&path, &bytes).unwrap();
        let damaged = Archive::open(&dir).unwrap();
        let _ = damaged.find(b"m.olean");
        assert!(damaged.find(b"zzz").is_none());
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
        let name = os_as_bytes(path.as_os_str());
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

    /// spec 017 FR49: an archive leaves out a file that somebody may be writing: its copy would stand for
    /// the finished file, which may have the same identity.
    #[test]
    #[cfg(target_os = "linux")]
    fn an_archive_leaves_out_a_file_being_written() {
        let dir = std::env::temp_dir().join(format!("slean-archive-busy-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let mut bytes = vec![0; 200];
        bytes[..5].copy_from_slice(b"olean");
        for name in ["A.olean", "B.olean"] {
            std::fs::write(dir.join(name), &bytes).unwrap();
        }
        let writer = std::fs::File::options()
            .append(true)
            .open(dir.join("A.olean"))
            .unwrap();
        let told = usize::from(leases_tell(writer.as_raw_fd()));
        let stats = build(&dir).unwrap();
        assert_eq!((stats.regions, stats.skipped), (2 - told, told));
        drop(writer);
        super::until_closed(&dir.join("A.olean"));
        assert_eq!(build(&dir).unwrap().regions, 2);
        std::fs::remove_dir_all(&dir).unwrap();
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
