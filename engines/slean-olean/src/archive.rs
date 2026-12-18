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

#[inline]
fn raw_file_of(f: &std::fs::File) -> RawFile {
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
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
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

    /// `stat(path)`, or `None` if it fails.
    /// The identity of the file `path`, or of the region a content-addressed archive in its
    /// directory holds under its name (spec 017 DEC-7: a region cache entry's parts have no file of
    /// their own; the identity is the one their reader records, so that an import image keyed by
    /// its regions' identities finds them again).
    pub fn of_path(path: &[u8]) -> Option<FileId> {
        match std::fs::metadata(&*os_from_bytes(path)) {
            Ok(m) => Some(FileId::of_metadata(&m)),
            Err(_) => {
                let slash = path
                    .iter()
                    .rposition(|&c| c == b'/' || (cfg!(windows) && c == b'\\'))?;
                let a = shared(&path[..slash.max(1)])?;
                if !a.content_addressed() {
                    return None;
                }
                a.find(&path[slash + 1..]).map(|e| e.source)
            }
        }
    }
}

/// An archived region: where its bytes are in the archive and where they go in memory.
#[derive(Clone, Copy, Debug)]
pub struct Entry {
    pub size: u64,
    pub base_addr: u64,
    pub offset: u64,
    pub source: FileId,
    /// A content-addressed archive's own identity (none for other archives): its regions,
    /// written together by the compactor, are recorded as validated together under it (spec 017
    /// FR22: one seal a module checked, not one a region).
    pub whole: Option<FileId>,
}

/// An archive's file, open or closed: shared with [`open_files`], which closes the least recently
/// opened content-addressed archives' files.
pub struct FileSlot(std::sync::Mutex<Option<std::fs::File>>);

impl FileSlot {
    fn lock(&self) -> std::sync::LockResult<std::sync::MutexGuard<'_, Option<std::fs::File>>> {
        self.0.lock()
    }
}

/// spec 017 FR49: how many content-addressed archives (a region cache entry each, one a module:
/// thousands for an import) keep their files open at once; the least recently opened is closed
/// past it, and reopened by its path, its identity checked, when a region is asked of it again.
/// Each kept its file until each of its regions was mapped, which an import never asks of most
/// (`import Lean` held 2,419 files open with a warm region cache, past the usual limit of 1,024).
const OPEN_CAP: usize = 64;

/// The content-addressed archives' files opened most recently, oldest first ([`note_opened`]).
fn open_files() -> &'static std::sync::Mutex<std::collections::VecDeque<std::sync::Weak<FileSlot>>>
{
    static OPEN: std::sync::OnceLock<
        std::sync::Mutex<std::collections::VecDeque<std::sync::Weak<FileSlot>>>,
    > = std::sync::OnceLock::new();
    OPEN.get_or_init(Default::default)
}

/// Records the content-addressed archive file `slot` as just opened, closing the oldest open ones
/// past [`OPEN_CAP`] (one in use, its lock held, stays open and is closed when its turn comes
/// again; the caller may hold `slot`'s own lock).
fn note_opened(slot: &std::sync::Arc<FileSlot>) {
    let mut q = open_files().lock().unwrap_or_else(|e| e.into_inner());
    q.push_back(std::sync::Arc::downgrade(slot));
    let mut busy = Vec::new();
    while q.len() > OPEN_CAP {
        let Some(w) = q.pop_front() else { break };
        let Some(s) = w.upgrade() else { continue };
        match s.0.try_lock() {
            Ok(mut f) => *f = None,
            Err(_) => busy.push(w),
        }
    }
    for w in busy.into_iter().rev() {
        q.push_front(w);
    }
}

/// How many content-addressed archives' files are open now ([`OPEN_CAP`] bounds it, but for those
/// in use).
pub fn open_content_files() -> usize {
    let q = open_files().lock().unwrap_or_else(|e| e.into_inner());
    q.iter()
        .filter_map(|w| w.upgrade())
        .filter(|s| s.0.try_lock().map(|f| f.is_some()).unwrap_or(true))
        .count()
}

/// An open archive: its file (kept open for mapping) and its mapped record and name tables.
pub struct Archive {
    /// The archive file, open while a region may still be mapped from it: a content-addressed
    /// archive (a region cache entry, one a module: thousands for an import) closes it once each of
    /// its regions is mapped, or when [`OPEN_CAP`] newer ones are open, and reopens it by `path` if
    /// a region is asked for again.
    file: std::sync::Arc<FileSlot>,
    path: PathBuf,
    /// How many regions were mapped from a content-addressed archive.
    mapped: std::sync::atomic::AtomicUsize,
    /// Its file closed, then found removed or replaced at its path ([`Self::with_file`]): nothing
    /// more is read from it, and the process's memo opens the directory's archive afresh.
    gone: std::sync::atomic::AtomicBool,
    tables: Tables,
    count: usize,
    records: usize,
    names: usize,
    /// A content-addressed archive ([`write_content_addressed`]): its regions are its own, with no
    /// file beside it to check, each identified by the archive's identity and its offset.
    content: bool,
    /// The archive file's own identity.
    id: FileId,
    /// Where its regions end (its tables start): a record whose region would pass it (a damaged
    /// table) maps nothing, rather than pages past the end of the file.
    regions_end: u64,
    /// The hash index of a large archive's names ([`Self::find`]): a name's hash to its record, or
    /// [`COLLIDED`] for a hash two names share.
    index: std::sync::OnceLock<rustc_hash::FxHashMap<u64, u32>>,
}

/// An archive's record and name tables: mapped, or read (a content-addressed archive's, a few
/// hundred bytes: no mapping a module, whose count the kernel limits).
enum Tables {
    Mapped(memmap2::Mmap),
    Read(Vec<u8>),
}

/// The header flag of a content-addressed archive (the word after the tables' offsets and sizes;
/// zero in other archives, whose header page is zero past them).
const FLAG_CONTENT: u32 = 1;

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
        let file = std::fs::File::open(&path).ok()?;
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
        let content = u32_at(&header, 48) & FLAG_CONTENT != 0;
        let tables = if content || tables_len == 0 {
            let mut b = vec![0u8; tables_len];
            if tables_len > 0 {
                file_read_exact_at(&file, &mut b, rec_off).ok()?;
            }
            Tables::Read(b)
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
        let file = std::sync::Arc::new(FileSlot(std::sync::Mutex::new(Some(file))));
        if content {
            note_opened(&file);
        }
        Some(Archive {
            file,
            path,
            mapped: std::sync::atomic::AtomicUsize::new(0),
            gone: std::sync::atomic::AtomicBool::new(false),
            tables,
            count,
            records: 0,
            names: rec_len as usize,
            content,
            id: FileId::of_metadata(&meta),
            regions_end: rec_off,
            index: std::sync::OnceLock::new(),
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

    /// Runs `f` with the archive file, reopened if it was closed; `None` if it cannot be, or when
    /// the file now at its path is not the archive this one opened (spec 017 FR22: its regions are
    /// vouched for under that archive's identity; a collection may have removed it since and a
    /// fill written another in its place, or anyone with access to the cache replaced it).
    fn with_file<T>(&self, f: impl FnOnce(&std::fs::File) -> Option<T>) -> Option<T> {
        let mut file = self.file.lock().unwrap_or_else(|e| e.into_inner());
        if file.is_none() {
            let same = std::fs::File::open(&self.path).ok().filter(|f| {
                f.metadata()
                    .is_ok_and(|m| FileId::of_metadata(&m) == self.id)
            });
            let Some(reopened) = same else {
                self.gone.store(true, std::sync::atomic::Ordering::Relaxed);
                return None;
            };
            *file = Some(reopened);
            if self.content {
                note_opened(&self.file);
            }
        }
        f(file.as_ref()?)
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
        if self.content {
            // The archive's identity, the region's offset in place of the nanoseconds of its
            // modification time: unique to the region, and new when the archive is replaced.
            let (size, offset) = (u64_at(t, r + 8), u64_at(t, r + 24));
            return Entry {
                size,
                base_addr: u64_at(t, r + 16),
                offset,
                source: FileId {
                    size,
                    mtime_ns: offset,
                    ..self.id
                },
                whole: Some(self.id),
            };
        }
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
            whole: None,
        }
    }

    /// Whether its file, closed, was found removed or replaced at its path since ([`Self::with_file`]):
    /// nothing more is read from it.
    pub fn is_gone(&self) -> bool {
        self.gone.load(std::sync::atomic::Ordering::Relaxed)
    }

    /// A content-addressed archive's own identity ([`Entry::whole`]); none for other archives.
    pub fn whole(&self) -> Option<FileId> {
        self.content.then_some(self.id)
    }

    /// The archive file's own identity, when it was opened.
    pub fn id(&self) -> FileId {
        self.id
    }

    /// The entry of `rel` (a path relative to the archive's directory). A large archive (a library
    /// directory's: Mathlib's holds 44,000 regions, each looked up by an import) answers through a
    /// hash index of its names built on its first lookup (the binary search was 2.6% of an `import
    /// Mathlib` image hit, the name comparisons more); a small one (a region cache entry's) by binary
    /// search.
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

    /// Whether the archive is content-addressed ([`write_content_addressed`]): its regions are
    /// read from it with no file beside it to check.
    pub fn content_addressed(&self) -> bool {
        self.content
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
        self.with_file(|file| file_read_exact_at(file, buf, e.offset + at).ok())
            .is_some()
    }

    pub fn map_anywhere(&self, e: &Entry) -> Option<*mut u8> {
        self.map_with(e, true)
    }

    /// Maps `e`'s region at its base address, or `None` when that cannot be (the address taken):
    /// an import image's hit that maps its regions without reading them (spec 011 FR26).
    pub fn map_at_base(&self, e: &Entry) -> Option<*mut u8> {
        self.map_with(e, false).filter(|&p| p as u64 == e.base_addr)
    }

    fn map_with(&self, e: &Entry, anywhere: bool) -> Option<*mut u8> {
        if !self.inside(e) {
            return None;
        }
        // At its base address, or (`anywhere`: its base address taken, the region read again while
        // still mapped, or unavailable) where the kernel puts it, its pointers relocated by the
        // reader as for a region read into a buffer (a content-addressed archive's region has no file
        // to read instead).
        let p = self.with_file(|file| {
            map_at(
                raw_file_of(file),
                e.offset,
                e.size as usize,
                e.base_addr,
                anywhere,
            )
            .ok()
        })?;
        // A content-addressed archive closes its file once each of its regions is mapped (the
        // mappings stay).
        if self.content
            && self
                .mapped
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed)
                + 1
                >= self.count
        {
            *self.file.lock().unwrap_or_else(|e| e.into_inner()) = None;
        }
        Some(p)
    }

    /// The `len` bytes of `e`'s region at `off`, read from the archive's file (a positioned read,
    /// without mapping the region), or `None` past its end.
    pub fn read_at(&self, e: &Entry, off: u64, len: usize) -> Option<Vec<u8>> {
        if off.checked_add(len as u64)? > e.size || !self.inside(e) {
            return None;
        }
        let mut b = vec![0u8; len];
        self.with_file(|file| file_read_exact_at(file, &mut b, e.offset + off).ok())?;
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

/// Maps `len` bytes of the file `fd` from `offset` (or anonymous memory, with `fd` negative)
/// copy-on-write at the address `at` exactly, as Lean's region reader maps a region at its base
/// address, or, `anywhere`, else where the kernel puts it (the caller relocates its pointers).
/// When neither can be had, the error number of the `mmap` that failed (0 when the kernel placed the
/// mapping elsewhere and it was released, and on Windows): Lean v4.37's reader names it when the
/// region's buffer cannot be allocated either. Release with [`unmap_at`].
pub fn map_at(
    fd: RawFile,
    offset: u64,
    len: usize,
    at: u64,
    anywhere: bool,
) -> Result<*mut u8, i32> {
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

/// A whole file mapped read-only ([`map_readonly`]): its bytes.
pub struct ReadOnlyMap(memmap2::Mmap);

impl std::ops::Deref for ReadOnlyMap {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.0
    }
}

impl ReadOnlyMap {
    /// Gives back the resident pages wholly inside `range` (`MADV_DONTNEED`): a later read faults
    /// them in again from the file (slean-db's proof blobs, read once). Nothing elsewhere.
    pub fn release(&self, range: std::ops::Range<usize>) {
        #[cfg(unix)]
        {
            const PAGE: usize = 4096;
            let (lo, hi) = (
                range.start.next_multiple_of(PAGE),
                range.end.min(self.0.len()) / PAGE * PAGE,
            );
            if lo < hi {
                // SAFETY: a read-only private mapping of a file never modified under its readers
                // ([`map_readonly`]): dropping its pages only makes the next read fault them in
                // again from the file.
                let _ = unsafe {
                    self.0
                        .unchecked_advise_range(memmap2::UncheckedAdvice::DontNeed, lo, hi - lo)
                };
            }
        }
        #[cfg(not(unix))]
        let _ = range;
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
    // SAFETY: a read-only private mapping (MAP_PRIVATE, PROT_READ) of the whole file; the files
    // mapped so are written to a temporary file and renamed into place, never modified or
    // truncated under readers (a mapping keeps the replaced file's pages).
    let map = unsafe { memmap2::MmapOptions::new().map_copy_read_only(&file) }.ok()?;
    Some(ReadOnlyMap(map))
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
                b.with_file(|bf| {
                    // SAFETY: both descriptors are ours.
                    Some(unsafe { libc::ioctl(out.as_raw_fd(), FICLONE, bf.as_raw_fd()) } == 0)
                })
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
            if !base.is_multiple_of(PAGE) {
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

/// [`shared`], remembering only an archive that opens: `None` (the directory holds none yet, as a
/// region cache entry before it is written) is asked again next time.
pub fn shared_existing(dir: &[u8]) -> Option<std::sync::Arc<Archive>> {
    use std::sync::Arc;
    if let Some(Some(a)) = shared_memo()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(dir)
        && !a.is_gone()
    {
        return Some(a.clone());
    }
    let a = Arc::new(Archive::open(Path::new(&*os_from_bytes(dir)))?);
    Some(
        shared_memo()
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .entry(dir.to_vec())
            .and_modify(|e| {
                if e.as_ref().is_none_or(|x| x.is_gone()) {
                    *e = Some(a.clone());
                }
            })
            .or_insert_with(|| Some(a.clone()))
            .clone()
            .unwrap_or(a),
    )
}

type SharedMemo = rustc_hash::FxHashMap<Vec<u8>, Option<std::sync::Arc<Archive>>>;

fn shared_memo() -> &'static std::sync::Mutex<SharedMemo> {
    static BY_DIR: std::sync::OnceLock<std::sync::Mutex<SharedMemo>> = std::sync::OnceLock::new();
    BY_DIR.get_or_init(Default::default)
}

/// The archive of the directory `dir` ([`Archive::open`]), opened once per process and shared by
/// its readers (slean-olean-abi's region reader and spec 017's region cache, which asks it which
/// parts a cache entry holds): `None`, remembered too, when the directory has none. An archive
/// found gone ([`Archive::is_gone`]: removed or replaced since its file closed) is opened afresh.
pub fn shared(dir: &[u8]) -> Option<std::sync::Arc<Archive>> {
    use std::sync::Arc;
    let memo = shared_memo();
    if let Some(a) = memo.lock().unwrap_or_else(|e| e.into_inner()).get(dir)
        && a.as_ref().is_none_or(|a| !a.is_gone())
    {
        return a.clone();
    }
    let a = Archive::open(Path::new(&*os_from_bytes(dir))).map(Arc::new);
    let mut memo = memo.lock().unwrap_or_else(|e| e.into_inner());
    let e = memo.entry(dir.to_vec()).or_insert_with(|| a.clone());
    if e.as_ref().is_some_and(|x| x.is_gone()) {
        *e = a;
    }
    e.clone()
}

/// Whether the archive the process's memo holds for `dir` ([`shared`]) was found gone
/// ([`Archive::is_gone`]): a read from it failed because its file, closed, was removed or replaced.
pub fn shared_gone(dir: &[u8]) -> bool {
    shared_memo()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(dir)
        .is_some_and(|a| a.as_ref().is_some_and(|a| a.is_gone()))
}

/// spec 017 DEC-7: writes `<dir>/.slean-regions`, a content-addressed archive of `regions` (each
/// a name and the bytes of a region file, all of one module's chains): a region cache entry in one
/// file, its regions mapped from it at their base addresses as from their files, with no file
/// beside it (a reader takes an archived region without a `stat`: the entry's name is the hash of
/// its contents). Written to a temporary name and renamed into place.
pub fn write_content_addressed(dir: &Path, regions: &[(&str, &[u8])]) -> std::io::Result<()> {
    use std::sync::atomic::{AtomicU64, Ordering};
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let bad = |msg: String| std::io::Error::new(std::io::ErrorKind::InvalidData, msg);
    let mut order: Vec<&(&str, &[u8])> = regions.iter().collect();
    order.sort_by(|a, b| a.0.cmp(b.0));
    let tmp = dir.join(format!(
        "{FILE_NAME}.tmp.{}.{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let result = (|| -> std::io::Result<()> {
        let out = std::fs::File::create(&tmp)?;
        let (mut records, mut names) = (Vec::new(), Vec::new());
        let mut pos = HEADER as u64;
        for (name, bytes) in &order {
            if bytes.len() < crate::header::HEADER_SIZE || &bytes[..5] != b"olean" {
                return Err(bad(format!("{name}: not a region file")));
            }
            let base = u64_at(bytes, 80);
            if !base.is_multiple_of(PAGE) {
                return Err(bad(format!("{name}: base address not page-aligned")));
            }
            file_write_all_at(&out, bytes, pos)?;
            records.extend_from_slice(&(names.len() as u32).to_le_bytes());
            records.extend_from_slice(&(name.len() as u32).to_le_bytes());
            for w in [bytes.len() as u64, base, pos, 0, 0, 0, 0, 0, 0] {
                records.extend_from_slice(&w.to_le_bytes());
            }
            names.extend_from_slice(name.as_bytes());
            pos = (pos + bytes.len() as u64).div_ceil(PAGE) * PAGE;
        }
        let (rec_off, names_off) = (pos, pos + records.len() as u64);
        file_write_all_at(&out, &records, rec_off)?;
        file_write_all_at(&out, &names, names_off)?;
        let mut h = Vec::with_capacity(52);
        h.extend_from_slice(MAGIC);
        h.extend_from_slice(&VERSION.to_le_bytes());
        h.extend_from_slice(&(order.len() as u32).to_le_bytes());
        for v in [rec_off, records.len() as u64, names_off, names.len() as u64] {
            h.extend_from_slice(&v.to_le_bytes());
        }
        h.extend_from_slice(&FLAG_CONTENT.to_le_bytes());
        file_write_all_at(&out, &h, 0)?;
        drop(out);
        std::fs::rename(&tmp, dir.join(FILE_NAME))
    })();
    if result.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    result
}

/// The bytes of the region file `path` from a content-addressed archive in its directory
/// ([`write_content_addressed`]), for a reader that opens region files by path (a region cache
/// entry has no files of its own). `None` when its directory has no such archive holding it.
pub fn read_content_addressed(path: &Path) -> Option<Vec<u8>> {
    let a = Archive::open(path.parent()?)?;
    if !a.content_addressed() {
        return None;
    }
    let e = a.find(&os_as_bytes(path.file_name()?))?;
    a.read_at(&e, 0, e.size as usize)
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
mod content_addressed_tests {
    use super::*;

    /// A fake region: an olean header with a page-aligned base address, then `fill`.
    fn region(base: u64, fill: u8, len: usize) -> Vec<u8> {
        let mut b = vec![fill; len];
        b[..5].copy_from_slice(b"olean");
        b[80..88].copy_from_slice(&base.to_le_bytes());
        b
    }

    /// spec 017 FR44 (DEC-2): a region cache entry is one content-addressed archive of its module's
    /// regions: each read back from it by name, by a reader that opens region files by path too (no
    /// file beside it), each identified by the archive's identity and its own offset (so that its
    /// validation is recorded per region and lapses when the archive is replaced).
    /// spec 017 FR49: an archive the process's memo holds, removed or replaced since its file closed
    /// (a collection, another process's fill), is found gone at its next read, and the memo opens
    /// the archive now there, or finds none.
    #[test]
    fn the_memo_opens_a_gone_archive_afresh() {
        let dir = std::env::temp_dir().join(format!("slean-archive-gone-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let key_cow = os_as_bytes(dir.as_os_str());
        let key = key_cow.as_ref();
        let a = region(6 << 40, 1, 3000);
        write_content_addressed(&dir, &[("m.olean", &a)]).unwrap();
        let first = shared(key).unwrap();
        let e = first.find(b"m.olean").unwrap();
        assert!(first.map_anywhere(&e).is_some());
        // Replaced (another fill), then read again: gone.
        let b = region(6 << 40, 2, 3000);
        write_content_addressed(&dir, &[("m.olean", &b)]).unwrap();
        assert!(!shared_gone(key));
        assert!(first.read_at(&e, 0, 88).is_none());
        assert!(first.is_gone() && shared_gone(key));
        // The memo opens the archive now there.
        let second = shared(key).unwrap();
        assert!(!std::sync::Arc::ptr_eq(&first, &second));
        assert!(!shared_gone(key));
        let e2 = second.find(b"m.olean").unwrap();
        assert_eq!(second.read_at(&e2, 0, 88).unwrap(), b[..88]);
        // Removed (a collection): gone, and none to open.
        assert!(second.map_anywhere(&e2).is_some());
        std::fs::remove_dir_all(&dir).unwrap();
        assert!(second.read_at(&e2, 0, 88).is_none());
        assert!(shared_existing(key).is_none());
    }

    /// spec 017 FR49: content-addressed archives (a region cache entry each, one a module: thousands for
    /// an import) keep at most [`OPEN_CAP`] files open between them; one closed for newer ones is
    /// reopened when a region is asked of it.
    #[test]
    fn content_addressed_archives_keep_few_files_open() {
        let root =
            std::env::temp_dir().join(format!("slean-archive-open-cap-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let a = region(5 << 40, 1, 3000);
        let mut archives = Vec::new();
        for i in 0..OPEN_CAP * 3 {
            let d = root.join(i.to_string());
            std::fs::create_dir_all(&d).unwrap();
            write_content_addressed(&d, &[("m.olean", &a)]).unwrap();
            archives.push(Archive::open(&d).unwrap());
        }
        // Other tests' archives may be in use (their files open past the cap) meanwhile.
        assert!(
            open_content_files() <= OPEN_CAP + 16,
            "{}",
            open_content_files()
        );
        assert!(archives[0].file.lock().unwrap().is_none());
        assert!(archives.last().unwrap().file.lock().unwrap().is_some());
        // The first, closed long ago, reads its region again (reopened).
        let e = archives[0].find(b"m.olean").unwrap();
        assert_eq!(archives[0].read_at(&e, 0, 88).unwrap(), a[..88]);
        assert!(archives[0].file.lock().unwrap().is_some());
        assert!(
            open_content_files() <= OPEN_CAP + 16,
            "{}",
            open_content_files()
        );
        drop(archives);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 017 FR22: an archive reopened once it closed its file (each of its regions mapped) is
    /// the archive it opened, or nothing: another written in its place since is not read under the
    /// first one's identity (the record vouches for that one's bytes).
    #[test]
    fn a_reopened_archive_is_the_one_it_opened() {
        let dir = std::env::temp_dir().join(format!("slean-archive-reopen-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let a = region(5 << 40, 1, 3000);
        write_content_addressed(&dir, &[("m.olean", &a)]).unwrap();
        let ar = Archive::open(&dir).unwrap();
        let e = ar.find(b"m.olean").unwrap();
        // Its one region mapped: the file closed, reopened to read it again.
        assert!(ar.map_anywhere(&e).is_some());
        assert!(ar.file.lock().unwrap().is_none());
        assert_eq!(ar.read_at(&e, 0, 88).unwrap(), a[..88]);
        *ar.file.lock().unwrap() = None;
        // Another archive written in its place: neither read nor mapped under the first one.
        let b = region(5 << 40, 2, 3000);
        write_content_addressed(&dir, &[("m.olean", &b)]).unwrap();
        assert!(ar.read_at(&e, 0, 88).is_none());
        assert!(ar.map_anywhere(&e).is_none());
        // Opened afresh, the new one is read.
        let ar2 = Archive::open(&dir).unwrap();
        let e2 = ar2.find(b"m.olean").unwrap();
        assert_eq!(ar2.read_at(&e2, 0, 88).unwrap(), b[..88]);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn a_content_addressed_archive_holds_a_modules_regions() {
        let dir = std::env::temp_dir().join(format!("slean-archive-ca-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let (a, b, c) = (
            region(1 << 40, 1, 10_000),
            region(2 << 40, 2, 5_000),
            region(3 << 40, 3, 100),
        );
        write_content_addressed(
            &dir,
            &[("m.olean", &a), ("m.ir.sig", &c), ("m.olean.server", &b)],
        )
        .unwrap();
        let ar = Archive::open(&dir).unwrap();
        assert!(ar.content_addressed());
        assert_eq!(ar.len(), 3);
        let ids: Vec<FileId> = ar.entries().iter().map(|e| e.source).collect();
        for (name, bytes) in [("m.olean", &a), ("m.olean.server", &b), ("m.ir.sig", &c)] {
            let e = ar.find(name.as_bytes()).unwrap();
            assert_eq!(e.size, bytes.len() as u64);
            assert_eq!(e.offset % PAGE, 0);
            assert_eq!(e.base_addr, u64_at(bytes, 80));
            assert_eq!(&ar.read_at(&e, 0, bytes.len()).unwrap(), bytes);
            assert_eq!(&read_content_addressed(&dir.join(name)).unwrap(), bytes);
            // Its identity, as a reader records it (an import image keys on it).
            assert_eq!(
                FileId::of_path(&os_as_bytes(dir.join(name).as_os_str())),
                Some(e.source)
            );
            // Found and parsed (a fake region's header is refused, not missing).
            let part = crate::image::Part::open(&dir.join(name));
            assert!(
                !matches!(part, Err(crate::error::Error::Io(..))),
                "{name}: {:?}",
                part.err()
            );
        }
        assert_eq!(ids.len(), 3);
        // Recorded as validated together, under the archive's own identity.
        assert!(
            ar.entries()
                .iter()
                .all(|e| e.whole.is_some() && e.whole == ar.whole())
        );
        assert!(ids[0] != ids[1] && ids[1] != ids[2] && ids[0] != ids[2]);
        assert_eq!(read_content_addressed(&dir.join("m.ir")), None);
        // The entry is the archive alone.
        assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 1);
        // spec 017 FR49: a record whose region would pass the regions (a damaged table) reads and
        // maps nothing, rather than pages past the end of the file.
        let e = ar.entries()[0];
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
        // A record whose name lies past the names table (a damaged table) matches nothing, rather
        // than panicking.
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

/// The identities of the region files read so far (from the `fstat` of the open file, or the
/// `stat` that validated an archived region): the identity of the bytes this process mapped,
/// which a heap image's key and an import's module summaries (spec 017 FR27) record. Keyed by the
/// path's bytes (an import key looks up every region file of the import: 55,625 for Mathlib);
/// slean-olean-abi's reader fills it.
pub fn read_identities() -> &'static std::sync::Mutex<rustc_hash::FxHashMap<Box<[u8]>, FileId>> {
    static I: std::sync::OnceLock<std::sync::Mutex<rustc_hash::FxHashMap<Box<[u8]>, FileId>>> =
        std::sync::OnceLock::new();
    I.get_or_init(Default::default)
}

/// The identity of the region file `path` when this process read it, if it did.
pub fn read_identity(path: &[u8]) -> Option<FileId> {
    read_identities().lock().unwrap().get(path).copied()
}

/// The IR region files mapped at their base address (`.ir`, `.ir.sig`), by where each starts: where
/// it ends, its path and the identity of its bytes. slean-ir's declaration lookups find an IR
/// entries array's file by the array's address (spec 017 FR27, `IrDecls`). A Mathlib import maps
/// 22,000 IR regions and looks a few hundred up: the regions noted and forgotten are kept as events
/// (their paths in one buffer), the map built from them at the first lookup after them (a map
/// insert and a path allocation per region cost 15 M instructions of an `import Mathlib` image hit).
#[derive(Default)]
struct IrRegions {
    /// Since the regions were last brought up to date: a region noted (start, end, its path's
    /// range in `paths`, identity), or forgotten (start, `None`).
    events: Vec<(usize, Option<(usize, u32, u32, FileId)>)>,
    /// The regions, by start (sorted when brought up to date): start, end, path range, identity.
    regions: Vec<(usize, usize, u32, u32, FileId)>,
    /// The paths of the regions and events, one after the other.
    paths: Vec<u8>,
}

fn ir_regions() -> &'static std::sync::Mutex<IrRegions> {
    static R: std::sync::OnceLock<std::sync::Mutex<IrRegions>> = std::sync::OnceLock::new();
    R.get_or_init(Default::default)
}

/// spec 011 FR26: the files other than region files whose state decided which regions this process
/// read (a `.slean` it read a module from, the `.olean` path beside it, the search path's stores),
/// each with its identity when first noted (`None`: no file there).
fn inputs_noted() -> &'static std::sync::Mutex<rustc_hash::FxHashMap<Box<[u8]>, Option<FileId>>> {
    static I: std::sync::OnceLock<
        std::sync::Mutex<rustc_hash::FxHashMap<Box<[u8]>, Option<FileId>>>,
    > = std::sync::OnceLock::new();
    I.get_or_init(Default::default)
}

/// spec 011 FR26: notes `path` (its identity now, or that there is no file) among the files that
/// decided this import's regions: an import image's manifest records them, and a hit without the
/// walk requires each as it was.
pub fn note_input(path: &[u8]) {
    let mut m = inputs_noted().lock().unwrap_or_else(|e| e.into_inner());
    if !m.contains_key(path) {
        m.insert(path.into(), FileId::of_path(path));
    }
}

/// spec 011 FR26: notes the files an import image's manifest recorded, as they were then (a hit without
/// the walk, which checked each): what the walk would have noted.
pub fn note_inputs_as(inputs: &[(Vec<u8>, Option<FileId>)]) {
    let mut m = inputs_noted().lock().unwrap_or_else(|e| e.into_inner());
    for (p, id) in inputs {
        m.entry(p.as_slice().into()).or_insert(*id);
    }
}

/// spec 011 FR26: the files [`note_input`] noted, with their identities then, sorted by path.
pub fn inputs() -> Vec<(Vec<u8>, Option<FileId>)> {
    let m = inputs_noted().lock().unwrap_or_else(|e| e.into_inner());
    let mut v: Vec<(Vec<u8>, Option<FileId>)> = m.iter().map(|(p, i)| (p.to_vec(), *i)).collect();
    v.sort_by(|a, b| a.0.cmp(&b.0));
    v
}

/// Notes the IR region file `path` of identity `id`, mapped at `start` for `size` bytes.
pub fn note_ir_region(start: usize, size: usize, path: &[u8], id: FileId) {
    let mut r = ir_regions().lock().unwrap();
    let off = r.paths.len() as u32;
    r.paths.extend_from_slice(path);
    r.events.push((
        start,
        Some((start.saturating_add(size), off, path.len() as u32, id)),
    ));
}

/// Forgets the region mapped at `start` (it is about to be released), if it was noted.
pub fn forget_region(start: usize) {
    let mut r = ir_regions().lock().unwrap();
    if r.events.is_empty() {
        if let Ok(i) = r.regions.binary_search_by_key(&start, |x| x.0) {
            r.regions.remove(i);
        }
    } else {
        r.events.push((start, None));
    }
}

/// The path and identity of the IR region file whose mapping holds `addr`.
pub fn ir_region_of(addr: usize) -> Option<(Box<[u8]>, FileId)> {
    let mut r = ir_regions().lock().unwrap();
    if !r.events.is_empty() {
        let IrRegions {
            events, regions, ..
        } = &mut *r;
        // The forgotten ones first dropped (a start noted again after it was forgotten is kept).
        let mut dead: rustc_hash::FxHashMap<usize, usize> = Default::default();
        for (i, (start, e)) in events.iter().enumerate() {
            if e.is_none() {
                dead.insert(*start, i);
            }
        }
        if !dead.is_empty() {
            regions.retain(|x| !dead.contains_key(&x.0));
        }
        for (i, (start, e)) in events.drain(..).enumerate() {
            if let Some((end, off, len, id)) = e
                && dead.get(&start).is_none_or(|&d| d < i)
            {
                regions.push((start, end, off, len, id));
            }
        }
        regions.sort_unstable_by_key(|x| x.0);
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

/// The paths and identities of the region files read (`SLEAN_LOG=import-census`), approximate bytes.
pub fn identities_footprint() -> usize {
    let m = read_identities().lock().unwrap();
    m.capacity() * (std::mem::size_of::<(Box<[u8]>, FileId)>() + 1)
        + m.keys().map(|k| k.len()).sum::<usize>()
}

#[cfg(test)]
mod ir_region_tests {
    use super::*;

    /// spec 017 FR27: an IR entries array's file is found by an address inside its mapping, the
    /// regions noted and forgotten applied in order (a region mapped again at a released one's start
    /// is found, the released one not).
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
        forget_region(base);
        note_ir_region(base, 0x800, b"/l/C.ir", id(3));
        assert_eq!(
            ir_region_of(base + 0x10),
            Some((b"/l/C.ir".to_vec().into_boxed_slice(), id(3)))
        );
        forget_region(base + 0x2_0000);
        assert_eq!(ir_region_of(base + 0x2_0010), None, "B forgotten");
        forget_region(base);
    }
}
