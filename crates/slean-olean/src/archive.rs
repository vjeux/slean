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
//! (`SLEAN_REGION_ARCHIVES=build`).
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

use std::ffi::OsStr;
use std::io::Write;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::FileExt;
use std::os::unix::io::AsRawFd;
use std::path::{Path, PathBuf};

pub const FILE_NAME: &str = ".slean-regions";
const MAGIC: &[u8; 8] = b"SLREGION";
const VERSION: u32 = 1;
const HEADER: usize = PAGE as usize;
const RECORD: usize = 80;
/// The page size the regions and tables are aligned to, so that each maps at its offset:
/// Apple Silicon's 16 KiB (spec 035 FR7), 4096 bytes elsewhere. Lean aligns region base
/// addresses to 64 KiB (`library/module.cpp`), so they map at either.
const PAGE: u64 = if cfg!(all(target_vendor = "apple", target_arch = "aarch64")) {
    16 << 10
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

    /// The identity in `m` (`stat`'s fields: `MetadataExt` reads them unchanged, `st_dev` widened
    /// to `u64` as [`FileId::of_stat`] does, also where `dev_t` is `i32` (Darwin, spec 035 FR7)).
    pub fn of_metadata(m: &std::fs::Metadata) -> FileId {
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

    /// `stat(path)`, or `None` if it fails.
    pub fn of_path(path: &[u8]) -> Option<FileId> {
        let m = std::fs::metadata(OsStr::from_bytes(path)).ok()?;
        Some(FileId::of_metadata(&m))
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
    file: std::fs::File,
    tables: memmap2::Mmap,
    count: usize,
    records: usize,
    names: usize,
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
        let file = std::fs::File::open(dir.join(FILE_NAME)).ok()?;
        let len = file.metadata().ok()?.len();
        let mut header = [0u8; 48];
        file.read_exact_at(&mut header, 0).ok()?;
        if &header[..8] != MAGIC || u32_at(&header, 8) != VERSION {
            return None;
        }
        let count = u32_at(&header, 12) as usize;
        let (rec_off, rec_len) = (u64_at(&header, 16), u64_at(&header, 24));
        let (names_off, names_len) = (u64_at(&header, 32), u64_at(&header, 40));
        if rec_len != (count * RECORD) as u64
            || names_off != rec_off + rec_len
            || names_off.checked_add(names_len)? > len
            || rec_off % PAGE != 0
        {
            return None;
        }
        let tables_len = (rec_len + names_len) as usize;
        // SAFETY: a read-only private mapping (MAP_PRIVATE, PROT_READ) of the tables, inside the
        // file (checked above); archives are written to a temporary file and renamed into place,
        // never modified under readers.
        let tables = unsafe {
            memmap2::MmapOptions::new()
                .offset(rec_off)
                .len(tables_len.max(1))
                .map_copy_read_only(&file)
        }
        .ok()?;
        Some(Archive {
            file,
            tables,
            count,
            records: 0,
            names: rec_len as usize,
        })
    }

    fn tables(&self) -> &[u8] {
        &self.tables
    }

    fn name(&self, i: usize) -> &[u8] {
        let t = self.tables();
        let r = self.records + i * RECORD;
        let (o, l) = (u32_at(t, r) as usize, u32_at(t, r + 4) as usize);
        &t[self.names + o..self.names + o + l]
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

    /// The entry of `rel` (a path relative to the archive's directory).
    pub fn find(&self, rel: &[u8]) -> Option<Entry> {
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

    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// Maps the region of `e` at its base address (copy-on-write, as the reader maps files), or
    /// `None` when that address range is taken.
    pub fn map(&self, e: &Entry) -> Option<*mut u8> {
        // SAFETY: a fresh private mapping of our file; MAP_FIXED_NOREPLACE never replaces an
        // existing mapping, and without it (not Linux) the address is a hint the kernel may move.
        unsafe {
            let p = libc::mmap(
                e.base_addr as *mut libc::c_void,
                e.size as usize,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | AT_BASE,
                self.file.as_raw_fd(),
                e.offset as libc::off_t,
            );
            if p == libc::MAP_FAILED {
                return None;
            }
            if p as u64 != e.base_addr {
                libc::munmap(p, e.size as usize);
                return None;
            }
            Some(p as *mut u8)
        }
    }

    /// The `len` bytes of `e`'s region at `off`, read from the archive's file (a positioned read,
    /// without mapping the region), or `None` past its end.
    pub fn read_at(&self, e: &Entry, off: u64, len: usize) -> Option<Vec<u8>> {
        use std::os::unix::fs::FileExt;
        if off.checked_add(len as u64)? > e.size {
            return None;
        }
        let mut b = vec![0u8; len];
        self.file.read_exact_at(&mut b, e.offset + off).ok()?;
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
    let n = src.read_at(&mut buf, *off_in as u64)?;
    out.write_all_at(&buf[..n], *off_out as u64)?;
    *off_in += n as i64;
    *off_out += n as i64;
    Ok(n)
}

/// The `mmap` flag that maps at the requested address only if it is free: Linux's
/// `MAP_FIXED_NOREPLACE`. Elsewhere (Darwin, spec 035 FR7) the address is only a hint, which the
/// kernel honors when the range is free; [`Archive::map`] checks the address either way.
#[cfg(target_os = "linux")]
const AT_BASE: libc::c_int = libc::MAP_FIXED_NOREPLACE;
#[cfg(not(target_os = "linux"))]
const AT_BASE: libc::c_int = 0;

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
            let name = p.file_name().map(OsStr::as_bytes).unwrap_or_default();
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
            let rel = f.strip_prefix(dir).ok()?.as_os_str().as_bytes().to_vec();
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
            const FICLONE: libc::c_ulong = 0x4004_9409;
            // SAFETY: both descriptors are ours.
            if unsafe { libc::ioctl(out.as_raw_fd(), FICLONE, b.file.as_raw_fd()) } != 0 {
                return Err(format!("{}: cannot clone the archive", dir.display()));
            }
            pos = out.metadata().map_err(err)?.len().div_ceil(PAGE) * PAGE;
        }
        out.set_len(pos).map_err(err)?;
        let mut count = 0u32;
        let mut live = HEADER as u64;
        for (rel, f) in &items {
            if let Some(e) = base.and_then(|b| b.find(rel))
                && FileId::of_path(f.as_os_str().as_bytes()) == Some(e.source)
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
            if src.read_exact_at(&mut header, 0).is_err() || &header[..5] != b"olean" {
                stats.skipped += 1;
                continue;
            }
            let base = u64_at(&header, 80);
            if base % PAGE != 0 {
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
                let mut block = [0u8; PAGE as usize];
                src.read_exact_at(&mut block[..tail], off_in as u64)
                    .and_then(|()| out.write_all_at(&block, off_out as u64))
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
            out.write_all_at(b, at)
                .map_err(|_| format!("{}: write failed", tmp.display()))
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
        std::fs::rename(&tmp, dir.join(FILE_NAME)).map_err(err)?;
        Ok(stats)
    })();
    if result.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    result
}

/// When [`refresh`] may write an archive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Policy {
    /// Only when it is cheap: the filesystem shares blocks between files (a `FICLONE` probe in
    /// the directory succeeds), or the user opted in with `SLEAN_REGION_ARCHIVES=build`.
    WhenCheap,
    /// Whenever the archive is missing or stale.
    Always,
}

/// Brings `<dir>/.slean-regions` up to date, for a build that just wrote `dir` (a toolchain's or
/// a package's library directory). `Ok(None)` when the policy declines, the archive is current,
/// or another process is writing it. The archive is a file Lake never reads, so a refresh changes
/// no trace and no `.olean`.
pub fn refresh(dir: &Path, policy: Policy) -> Result<Option<BuildStats>, String> {
    let opted_in = std::env::var_os("SLEAN_REGION_ARCHIVES").is_some_and(|v| v == "build");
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
        a.find(rel.as_os_str().as_bytes())
            .is_some_and(|e| FileId::of_path(f.as_os_str().as_bytes()) == Some(e.source))
    })
}

/// Whether `dir`'s filesystem shares blocks between files (`FICLONE` on two temporary files),
/// which makes an archive nearly free in disk and time.
pub fn shares_blocks(dir: &Path) -> bool {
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

#[cfg(test)]
mod refresh_tests {
    use super::*;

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
            let mut b = vec![0u8; len];
            use std::os::unix::fs::FileExt;
            a.file.read_exact_at(&mut b, e.offset).unwrap();
            assert_eq!(b[len - 1], fill, "{rel}");
        }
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
