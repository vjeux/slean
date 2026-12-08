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
//! Layout (little-endian): a 4096-byte header `"SLREGION"`, version (u32), entry count (u32),
//! offset and size of the record table, offset and size of the name table; the region data; then
//! the records, sorted by path relative to the directory, 80 bytes each: name offset (u32), name
//! length (u32), size, base address, data offset, mtime (s, ns), ctime (s, ns), device, inode
//! (u64 each, times as i64 seconds and u64 nanoseconds); then the names.

// System calls: mapping, positioned reads and writes, `copy_file_range`.
#![allow(unsafe_code)]

use std::ffi::{CString, OsStr};
use std::io::Write;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::io::AsRawFd;
use std::path::{Path, PathBuf};

pub const FILE_NAME: &str = ".slean-regions";
const MAGIC: &[u8; 8] = b"SLREGION";
const VERSION: u32 = 1;
const HEADER: usize = 4096;
const RECORD: usize = 80;
const PAGE: u64 = 4096;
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
    pub fn of_stat(st: &libc::stat) -> FileId {
        FileId {
            size: st.st_size as u64,
            mtime: st.st_mtime,
            mtime_ns: st.st_mtime_nsec as u64,
            ctime: st.st_ctime,
            ctime_ns: st.st_ctime_nsec as u64,
            dev: st.st_dev,
            ino: st.st_ino,
        }
    }

    /// `stat(path)`, or `None` if it fails.
    pub fn of_path(path: &[u8]) -> Option<FileId> {
        let c = CString::new(path).ok()?;
        // SAFETY: `st` is written by stat.
        let mut st: libc::stat = unsafe { std::mem::zeroed() };
        if unsafe { libc::stat(c.as_ptr(), &mut st) } != 0 {
            return None;
        }
        Some(FileId::of_stat(&st))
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
    tables: *const u8,
    tables_len: usize,
    count: usize,
    records: usize,
    names: usize,
}

// SAFETY: the tables are an immutable read-only mapping owned by the archive.
unsafe impl Send for Archive {}
unsafe impl Sync for Archive {}

impl Drop for Archive {
    fn drop(&mut self) {
        // SAFETY: our mapping.
        unsafe { libc::munmap(self.tables as *mut libc::c_void, self.tables_len) };
    }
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
        // SAFETY: reads into our buffer.
        let n = unsafe {
            libc::pread(
                file.as_raw_fd(),
                header.as_mut_ptr() as *mut libc::c_void,
                48,
                0,
            )
        };
        if n != 48 || &header[..8] != MAGIC || u32_at(&header, 8) != VERSION {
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
        // SAFETY: a read-only mapping of the tables, inside the file (checked above).
        let p = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                tables_len.max(1),
                libc::PROT_READ,
                libc::MAP_PRIVATE,
                file.as_raw_fd(),
                rec_off as libc::off_t,
            )
        };
        if p == libc::MAP_FAILED {
            return None;
        }
        Some(Archive {
            file,
            tables: p as *const u8,
            tables_len: tables_len.max(1),
            count,
            records: 0,
            names: rec_len as usize,
        })
    }

    fn tables(&self) -> &[u8] {
        // SAFETY: the mapping lives as long as `self`.
        unsafe { std::slice::from_raw_parts(self.tables, self.tables_len) }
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
        // existing mapping.
        unsafe {
            let p = libc::mmap(
                e.base_addr as *mut libc::c_void,
                e.size as usize,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_FIXED_NOREPLACE,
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
}

/// What [`build`] wrote.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct BuildStats {
    pub regions: usize,
    pub bytes: u64,
    pub skipped: usize,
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

/// Writes `<dir>/.slean-regions` with every region file under `dir` (a temporary file renamed
/// into place). Files that are not regions (wrong magic) are skipped.
pub fn build(dir: &Path) -> Result<BuildStats, String> {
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
        out.set_len(pos).map_err(err)?;
        let mut count = 0u32;
        for (rel, f) in &items {
            let Ok(src) = std::fs::File::open(f) else {
                stats.skipped += 1;
                continue;
            };
            // SAFETY: `st` is written by fstat.
            let mut st: libc::stat = unsafe { std::mem::zeroed() };
            if unsafe { libc::fstat(src.as_raw_fd(), &mut st) } != 0 {
                stats.skipped += 1;
                continue;
            }
            let id = FileId::of_stat(&st);
            let mut header = [0u8; crate::header::HEADER_SIZE];
            // SAFETY: reads into our buffer.
            let n = unsafe {
                libc::pread(
                    src.as_raw_fd(),
                    header.as_mut_ptr() as *mut libc::c_void,
                    header.len(),
                    0,
                )
            };
            if n != header.len() as isize || &header[..5] != b"olean" {
                stats.skipped += 1;
                continue;
            }
            let base = u64_at(&header, 80);
            if base % PAGE != 0 {
                stats.skipped += 1;
                continue;
            }
            // copy the region (shares blocks where the filesystem can)
            let mut off_in: libc::loff_t = 0;
            let mut off_out: libc::loff_t = pos as libc::loff_t;
            let mut left = id.size as usize;
            while left > 0 {
                // SAFETY: both descriptors are ours.
                let r = unsafe {
                    libc::copy_file_range(
                        src.as_raw_fd(),
                        &mut off_in,
                        out.as_raw_fd(),
                        &mut off_out,
                        left,
                        0,
                    )
                };
                if r <= 0 {
                    return Err(format!(
                        "{}: copy failed: {}",
                        f.display(),
                        std::io::Error::last_os_error()
                    ));
                }
                left -= r as usize;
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
            pos = (pos + id.size).div_ceil(PAGE) * PAGE;
            out.set_len(pos).map_err(err)?;
        }
        let rec_off = pos;
        let names_off = rec_off + records.len() as u64;
        // SAFETY: writes our buffers at the end of our file.
        let w = |b: &[u8], at: u64| -> Result<(), String> {
            let r = unsafe {
                libc::pwrite(
                    out.as_raw_fd(),
                    b.as_ptr() as *const libc::c_void,
                    b.len(),
                    at as i64,
                )
            };
            if r != b.len() as isize {
                return Err(format!("{}: write failed", tmp.display()));
            }
            Ok(())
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
