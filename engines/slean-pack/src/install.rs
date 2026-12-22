//! A pack where it is read (spec 017 FR52, DEC-9's decision 2): a pack shipped in its compact
//! encoding (a release's core, a CDN's package pack) becomes its raw pack once, the first time it
//! is read. It is unpacked in place: written to a temporary file beside it, then renamed over it,
//! so that a reader sees the compact file or the raw one, never a part of either (concurrent first
//! reads each write the same bytes, the same content id). Where its directory cannot be written
//! (a read-only toolchain), the raw pack goes to the cache `packs` under its content id instead.
//! Both the compact pack and the raw one it decodes to are mapped, never read into the process's
//! memory (FR67): the raw pack is written through a mapping of its temporary file.

use crate::compact;
use crate::format::HEADER_LEN;
use crate::raw::Backing;
use std::fmt;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// Why a pack could not be made raw where it is read.
#[derive(Debug)]
pub enum Error {
    /// The file could not be read, or no raw copy written anywhere.
    Io(PathBuf, std::io::Error),
    /// Its compact encoding does not decode (corrupt, or not its content id).
    Compact(PathBuf, compact::Error),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Io(p, e) => write!(f, "{}: {e}", p.display()),
            Error::Compact(p, e) => write!(f, "{}: {e}", p.display()),
        }
    }
}

impl std::error::Error for Error {}

/// The Lean core's package pack in a toolchain's `lib/lean`: compact in a release archive, raw once
/// installed or first read.
pub const CORE: &str = "core.slean";

/// Whether the file at `path` starts as a compact pack does.
pub fn is_compact_file(path: &Path) -> Result<bool, Error> {
    let mut head = [0u8; HEADER_LEN];
    let mut f = std::fs::File::open(path).map_err(|e| Error::Io(path.to_path_buf(), e))?;
    match f.read_exact(&mut head) {
        Ok(()) => Ok(compact::is_compact(&head)),
        // Shorter than a header: not a pack, which its reader reports.
        Err(e) if e.kind() == std::io::ErrorKind::UnexpectedEof => Ok(false),
        Err(e) => Err(Error::Io(path.to_path_buf(), e)),
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// A name of its own beside `dest` for a file renamed over it (another thread of the process may
/// write the same pack).
fn temp_beside(dest: &Path) -> PathBuf {
    static WRITES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    dest.with_file_name(format!(
        ".{}.{}.{}.tmp",
        dest.file_name()
            .map_or_else(Default::default, |n| n.to_string_lossy()),
        std::process::id(),
        WRITES.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ))
}

/// Why [`unpack_into`] made no raw pack.
enum Unpack {
    /// The compact pack does not decode.
    Decode(compact::Error),
    /// Its raw file could not be made, mapped, synced or renamed into place.
    Io(std::io::Error),
}

/// spec 017 FR52, FR67: the compact pack `bytes` decoded into a new file beside `dest`, through a
/// shared mapping of it ([`compact::decode_into_file`]: the raw pack's gigabytes are the page
/// cache's, not the process's memory), synced through the handle that wrote it (Windows flushes
/// no handle opened only to read, "Access is denied"), renamed over `dest` once unmapped, and the
/// directory synced, so that a crash right after cannot lose the rename.
fn unpack_into(dest: &Path, bytes: &Backing) -> Result<(), Unpack> {
    let tmp = temp_beside(dest);
    let made = (|| {
        let file = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .open(&tmp)
            .map_err(Unpack::Io)?;
        let raw = compact::decode_into_file(bytes.clone(), &file, false).map_err(|e| match e {
            compact::Error::Output(e) => Unpack::Io(e),
            e => Unpack::Decode(e),
        })?;
        raw.flush().map_err(Unpack::Io)?;
        drop(raw);
        file.sync_all().map_err(Unpack::Io)?;
        drop(file);
        std::fs::rename(&tmp, dest).map_err(Unpack::Io)
    })();
    if made.is_err() {
        let _ = std::fs::remove_file(&tmp);
        return made;
    }
    // A directory opened for syncing (not on every system: Windows opens no directory as a file).
    if let Some(dir) = dest.parent()
        && let Ok(d) = std::fs::File::open(dir)
    {
        let _ = d.sync_all();
    }
    Ok(())
}

/// spec 017 FR67: the file at `path` mapped read-only (read, where it cannot be mapped): a
/// compact pack's bytes left in the page cache rather than copied into the process's memory. Its
/// writers replace it only by renaming a new file over it.
pub fn read_mapped(path: &Path) -> Result<Backing, Error> {
    if let Some(m) = slean_olean::archive::map_readonly(path) {
        return Ok(Arc::new(m));
    }
    let bytes = std::fs::read(path).map_err(|e| Error::Io(path.to_path_buf(), e))?;
    Ok(Arc::new(bytes))
}

/// The raw pack the file at `path` is or encodes, unpacked once where it is read ([`self`]):
/// `path` itself when it is raw or once it has been unpacked in place, else its copy in the cache
/// `packs` (`$XDG_CACHE_HOME/slean/packs/<content id>.slean`).
pub fn raw_path(path: &Path) -> Result<PathBuf, Error> {
    raw_path_in(path, slean_base::cache_dir("packs").as_deref())
}

/// [`raw_path`] with the cache directory `cache` (none: unpack in place or fail).
pub fn raw_path_in(path: &Path, cache: Option<&Path>) -> Result<PathBuf, Error> {
    if !is_compact_file(path)? {
        return Ok(path.to_path_buf());
    }
    // One first read at a time unpacks it: concurrent first reads (a release's tests starting
    // together, a build's workers) each decoded the pack, a gigabyte and seconds of CPU each, and
    // could run the machine out of memory; the others wait for the lock, then find it raw. With no
    // lock to take (nowhere writable), each unpacks.
    let _lock = unpack_lock(path, cache);
    if !is_compact_file(path)? {
        return Ok(path.to_path_buf());
    }
    let bytes = read_mapped(path)?;
    unpack_read(path, bytes, cache)
}

/// The lock a first read of the pack at `path` holds while it unpacks it: `.<name>.lock` beside
/// it, else in `cache`; `None` when neither can be written.
fn unpack_lock(path: &Path, cache: Option<&Path>) -> Option<std::fs::File> {
    let name = path.file_name()?.to_string_lossy().into_owned();
    let take = |dir: &Path| -> Option<std::fs::File> {
        let f = std::fs::OpenOptions::new()
            .create(true)
            .truncate(false)
            .write(true)
            .open(dir.join(format!(".{name}.lock")))
            .ok()?;
        slean_base::sync::lock_file(&f, false).ok()?;
        Some(f)
    };
    path.parent().and_then(take).or_else(|| {
        let c = cache?;
        std::fs::create_dir_all(c).ok()?;
        take(c)
    })
}

/// [`raw_path_in`] once the file at `path` was mapped, its `bytes`: what it decodes to, written in
/// place or into `cache`; `path` itself when the bytes are raw already, another process's first
/// read having made it raw between the encoding's check and the mapping (its rename replaces the
/// file whole, so the bytes mapped are the compact pack's or the raw one's).
fn unpack_read(path: &Path, bytes: Backing, cache: Option<&Path>) -> Result<PathBuf, Error> {
    let b: &[u8] = (*bytes).as_ref();
    if !compact::is_compact(b) {
        return Ok(path.to_path_buf());
    }
    // A copy an earlier read left in the cache, when the pack itself could not be unpacked (under
    // its content id; a file too short to have one is the decode's to refuse).
    let cached = b
        .get(48..80)
        .and_then(|id| cache.map(|c| c.join(format!("{}.slean", hex(id)))));
    if let Some(c) = &cached
        && c.is_file()
        && !is_compact_file(c)?
    {
        return Ok(c.clone());
    }
    match unpack_into(path, &bytes) {
        Ok(()) => Ok(path.to_path_buf()),
        Err(Unpack::Decode(e)) => Err(Error::Compact(path.to_path_buf(), e)),
        // Another first read may have renamed its own raw copy over it meanwhile.
        Err(Unpack::Io(_)) if !is_compact_file(path)? => Ok(path.to_path_buf()),
        Err(Unpack::Io(e)) => {
            let Some(c) = cached else {
                return Err(Error::Io(path.to_path_buf(), e));
            };
            if let Some(dir) = c.parent() {
                std::fs::create_dir_all(dir).map_err(|e| Error::Io(dir.to_path_buf(), e))?;
            }
            match unpack_into(&c, &bytes) {
                Ok(()) => Ok(c),
                Err(Unpack::Decode(e)) => Err(Error::Compact(path.to_path_buf(), e)),
                Err(Unpack::Io(e)) => Err(Error::Io(c, e)),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::format::Profile;
    use crate::format::{Ref, value_kind};
    use crate::tables::ValueTable;
    use crate::write;

    fn sample() -> Vec<u8> {
        let mut v = ValueTable::default();
        let a = v
            .intern(value_kind::CTOR, 0, &[Ref::Scalar(1), Ref::Scalar(2)], &[])
            .unwrap();
        v.intern(
            value_kind::ARRAY,
            0,
            &[Ref::Value(a), Ref::Value(a)],
            &[3; 9],
        )
        .unwrap();
        let sections: Vec<write::Section> =
            write::value_sections(&v).unwrap().into_iter().collect();
        write::to_bytes(Profile::Package, "lean v4.36.0", &sections).0
    }

    fn compact_of(raw: &[u8]) -> Vec<u8> {
        let p = crate::raw::Pack::open(Arc::new(raw.to_vec())).unwrap();
        compact::encode(&p, 3).unwrap()
    }

    fn scratch(name: &str) -> PathBuf {
        let d =
            std::env::temp_dir().join(format!("slean-pack-install-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    /// spec 017 FR52: a compact pack read for the first time is unpacked in place, byte for byte
    /// its raw pack, and read as it is from then on; a raw pack is read as it is.
    #[test]
    fn a_compact_pack_is_unpacked_once_in_place() {
        let d = scratch("in-place");
        let raw = sample();
        let file = d.join("core.slean");
        std::fs::write(&file, compact_of(&raw)).unwrap();
        assert_eq!(raw_path_in(&file, None).unwrap(), file);
        assert_eq!(std::fs::read(&file).unwrap(), raw);
        // Raw from then on: read as it is.
        assert_eq!(raw_path_in(&file, None).unwrap(), file);
        assert_eq!(std::fs::read(&file).unwrap(), raw);
        // No temporary file left beside it (its lock stays).
        let left: Vec<_> = std::fs::read_dir(&d)
            .unwrap()
            .flatten()
            .map(|e| e.file_name())
            .collect();
        assert!(
            left.iter().all(|n| !n.to_string_lossy().ends_with(".tmp")),
            "{left:?}"
        );
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR52, FR67: an unpacked pack is written through a mapping of its new file and
    /// synced through the one handle that made it, then renamed over the file it replaces, leaving
    /// nothing beside it. Windows refuses to flush a handle opened only to read (os error 5): every
    /// first read of a release's compact core failed there, the by-itself import smoke of
    /// `release verify` (Dec 18).
    #[test]
    fn an_unpacked_pack_is_synced_through_its_writing_handle() {
        let d = scratch("write-into");
        let dest = d.join("p.slean");
        let raw = sample();
        let compact = compact_of(&raw);
        std::fs::write(&dest, &compact).unwrap();
        let bytes: Backing = Arc::new(compact);
        assert!(unpack_into(&dest, &bytes).is_ok());
        assert_eq!(std::fs::read(&dest).unwrap(), raw);
        assert_eq!(std::fs::read_dir(&d).unwrap().count(), 1);
        // A pack that does not decode leaves the file it would replace, and nothing beside it.
        let broken: Backing = Arc::new(b"not a pack at all".to_vec());
        assert!(matches!(
            unpack_into(&dest, &broken),
            Err(Unpack::Decode(_))
        ));
        assert_eq!(std::fs::read(&dest).unwrap(), raw);
        assert_eq!(std::fs::read_dir(&d).unwrap().count(), 1);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR52: concurrent first reads of a compact pack (threads here, processes alike: each
    /// takes the lock on its own descriptor) all get the raw pack, byte for byte, one of them
    /// unpacking it while the others wait, and leave no temporary file.
    #[test]
    fn concurrent_first_reads_unpack_it_once() {
        let d = scratch("concurrent");
        let raw = sample();
        let file = d.join("core.slean");
        std::fs::write(&file, compact_of(&raw)).unwrap();
        let got: Vec<PathBuf> = slean_base::sync::scope(|s| {
            let hs: Vec<_> = (0..8)
                .map(|_| s.spawn(|| raw_path_in(&file, None).unwrap()))
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        assert!(got.iter().all(|p| p == &file));
        assert_eq!(std::fs::read(&file).unwrap(), raw);
        let left: Vec<_> = std::fs::read_dir(&d)
            .unwrap()
            .flatten()
            .map(|e| e.file_name())
            .collect();
        assert!(
            left.iter().all(|n| !n.to_string_lossy().ends_with(".tmp")),
            "{left:?}"
        );
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR52: a compact pack another process made raw between this read's check of its
    /// encoding and its read of the bytes (concurrent first reads, each renaming its raw copy over
    /// the file) is taken as it is: the raw bytes read are not decoded again, and nothing is
    /// written.
    #[test]
    fn a_pack_made_raw_meanwhile_is_read_as_it_is() {
        let d = scratch("raced");
        let raw = sample();
        let file = d.join("core.slean");
        std::fs::write(&file, &raw).unwrap();
        assert_eq!(
            unpack_read(&file, Arc::new(raw.clone()), None).unwrap(),
            file
        );
        assert_eq!(std::fs::read(&file).unwrap(), raw);
        assert_eq!(std::fs::read_dir(&d).unwrap().count(), 1);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR52: a compact pack in a directory that cannot be written is unpacked into the
    /// cache under its content id, once; a corrupt one is an error and is left as it is.
    #[cfg(unix)]
    #[test]
    fn a_read_only_or_corrupt_compact_pack() {
        use std::os::unix::fs::PermissionsExt;
        let d = scratch("read-only");
        let (tc, cache) = (d.join("toolchain"), d.join("cache"));
        std::fs::create_dir_all(&tc).unwrap();
        let raw = sample();
        let c = compact_of(&raw);
        let file = tc.join("core.slean");
        std::fs::write(&file, &c).unwrap();
        std::fs::set_permissions(&tc, std::fs::Permissions::from_mode(0o555)).unwrap();
        // A user who may write anywhere (root) unpacks in place: nothing more to check then.
        if std::fs::write(tc.join("probe"), b"").is_err() {
            let got = raw_path_in(&file, Some(&cache)).unwrap();
            assert!(got.starts_with(&cache), "{}", got.display());
            assert_eq!(std::fs::read(&got).unwrap(), raw);
            assert_eq!(
                std::fs::read(&file).unwrap(),
                c,
                "the compact file left as it is"
            );
            // The cached copy is found again, without a decode.
            assert_eq!(raw_path_in(&file, Some(&cache)).unwrap(), got);
            assert!(
                raw_path_in(&file, None).is_err(),
                "no cache: nowhere to unpack"
            );
        }
        std::fs::set_permissions(&tc, std::fs::Permissions::from_mode(0o755)).unwrap();
        let bad = d.join("bad.slean");
        let mut b = c.clone();
        let n = b.len();
        b[n / 2] ^= 0x5a;
        std::fs::write(&bad, &b).unwrap();
        if compact::decode(&b).is_err() {
            assert!(matches!(raw_path_in(&bad, None), Err(Error::Compact(..))));
            assert_eq!(std::fs::read(&bad).unwrap(), b);
        }
        let _ = std::fs::remove_dir_all(&d);
    }
}
