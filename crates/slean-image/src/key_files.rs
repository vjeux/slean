//! spec 011 FR18: the files an import key covers, checked by content when their change time moved.
//!
//! A key names each file it covers (the imported regions, the binary, its libraries) by path,
//! device, inode, size and modification time, but not by its change time: creating or removing a
//! hard link moves a file's change time and not its bytes, and on machines where toolchains are
//! copies hard-linked to one another (slean's own build machines, `cargo xtask slean`'s mirror),
//! every key covering them changed whenever another copy came or went, so that the image saved
//! under one was not found again (the oracle's `import Mathlib`). spec 011 FR1 still holds:
//! beside the image, its save records each file's change time and the BLAKE3 hash of its bytes
//! (`<key>.files`, sealed with the image key), and a load whose file's change time moved hashes it
//! again: the same bytes are a hit (the record taking the new change time), other bytes (a file
//! rewritten in place with its size and modification time restored) a miss. A region mapped at its
//! base address is hashed from the bytes this process mapped, which no link made meanwhile changes;
//! a file whose identity moved before the save could hash it (a link made by another process during
//! the save) is recorded with an unknown digest, so that only a load seeing its change time moved
//! misses, and that load removes the image for the next save to write again.

use slean_olean_abi::archive::FileId;
use std::io::Write;
#[cfg(unix)]
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};

fn path_from_bytes(b: &[u8]) -> PathBuf {
    #[cfg(unix)]
    {
        PathBuf::from(std::ffi::OsStr::from_bytes(b))
    }
    #[cfg(not(unix))]
    {
        PathBuf::from(String::from_utf8_lossy(b).into_owned())
    }
}

/// A file an import key covers.
pub struct KeyFile {
    pub path: Vec<u8>,
    /// Its identity when the key was computed (a region's: that of the bytes this process mapped);
    /// `None`: no such file.
    pub id: Option<FileId>,
    /// The bytes this process mapped, for a region mapped at its base address (the file's bytes as
    /// they were read, mapped for the process's life); `None` for any other file.
    pub mapped: Option<&'static [u8]>,
    /// spec 011 FR27: the key names its bytes (a region file by the digest of its bytes): a check
    /// takes its moved change time as it is, the key having vouched for the bytes.
    pub vouched: bool,
}

impl KeyFile {
    fn ctime(&self) -> (i64, u64) {
        self.id.map_or(ABSENT, |id| (id.ctime, id.ctime_ns))
    }

    /// The BLAKE3 hash of the file's bytes: those this process mapped for a region mapped at its
    /// base address, else the file's, read while it still has the identity the key saw (a file
    /// rewritten since then is not vouched for), `None` otherwise or for a file that cannot be
    /// read. A region mapped away from its base address was relocated in memory: its file is read.
    fn digest(&self) -> Option<[u8; 32]> {
        // a region file's, recorded with its validation (spec 011 FR27: once per identity)
        if let (Some(id), Ok(p)) = (self.id, std::str::from_utf8(&self.path))
            && let Some(d) =
                slean_olean::valid_cache::digest_of(&id, slean_olean::valid_cache::Policy::DATA, p)
        {
            return Some(d);
        }
        if let Some(b) = self.mapped {
            return Some(*blake3::hash(b).as_bytes());
        }
        let id = self.id?;
        let mut f = std::fs::File::open(path_from_bytes(&self.path)).ok()?;
        let same =
            |f: &std::fs::File| f.metadata().ok().map(|m| FileId::of_metadata(&m)) == Some(id);
        if !same(&f) {
            return None;
        }
        let mut h = blake3::Hasher::new();
        let mut buf = vec![0u8; 1 << 20];
        loop {
            let n = std::io::Read::read(&mut f, &mut buf).ok()?;
            if n == 0 {
                break;
            }
            h.update(&buf[..n]);
        }
        // not written while it was read
        same(&f).then(|| *h.finalize().as_bytes())
    }
}

/// One file's record: its change time (`-1` seconds for an absent file) and digest.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Entry {
    ctime: (i64, u64),
    digest: [u8; 32],
}

/// `SLKFILE1`: the records of SHA-256 digests before BLAKE3, refused (the image is then saved again).
const MAGIC: &[u8; 8] = b"SLKFILE2";
const ENTRY: usize = 8 + 8 + 32;
const ABSENT: (i64, u64) = (-1, 0);
/// The digest of a file the save could not hash (its identity moved before it was read).
const UNKNOWN: [u8; 32] = [0; 32];

/// The record of the image `image`: `<key>.files`.
pub fn files_path(image: &Path) -> PathBuf {
    image.with_extension("files")
}

fn encode(entries: &[Entry]) -> Vec<u8> {
    let mut b = Vec::with_capacity(16 + entries.len() * ENTRY);
    b.extend_from_slice(MAGIC);
    b.extend_from_slice(&(entries.len() as u64).to_le_bytes());
    for e in entries {
        b.extend_from_slice(&e.ctime.0.to_le_bytes());
        b.extend_from_slice(&e.ctime.1.to_le_bytes());
        b.extend_from_slice(&e.digest);
    }
    b
}

fn decode(b: &[u8]) -> Option<Vec<Entry>> {
    let n = u64::from_le_bytes(b.get(8..16)?.try_into().ok()?) as usize;
    if b.get(..8)? != MAGIC || b.len() != 16 + n.checked_mul(ENTRY)? {
        return None;
    }
    Some(
        b[16..]
            .as_chunks::<ENTRY>()
            .0
            .iter()
            .map(|c| Entry {
                ctime: (
                    i64::from_le_bytes(c[..8].try_into().unwrap()),
                    u64::from_le_bytes(c[8..16].try_into().unwrap()),
                ),
                digest: c[16..].try_into().unwrap(),
            })
            .collect(),
    )
}

/// Writes the record `entries` sealed under `key` to `path`, through a temporary file renamed
/// into place, only this user able to read or write it.
fn write(path: &Path, entries: &[Entry], key: &[u8; 32]) -> Option<()> {
    let mut bytes = encode(entries);
    crate::verify::seal(&mut bytes, key);
    let tmp = path.with_extension(format!("files.tmp.{}", std::process::id()));
    let mut opts = std::fs::OpenOptions::new();
    opts.write(true).create(true).truncate(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    let written = opts
        .open(&tmp)
        .and_then(|mut f| f.write_all(&bytes))
        .and_then(|()| std::fs::rename(&tmp, path));
    if written.is_err() {
        let _ = std::fs::remove_file(&tmp);
        return None;
    }
    Some(())
}

/// The digests of `files`, on up to 8 threads, the largest files first: a save hashes every file its
/// key covers (`import Mathlib`: about 5 GB, some 3 s on one core).
fn digests(files: &[&KeyFile]) -> Vec<Option<[u8; 32]>> {
    use std::sync::atomic::{AtomicUsize, Ordering};
    let mut order: Vec<usize> = (0..files.len()).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(files[i].id.map_or(0, |id| id.size)));
    let threads = std::thread::available_parallelism()
        .map_or(1, |n| n.get())
        .clamp(1, 8)
        .min(files.len().max(1));
    let next = AtomicUsize::new(0);
    let done: Vec<(usize, Option<[u8; 32]>)> = std::thread::scope(|s| {
        let workers: Vec<_> = (0..threads)
            .map(|_| {
                s.spawn(|| {
                    let mut v = Vec::new();
                    while let Some(&i) = order.get(next.fetch_add(1, Ordering::Relaxed)) {
                        v.push((i, files[i].digest()));
                    }
                    v
                })
            })
            .collect();
        workers
            .into_iter()
            .flat_map(|w| w.join().unwrap())
            .collect()
    });
    let mut out = vec![None; files.len()];
    for (i, d) in done {
        out[i] = d;
    }
    out
}

/// Records `files` beside the image `image` (before the image itself is written: a record without
/// its image is never read): their change times and digests, a file whose identity moved before it
/// could be hashed with an unknown one. Returns how many digests are unknown, or why the record
/// could not be written.
pub fn record(image: &Path, files: &[KeyFile], key: &[u8; 32]) -> Result<usize, String> {
    let present: Vec<&KeyFile> = files.iter().filter(|f| f.id.is_some()).collect();
    let mut sums = digests(&present).into_iter();
    let mut unknown = 0;
    let entries: Vec<Entry> = files
        .iter()
        .map(|f| Entry {
            ctime: f.ctime(),
            digest: if f.id.is_some() {
                sums.next().flatten().unwrap_or_else(|| {
                    unknown += 1;
                    UNKNOWN
                })
            } else {
                UNKNOWN
            },
        })
        .collect();
    let path = files_path(image);
    write(&path, &entries, key).ok_or_else(|| format!("{}: cannot be written", path.display()))?;
    Ok(unknown)
}

/// Checks `files` against the record of the image `image`: each file whose change time is the
/// recorded one is unchanged (a change time moves on every write); another one is hashed, and
/// must have the recorded digest, the record then taking its new change time.
pub fn check(image: &Path, files: &[KeyFile], key: &[u8; 32]) -> Result<(), String> {
    let path = files_path(image);
    let bytes = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let body = crate::verify::unseal(&bytes, key)?;
    let mut entries =
        decode(body).ok_or_else(|| format!("{}: not a record of files", path.display()))?;
    if entries.len() != files.len() {
        return Err(format!(
            "{}: {} files recorded, the key covers {}",
            path.display(),
            entries.len(),
            files.len()
        ));
    }
    let changed = |f: &KeyFile| {
        format!(
            "{} changed since the image was saved",
            String::from_utf8_lossy(&f.path)
        )
    };
    let mut moved = Vec::new();
    for (i, (f, e)) in files.iter().zip(&entries).enumerate() {
        let now = f.ctime();
        if now != e.ctime {
            if now == ABSENT || e.ctime == ABSENT {
                return Err(changed(f));
            }
            if f.vouched {
                continue;
            }
            moved.push(i);
        }
    }
    let t = std::time::Instant::now();
    let sums = digests(&moved.iter().map(|&i| &files[i]).collect::<Vec<_>>());
    if !moved.is_empty() && slean_config::log("image-stats").is_some() {
        stats!(
            "slean-image: hashed {} of {} files whose change time moved in {:?}",
            moved.len(),
            files.len(),
            t.elapsed()
        );
    }
    // spec 011 FR27: the files the key vouched for take their change times as they are
    let mut retimed = false;
    for (f, e) in files.iter().zip(entries.iter_mut()) {
        if f.vouched && f.ctime() != e.ctime {
            e.ctime = f.ctime();
            retimed = true;
        }
    }
    for (&i, sum) in moved.iter().zip(sums) {
        if entries[i].digest == UNKNOWN {
            return Err(format!(
                "{}: its change time moved, and its save could not hash it",
                String::from_utf8_lossy(&files[i].path)
            ));
        }
        if sum != Some(entries[i].digest) {
            return Err(changed(&files[i]));
        }
        entries[i].ctime = files[i].ctime();
    }
    if !moved.is_empty() || retimed {
        let _ = write(&path, &entries, key);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key() -> [u8; 32] {
        [3u8; 32]
    }

    fn file(path: &Path) -> KeyFile {
        KeyFile {
            path: path.as_os_str().as_bytes().to_vec(),
            id: FileId::of_path(path.as_os_str().as_bytes()),
            mapped: None,
            vouched: false,
        }
    }

    fn recorded_ctime(image: &Path) -> (i64, u64) {
        let b = std::fs::read(files_path(image)).unwrap();
        decode(crate::verify::unseal(&b, &key()).unwrap()).unwrap()[0].ctime
    }

    /// spec 011 FR18: a file whose change time moved with its bytes unchanged (a hard link made to
    /// it) checks, and the record takes its new change time; one rewritten in place with other
    /// bytes and its size and modification time restored does not (spec 011 FR1), nor does a file
    /// changed since the key saw it.
    #[test]
    fn moved_change_times_are_checked_by_content() {
        let dir = std::env::temp_dir().join(format!("slean-keyfiles-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let image = dir.join("k.img");
        let region = dir.join("region.olean");
        std::fs::write(&region, b"region bytes").unwrap();
        record(&image, &[file(&region)], &key()).unwrap();
        assert_eq!(check(&image, &[file(&region)], &key()), Ok(()));
        // linked: the change time moved, the bytes did not
        let saw = file(&region);
        std::thread::sleep(std::time::Duration::from_millis(20));
        std::fs::hard_link(&region, dir.join("link.olean")).unwrap();
        let linked = file(&region);
        assert_ne!(linked.ctime(), saw.ctime());
        assert_eq!(check(&image, &[linked], &key()), Ok(()));
        assert_eq!(recorded_ctime(&image), file(&region).ctime());
        // the key saw the file before it was rewritten: not vouched for
        let modified = std::fs::metadata(&region).unwrap().modified().unwrap();
        let stale = file(&region);
        std::thread::sleep(std::time::Duration::from_millis(20));
        std::fs::write(&region, b"region bytez").unwrap();
        let f = std::fs::File::options().append(true).open(&region).unwrap();
        f.set_modified(modified).unwrap();
        let mut moved = KeyFile {
            path: stale.path.clone(),
            id: stale.id,
            mapped: None,
            vouched: false,
        };
        moved.id = Some(FileId {
            ctime: moved.id.unwrap().ctime + 1,
            ..moved.id.unwrap()
        });
        assert!(check(&image, &[moved], &key()).is_err());
        // rewritten in place with other bytes, its size and modification time restored
        let rewritten = file(&region);
        let (was, is) = (stale.id.unwrap(), rewritten.id.unwrap());
        assert_eq!(
            (was.ino, was.size, was.mtime, was.mtime_ns),
            (is.ino, is.size, is.mtime, is.mtime_ns)
        );
        let e = check(&image, &[rewritten], &key()).unwrap_err();
        assert!(e.contains("changed since the image was saved"), "{e}");
        // another key cannot vouch for the record, nor does it hold the files of another key
        assert!(check(&image, &[file(&region)], &[4u8; 32]).is_err());
        assert!(check(&image, &[], &key()).is_err());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 011 FR27: a file the key vouched for (a region named by the digest of its bytes) takes a
    /// moved change time as it is, the record then holding it, without being hashed (the key named its
    /// bytes); the same file unvouched, its bytes other than recorded, does not check.
    #[test]
    fn vouched_files_take_their_moved_change_times() {
        let dir = std::env::temp_dir().join(format!("slean-keyfiles-v-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let image = dir.join("k.img");
        let region = dir.join("region.olean");
        std::fs::write(&region, b"region bytes").unwrap();
        record(&image, &[file(&region)], &key()).unwrap();
        std::thread::sleep(std::time::Duration::from_millis(20));
        std::fs::write(&region, b"other bytes!").unwrap();
        assert!(check(&image, &[file(&region)], &key()).is_err());
        let vouched = KeyFile {
            vouched: true,
            ..file(&region)
        };
        assert_eq!(check(&image, &[vouched], &key()), Ok(()));
        assert_eq!(recorded_ctime(&image), file(&region).ctime());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 011 FR18: a region mapped at its base address is hashed from the bytes mapped, so a
    /// link made to its file while the save hashes changes nothing; a file whose identity moved
    /// before the save read it gets an unknown digest instead of failing the save, which checks
    /// while its change time is the recorded one and misses once it moved.
    #[test]
    fn files_moved_during_the_save_have_unknown_digests() {
        let dir = std::env::temp_dir().join(format!("slean-keyfiles-moved-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let image = dir.join("k.img");
        let region = dir.join("region.olean");
        std::fs::write(&region, b"region bytes").unwrap();
        let mapped = |f: &KeyFile| KeyFile {
            path: f.path.clone(),
            id: f.id,
            mapped: Some(&b"region bytes"[..]),
            vouched: false,
        };
        let unmapped = |f: &KeyFile| KeyFile {
            path: f.path.clone(),
            id: f.id,
            mapped: None,
            vouched: false,
        };
        // the key saw the file, then another process linked it before the save hashed it
        let saw = file(&region);
        std::thread::sleep(std::time::Duration::from_millis(20));
        std::fs::hard_link(&region, dir.join("link.olean")).unwrap();
        let now = file(&region);
        assert_ne!(now.ctime(), saw.ctime());
        assert_eq!(
            record(&image, &[mapped(&saw), unmapped(&saw)], &key()),
            Ok(1)
        );
        // a load seeing the recorded change times hits
        assert_eq!(
            check(&image, &[mapped(&saw), unmapped(&saw)], &key()),
            Ok(())
        );
        // once they moved, the mapped region checks by its bytes; the unknown digest misses
        assert_eq!(
            check(&image, &[mapped(&now), unmapped(&saw)], &key()),
            Ok(())
        );
        let e = check(&image, &[mapped(&now), unmapped(&now)], &key()).unwrap_err();
        assert!(e.contains("could not hash it"), "{e}");
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
