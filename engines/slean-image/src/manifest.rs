//! spec 011 FR26: an import image's manifest, for a hit that skips the import's walk.
//!
//! An image's key covers the imported region files by identity, and the walk that lists them
//! (every module's parts, found on the search path) costs most of an image hit (about 460 ms of an
//! `import Mathlib` hit's 620: 55,627 regions, each with a `stat`, a header read, a validated-record
//! lookup and a mapping). A save also writes, under a key of what is known before the walk (the
//! *pre-key*: the imports, options, trust level, flags, Lake's artifacts, the search path, the
//! binary and its libraries), the image's key, the root packages' resolved search-path entries,
//! the files its record covers and where each region goes. A later import with the same pre-key
//! checks those files against the image's authenticated record (`key_files::check`: their change
//! times, else their digests) and the roots' resolution against the file system; when everything
//! holds, the walk would list the same regions (the same files, found where they were), so the
//! regions are mapped at their base addresses as the manifest says and the image is loaded,
//! without the walk. Anything else falls back to the walk.
//!
//! The manifest is sealed under the image key (spec 003 FR14): a planted manifest cannot steer a
//! hit. The regions it maps are not read or looked up in the validated record: the image's
//! authenticated record vouches for each file's identity, which the process that saved the image
//! read validated.

use slean_olean_abi::archive::FileId;
use std::path::{Path, PathBuf};

/// A region the manifest maps: its file, its base address and size, and its data section (for
/// regions read later with it as a dependency).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Region {
    /// Its file's index among the manifest's `files`; none for a region cache entry's region (not in
    /// the image's record), whose file is then `path`.
    pub file: Option<u32>,
    pub path: Vec<u8>,
    pub base: u64,
    pub size: u64,
    pub data_off: u64,
    pub data_size: u64,
}

/// What a save records for a hit without the walk.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Manifest {
    /// The image's key (its file `<key>.img`).
    pub key: String,
    /// The root packages of the imported modules and the index of the search-path entry each was
    /// found in (`SearchPath.findWithExt`: the first entry holding a directory or an `.olean` of
    /// that name).
    pub roots: Vec<(Vec<u8>, u32)>,
    /// The files the image's record covers, in its order (the regions', then the binary's and its
    /// libraries').
    pub files: Vec<Vec<u8>>,
    /// The regions, in the import's order.
    pub regions: Vec<Region>,
    /// The other files whose state decided the regions, each with its identity then (`None`: no
    /// file there): a `.slean` a module was read from, the `.olean` path beside it, the search path's
    /// stores, and the archive of each content-addressed region (a region cache entry: its identity
    /// is not in the image's record).
    pub inputs: Vec<(Vec<u8>, Option<FileId>)>,
}

const MAGIC: &[u8] = b"slean import manifest v3";

/// The manifest file of the pre-key `prekey` in the image directory `dir`.
pub fn path(dir: &Path, prekey: &str) -> PathBuf {
    dir.join(format!("{prekey}.manifest"))
}

fn put(out: &mut Vec<u8>, b: &[u8]) {
    out.extend_from_slice(&(b.len() as u64).to_le_bytes());
    out.extend_from_slice(b);
}

fn u64_of(b: &mut &[u8]) -> Option<u64> {
    let (n, rest) = b.split_at_checked(8)?;
    *b = rest;
    Some(u64::from_le_bytes(n.try_into().ok()?))
}

fn u32_of(b: &mut &[u8]) -> Option<u32> {
    let (n, rest) = b.split_at_checked(4)?;
    *b = rest;
    Some(u32::from_le_bytes(n.try_into().ok()?))
}

fn bytes_of<'a>(b: &mut &'a [u8]) -> Option<&'a [u8]> {
    let n = usize::try_from(u64_of(b)?).ok()?;
    let (s, rest) = b.split_at_checked(n)?;
    *b = rest;
    Some(s)
}

/// The manifest's bytes, before its seal.
pub fn encode(m: &Manifest) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(MAGIC);
    put(&mut out, m.key.as_bytes());
    out.extend_from_slice(&(m.roots.len() as u64).to_le_bytes());
    for (r, i) in &m.roots {
        put(&mut out, r);
        out.extend_from_slice(&u64::from(*i).to_le_bytes());
    }
    // Each file as its prefix in common with the one before and the rest (a library's paths share most
    // of theirs), and each region's file by its index among them when it is one: Mathlib's manifest
    // was 16 MB with every path written out twice.
    out.extend_from_slice(&(m.files.len() as u64).to_le_bytes());
    let mut prev: &[u8] = &[];
    for f in &m.files {
        let common = prev
            .iter()
            .zip(f.iter())
            .take_while(|(a, b)| a == b)
            .count();
        out.extend_from_slice(&(common as u32).to_le_bytes());
        put(&mut out, &f[common..]);
        prev = f;
    }
    out.extend_from_slice(&(m.regions.len() as u64).to_le_bytes());
    for r in &m.regions {
        match r.file {
            Some(i) => out.extend_from_slice(&(i + 1).to_le_bytes()),
            None => {
                out.extend_from_slice(&0u32.to_le_bytes());
                put(&mut out, &r.path);
            }
        }
        for x in [r.base, r.size, r.data_off, r.data_size] {
            out.extend_from_slice(&x.to_le_bytes());
        }
    }
    out.extend_from_slice(&(m.inputs.len() as u64).to_le_bytes());
    for (p, id) in &m.inputs {
        put(&mut out, p);
        put_id(&mut out, id);
    }
    out
}

/// A file's identity, or none: a byte, then its seven fields.
fn put_id(out: &mut Vec<u8>, id: &Option<FileId>) {
    match id {
        None => out.push(0),
        Some(i) => {
            out.push(1);
            for x in [
                i.size,
                i.mtime as u64,
                i.mtime_ns,
                i.ctime as u64,
                i.ctime_ns,
                i.dev,
                i.ino,
            ] {
                out.extend_from_slice(&x.to_le_bytes());
            }
        }
    }
}

/// [`put_id`]'s identity back; `None` for anything else (the outer option).
fn id_of(b: &mut &[u8]) -> Option<Option<FileId>> {
    let (&present, rest) = b.split_first()?;
    *b = rest;
    match present {
        0 => Some(None),
        1 => {
            let mut w = [0u64; 7];
            for x in &mut w {
                *x = u64_of(b)?;
            }
            Some(Some(FileId {
                size: w[0],
                mtime: w[1] as i64,
                mtime_ns: w[2],
                ctime: w[3] as i64,
                ctime_ns: w[4],
                dev: w[5],
                ino: w[6],
            }))
        }
        _ => None,
    }
}

impl Manifest {
    /// The file of region `r`.
    pub fn region_path<'a>(&'a self, r: &'a Region) -> &'a [u8] {
        match r.file {
            Some(i) => self.files.get(i as usize).map_or(&[], Vec::as_slice),
            None => &r.path,
        }
    }
}

/// [`encode`]'s bytes back, `None` for anything else.
pub fn decode(b: &[u8]) -> Option<Manifest> {
    let mut b = b.strip_prefix(MAGIC)?;
    let key = String::from_utf8(bytes_of(&mut b)?.to_vec()).ok()?;
    // Counts bounded by what the bytes can hold, so that a corrupt count allocates nothing.
    let count = |b: &mut &[u8], each: usize| -> Option<usize> {
        let n = usize::try_from(u64_of(b)?).ok()?;
        (n <= b.len() / each).then_some(n)
    };
    let n = count(&mut b, 16)?;
    let mut roots = Vec::with_capacity(n);
    for _ in 0..n {
        let r = bytes_of(&mut b)?.to_vec();
        roots.push((r, u32::try_from(u64_of(&mut b)?).ok()?));
    }
    let n = count(&mut b, 12)?;
    let mut files: Vec<Vec<u8>> = Vec::with_capacity(n);
    for _ in 0..n {
        let common = u32_of(&mut b)? as usize;
        let rest = bytes_of(&mut b)?;
        let prev = files.last().map(Vec::as_slice).unwrap_or_default();
        let mut f = prev.get(..common)?.to_vec();
        f.extend_from_slice(rest);
        files.push(f);
    }
    let n = count(&mut b, 36)?;
    let mut regions = Vec::with_capacity(n);
    for _ in 0..n {
        let (file, path) = match u32_of(&mut b)? {
            0 => (None, bytes_of(&mut b)?.to_vec()),
            i => {
                files.get(i as usize - 1)?;
                (Some(i - 1), Vec::new())
            }
        };
        let (base, size) = (u64_of(&mut b)?, u64_of(&mut b)?);
        let (data_off, data_size) = (u64_of(&mut b)?, u64_of(&mut b)?);
        regions.push(Region {
            file,
            path,
            base,
            size,
            data_off,
            data_size,
        });
    }
    let n = count(&mut b, 9)?;
    let mut inputs = Vec::with_capacity(n);
    for _ in 0..n {
        let p = bytes_of(&mut b)?.to_vec();
        inputs.push((p, id_of(&mut b)?));
    }
    b.is_empty().then_some(Manifest {
        key,
        roots,
        files,
        regions,
        inputs,
    })
}

/// Writes `m` under `prekey`, sealed with `key`, through a file renamed into place (best effort:
/// without it, the next import walks).
pub fn write(dir: &Path, prekey: &str, m: &Manifest, key: &[u8; 32]) {
    use std::io::Write as _;
    let mut bytes = encode(m);
    crate::verify::seal(&mut bytes, key);
    let to = path(dir, prekey);
    let tmp = to.with_extension(format!("manifest.{}", std::process::id()));
    let written = std::fs::File::create(&tmp).and_then(|mut f| f.write_all(&bytes));
    if written.is_err() || std::fs::rename(&tmp, &to).is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
}

/// The image key the manifest under `prekey` names, unauthenticated (whether to write it again).
pub fn key_of(dir: &Path, prekey: &str) -> Option<String> {
    use std::io::Read as _;
    let mut head = vec![0u8; MAGIC.len() + 8 + 64];
    let mut f = std::fs::File::open(path(dir, prekey)).ok()?;
    let mut n = 0;
    while n < head.len() {
        match f.read(&mut head[n..]) {
            Ok(0) | Err(_) => break,
            Ok(k) => n += k,
        }
    }
    let mut b = head[..n].strip_prefix(MAGIC)?;
    String::from_utf8(bytes_of(&mut b)?.to_vec()).ok()
}

/// The manifest under `prekey`, authenticated with `key`; `None` when there is none, or it does
/// not authenticate or decode.
pub fn read(dir: &Path, prekey: &str, key: &[u8; 32]) -> Option<Manifest> {
    let bytes = std::fs::read(path(dir, prekey)).ok()?;
    decode(crate::verify::unseal(&bytes, key).ok()?)
}

// ----- spec 011 FR31: an extended import's manifest -----

/// spec 011 FR31: what a later run of an import extended from a base image needs to skip the walk:
/// the import's regions as an image's manifest records them (`m`, its key the base's), its own
/// key, each
/// region's root object's address, buffer offset and whether it is mapped (the `CompactedRegion`
/// the walk made), the identity of each of `m`'s files when the walk read it validated, the base's
/// number of modules, and the walk's shape of the import (`shape`, encoded by the importer: its
/// modules, their imports' flags and parts).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Extend {
    pub m: Manifest,
    /// The import's own key (its marker decides whether its walk saves its image).
    pub import_key: String,
    pub base_modules: u32,
    pub roots: Vec<(u64, u64, bool)>,
    pub ids: Vec<Option<FileId>>,
    pub shape: Vec<u8>,
}

const EXTEND_MAGIC: &[u8] = b"slean extend manifest v1";

/// The extended import's manifest file of the pre-key `prekey` in the image directory `dir`.
pub fn extend_path(dir: &Path, prekey: &str) -> PathBuf {
    dir.join(format!("{prekey}.extend"))
}

/// The extended import's manifest's bytes, before its seal.
pub fn encode_extend(e: &Extend) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(EXTEND_MAGIC);
    put(&mut out, &encode(&e.m));
    put(&mut out, e.import_key.as_bytes());
    out.extend_from_slice(&e.base_modules.to_le_bytes());
    out.extend_from_slice(&(e.roots.len() as u64).to_le_bytes());
    for &(root, offset, mapped) in &e.roots {
        out.extend_from_slice(&root.to_le_bytes());
        out.extend_from_slice(&offset.to_le_bytes());
        out.push(u8::from(mapped));
    }
    out.extend_from_slice(&(e.ids.len() as u64).to_le_bytes());
    for id in &e.ids {
        put_id(&mut out, id);
    }
    put(&mut out, &e.shape);
    out
}

/// [`encode_extend`]'s bytes back, `None` for anything else (one root per region, one identity per
/// file).
pub fn decode_extend(b: &[u8]) -> Option<Extend> {
    let mut b = b.strip_prefix(EXTEND_MAGIC)?;
    let m = decode(bytes_of(&mut b)?)?;
    let import_key = String::from_utf8(bytes_of(&mut b)?.to_vec()).ok()?;
    let base_modules = u32_of(&mut b)?;
    let count = |b: &mut &[u8], each: usize| -> Option<usize> {
        let n = usize::try_from(u64_of(b)?).ok()?;
        (n <= b.len() / each).then_some(n)
    };
    let n = count(&mut b, 17)?;
    let mut roots = Vec::with_capacity(n);
    for _ in 0..n {
        let (root, offset) = (u64_of(&mut b)?, u64_of(&mut b)?);
        let (&mapped, rest) = b.split_first()?;
        b = rest;
        roots.push((root, offset, mapped == 1));
    }
    let n = count(&mut b, 1)?;
    let mut ids = Vec::with_capacity(n);
    for _ in 0..n {
        ids.push(id_of(&mut b)?);
    }
    let shape = bytes_of(&mut b)?.to_vec();
    (b.is_empty() && roots.len() == m.regions.len() && ids.len() == m.files.len()).then_some(
        Extend {
            m,
            import_key,
            base_modules,
            roots,
            ids,
            shape,
        },
    )
}

/// Writes the extended import's manifest `e` under `prekey`, sealed with `key` (best effort:
/// without it, the next import walks).
pub fn write_extend(dir: &Path, prekey: &str, e: &Extend, key: &[u8; 32]) {
    use std::io::Write as _;
    let mut bytes = encode_extend(e);
    crate::verify::seal(&mut bytes, key);
    let to = extend_path(dir, prekey);
    let tmp = to.with_extension(format!("extend.{}", std::process::id()));
    let written = std::fs::File::create(&tmp).and_then(|mut f| f.write_all(&bytes));
    if written.is_err() || std::fs::rename(&tmp, &to).is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
}

/// The base image key the extended import's manifest under `prekey` names, unauthenticated (whether
/// it expired with its base).
pub fn extend_key_of(dir: &Path, prekey: &str) -> Option<String> {
    use std::io::Read as _;
    let mut head = vec![0u8; EXTEND_MAGIC.len() + 8 + MAGIC.len() + 8 + 64];
    let mut f = std::fs::File::open(extend_path(dir, prekey)).ok()?;
    let mut n = 0;
    while n < head.len() {
        match f.read(&mut head[n..]) {
            Ok(0) | Err(_) => break,
            Ok(k) => n += k,
        }
    }
    let mut b = head[..n].strip_prefix(EXTEND_MAGIC)?;
    u64_of(&mut b)?;
    let mut b = b.strip_prefix(MAGIC)?;
    String::from_utf8(bytes_of(&mut b)?.to_vec()).ok()
}

/// The extended import's manifest under `prekey`, authenticated with `key`; `None` when there is
/// none, or it does not authenticate or decode.
pub fn read_extend(dir: &Path, prekey: &str, key: &[u8; 32]) -> Option<Extend> {
    let bytes = std::fs::read(extend_path(dir, prekey)).ok()?;
    decode_extend(crate::verify::unseal(&bytes, key).ok()?)
}

/// The index of the search-path entry the root package `root` is found in, as
/// `SearchPath.findRootWithExt` finds it for `.olean` files: the first entry holding a directory
/// `root` or a file `root.olean`, or a store (slean-env's `findOLean` hook asks the store whether it
/// holds the root: any store is taken here, its contents among the manifest's inputs).
pub fn resolve_root(search: &[String], root: &[u8]) -> Option<u32> {
    let root = std::str::from_utf8(root).ok()?;
    search
        .iter()
        .position(|d| {
            let p = Path::new(d).join(root);
            p.is_dir()
                || p.with_extension("olean").exists()
                || Path::new(d).join(".store.slean").is_file()
        })
        .and_then(|i| u32::try_from(i).ok())
}

/// Whether every other file that decided `m`'s regions is as it was (its identity, or still none).
pub fn inputs_hold(m: &Manifest) -> bool {
    m.inputs.iter().all(|(p, id)| FileId::of_path(p) == *id)
}

/// Whether every root of `m` is still found where it was.
pub fn roots_hold(m: &Manifest, search: &[String]) -> bool {
    m.roots
        .iter()
        .all(|(r, i)| resolve_root(search, r) == Some(*i))
}

/// The identity of each file of `m`, `None` for one that cannot be read.
pub fn identities(m: &Manifest) -> Vec<Option<FileId>> {
    // Several threads: Mathlib's 55,627 `stat`s were 10% of a hit without the walk, most of it the
    // kernel's path walk, which scales across threads.
    let n = m.files.len();
    let threads = std::thread::available_parallelism()
        .map_or(1, |t| t.get())
        .min(8)
        .min(n.div_ceil(4096));
    if threads <= 1 {
        return m.files.iter().map(|p| FileId::of_path(p)).collect();
    }
    let chunk = n.div_ceil(threads);
    let mut out = vec![None; n];
    std::thread::scope(|s| {
        for (files, ids) in m.files.chunks(chunk).zip(out.chunks_mut(chunk)) {
            s.spawn(move || {
                for (f, id) in files.iter().zip(ids) {
                    *id = FileId::of_path(f);
                }
            });
        }
    });
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample() -> Manifest {
        Manifest {
            key: "0123456789abcdef0123456789abcdef".into(),
            roots: vec![(b"Mathlib".to_vec(), 2), (b"Init".to_vec(), 0)],
            files: vec![
                b"/lib/Init/Core.olean".to_vec(),
                b"/lib/Init/Prelude.olean".to_vec(),
                b"/bin/lean".to_vec(),
            ],
            regions: vec![
                Region {
                    file: Some(0),
                    path: Vec::new(),
                    base: 7 << 40,
                    size: 4096,
                    data_off: 104,
                    data_size: 3000,
                },
                // a region cache entry's: not among the files
                Region {
                    file: None,
                    path: b"/cache/regions/0a/m.olean".to_vec(),
                    base: 9 << 40,
                    size: 8192,
                    data_off: 104,
                    data_size: 8000,
                },
            ],
            inputs: vec![
                (b"/lib/.store.slean".to_vec(), None),
                (
                    b"/lib/A.slean".to_vec(),
                    Some(FileId {
                        size: 9,
                        mtime: -1,
                        mtime_ns: 2,
                        ctime: 3,
                        ctime_ns: 4,
                        dev: 5,
                        ino: 6,
                    }),
                ),
            ],
        }
    }

    /// spec 011 FR26: a manifest reads back as written, sealed under the image key; one written
    /// under another key, changed, cut or lengthened is refused.
    #[test]
    fn a_manifest_reads_back_only_as_written_under_the_key() {
        let dir = std::env::temp_dir().join(format!("slean-manifest-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let (key, other) = ([7u8; 32], [8u8; 32]);
        let m = sample();
        write(&dir, "pk", &m, &key);
        assert_eq!(read(&dir, "pk", &key), Some(m.clone()));
        assert_eq!(read(&dir, "pk", &other), None, "another key");
        assert_eq!(read(&dir, "absent", &key), None);
        let p = path(&dir, "pk");
        let bytes = std::fs::read(&p).unwrap();
        let mut changed = bytes.clone();
        changed[MAGIC.len() + 9] ^= 1;
        std::fs::write(&p, &changed).unwrap();
        assert_eq!(read(&dir, "pk", &key), None, "a changed byte");
        let enc = encode(&m);
        assert_eq!(decode(&enc[..enc.len() - 1]), None, "cut");
        let mut longer = enc.clone();
        longer.push(0);
        assert_eq!(decode(&longer), None, "lengthened");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 011 FR31: an extended import's manifest reads back as written, sealed under the image key;
    /// one under another key, cut, lengthened, or with a root or an identity missing is refused.
    #[test]
    fn an_extend_manifest_reads_back_only_as_written() {
        let dir = std::env::temp_dir().join(format!("slean-extend-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let key = [7u8; 32];
        let m = sample();
        let e = Extend {
            import_key: "fedcba9876543210fedcba9876543210".into(),
            base_modules: 1,
            roots: vec![((7 << 40) + 104, 104, true), ((9 << 40) + 104, 104, false)],
            ids: vec![None, m.inputs[1].1, None],
            shape: b"the importer's bytes".to_vec(),
            m,
        };
        write_extend(&dir, "pk", &e, &key);
        assert_eq!(read_extend(&dir, "pk", &key), Some(e.clone()));
        assert_eq!(read_extend(&dir, "pk", &[8u8; 32]), None, "another key");
        let enc = encode_extend(&e);
        assert_eq!(decode_extend(&enc[..enc.len() - 1]), None, "cut");
        let mut longer = enc.clone();
        longer.push(0);
        assert_eq!(decode_extend(&longer), None, "lengthened");
        let short = Extend {
            roots: e.roots[..1].to_vec(),
            ..e.clone()
        };
        assert_eq!(
            decode_extend(&encode_extend(&short)),
            None,
            "a root missing"
        );
        let short = Extend {
            ids: e.ids[..2].to_vec(),
            ..e
        };
        assert_eq!(
            decode_extend(&encode_extend(&short)),
            None,
            "an identity missing"
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 011 FR26: a region overlapping a mapping the process holds is found (the first), and none
    /// when the mappings leave every region's range free.
    #[test]
    fn a_region_overlapping_a_mapping_is_found_first() {
        let m = sample();
        let (b0, b1) = (7u64 << 40, 9u64 << 40);
        assert_eq!(first_collision(&m, &[]), None);
        assert_eq!(
            first_collision(&m, &[(b0 - 4096, b0)]),
            None,
            "ends at the base"
        );
        assert_eq!(
            first_collision(&m, &[(b0 + 4096, b0 + 8192)]),
            None,
            "starts at the end"
        );
        assert_eq!(
            first_collision(&m, &[(b0 + 100, b0 + 200), (b1, b1 + 1)]),
            Some((0, (b0 + 100, b0 + 200)))
        );
        assert_eq!(
            first_collision(&m, &[(b1 - 1, b1 + 1)]),
            Some((1, (b1 - 1, b1 + 1)))
        );
        assert!(mapped_ranges().is_none_or(|r| r.windows(2).all(|w| w[0].0 <= w[1].0)));
    }

    /// spec 011 FR26: a root package resolves to the first search-path entry holding its directory
    /// or its `.olean`; a manifest's roots hold until another entry before it gets one.
    #[test]
    fn a_root_resolves_to_the_first_entry_holding_it() {
        let base = std::env::temp_dir().join(format!("slean-roots-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let (a, b) = (base.join("a"), base.join("b"));
        std::fs::create_dir_all(b.join("Pkg")).unwrap();
        std::fs::create_dir_all(&a).unwrap();
        let search = vec![a.display().to_string(), b.display().to_string()];
        assert_eq!(resolve_root(&search, b"Pkg"), Some(1));
        assert_eq!(resolve_root(&search, b"Missing"), None);
        let m = Manifest {
            roots: vec![(b"Pkg".to_vec(), 1)],
            ..sample()
        };
        assert!(roots_hold(&m, &search));
        std::fs::write(a.join("Pkg.olean"), b"").unwrap();
        assert_eq!(resolve_root(&search, b"Pkg"), Some(0));
        assert!(!roots_hold(&m, &search), "shadowed by an earlier entry");
        std::fs::remove_dir_all(&base).unwrap();
    }
}

/// spec 011 FR26: the first region of `m` whose range overlaps a mapping the process already holds
/// (`ranges`: sorted, disjoint `[start, end)`), with that mapping: a region that cannot be mapped at
/// its base address (the walk reads it elsewhere, its pointers relocated), found before anything is
/// mapped.
pub fn first_collision(m: &Manifest, ranges: &[(u64, u64)]) -> Option<(usize, (u64, u64))> {
    m.regions.iter().enumerate().find_map(|(i, r)| {
        let end = r.base.checked_add(r.size)?;
        // the last mapping starting before the region's end
        let k = ranges.partition_point(|&(s, _)| s < end);
        let &(s, e) = ranges.get(k.checked_sub(1)?)?;
        (e > r.base).then_some((i, (s, e)))
    })
}

/// The address ranges this process maps, sorted (Linux's `/proc/self/maps`); `None` elsewhere.
pub fn mapped_ranges() -> Option<Vec<(u64, u64)>> {
    if !cfg!(target_os = "linux") {
        return None;
    }
    let maps = std::fs::read_to_string("/proc/self/maps").ok()?;
    let mut v: Vec<(u64, u64)> = maps
        .lines()
        .filter_map(|l| {
            let (range, _) = l.split_once(' ')?;
            let (s, e) = range.split_once('-')?;
            Some((
                u64::from_str_radix(s, 16).ok()?,
                u64::from_str_radix(e, 16).ok()?,
            ))
        })
        .collect();
    v.sort_unstable();
    Some(v)
}
