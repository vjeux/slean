//! spec 003 FR14 (the import images' gap), spec 011 FR11: an image file is data, never code. Its
//! object graph is validated when it is saved, before the file is sealed; a load uses only a file
//! whose seal verifies (every byte of it is one the saver validated) and whose closures point at the
//! code their names resolve to here:
//!
//! - **Integrity** ([`seal`], [`unseal`], [`open_sealed`]): the file ends with a keyed BLAKE3 MAC
//!   of everything before it (in 4 MiB parts), under a per-user key ([`load_key`]: slean-config's secret, made owner-only on the first save). A
//!   corrupted or truncated file, one written by someone without the key (a shared
//!   cache directory), or any byte changed after the save is refused.
//! - **Code** ([`append_code_names`], [`open_sealed`], [`check_closures`]): a closure's code
//!   pointer is never trusted from the file. The image lists its closures' functions by name; each
//!   name must be an exported Lean function (`l_…`), and is resolved through this process's own
//!   symbol table. Every closure in the image must point at one of those addresses, or the image is
//!   refused (and an image whose closures point anywhere else is not saved).
//! - **Structure** ([`validate`], at save): every object lies inside the data section with a known
//!   tag, a consistent size and reference count 0; every pointer is a scalar, a pointer to an earlier
//!   object of the image (the compactor writes children first, so the graph is acyclic), or a
//!   pointer into a dependency region; strings are NUL-terminated UTF-8 with their cached length;
//!   a big number's digits are its own; a thunk holds a value or a closure, a task its value.
//!
//! What stays trusted is what a dependency region (an `.olean`) holds: its own validation is
//! spec 003 FR14's `.olean` gap. A refused image falls back to Lean's own import.

#![forbid(unsafe_code)]

/// The trailer of the closures' function names: `name* [len:u32]* count:u32 "SLFUNC01"` (the names, then
/// their lengths, so that it parses from the end).
pub const CODE_MAGIC: &[u8; 8] = b"SLFUNC01";
/// The trailer of the MAC: `mac:[u8; 32] "SLMAC002"`, over every byte before it (`SLMAC001`: the
/// HMAC-SHA256 MAC before BLAKE3, refused).
pub const MAC_MAGIC: &[u8; 8] = b"SLMAC002";
const MAC_LEN: usize = 32;

/// The per-user key that authenticates images: slean-config's secret for
/// [`slean_base::IMAGE_KEY`] (spec 007 FR2). It lives apart from the images, so that write access
/// to an image directory is not enough to forge an image. `None` when there is none yet.
pub fn load_key() -> Option<[u8; 32]> {
    slean_base::existing_secret_key(slean_base::IMAGE_KEY)
}

/// The image key, made on first use (spec 007 FR2: owner-only, made whole).
pub fn create_key() -> Option<[u8; 32]> {
    slean_base::secret_key(slean_base::IMAGE_KEY).ok()
}

/// The threads [`mac`] and [`validate`] use: `SLEAN_TUNE=image-threads=<n>`, else up to 8.
fn threads() -> usize {
    slean_base::tune::<usize>("image-threads")
        .unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map_or(1, |n| n.get())
                .min(8)
        })
        .max(1)
}

/// The MAC parts' size: an import image is hashed on several threads, part by part.
const MAC_PART: usize = 4 << 20;

/// The MAC of `bytes` under `key`: the keyed BLAKE3 hash of each [`MAC_PART`]-sized part (its
/// index first), on up to 8 threads, then of the parts' count, the length and the parts' MACs.
fn mac(key: &[u8; 32], bytes: &[u8]) -> [u8; MAC_LEN] {
    let parts: Vec<&[u8]> = bytes.chunks(MAC_PART).collect();
    let threads = threads().min(parts.len().max(1));
    let mut digests = vec![[0u8; 32]; parts.len()];
    let per = parts.len().div_ceil(threads).max(1);
    std::thread::scope(|s| {
        for (t, out) in digests.chunks_mut(per).enumerate() {
            let parts = &parts;
            s.spawn(move || {
                for (j, d) in out.iter_mut().enumerate() {
                    let i = t * per + j;
                    *d = part_mac(key, i, parts[i]);
                }
            });
        }
    });
    final_mac(key, bytes.len(), &digests)
}

/// The MAC of the concatenation of `parts` under `key`: BLAKE3 in its keyed mode, a MAC (and PRF)
/// by design, with the SIMD backends of the processor (several bytes per instruction on a large
/// part).
fn keyed_mac(key: &[u8; 32], parts: &[&[u8]]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_keyed(key);
    for p in parts {
        h.update(p);
    }
    *h.finalize().as_bytes()
}

/// The MAC of part `i`.
fn part_mac(key: &[u8; 32], i: usize, part: &[u8]) -> [u8; 32] {
    keyed_mac(key, &[b"slean-image-part", &(i as u64).to_le_bytes(), part])
}

/// The MAC of a file of `len` bytes from its parts' MACs.
fn final_mac(key: &[u8; 32], len: usize, digests: &[[u8; 32]]) -> [u8; 32] {
    let mut msg = Vec::with_capacity(32 + 32 * digests.len());
    msg.extend_from_slice(b"slean-image-mac-v3");
    msg.extend_from_slice(&(digests.len() as u64).to_le_bytes());
    msg.extend_from_slice(&(len as u64).to_le_bytes());
    for d in digests {
        msg.extend_from_slice(d);
    }
    keyed_mac(key, &[&msg])
}

/// Equality of two MACs in time independent of where they differ.
fn same_mac(a: &[u8; 32], b: &[u8; 32]) -> bool {
    a.iter().zip(b).fold(0u8, |acc, (x, y)| acc | (x ^ y)) == 0
}

fn file_read_exact_at(
    file: &std::fs::File,
    mut buf: &mut [u8],
    mut offset: u64,
) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::FileExt;
        let _ = &mut offset;
        file.read_exact_at(buf, offset)
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::FileExt;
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

/// The MAC of the first `len` bytes of `file` under `key`, as [`mac`] computes it over them: each
/// thread reads its parts (`pread`) and hashes them, so the file is never copied whole.
fn mac_file(file: &std::fs::File, len: u64, key: &[u8; 32]) -> Result<[u8; MAC_LEN], String> {
    let len = usize::try_from(len).map_err(|_| "image too large")?;
    let nparts = len.div_ceil(MAC_PART);
    let threads = threads().min(nparts.max(1));
    let per = nparts.div_ceil(threads).max(1);
    let mut digests = vec![[0u8; 32]; nparts];
    let failed = std::sync::atomic::AtomicBool::new(false);
    std::thread::scope(|s| {
        for (t, out) in digests.chunks_mut(per).enumerate() {
            let failed = &failed;
            s.spawn(move || {
                let mut buf = vec![0u8; MAC_PART];
                for (j, d) in out.iter_mut().enumerate() {
                    let i = t * per + j;
                    let n = MAC_PART.min(len - i * MAC_PART);
                    if file_read_exact_at(file, &mut buf[..n], (i * MAC_PART) as u64).is_err() {
                        failed.store(true, std::sync::atomic::Ordering::Relaxed);
                        return;
                    }
                    *d = part_mac(key, i, &buf[..n]);
                }
            });
        }
    });
    if failed.into_inner() {
        return Err("image read failed".into());
    }
    Ok(final_mac(key, len, &digests))
}

/// The closure code table of the image file `file` (`len` bytes, authenticated by its marker): as
/// [`open_sealed`], without hashing the contents.
pub fn open_marked(file: &std::fs::File, len: u64) -> Result<(usize, Vec<String>), String> {
    code_table(file, len)
}

/// Authenticates the image file `file` (`len` bytes) under `key` and reads its closure code table:
/// the length of what precedes the table (the region and its relocation table), and the names.
/// Reads only the trailers whole; the rest is hashed part by part ([`mac_file`]).
pub fn open_sealed(
    file: &std::fs::File,
    len: u64,
    key: &[u8; 32],
) -> Result<(usize, Vec<String>), String> {
    let stored = mac_trailer(file, len)?;
    if !same_mac(&mac_file(file, len - (MAC_LEN + 8) as u64, key)?, &stored) {
        return Err(
            "MAC mismatch: the image was changed or written without this user's key".into(),
        );
    }
    code_table(file, len)
}

/// `n` bytes of `file` at `o`.
fn read_at(file: &std::fs::File, o: u64, n: usize) -> Result<Vec<u8>, String> {
    let mut b = vec![0u8; n];
    file_read_exact_at(file, &mut b, o).map_err(|_| "truncated image".to_string())?;
    Ok(b)
}

/// The MAC stored in the trailer of the image file `file` (`len` bytes).
fn mac_trailer(file: &std::fs::File, len: u64) -> Result<[u8; 32], String> {
    let trailer = (MAC_LEN + 8) as u64;
    if len < trailer + 12 {
        return Err("no MAC trailer".into());
    }
    let t = read_at(file, len - trailer, MAC_LEN + 8)?;
    if &t[MAC_LEN..] != MAC_MAGIC {
        return Err("no MAC trailer".into());
    }
    Ok(t[..MAC_LEN].try_into().unwrap())
}

/// The closure code table before the MAC trailer of the image file `file` (`len` bytes): the
/// length of what precedes it, and the names.
fn code_table(file: &std::fs::File, len: u64) -> Result<(usize, Vec<String>), String> {
    mac_trailer(file, len)?;
    let at = |o: u64, n: usize| read_at(file, o, n);
    // the code table, read back to front: magic, count, lengths, names
    let end = len - (MAC_LEN + 8) as u64;
    let h = at(end - 12, 12)?;
    if &h[4..] != CODE_MAGIC {
        return Err("no closure code table".into());
    }
    let count = u32::from_le_bytes(h[..4].try_into().unwrap()) as u64;
    let lens_at = (end - 12)
        .checked_sub(4 * count)
        .ok_or("truncated closure code table")?;
    let lens = at(lens_at, 4 * count as usize)?;
    let lens: Vec<usize> = lens
        .as_chunks::<4>()
        .0
        .iter()
        .map(|c| u32::from_le_bytes(*c) as usize)
        .collect();
    let total: u64 = lens.iter().map(|&l| l as u64).sum();
    let names_at = lens_at
        .checked_sub(total)
        .ok_or("truncated closure code table")?;
    let bytes = at(names_at, total as usize)?;
    let mut names = Vec::with_capacity(lens.len());
    let mut p = 0;
    for l in lens {
        let name = std::str::from_utf8(&bytes[p..p + l])
            .ok()
            .filter(|s| is_code_name(s))
            .ok_or("a closure code name that is not an exported Lean function")?;
        names.push(name.to_string());
        p += l;
    }
    Ok((
        usize::try_from(names_at).map_err(|_| "image too large")?,
        names,
    ))
}

/// Appends the MAC trailer of `bytes` under `key`.
pub fn seal(bytes: &mut Vec<u8>, key: &[u8; 32]) {
    let m = mac(key, bytes);
    bytes.extend_from_slice(&m);
    bytes.extend_from_slice(MAC_MAGIC);
}

/// The bytes before the MAC trailer when it authenticates them under `key`.
pub fn unseal<'a>(bytes: &'a [u8], key: &[u8; 32]) -> Result<&'a [u8], String> {
    let n = bytes.len();
    if n < MAC_LEN + 8 || &bytes[n - 8..] != MAC_MAGIC {
        return Err("no MAC trailer".into());
    }
    let body = &bytes[..n - 8 - MAC_LEN];
    let stored: &[u8] = &bytes[n - 8 - MAC_LEN..n - 8];
    if !same_mac(&mac(key, body), &<[u8; 32]>::try_from(stored).unwrap()) {
        return Err(
            "MAC mismatch: the image was changed or written without this user's key".into(),
        );
    }
    Ok(body)
}

/// A file's identity, as bytes: device, inode, size, and modification and change times (seconds and
/// nanoseconds). A write to the file changes its change time, which no user can set.
pub fn identity_bytes(meta: &std::fs::Metadata) -> [u8; 56] {
    let id = slean_olean_abi::archive::FileId::of_metadata(meta);
    let mut b = [0u8; 56];
    for (i, v) in [
        id.dev,
        id.ino,
        id.size,
        id.mtime as u64,
        id.mtime_ns,
        id.ctime as u64,
        id.ctime_ns,
    ]
    .into_iter()
    .enumerate()
    {
        b[8 * i..8 * i + 8].copy_from_slice(&v.to_le_bytes());
    }
    b
}

/// The verification marker of the image file `meta` describes: the MAC of its identity under the
/// key. An image whose marker file holds its marker was authenticated in full (its MAC) or written
/// by this user's saver while it had its current identity, and nothing but its owner can have
/// written it since ([`writable_only_by_owner`]) without changing its identity: a load need not
/// hash its contents again.
pub fn marker(key: &[u8; 32], meta: &std::fs::Metadata) -> [u8; 32] {
    keyed_mac(key, &[b"slean-image-ok-v2", &identity_bytes(meta)])
}

/// Whether `stored` (a marker file's bytes) is the marker of `meta` under `key`.
pub fn marker_matches(key: &[u8; 32], meta: &std::fs::Metadata, stored: &[u8]) -> bool {
    <&[u8; 32]>::try_from(stored).is_ok_and(|s| same_mac(&marker(key, meta), s))
}

/// An image file is used only when its owner is `euid` and neither its group nor others may write
/// it: the image is mapped copy-on-write, so a write after its authentication by anyone who may
/// write the file would show in the mapping (a file in a shared directory owned by someone else,
/// even a byte-for-byte copy of a valid image, is refused).
pub fn writable_only_by_owner(meta: &std::fs::Metadata, euid: u32) -> Result<(), String> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if meta.uid() != euid {
            return Err(format!(
                "the image is owned by uid {}, not this user",
                meta.uid()
            ));
        }
        if meta.mode() & 0o022 != 0 {
            return Err(format!(
                "others may write the image (mode {:o})",
                meta.mode() & 0o777
            ));
        }
    }
    #[cfg(not(unix))]
    let _ = (meta, euid);
    Ok(())
}

/// Whether `name` may be a closure's code: an exported Lean function's C name, `l_…`, or `lp_…`
/// for a declaration of a Lake package (a library's, ahead-of-time compiled), never a C library's.
pub fn is_code_name(name: &str) -> bool {
    let rest = name.strip_prefix("lp_").or_else(|| name.strip_prefix("l_"));
    rest.is_some_and(|r| !r.is_empty())
        && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

/// Appends the names of the image's closure functions.
pub fn append_code_names(bytes: &mut Vec<u8>, names: &[String]) {
    for n in names {
        bytes.extend_from_slice(n.as_bytes());
    }
    for n in names {
        bytes.extend_from_slice(&(n.len() as u32).to_le_bytes());
    }
    bytes.extend_from_slice(&(names.len() as u32).to_le_bytes());
    bytes.extend_from_slice(CODE_MAGIC);
}

/// The names trailer at the end of `bytes`: the bytes before it, and the names (each checked by
/// [`is_code_name`]).
pub fn split_code_names(bytes: &[u8]) -> Result<(&[u8], Vec<String>), String> {
    let n = bytes.len();
    if n < 12 || &bytes[n - 8..] != CODE_MAGIC {
        return Err("no closure code table".into());
    }
    let count = u32::from_le_bytes(bytes[n - 12..n - 8].try_into().unwrap()) as usize;
    let lens_start = count
        .checked_mul(4)
        .and_then(|l| (n - 12).checked_sub(l))
        .ok_or("truncated closure code table")?;
    let lens: Vec<usize> = bytes[lens_start..n - 12]
        .as_chunks::<4>()
        .0
        .iter()
        .map(|c| u32::from_le_bytes(*c) as usize)
        .collect();
    let total = lens
        .iter()
        .try_fold(0usize, |t, &l| t.checked_add(l))
        .ok_or("closure code table too large")?;
    let start = lens_start
        .checked_sub(total)
        .ok_or("truncated closure code table")?;
    let mut p = start;
    let mut names = Vec::with_capacity(count);
    for l in lens {
        let name = std::str::from_utf8(&bytes[p..p + l])
            .ok()
            .filter(|s| is_code_name(s))
            .ok_or("a closure code name that is not an exported Lean function")?;
        names.push(name.to_string());
        p += l;
    }
    Ok((&bytes[..start], names))
}

/// The defined functions named `l_…` that the ELF executable `exe` exports (its `.dynsym`), as
/// `(st_value, name)`, and whether the file is position-independent (`ET_DYN`: the values are
/// offsets from its load address).
pub fn exported_functions(exe: &std::path::Path) -> Result<(Vec<(u64, String)>, bool), String> {
    use std::io::{Read, Seek, SeekFrom};
    let mut f = std::fs::File::open(exe).map_err(|e| format!("{}: {e}", exe.display()))?;
    let mut read_at = |off: u64, len: usize| -> Result<Vec<u8>, String> {
        let mut b = vec![0u8; len];
        f.seek(SeekFrom::Start(off))
            .and_then(|_| f.read_exact(&mut b))
            .map_err(|e| format!("{}: {e}", exe.display()))?;
        Ok(b)
    };
    let eh = read_at(0, 64)?;
    if &eh[..4] != b"\x7fELF" || eh[4] != 2 || eh[5] != 1 {
        return Err("not a 64-bit little-endian ELF file".into());
    }
    let u16_at = |b: &[u8], o: usize| u16::from_le_bytes(b[o..o + 2].try_into().unwrap());
    let u32_at = |b: &[u8], o: usize| u32::from_le_bytes(b[o..o + 4].try_into().unwrap());
    let u64_at = |b: &[u8], o: usize| u64::from_le_bytes(b[o..o + 8].try_into().unwrap());
    let pie = u16_at(&eh, 16) == 3;
    let (shoff, shentsize, shnum) = (
        u64_at(&eh, 0x28),
        u16_at(&eh, 0x3a) as usize,
        u16_at(&eh, 0x3c) as usize,
    );
    if shentsize < 64 {
        return Err("bad section header size".into());
    }
    let sh = read_at(shoff, shentsize * shnum)?;
    let sec = |i: usize| &sh[i * shentsize..(i + 1) * shentsize];
    let dynsym = (0..shnum)
        .find(|&i| u32_at(sec(i), 4) == 11)
        .ok_or("no .dynsym")?;
    let s = sec(dynsym);
    let (sym_off, sym_size, link) = (
        u64_at(s, 24),
        u64_at(s, 32) as usize,
        u32_at(s, 40) as usize,
    );
    if link >= shnum {
        return Err("bad .dynsym link".into());
    }
    let strs = sec(link);
    let syms = read_at(sym_off, sym_size)?;
    let names = read_at(u64_at(strs, 24), u64_at(strs, 32) as usize)?;
    let mut out = Vec::new();
    for e in syms.as_chunks::<24>().0 {
        let (name, info, shndx, value) = (u32_at(e, 0) as usize, e[4], u16_at(e, 6), u64_at(e, 8));
        if info & 0xf != 2 || shndx == 0 || value == 0 {
            continue;
        }
        let Some(rest) = names.get(name..) else {
            continue;
        };
        let n = &rest[..rest.iter().position(|&c| c == 0).unwrap_or(rest.len())];
        if let Ok(n) = std::str::from_utf8(n)
            && is_code_name(n)
        {
            out.push((value, n.to_string()));
        }
    }
    Ok((out, pie))
}

/// A Mach-O image's exported Lean functions (see [`macho_exported_functions`]).
#[derive(Debug, Default, PartialEq, Eq)]
pub struct MachoExports {
    /// The defined functions named `l_…` that the image exports, by offset from its Mach-O header
    /// (`n_value - __TEXT.vmaddr`: dyld maps the header at the image's load address).
    pub functions: Vec<(u64, String)>,
    /// spec 011 FR34: the defined data symbols named `l_…` that the image exports in a section of
    /// its writable `__DATA` segment (object globals' slots, or scalar globals'), by offset from
    /// its header.
    pub data: Vec<(u64, String)>,
    /// The size of its `__TEXT` segment, which starts at the header: the image's code.
    pub text_size: u64,
}

/// The Lean functions the Mach-O file `path` exports: the external symbols of its `LC_SYMTAB`
/// defined in a section (`N_SECT | N_EXT`, without the C underscore), offsets from its header; of
/// a universal file, the slice for `cputype`. Reads the header, the load commands and the symbol
/// and string tables, not the whole file.
pub fn macho_exported_functions(
    path: &std::path::Path,
    cputype: u32,
) -> Result<MachoExports, String> {
    use std::io::{Read, Seek, SeekFrom};
    let mut f = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut read_at = |off: u64, len: usize| -> Result<Vec<u8>, String> {
        let mut b = vec![0u8; len];
        f.seek(SeekFrom::Start(off))
            .and_then(|_| f.read_exact(&mut b))
            .map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(b)
    };
    let le32 = |b: &[u8], o: usize| -> Result<u32, String> {
        b.get(o..o + 4)
            .map(|x| u32::from_le_bytes(x.try_into().unwrap()))
            .ok_or_else(|| "truncated Mach-O".to_string())
    };
    let le64 = |b: &[u8], o: usize| -> Result<u64, String> {
        b.get(o..o + 8)
            .map(|x| u64::from_le_bytes(x.try_into().unwrap()))
            .ok_or_else(|| "truncated Mach-O".to_string())
    };
    // A universal file: the offset of the slice for `cputype` (big-endian `fat_arch` entries).
    let magic = read_at(0, 8)?;
    let slice = if magic[..4] == [0xca, 0xfe, 0xba, 0xbe] {
        let n = u32::from_be_bytes(magic[4..8].try_into().unwrap()) as usize;
        let archs = read_at(8, n.checked_mul(20).ok_or("bad fat header")?)?;
        archs
            .chunks_exact(20)
            .find(|a| u32::from_be_bytes(a[..4].try_into().unwrap()) == cputype)
            .map(|a| u64::from(u32::from_be_bytes(a[8..12].try_into().unwrap())))
            .ok_or("no slice for this CPU")?
    } else {
        0
    };
    let h = read_at(slice, 32)?;
    if le32(&h, 0)? != 0xfeed_facf {
        return Err("not a 64-bit Mach-O file".into());
    }
    let (ncmds, sizeofcmds) = (le32(&h, 16)? as usize, le32(&h, 20)? as usize);
    let cmds = read_at(slice + 32, sizeofcmds)?;
    let (mut symtab, mut text) = (None, None);
    // the 1-based numbers (`n_sect`) of the sections of the `__DATA` segment, which number every
    // segment's sections in load-command order
    let (mut sections, mut data_sections) = (0usize, std::collections::HashSet::new());
    let mut at = 0usize;
    for _ in 0..ncmds {
        let (cmd, size) = (le32(&cmds, at)?, le32(&cmds, at + 4)? as usize);
        match cmd {
            // LC_SYMTAB: symoff, nsyms, stroff, strsize
            0x2 => {
                symtab = Some((
                    le32(&cmds, at + 8)?,
                    le32(&cmds, at + 12)?,
                    le32(&cmds, at + 16)?,
                    le32(&cmds, at + 20)?,
                ))
            }
            // LC_SEGMENT_64: segname, vmaddr, vmsize, ..., nsects (at 64)
            0x19 => {
                let name = cmds.get(at + 8..at + 24).ok_or("truncated Mach-O")?;
                if name.starts_with(b"__TEXT\0") {
                    text = Some((le64(&cmds, at + 24)?, le64(&cmds, at + 32)?));
                }
                let n = le32(&cmds, at + 64)? as usize;
                if name.starts_with(b"__DATA\0") {
                    data_sections.extend(sections + 1..=sections + n);
                }
                sections += n;
            }
            _ => {}
        }
        if size < 8 {
            return Err("bad load command size".into());
        }
        at += size;
    }
    let (symoff, nsyms, stroff, strsize) = symtab.ok_or("no LC_SYMTAB")?;
    let (text_addr, text_size) = text.ok_or("no __TEXT segment")?;
    let syms = read_at(
        slice + u64::from(symoff),
        (nsyms as usize).checked_mul(16).ok_or("bad symtab")?,
    )?;
    let strs = read_at(slice + u64::from(stroff), strsize as usize)?;
    let (mut functions, mut data) = (Vec::new(), Vec::new());
    for s in syms.chunks_exact(16) {
        let (strx, ty, sect, value) = (le32(s, 0)? as usize, s[4], s[5], le64(s, 8)?);
        // not a debugging entry, defined in a section, external
        if ty & 0xe0 != 0 || ty & 0x0e != 0x0e || ty & 0x01 == 0 || sect == 0 || value < text_addr {
            continue;
        }
        let Some(rest) = strs.get(strx..) else {
            continue;
        };
        let n = &rest[..rest.iter().position(|&c| c == 0).unwrap_or(rest.len())];
        if let Some(n) = n.strip_prefix(b"_")
            && let Ok(n) = std::str::from_utf8(n)
            && is_code_name(n)
        {
            let to = if data_sections.contains(&usize::from(sect)) {
                &mut data
            } else {
                &mut functions
            };
            to.push((value - text_addr, n.to_string()));
        }
    }
    Ok(MachoExports {
        functions,
        data,
        text_size,
    })
}

/// A word of `data` at byte offset `o`.
fn word(data: &[u8], o: usize) -> Result<u64, String> {
    data.get(o..o.checked_add(8).ok_or("offset overflow")?)
        .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
        .ok_or_else(|| format!("truncated object at {o:#x}"))
}

/// Object tags (lean.h).
mod tag {
    pub const MAX_CTOR: u8 = 243;
    pub const PROMISE: u8 = 244;
    pub const CLOSURE: u8 = 245;
    pub const ARRAY: u8 = 246;
    pub const SCALAR_ARRAY: u8 = 248;
    pub const STRING: u8 = 249;
    pub const MPZ: u8 = 250;
    pub const THUNK: u8 = 251;
    pub const TASK: u8 = 252;
    pub const REF: u8 = 253;
}

/// The size in bytes (before padding to 8) of the object at `o`, and its tag.
fn object_size(data: &[u8], o: usize) -> Result<(u8, usize), String> {
    let h = word(data, o)?;
    let (cs_sz, other, t) = ((h >> 32) as u16 as usize, (h >> 48) as u8, (h >> 56) as u8);
    let words = |n: u64, each: usize, fixed: usize| -> Result<usize, String> {
        usize::try_from(n)
            .ok()
            .and_then(|n| n.checked_mul(each))
            .and_then(|b| b.checked_add(fixed))
            .and_then(|b| b.checked_next_multiple_of(8))
            .ok_or_else(|| format!("object size overflow at {o:#x}"))
    };
    let sz = match t {
        0..=tag::MAX_CTOR => {
            if cs_sz < 8 + 8 * other as usize {
                return Err(format!("constructor at {o:#x} smaller than its fields"));
            }
            cs_sz
        }
        tag::PROMISE | tag::REF => 16,
        tag::CLOSURE => 24 + 8 * ((word(data, o + 16)? >> 16) & 0xffff) as usize,
        tag::ARRAY => words(word(data, o + 16)?, 8, 24)?,
        tag::SCALAR_ARRAY => {
            if !matches!(other, 1 | 2 | 4 | 8) {
                return Err(format!(
                    "scalar array at {o:#x} with elements of {other} bytes"
                ));
            }
            words(word(data, o + 16)?, other as usize, 24)?
        }
        tag::STRING => words(word(data, o + 16)?, 1, 32)?,
        tag::MPZ => 24 + 8 * ((word(data, o + 8)? >> 32) as u32 as i32).unsigned_abs() as usize,
        tag::THUNK | tag::TASK => 24,
        t => return Err(format!("object with tag {t} at {o:#x}")),
    };
    Ok((t, sz))
}

/// The distinct code addresses of the closures in compacted `data` (a data section), sorted.
pub fn closure_code(data: &[u8]) -> Result<Vec<u64>, String> {
    let mut out = Vec::new();
    let mut o = 8usize;
    while o < data.len() {
        let (t, sz) = object_size(data, o)?;
        if t == tag::CLOSURE {
            out.push(word(data, o + 8)?);
        }
        o = sz
            .checked_next_multiple_of(8)
            .and_then(|s| o.checked_add(s))
            .ok_or("object size overflow")?;
    }
    out.sort_unstable();
    out.dedup();
    Ok(out)
}

/// The dependency regions by 4 GiB granule of the address space: for each granule, the regions that
/// overlap it (`ranges[flat[first[g]..first[g + 1]]]`), so that a pointer finds its region in one
/// table read and a scan of the few regions sharing its granule.
struct DepIndex {
    ranges: Vec<(usize, usize)>,
    first: Vec<u32>,
    flat: Vec<u32>,
}

impl DepIndex {
    const SHIFT: u32 = 32;

    fn new(ranges: Vec<(usize, usize)>) -> DepIndex {
        let granules = ranges
            .iter()
            .map(|r| (r.1.saturating_sub(1) >> Self::SHIFT) + 1)
            .max()
            .unwrap_or(0);
        let mut count = vec![0u32; granules + 1];
        for r in ranges.iter().filter(|r| r.0 < r.1) {
            for c in &mut count[(r.0 >> Self::SHIFT)..=((r.1 - 1) >> Self::SHIFT)] {
                *c += 1;
            }
        }
        let mut first = vec![0u32; granules + 1];
        for g in 0..granules {
            first[g + 1] = first[g] + count[g];
        }
        let mut fill = first.clone();
        let mut flat = vec![0u32; first[granules] as usize];
        for (i, r) in ranges.iter().enumerate().filter(|(_, r)| r.0 < r.1) {
            for g in (r.0 >> Self::SHIFT)..=((r.1 - 1) >> Self::SHIFT) {
                flat[fill[g] as usize] = i as u32;
                fill[g] += 1;
            }
        }
        DepIndex {
            ranges,
            first,
            flat,
        }
    }

    #[inline]
    fn contains(&self, a: usize) -> bool {
        let g = a >> Self::SHIFT;
        if g + 1 >= self.first.len() {
            return false;
        }
        self.flat[self.first[g] as usize..self.first[g + 1] as usize]
            .iter()
            .any(|&i| {
                let r = self.ranges[i as usize];
                r.0 <= a && a < r.1
            })
    }
}

/// The pointer checks of [`validate`]: object starts so far, and the dependency regions.
struct Pointers {
    addr: usize,
    end: usize,
    starts: Vec<u64>,
    deps: DepIndex,
}

impl Pointers {
    fn is_start(&self, off: usize) -> bool {
        (self.starts[off / 512] >> ((off / 8) % 64)) & 1 == 1
    }

    /// Checks the pointer `v` held by the object at `cur`: the offset of the object it reaches when
    /// that is an (earlier) object of the image.
    #[inline]
    fn check(&self, v: u64, cur: usize) -> Result<Option<usize>, String> {
        self.check_fast(v, cur).map_err(|()| self.why(v, cur))
    }

    /// [`Pointers::check`] without the message: the hot path allocates nothing.
    #[inline(always)]
    fn check_fast(&self, v: u64, cur: usize) -> Result<Option<usize>, ()> {
        if v & 1 == 1 {
            return Ok(None);
        }
        let a = v as usize;
        if a.wrapping_sub(self.addr) < self.end - self.addr {
            let off = a - self.addr;
            return if a.is_multiple_of(8) && off >= 8 && off < cur && self.is_start(off) {
                Ok(Some(off))
            } else {
                Err(())
            };
        }
        if a.is_multiple_of(8) && a != 0 && self.deps.contains(a) {
            Ok(None)
        } else {
            Err(())
        }
    }

    /// Why [`Pointers::check_fast`] refused `v`.
    #[cold]
    fn why(&self, v: u64, cur: usize) -> String {
        let a = v as usize;
        if (self.addr..self.end).contains(&a) {
            format!(
                "pointer {a:#x} in the object at {cur:#x} is not an earlier object of the image"
            )
        } else if a == 0 {
            format!("null pointer in the object at {cur:#x}")
        } else if !a.is_multiple_of(8) {
            format!("misaligned pointer {a:#x} in the object at {cur:#x}")
        } else {
            format!(
                "pointer {a:#x} in the object at {cur:#x} is outside the image and its dependencies"
            )
        }
    }

    /// Checks the pointers of the object at `cur`, `n` words from byte `from` (in bounds: the
    /// layout pass checked the object fits).
    #[inline]
    fn check_words(&self, data: &[u8], from: usize, n: usize, cur: usize) -> Result<(), String> {
        let bytes = &data[from..from + 8 * n];
        for c in bytes.as_chunks::<8>().0 {
            let v = u64::from_le_bytes(*c);
            if self.check_fast(v, cur).is_err() {
                return Err(self.why(v, cur));
            }
        }
        Ok(())
    }
}

/// A set of code addresses: open addressing over a power-of-two table at most half full,
/// multiplicative hashing (addresses of distinct functions differ in their middle bits).
struct CodeSet {
    slots: Vec<u64>,
    shift: u32,
}

impl CodeSet {
    fn new(code: &[u64]) -> CodeSet {
        let bits = (code.len().max(1) * 2)
            .next_power_of_two()
            .trailing_zeros()
            .max(4);
        let mut s = CodeSet {
            slots: vec![0; 1 << bits],
            shift: 64 - bits,
        };
        for &c in code.iter().filter(|&&c| c != 0) {
            let mut i = s.slot(c);
            while s.slots[i] != 0 && s.slots[i] != c {
                i = (i + 1) & (s.slots.len() - 1);
            }
            s.slots[i] = c;
        }
        s
    }

    #[inline]
    fn slot(&self, c: u64) -> usize {
        (c.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> self.shift) as usize
    }

    #[inline]
    fn contains(&self, c: u64) -> bool {
        let mut i = self.slot(c);
        loop {
            match self.slots[i] {
                0 => return false,
                s if s == c => return c != 0,
                _ => i = (i + 1) & (self.slots.len() - 1),
            }
        }
    }
}

/// Checks the closures the region's closure table lists (`offsets`: the byte offsets in `data` of
/// their code words, as `u64`s): each is a closure's code word, pointing at one of `code` (sorted).
pub fn check_closures(data: &[u8], offsets: &[u8], code: &[u64]) -> Result<(), String> {
    let set = CodeSet::new(code);
    for c in offsets.as_chunks::<8>().0 {
        let off = usize::try_from(u64::from_le_bytes(*c)).map_err(|_| "closure offset overflow")?;
        if off < 16 || !off.is_multiple_of(8) || off + 8 > data.len() {
            return Err(format!(
                "closure table entry {off:#x} outside the data section"
            ));
        }
        if (word(data, off - 8)? >> 56) as u8 != tag::CLOSURE {
            return Err(format!(
                "closure table entry {off:#x} is not a closure's code"
            ));
        }
        let f = word(data, off)?;
        if !set.contains(f) {
            return Err(format!(
                "closure at {:#x} points at code {f:#x}, not a listed Lean function",
                off - 8
            ));
        }
    }
    Ok(())
}

/// Validates the data section `data` of an image mapped at address `addr` and its root `root` (the
/// reader's: a relocated read leaves the root slot as saved; `None`: the root slot), whose pointers
/// may reach the dependency regions `deps` (`(begin, size)` in memory) and whose closures may only
/// point at `code` (sorted addresses). The objects' layout is read first, then their contents on up
/// to 8 threads.
pub fn validate(
    data: &[u8],
    addr: usize,
    deps: &[(usize, usize)],
    code: &[u64],
    root: Option<u64>,
) -> Result<(), String> {
    let len = data.len();
    if len < 8 || !len.is_multiple_of(8) || !addr.is_multiple_of(8) {
        return Err("misaligned or empty data section".into());
    }
    if len / 8 > u32::MAX as usize {
        return Err("image too large".into());
    }
    // spec 011 FR16: a pointer into a dependency region inside the image's range would read as a
    // pointer into the image
    if let Some(&(b, size)) = deps
        .iter()
        .find(|&&(b, size)| addr < b.saturating_add(size) && b < addr + len)
    {
        return Err(format!(
            "the image's range [{addr:#x}, {:#x}) overlaps the dependency region [{b:#x}, {:#x})",
            addr + len,
            b + size
        ));
    }
    // The layout: every object's offset (in words), sized from its header and inside the data.
    let mut objects: Vec<u32> = Vec::new();
    let mut starts = vec![0u64; len / 512 + 1];
    let mut o = 8usize;
    while o < len {
        if word(data, o)? as u32 != 0 {
            return Err(format!("object at {o:#x} is not persistent"));
        }
        let (_, sz) = object_size(data, o)?;
        let next = sz
            .checked_next_multiple_of(8)
            .and_then(|s| o.checked_add(s))
            .filter(|&n| n <= len)
            .ok_or_else(|| format!("object at {o:#x} runs past the data section"))?;
        objects.push((o / 8) as u32);
        starts[o / 512] |= 1 << ((o / 8) % 64);
        o = next;
    }
    let p = Pointers {
        addr,
        end: addr.checked_add(len).ok_or("data section wraps")?,
        starts,
        deps: DepIndex::new(
            deps.iter()
                .map(|&(b, s)| (b, b.saturating_add(s)))
                .collect(),
        ),
    };
    let threads = if objects.len() < 1 << 16 {
        1
    } else {
        threads()
    };
    let per = objects.len().div_ceil(threads).max(1);
    let check_all = |chunk: &[u32]| -> Result<(), String> {
        let mut last_code = u64::MAX;
        chunk
            .iter()
            .try_for_each(|&w| p.object(data, w as usize * 8, code, &mut last_code))
    };
    if threads == 1 {
        check_all(&objects)?;
    } else {
        std::thread::scope(|s| {
            let handles: Vec<_> = objects
                .chunks(per)
                .map(|c| s.spawn(move || check_all(c)))
                .collect();
            handles.into_iter().try_for_each(|h| {
                h.join()
                    .unwrap_or_else(|_| Err("validation panicked".into()))
            })
        })?;
    }
    // the root: any object of the image, or a dependency's
    let root = match root {
        Some(r) => r,
        None => word(data, 0)?,
    };
    p.check(root, len)?;
    Ok(())
}

impl Pointers {
    /// Checks the contents of the object at `o` (its layout checked already): its pointers, a
    /// closure's code (`last_code`: the code last found in `code`), a string's text.
    fn object(
        &self,
        data: &[u8],
        o: usize,
        code: &[u64],
        last_code: &mut u64,
    ) -> Result<(), String> {
        let h = word(data, o)?;
        let t = (h >> 56) as u8;
        let tag_of = |off: usize| -> Result<u8, String> { Ok((word(data, off)? >> 56) as u8) };
        let field = |i: usize| word(data, o + 8 * i);
        match t {
            0..=tag::MAX_CTOR => {
                self.check_words(data, o + 8, (h >> 48) as u8 as usize, o)?;
            }
            tag::PROMISE => match self.check(field(1)?, o)? {
                Some(off) if tag_of(off)? == tag::TASK => {}
                _ => return Err(format!("promise at {o:#x} without a task of the image")),
            },
            tag::CLOSURE => {
                let f = field(1)?;
                if f != *last_code {
                    if code.binary_search(&f).is_err() {
                        return Err(format!(
                            "closure at {o:#x} points at code {f:#x}, not a listed Lean function"
                        ));
                    }
                    *last_code = f;
                }
                let w = field(2)?;
                let (arity, fixed) = (w & 0xffff, (w >> 16) & 0xffff);
                if arity == 0 || fixed >= arity {
                    return Err(format!(
                        "closure at {o:#x} with arity {arity} and {fixed} arguments"
                    ));
                }
                self.check_words(data, o + 24, fixed as usize, o)?;
            }
            tag::ARRAY => {
                let (n, cap) = (field(1)?, field(2)?);
                if n > cap {
                    return Err(format!("array at {o:#x} larger than its capacity"));
                }
                self.check_words(data, o + 24, n as usize, o)?;
            }
            tag::SCALAR_ARRAY => {
                if field(1)? > field(2)? {
                    return Err(format!("scalar array at {o:#x} larger than its capacity"));
                }
            }
            tag::STRING => {
                let (n, cap, chars) = (field(1)?, field(2)?, field(3)?);
                if n == 0 || n > cap {
                    return Err(format!("string at {o:#x} with size {n} and capacity {cap}"));
                }
                let bytes = &data[o + 32..o + 32 + n as usize];
                let (text, nul) = bytes.split_at(bytes.len() - 1);
                if nul != [0] {
                    return Err(format!("string at {o:#x} not NUL-terminated"));
                }
                let s = std::str::from_utf8(text)
                    .map_err(|_| format!("string at {o:#x} is not UTF-8"))?;
                let count = if s.is_ascii() {
                    s.len()
                } else {
                    s.chars().count()
                };
                if count as u64 != chars {
                    return Err(format!("string at {o:#x} with a wrong length"));
                }
            }
            tag::MPZ => {
                let digits = field(2)?;
                if digits != (self.addr + o + 24) as u64 || (field(1)? >> 32) as u32 == 0 {
                    return Err(format!("number at {o:#x} without its own digits"));
                }
            }
            tag::THUNK => {
                let (v, c) = (field(1)?, field(2)?);
                if v != 0 {
                    self.check(v, o)?;
                } else {
                    match self.check(c, o)? {
                        Some(off) if tag_of(off)? == tag::CLOSURE => {}
                        _ => {
                            return Err(format!(
                                "thunk at {o:#x} without a value or a closure of the image"
                            ));
                        }
                    }
                }
            }
            tag::TASK => {
                if field(2)? != 0 {
                    return Err(format!("task at {o:#x} is not finished"));
                }
                self.check(field(1)?, o)?;
            }
            tag::REF => {
                self.check(field(1)?, o)?;
            }
            t => return Err(format!("object with tag {t} at {o:#x}")),
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A 64-bit Mach-O dylib for arm64: a `__TEXT` segment at 0x1_0000_0000 and a symbol table
    /// with an exported Lean function, a local one, an undefined one, an exported C function and a
    /// debugging entry.
    fn macho_image() -> Vec<u8> {
        let syms: [(&str, u8, u8, u64); 5] = [
            ("_l_Foo_bar", 0x0f, 1, 0x1_0000_1230),
            ("_l_local", 0x0e, 1, 0x1_0000_1240),
            ("_l_undef", 0x01, 0, 0),
            ("_main", 0x0f, 1, 0x1_0000_1250),
            ("_l_stab", 0x24, 1, 0x1_0000_1260),
        ];
        let mut strs = vec![0u8];
        let mut strx = Vec::new();
        for (n, ..) in syms {
            strx.push(strs.len() as u32);
            strs.extend_from_slice(n.as_bytes());
            strs.push(0);
        }
        let (symoff, nsyms) = (32 + 72 + 24u32, syms.len() as u32);
        let stroff = symoff + 16 * nsyms;
        let mut b = Vec::new();
        for w in [0xfeed_facfu32, 0x0100_000c, 0, 6, 2, 72 + 24, 0, 0] {
            b.extend_from_slice(&w.to_le_bytes());
        }
        b.extend_from_slice(&0x19u32.to_le_bytes());
        b.extend_from_slice(&72u32.to_le_bytes());
        b.extend_from_slice(b"__TEXT\0\0\0\0\0\0\0\0\0\0");
        for w in [0x1_0000_0000u64, 0x4000, 0, 0x4000] {
            b.extend_from_slice(&w.to_le_bytes());
        }
        for w in [5u32, 5, 0, 0] {
            b.extend_from_slice(&w.to_le_bytes());
        }
        for w in [0x2u32, 24, symoff, nsyms, stroff, strs.len() as u32] {
            b.extend_from_slice(&w.to_le_bytes());
        }
        for (i, (_, ty, sect, value)) in syms.into_iter().enumerate() {
            b.extend_from_slice(&strx[i].to_le_bytes());
            b.extend_from_slice(&[ty, sect, 0, 0]);
            b.extend_from_slice(&value.to_le_bytes());
        }
        b.extend_from_slice(&strs);
        b
    }

    /// spec 003 FR14 (an import image names its closures' code; on macOS from the images' Mach-O
    /// symbol tables): a Mach-O file's exported Lean functions, as offsets from its header, and the
    /// size of its code; in a universal file, the slice for the CPU asked for.
    #[test]
    fn macho_exports_are_read_from_the_symbol_table() {
        let dir = std::env::temp_dir().join(format!("slean-macho-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let thin = dir.join("thin.dylib");
        std::fs::write(&thin, macho_image()).unwrap();
        let want = MachoExports {
            functions: vec![(0x1230, "l_Foo_bar".to_string())],
            data: Vec::new(),
            text_size: 0x4000,
        };
        assert_eq!(macho_exported_functions(&thin, 0x0100_000c).unwrap(), want);
        // A universal file: an x86_64 slice of garbage at 4096, the arm64 image at 8192.
        let mut fat = Vec::new();
        for w in [0xcafe_babeu32, 2] {
            fat.extend_from_slice(&w.to_be_bytes());
        }
        let image = macho_image();
        for (cpu, off) in [(0x0100_0007u32, 4096u32), (0x0100_000c, 8192)] {
            for w in [cpu, 0, off, image.len() as u32, 12] {
                fat.extend_from_slice(&w.to_be_bytes());
            }
        }
        fat.resize(4096, 0);
        fat.extend_from_slice(&[0xab; 4096]);
        fat.extend_from_slice(&image);
        let universal = dir.join("universal.dylib");
        std::fs::write(&universal, fat).unwrap();
        assert_eq!(
            macho_exported_functions(&universal, 0x0100_000c).unwrap(),
            want
        );
        assert!(macho_exported_functions(&universal, 0x0000_0012).is_err());
        assert!(macho_exported_functions(&universal, 0x0100_0007).is_err());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 011 FR34: a Mach-O image's exported Lean symbols in a section of its `__DATA` segment
    /// (sections number every segment's in load-command order: `__text` is 1, `__data` 2, `__bss`
    /// 3) are its data (object globals' slots), the others its functions; local ones are neither.
    #[test]
    fn macho_data_symbols_are_the_data_segment_s() {
        let syms: [(&str, u8, u8, u64); 4] = [
            ("_l_Foo_bar", 0x0f, 1, 0x1_0000_1230),
            ("_l_Foo_global", 0x0f, 2, 0x1_0000_4010),
            ("_l_Foo_flag", 0x0f, 3, 0x1_0000_4100),
            ("_l_local_global", 0x0e, 2, 0x1_0000_4020),
        ];
        let mut strs = vec![0u8];
        let mut strx = Vec::new();
        for (n, ..) in syms {
            strx.push(strs.len() as u32);
            strs.extend_from_slice(n.as_bytes());
            strs.push(0);
        }
        let section = |b: &mut Vec<u8>, sect: &[u8], seg: &[u8]| {
            for name in [sect, seg] {
                let mut n = [0u8; 16];
                n[..name.len()].copy_from_slice(name);
                b.extend_from_slice(&n);
            }
            b.extend_from_slice(&[0u8; 48]);
        };
        let segment = |b: &mut Vec<u8>, name: &[u8], vmaddr: u64, sects: &[&[u8]]| {
            b.extend_from_slice(&0x19u32.to_le_bytes());
            b.extend_from_slice(&(72 + 80 * sects.len() as u32).to_le_bytes());
            let mut n = [0u8; 16];
            n[..name.len()].copy_from_slice(name);
            b.extend_from_slice(&n);
            for w in [vmaddr, 0x4000, 0, 0x4000] {
                b.extend_from_slice(&w.to_le_bytes());
            }
            for w in [5u32, 5, sects.len() as u32, 0] {
                b.extend_from_slice(&w.to_le_bytes());
            }
            for s in sects {
                section(b, s, name);
            }
        };
        let sizeofcmds = (72 + 80) + (72 + 2 * 80) + 24u32;
        let (symoff, nsyms) = (32 + sizeofcmds, syms.len() as u32);
        let stroff = symoff + 16 * nsyms;
        let mut b = Vec::new();
        for w in [0xfeed_facfu32, 0x0100_000c, 0, 6, 3, sizeofcmds, 0, 0] {
            b.extend_from_slice(&w.to_le_bytes());
        }
        segment(&mut b, b"__TEXT", 0x1_0000_0000, &[b"__text"]);
        segment(&mut b, b"__DATA", 0x1_0000_4000, &[b"__data", b"__bss"]);
        for w in [0x2u32, 24, symoff, nsyms, stroff, strs.len() as u32] {
            b.extend_from_slice(&w.to_le_bytes());
        }
        for (i, (_, ty, sect, value)) in syms.into_iter().enumerate() {
            b.extend_from_slice(&strx[i].to_le_bytes());
            b.extend_from_slice(&[ty, sect, 0, 0]);
            b.extend_from_slice(&value.to_le_bytes());
        }
        b.extend_from_slice(&strs);
        let path = std::env::temp_dir().join(format!("slean-macho-data-{}", std::process::id()));
        std::fs::write(&path, b).unwrap();
        let e = macho_exported_functions(&path, 0x0100_000c).unwrap();
        std::fs::remove_file(&path).unwrap();
        assert_eq!(e.functions, [(0x1230, "l_Foo_bar".to_string())]);
        assert_eq!(
            e.data,
            [
                (0x4010, "l_Foo_global".to_string()),
                (0x4100, "l_Foo_flag".to_string())
            ]
        );
    }

    /// spec 011 FR16: an image whose range overlaps a dependency region is refused, by name: its
    /// pointers into the region could not be told from its own (an `import Mathlib` image refused
    /// before as holding "a pointer that is not an earlier object of the image").
    #[test]
    fn an_image_overlapping_a_dependency_region_is_refused() {
        let data = [0u8; 64];
        let addr = 0x1000_0000usize;
        let e = validate(&data, addr, &[(addr + 32, 4096)], &[], None).unwrap_err();
        assert!(e.contains("overlaps the dependency region"), "{e}");
        // adjacent regions do not overlap
        let e = validate(
            &data,
            addr,
            &[(addr + 64, 4096), (addr - 4096, 4096)],
            &[],
            None,
        );
        assert!(e.is_err_and(|e| !e.contains("overlaps")));
    }

    fn key() -> [u8; 32] {
        [7u8; 32]
    }

    /// spec 003 FR14: an image whose bytes changed after the save is refused.
    #[test]
    fn a_changed_byte_breaks_the_mac() {
        let mut b = b"region bytes".to_vec();
        seal(&mut b, &key());
        assert_eq!(unseal(&b, &key()).unwrap(), b"region bytes");
        let mut tampered = b.clone();
        tampered[3] ^= 1;
        assert!(unseal(&tampered, &key()).is_err());
        assert!(unseal(&b, &[8u8; 32]).is_err(), "another user's key");
        assert!(unseal(&b[..b.len() - 1], &key()).is_err(), "torn");
    }

    /// spec 003 FR14: the closure check's set holds exactly the resolved code addresses.
    #[test]
    fn code_sets_hold_exactly_their_addresses() {
        let code: Vec<u64> = (1..2000u64).map(|i| 0x5555_0000_0000 + i * 48).collect();
        let set = CodeSet::new(&code);
        assert!(code.iter().all(|&c| set.contains(c)));
        assert!(!(0..4000u64).any(|i| set.contains(0x5555_0000_0000 + i * 48 + 8)));
        assert!(!set.contains(0), "zero is never code");
        assert!(!CodeSet::new(&[]).contains(0x1234));
    }

    /// spec 003 FR14: only exported Lean functions can name a closure's code, a core one or a Lake
    /// package's (`lp_…`, an ahead-of-time compiled library's).
    #[test]
    fn code_names_are_lean_functions_only() {
        let names = vec![
            "l_Lean_Parser_andthenFn".to_string(),
            "l_f___boxed".to_string(),
            "lp_aotpkg_bump___boxed".to_string(),
        ];
        let mut b = b"rest".to_vec();
        append_code_names(&mut b, &names);
        let (rest, got) = split_code_names(&b).unwrap();
        assert_eq!((rest, got), (&b"rest"[..], names));
        for bad in [
            "system",
            "lean_apply_1",
            "l_",
            "lp_",
            "lpx_a",
            "l_a.b",
            "l_a b",
        ] {
            let mut b = b"rest".to_vec();
            append_code_names(&mut b, &[bad.to_string()]);
            assert!(split_code_names(&b).is_err(), "{bad}");
        }
    }

    /// A data section from words.
    fn data(words: &[u64]) -> Vec<u8> {
        words.iter().flat_map(|w| w.to_le_bytes()).collect()
    }

    fn header(tag: u8, other: u8, cs_sz: u16) -> u64 {
        (tag as u64) << 56 | (other as u64) << 48 | (cs_sz as u64) << 32
    }

    const ADDR: usize = 0x1000_0000;

    /// spec 003 FR14: an object whose size is near `usize::MAX` is refused (perf-sat's fuzzer: a
    /// string whose size word is 2^64 - 39). Its size rounded up to a whole word overflowed: a panic
    /// in debug builds, and in release a step of 0 that kept the walk on the same object, pushing it
    /// until the process ran out of memory.
    #[test]
    fn object_sizes_near_the_end_of_the_address_space_are_refused() {
        let size = u64::MAX - 38;
        let d = data(&[(ADDR + 8) as u64, header(tag::STRING, 0, 0), size, size, 0]);
        assert!(closure_code(&d).is_err());
        assert!(validate(&d, ADDR, &[], &[0xc0de], None).is_err());
    }

    /// spec 003 FR14: a well-formed graph passes (positive control for the negative tests).
    #[test]
    fn a_well_formed_graph_passes() {
        // [root] [ctor 0, 1 field: box(3)] [closure f/2, 1 arg -> ctor] ; root -> closure
        let d = data(&[
            (ADDR + 24) as u64,
            header(0, 1, 16),
            7,
            header(tag::CLOSURE, 0, 0),
            0xc0de,
            2 | 1 << 16,
            (ADDR + 8) as u64,
        ]);
        validate(&d, ADDR, &[], &[0xc0de], None).unwrap();
    }

    /// spec 003 FR14: a closure is refused unless it points at a listed function, with a
    /// consistent arity.
    #[test]
    fn closures_point_only_at_listed_code() {
        let clo = |f: u64, arity_fixed: u64| {
            data(&[
                (ADDR + 8) as u64,
                header(tag::CLOSURE, 0, 0),
                f,
                arity_fixed,
                1,
            ])
        };
        validate(&clo(0xc0de, 2 | 1 << 16), ADDR, &[], &[0xc0de], None).unwrap();
        assert!(validate(&clo(0xbad, 2 | 1 << 16), ADDR, &[], &[0xc0de], None).is_err());
        assert!(
            validate(&clo(0xc0de, 1 | 1 << 16), ADDR, &[], &[0xc0de], None).is_err(),
            "saturated"
        );
        assert!(
            validate(&clo(0xc0de, 0), ADDR, &[], &[0xc0de], None).is_err(),
            "arity 0"
        );
    }

    /// spec 003 FR14: pointers reach only earlier objects of the image or a dependency region.
    #[test]
    fn pointers_reach_only_objects() {
        let ctor_to = |p: u64| data(&[(ADDR + 8) as u64, header(0, 1, 16), p]);
        let dep = [(0x5000_0000usize, 0x100usize)];
        validate(&ctor_to(0x5000_0010), ADDR, &dep, &[], None).unwrap();
        assert!(
            validate(&ctor_to(0x5000_0100), ADDR, &dep, &[], None).is_err(),
            "past the dependency"
        );
        assert!(
            validate(&ctor_to(0x5000_0012), ADDR, &dep, &[], None).is_err(),
            "misaligned"
        );
        assert!(
            validate(&ctor_to(0xdead_0000), ADDR, &dep, &[], None).is_err(),
            "outside"
        );
        assert!(
            validate(&ctor_to(0), ADDR, &dep, &[], None).is_err(),
            "null"
        );
        assert!(
            validate(&ctor_to((ADDR + 8) as u64), ADDR, &dep, &[], None).is_err(),
            "itself: a cycle"
        );
        // into the middle of an object
        let d = data(&[
            (ADDR + 24) as u64,
            header(0, 1, 16),
            1,
            header(0, 1, 16),
            (ADDR + 16) as u64,
        ]);
        assert!(validate(&d, ADDR, &[], &[], None).is_err());
    }

    /// spec 003 FR14: objects have known tags, fit the data section and are persistent.
    #[test]
    fn objects_are_well_formed() {
        let one = |words: &[u64]| {
            let mut w = vec![(ADDR + 8) as u64];
            w.extend_from_slice(words);
            data(&w)
        };
        assert!(
            validate(&one(&[header(254, 0, 0), 0]), ADDR, &[], &[], None).is_err(),
            "external"
        );
        assert!(
            validate(&one(&[header(0, 2, 16), 1]), ADDR, &[], &[], None).is_err(),
            "too small"
        );
        assert!(
            validate(&one(&[header(0, 1, 16) | 1, 1]), ADDR, &[], &[], None).is_err(),
            "rc 1"
        );
        assert!(
            validate(&one(&[header(0, 1, 64), 1]), ADDR, &[], &[], None).is_err(),
            "runs past"
        );
        // a string: size 4 ("abc" + NUL), capacity 8, length 3
        let s = |size: u64, len: u64, payload: u64| {
            one(&[header(tag::STRING, 0, 0), size, 8, len, payload])
        };
        validate(
            &s(4, 3, u64::from_le_bytes(*b"abc\0\0\0\0\0")),
            ADDR,
            &[],
            &[],
            None,
        )
        .unwrap();
        assert!(
            validate(
                &s(4, 3, u64::from_le_bytes(*b"abcd\0\0\0\0")),
                ADDR,
                &[],
                &[],
                None
            )
            .is_err(),
            "no NUL"
        );
        assert!(
            validate(
                &s(4, 2, u64::from_le_bytes(*b"abc\0\0\0\0\0")),
                ADDR,
                &[],
                &[],
                None
            )
            .is_err(),
            "length"
        );
        assert!(
            validate(
                &s(4, 2, u64::from_le_bytes(*b"a\xff\xfe\0\0\0\0\0")),
                ADDR,
                &[],
                &[],
                None
            )
            .is_err(),
            "UTF-8"
        );
        assert!(
            validate(&s(9, 8, 0), ADDR, &[], &[], None).is_err(),
            "size past capacity"
        );
        // an unfinished task
        assert!(
            validate(
                &one(&[header(tag::TASK, 0, 0), 1, 0xfeed]),
                ADDR,
                &[],
                &[],
                None
            )
            .is_err()
        );
        // a number whose digits are elsewhere
        assert!(
            validate(
                &one(&[header(tag::MPZ, 0, 0), 1 << 32, 0x10, 5]),
                ADDR,
                &[],
                &[],
                None
            )
            .is_err()
        );
        validate(
            &one(&[header(tag::MPZ, 0, 0), 1 << 32, (ADDR + 8 + 24) as u64, 5]),
            ADDR,
            &[],
            &[],
            None,
        )
        .unwrap();
    }
}

/// spec 011 FR2: the GNU build ID of the ELF executable `exe` (its `NT_GNU_BUILD_ID` note, read
/// from its `PT_NOTE` segments), or `None` (another format, or no such note).
pub fn build_id(exe: &std::path::Path) -> Option<Vec<u8>> {
    use std::io::{Read, Seek, SeekFrom};
    let mut f = std::fs::File::open(exe).ok()?;
    let mut read_at = |off: u64, len: usize| -> Option<Vec<u8>> {
        let mut b = vec![0u8; len];
        f.seek(SeekFrom::Start(off)).ok()?;
        f.read_exact(&mut b).ok()?;
        Some(b)
    };
    let eh = read_at(0, 64)?;
    if &eh[..4] != b"\x7fELF" || eh[4] != 2 || eh[5] != 1 {
        return None;
    }
    let u16_at = |b: &[u8], o: usize| u16::from_le_bytes(b[o..o + 2].try_into().unwrap());
    let u32_at = |b: &[u8], o: usize| u32::from_le_bytes(b[o..o + 4].try_into().unwrap());
    let u64_at = |b: &[u8], o: usize| u64::from_le_bytes(b[o..o + 8].try_into().unwrap());
    let (phoff, phentsize, phnum) = (
        u64_at(&eh, 0x20),
        u16_at(&eh, 0x36) as usize,
        u16_at(&eh, 0x38) as usize,
    );
    if phentsize < 56 || phnum > 4096 {
        return None;
    }
    let ph = read_at(phoff, phentsize * phnum)?;
    for i in 0..phnum {
        let p = &ph[i * phentsize..(i + 1) * phentsize];
        // PT_NOTE
        if u32_at(p, 0) != 4 {
            continue;
        }
        let (off, size) = (u64_at(p, 0x08), u64_at(p, 0x20));
        if size > 1 << 20 {
            continue;
        }
        let notes = read_at(off, size as usize)?;
        let mut at = 0usize;
        while at + 12 <= notes.len() {
            let (namesz, descsz, kind) = (
                u32_at(&notes, at) as usize,
                u32_at(&notes, at + 4) as usize,
                u32_at(&notes, at + 8),
            );
            let name_at = at + 12;
            let desc_at = name_at + namesz.next_multiple_of(4);
            let end = desc_at + descsz.next_multiple_of(4);
            if end > notes.len() {
                break;
            }
            // NT_GNU_BUILD_ID, owner "GNU"
            if kind == 3 && &notes[name_at..name_at + namesz] == b"GNU\0" && descsz > 0 {
                return Some(notes[desc_at..desc_at + descsz].to_vec());
            }
            at = end;
        }
    }
    None
}

#[cfg(test)]
mod build_id_tests {
    /// spec 011 FR2: an image key names the binary by its build ID, which a copy of the binary
    /// keeps (a copy has another file identity) and a file without an ELF build ID note lacks.
    #[test]
    fn the_build_id_names_the_binary_by_its_contents() {
        let exe = std::env::current_exe().unwrap();
        let id = super::build_id(&exe).expect("the test binary has a build ID");
        assert!(id.len() >= 8, "{id:?}");
        let dir = std::env::temp_dir().join(format!("slean-build-id-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let copy = dir.join("copy");
        std::fs::copy(&exe, &copy).unwrap();
        assert_eq!(super::build_id(&copy), Some(id));
        let other = dir.join("other");
        std::fs::write(&other, b"#!/bin/sh\n").unwrap();
        assert_eq!(super::build_id(&other), None);
        let _ = std::fs::remove_dir_all(&dir);
    }
}
