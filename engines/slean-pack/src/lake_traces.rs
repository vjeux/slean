//! spec 017 DEC-10, FR60: Lake's records of the modules a pack holds (each module's build trace,
//! `.trace`, and its artifacts' hashes, `.hash`) kept in the pack's `LakeTraces` section instead of
//! files of their own: a Mathlib install leaves 72,936 fewer files. The section is outside the
//! pack's content id, and always its last: a module pack ends with it empty (its slot, which
//! [`crate::adapter::module_pack`] reserves), filled in place ([`fill_pack`]) when Lake writes the
//! module's records; a CDN install fills a package pack's with the records of every package it
//! holds (spec 035 FR21).
//!
//! slean-lake reads and writes a record ([`get`], [`put`], [`clear`]) through the pack holding its
//! module: the module's own `.slean` when it was built here, else its package's CDN pack. A
//! module whose own `.slean` has no slot (written before it) and a module of no pack (`.olean`
//! files: `SLEAN_PACK=0`, DEC-10 item 5) keep Lake's files.
//!
//! The section's bytes: [`MAGIC`], the number of records, then each record (its key, its
//! modification time and its bytes) in key order, then the first 8 bytes of the digest of everything before it: they tell
//! a record that was torn from a whole one, and let nobody in. Behind that a module's own pack may have what slean's Lake writes down for itself
//! ([`crate::grown`]). **Both together have one id, in the pack's directory, and that's what a reader goes by** ([`read_whole`]): the system can end a write
//! between two pages when the process is stopped, and then the new records stand before the old rest, with their own digest right.
//! A key is the record's path relative to its package's build directory
//! (`lib/lean/A/B.trace`, `ir/A/B.c.hash`), behind its package's name and a `/` in a package pack.
//! Bytes that do not decode (cut short by a crash, another version's) hold no record: their
//! modules are built again.

use crate::format::{Codec, SectionKind};
use crate::format::{DIR_ENTRY_LEN, HEADER_LEN, MAGIC as PACK_MAGIC, REVISION, SECTION_ALIGN};
use crate::grown::{Grown, Kept};
use crate::held::{Now, Own, own_by};
use slean_base::file::{FileId, time_of};
use slean_base::part::Part;
use slean_base::shares::Shares;
use slean_base::sync::{Arc, RwLock};
use slean_olean::file::{Version, read_whole_at};
use std::collections::BTreeMap;
use std::io::{Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

/// The section's first bytes (its layout's version in the last).
pub const MAGIC: [u8; 8] = *b"SLNTRCS1";

/// One record: its bytes and modification time (seconds and nanoseconds since the epoch).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    pub data: Vec<u8>,
    pub mtime: (i64, u32),
}

/// Records by key.
pub type Records = BTreeMap<String, Record>;

/// Whether a file of a build directory is one of Lake's records (a trace, a hash).
pub fn is_record_path(rel: &str) -> bool {
    rel.ends_with(".trace") || rel.ends_with(".hash")
}

/// Whether the record at `rel` is of what a module's own pack holds, and so is in that pack: the trace of the module's build,
/// and the hashes of its `.olean` files and of its `.ilean`. What else Lake makes of a module are files, its C, its objects and
/// the code that `leanir` makes, and so are their records, beside them.
///
/// (Until Dec 23, 2026 the pack had these too. A pack is replaced as a whole: one that came back out of Lake's artifact cache
/// said of the object on the disk what had been true of another one, and a program kept the code of an edit that had been
/// taken back; or it said nothing of it, and each `lake build` compiled every object again.)
fn is_own(rel: &str) -> bool {
    match rel.strip_suffix(".hash").map(Part::split) {
        Some(Some((_, part))) => Part::DATA.contains(&part) || part == Part::Ilean,
        Some(None) => false,
        None => rel.starts_with("lib/lean/") && Part::Trace.is(rel.as_ref()),
    }
}

/// The section bytes holding `records`.
pub fn encode(records: &Records) -> Vec<u8> {
    let size: usize = records
        .iter()
        .map(|(k, r)| 4 + k.len() + 12 + 4 + r.data.len())
        .sum();
    let mut out = Vec::with_capacity(8 + 8 + size + 8);
    out.extend_from_slice(&MAGIC);
    out.extend_from_slice(&(records.len() as u64).to_le_bytes());
    for (k, r) in records {
        out.extend_from_slice(&(k.len() as u32).to_le_bytes());
        out.extend_from_slice(k.as_bytes());
        out.extend_from_slice(&r.mtime.0.to_le_bytes());
        out.extend_from_slice(&r.mtime.1.to_le_bytes());
        out.extend_from_slice(&(r.data.len() as u32).to_le_bytes());
        out.extend_from_slice(&r.data);
    }
    let sum = slean_base::hash::digest(&out);
    out.extend_from_slice(&sum[..8]);
    out
}

/// The records section bytes hold (none for an empty section); `None` when they do not decode, or aren't what their own digest stands for. (Of a pack's section its id in the
/// directory is asked: [`read_whole`].)
pub fn decode(b: &[u8]) -> Option<Records> {
    let (records, behind) = parse(b)?;
    let its = &b[..b.len() - behind.len()];
    let is_whole = || {
        let (body, sum) = its.split_last_chunk::<8>()?;
        Some(slean_base::hash::digest(body)[..8] == *sum)
    };
    (its.is_empty() || is_whole()?).then_some(records)
}

/// The records in the section bytes `b`, and what stands behind them: what slean's own `lake build` writes down of a module ([`crate::grown::Kept`]). (Nobody has asked yet
/// whether they're whole.)
fn parse(b: &[u8]) -> Option<(Records, &[u8])> {
    if b.is_empty() {
        return Some((Records::new(), b));
    }
    if b.get(..8)? != MAGIC {
        return None;
    }
    let mut at: usize = 8;
    let mut take = |n: usize| -> Option<&[u8]> {
        let s = b.get(at..at.checked_add(n)?)?;
        at += n;
        Some(s)
    };
    let u32_of = |s: &[u8]| u32::from_le_bytes(s.try_into().expect("4 bytes")) as usize;
    let count = u64::from_le_bytes(take(8)?.try_into().ok()?);
    let mut records = Records::new();
    for _ in 0..count {
        let klen = u32_of(take(4)?);
        let key = std::str::from_utf8(take(klen)?).ok()?.to_string();
        let sec = i64::from_le_bytes(take(8)?.try_into().ok()?);
        let nsec = u32::from_le_bytes(take(4)?.try_into().ok()?);
        let dlen = u32_of(take(4)?);
        let data = take(dlen)?.to_vec();
        records.insert(
            key,
            Record {
                data,
                mtime: (sec, nsec),
            },
        );
    }
    // (the digest of all that comes before it)
    take(8)?;
    Some((records, &b[at..]))
}

/// The empty `LakeTraces` section a module pack ends with: its slot.
pub fn slot_section() -> crate::write::Section {
    crate::write::Section {
        kind: SectionKind::LakeTraces,
        level: 0,
        rows: 0,
        bytes: Vec::new(),
    }
}

/// spec 017 DEC-10: the optional sections a pack ends with, in this order, outside its content
/// id: each written where the sections before it end.
pub const TRAILING: [SectionKind; 3] = [
    SectionKind::Ilean,
    SectionKind::CText,
    SectionKind::LakeTraces,
];

/// The [`TRAILING`] sections filled in place ([`fill_slot`]), which a pack written to be filled has,
/// empty ones included. A module's C is written with its pack: a pack without it has no section for
/// it, and gets none behind the records it may already hold.
pub const SLOTS: [SectionKind; 2] = [SectionKind::Ilean, SectionKind::LakeTraces];

/// The raw pack `raw` written to `dst` with an empty section of each [`SLOTS`] kind it lacks
/// (its slots), last: its directory longer by as many entries, which moves every section by the
/// same multiple of [`SECTION_ALIGN`], their bytes and the content id unchanged (DEC-10 item 4): what
/// a decode with slots gives.
#[cfg(test)]
pub(crate) fn write_with_slots(raw: &[u8], dst: &Path) -> Result<(), String> {
    let err = |e: &dyn std::fmt::Display| format!("{}: {e}", dst.display());
    let align = |n: usize| n.div_ceil(SECTION_ALIGN) * SECTION_ALIGN;
    if raw.len() < HEADER_LEN || raw[..8] != PACK_MAGIC || u32_at(raw, 80) != 0 {
        return Err(err(&"not a raw pack"));
    }
    let n = u32_at(raw, 84) as usize;
    let dir_end = HEADER_LEN + n * DIR_ENTRY_LEN;
    let entries = raw
        .get(HEADER_LEN..dir_end)
        .ok_or_else(|| err(&"cut short"))?;
    let kind_of = |e: &[u8]| u16::from_le_bytes([e[0], e[1]]);
    let missing: Vec<SectionKind> = SLOTS
        .iter()
        .copied()
        .filter(|k| {
            !entries
                .chunks(DIR_ENTRY_LEN)
                .any(|e| kind_of(e) == *k as u16)
        })
        .collect();
    if missing.is_empty() {
        return std::fs::write(dst, raw).map_err(|e| err(&e));
    }
    let added = missing.len() * DIR_ENTRY_LEN;
    let data_start = align(dir_end);
    let shift = (align(dir_end + added) - data_start) as u64;
    let mut head = Vec::with_capacity(align(dir_end + added));
    head.extend_from_slice(&raw[..HEADER_LEN]);
    head[84..88].copy_from_slice(&((n + missing.len()) as u32).to_le_bytes());
    for e in entries.chunks(DIR_ENTRY_LEN) {
        let mut e = e.to_vec();
        let offset = u64_at(&e, 24) + shift;
        e[24..32].copy_from_slice(&offset.to_le_bytes());
        head.extend_from_slice(&e);
    }
    let end = align(raw.len()) as u64 + shift;
    for k in &missing {
        head.extend_from_slice(&entry(*k, 0, end, &[]));
    }
    head.resize(align(head.len()), 0);
    let mut f = std::fs::File::create(dst).map_err(|e| err(&e))?;
    f.write_all(&head)
        .and_then(|()| f.write_all(&raw[data_start.min(raw.len())..]))
        .and_then(|()| f.set_len(end))
        .map_err(|e| err(&e))
}

/// A directory entry as `write::head` lays it out (kind, level, codec, rows, raw and stored
/// lengths, offset, id) for a raw section of `bytes` at `offset`.
fn entry(kind: SectionKind, rows: u64, offset: u64, bytes: &[u8]) -> [u8; DIR_ENTRY_LEN] {
    let mut e = [0u8; DIR_ENTRY_LEN];
    e[0..2].copy_from_slice(&(kind as u16).to_le_bytes());
    e[3] = Codec::Raw as u8;
    e[8..16].copy_from_slice(&rows.to_le_bytes());
    e[16..24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
    e[24..32].copy_from_slice(&offset.to_le_bytes());
    e[32..40].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
    e[40..56].copy_from_slice(&crate::write::section_id(bytes));
    e
}

/// A raw pack's directory entry of a [`TRAILING`] kind: where it is, the section's place and its id, where
/// the sections before it end (the others, and the trailing ones before it), and the entries of
/// the trailing ones after it.
struct Slot {
    entry_at: u64,
    offset: u64,
    stored: u64,
    id: [u8; 16],
    before_end: u64,
    later: Vec<(u64, SectionKind)>,
}

fn u32_at(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(b[at..at + 4].try_into().expect("4 bytes"))
}

fn u64_at(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().expect("8 bytes"))
}

/// The slot of `kind` in the raw pack `f` (`None`: not a raw pack, no such section, one not where
/// the sections before it end, a directory past the file's end or a section longer than the file;
/// an empty trailing section may lie past its end, where [`fill_slot`] places the next one).
fn slot(f: &std::fs::File, kind: SectionKind) -> Option<Slot> {
    let len = f.metadata().ok()?.len();
    slot_of(len, |to, at| read_whole_at(f, to, at), kind)
}

/// [`slot`] of a file of `len` bytes, which `read` reads from a place on.
fn slot_of(
    len: u64,
    read: impl Fn(&mut [u8], u64) -> std::io::Result<()>,
    kind: SectionKind,
) -> Option<Slot> {
    let me = TRAILING.iter().position(|k| *k == kind)?;
    let mut head = [0u8; HEADER_LEN];
    read(&mut head, 0).ok()?;
    if head[..8] != PACK_MAGIC
        || u32_at(&head, 8) != REVISION
        || !crate::raw::is_ours(&head)
        || head[13] != Codec::Raw as u8
        || u32_at(&head, 80) != 0
        // (which module's would it be?)
        || (kind == SectionKind::CText && crate::raw::is_package(&head))
    {
        return None;
    }
    let n = u32_at(&head, 84) as usize;
    let dir_len = n.checked_mul(DIR_ENTRY_LEN)?;
    if HEADER_LEN.checked_add(dir_len)? as u64 > len {
        return None;
    }
    let mut dir = vec![0u8; dir_len];
    read(&mut dir, HEADER_LEN as u64).ok()?;
    let mut found = None;
    let mut later = Vec::new();
    let mut before_end = 0u64;
    for i in 0..n {
        let e = &dir[i * DIR_ENTRY_LEN..(i + 1) * DIR_ENTRY_LEN];
        let (offset, stored) = (u64_at(e, 24), u64_at(e, 32));
        let end = offset.checked_add(stored)?;
        if stored > len {
            return None;
        }
        let at = (HEADER_LEN + i * DIR_ENTRY_LEN) as u64;
        let k = u16::from_le_bytes([e[0], e[1]]);
        match TRAILING.iter().position(|t| *t as u16 == k) {
            Some(j) if j == me => {
                let id: [u8; 16] = e[40..56].try_into().expect("16 bytes");
                found = Some((at, offset, stored, id));
            }
            Some(j) if j > me => later.push((at, TRAILING[j])),
            _ => before_end = before_end.max(end),
        }
    }
    let (entry_at, offset, stored, id) = found?;
    let before_end = before_end
        .div_ceil(SECTION_ALIGN as u64)
        .checked_mul(SECTION_ALIGN as u64)?;
    (offset >= before_end).then_some(Slot {
        entry_at,
        offset,
        stored,
        id,
        before_end,
        later,
    })
}

/// Where the module's sections end in the raw pack `bytes`, and where the entry of its `LakeTraces` slot stands in the
/// directory: none in what isn't a raw pack with such a slot (spec 017 FR60). Lake's own build trace in that slot (whose `cmd_log`
/// holds a `LEAN_PATH` naming the workspace), and any stale tail past it, are behind that end.
fn payload_of(bytes: &[u8]) -> Option<(usize, usize)> {
    if bytes.len() < HEADER_LEN
        || bytes[..8] != PACK_MAGIC
        || u32_at(bytes, 8) != REVISION
        || bytes[13] != Codec::Raw as u8
        || u32_at(bytes, 80) != 0
    {
        return None;
    }
    let sections = u32_at(bytes, 84) as usize;
    let dir_end = HEADER_LEN.checked_add(sections.checked_mul(DIR_ENTRY_LEN)?)?;
    let dir = bytes.get(HEADER_LEN..dir_end)?;
    let mut slot = None;
    let mut before_end = dir_end as u64;
    for (i, e) in dir.chunks_exact(DIR_ENTRY_LEN).enumerate() {
        let (offset, stored) = (u64_at(e, 24), u64_at(e, 32));
        match u16::from_le_bytes([e[0], e[1]]) == SectionKind::LakeTraces as u16 {
            true => slot = Some((HEADER_LEN + i * DIR_ENTRY_LEN, offset)),
            false => before_end = before_end.max(offset.saturating_add(stored)),
        }
    }
    let (entry, traces_offset) = slot?;
    let aligned = before_end
        .div_ceil(SECTION_ALIGN as u64)
        .saturating_mul(SECTION_ALIGN as u64);
    let end = usize::try_from(aligned).map_or(bytes.len(), |end| end.min(bytes.len()));
    (traces_offset >= aligned).then_some((end, entry))
}

/// `bytes` without what Lake keeps in a module's raw pack, its times above all: the pack up to its
/// [`SectionKind::LakeTraces`] slot, the slot's entry in the directory zeroed. Two builds of one module
/// have the same (spec 040 FR9), and so has one whose slot nobody has filled yet.
pub fn without_lake_records(mut bytes: Vec<u8>) -> Vec<u8> {
    if let Some((end, entry)) = payload_of(&bytes) {
        bytes.truncate(end);
        bytes[entry..entry + DIR_ENTRY_LEN].fill(0);
    }
    bytes
}

/// The section of [`TRAILING`] kind `kind` of the pack at `path`, mapped (the whole file that is read for it,
/// [`crate::install::raw_file`], read-only, with the section's range in it): a large section's bytes stay the file's pages,
/// which the kernel can drop, rather than a copy in the process's heap (a package pack's `Ilean`
/// section, read by Lake's every job: 450 MB of Mathlib's held by each build). `None` when the
/// pack has no such section or cannot be mapped.
pub fn map_slot(
    path: &Path,
    kind: SectionKind,
) -> Option<(
    Arc<slean_olean::archive::ReadOnlyMap>,
    std::ops::Range<usize>,
)> {
    let map = crate::install::raw_file(path).ok()?.mapped().ok()?;
    // (where it lies is asked of the bytes that it's taken from: a build may be filling the file)
    let read = |to: &mut [u8], at: u64| {
        let from = usize::try_from(at)
            .ok()
            .and_then(|at| map.get(at..)?.get(..to.len()));
        to.copy_from_slice(from.ok_or(std::io::ErrorKind::UnexpectedEof)?);
        Ok(())
    };
    let s = slot_of(map.len() as u64, read, kind)?;
    let start = usize::try_from(s.offset).ok()?;
    let end = start.checked_add(usize::try_from(s.stored).ok()?)?;
    (end <= map.len()).then_some((map, start..end))
}

/// The id of the section of [`TRAILING`] kind `kind` of the raw pack at `path`, which stands for its bytes: the pack's
/// content id says nothing of them.
pub fn slot_id(path: &Path, kind: SectionKind) -> Option<[u8; 16]> {
    let f = slean_base::observe::open(path).ok()?;
    Some(slot(&f, kind)?.id)
}

/// The bytes of the section of [`TRAILING`] kind `kind` of the raw pack at `path` (observed as a
/// read: spec 031 FR106); `None` when it is not a raw pack or has no such section.
pub fn read_slot(path: &Path, kind: SectionKind) -> Option<Vec<u8>> {
    let f = slean_base::observe::open(path).ok()?;
    bytes_of(&f, &slot(&f, kind)?)
}

/// The bytes of the section that the entry `s` of the pack `f` names.
fn bytes_of(f: &std::fs::File, s: &Slot) -> Option<Vec<u8>> {
    let mut bytes = vec![0u8; usize::try_from(s.stored).ok()?];
    read_whole_at(f, &mut bytes, s.offset).ok()?;
    Some(bytes)
}

/// `bytes` (of `rows` rows) written as the section of [`TRAILING`] kind `kind` of the raw pack at
/// `path`, in place: where the sections before it end, then its directory entry, the trailing
/// sections after it left empty after it (to be filled again). The content id covers none of
/// them (spec 017 DEC-10 item 4); the file is never cut (a reader may have it mapped), and a fill a
/// crash cut short leaves the old entry over bytes that do not decode.
pub fn fill_slot(path: &Path, kind: SectionKind, bytes: &[u8], rows: u64) -> Result<(), String> {
    let filled = to_fill(path).and_then(|mut f| fill_slot_in(&mut f, kind, bytes, rows));
    filled.map_err(|e| format!("{}: {e}", path.display()))
}

/// The pack at `path`, to read and to fill.
fn to_fill(path: &Path) -> std::io::Result<std::fs::File> {
    std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(path)
}

/// [`fill_slot`] of the pack `f`.
fn fill_slot_in(
    f: &mut std::fs::File,
    kind: SectionKind,
    bytes: &[u8],
    rows: u64,
) -> std::io::Result<()> {
    let none = || std::io::Error::other(format!("no {kind:?} section to fill"));
    let s = slot(f, kind).ok_or_else(none)?;
    f.seek(SeekFrom::Start(s.before_end))?;
    f.write_all(bytes)?;
    let mut write_entry = |at: u64, e: &[u8; DIR_ENTRY_LEN]| {
        f.seek(SeekFrom::Start(at))?;
        f.write_all(&e[..56])
    };
    write_entry(s.entry_at, &entry(kind, rows, s.before_end, bytes))?;
    let end =
        (s.before_end + bytes.len() as u64).div_ceil(SECTION_ALIGN as u64) * SECTION_ALIGN as u64;
    for (at, k) in s.later {
        write_entry(at, &entry(k, 0, end, &[]))?;
    }
    Ok(())
}

/// The records in the `LakeTraces` section of the raw pack at `path`; `None` when it is not a raw
/// pack or has no such section.
pub fn read_pack(path: &Path) -> Option<Records> {
    read_whole(path).map(|(records, _)| records)
}

/// The records in the `LakeTraces` section of the raw pack at `path`, and what stands behind them: both as one process has written them, together. `None` when it is not a
/// raw pack or has no such section; none of either where a write of them was cut short.
pub(crate) fn read_whole(path: &Path) -> Option<(Records, Vec<u8>)> {
    let read = || traces_in(&slean_base::observe::open(path).ok()?);
    match read()? {
        Some(all) => Some(all),
        // Another process is filling the section, or one was stopped at it: then there is no record.
        None => {
            let _filled = lock(path, std::fs::File::lock_shared);
            read().map(Option::unwrap_or_default)
        }
    }
}

/// The records of the pack `f` and what's behind them, for [`read_whole`]: none where they aren't what the directory's id of the section stands for. `None` where there's no
/// such section.
fn traces_in(f: &std::fs::File) -> Option<Option<(Records, Vec<u8>)>> {
    let s = slot(f, SectionKind::LakeTraces)?;
    let bytes = bytes_of(f, &s)?;
    let is_whole = bytes.is_empty() || crate::write::section_id(&bytes) == s.id;
    let all = || parse(&bytes).map(|(records, behind)| (records, behind.to_vec()));
    Some(is_whole.then(all).flatten())
}

/// The pack at `path` locked (by `how`) against the other processes that fill its records, as long
/// as the file is open; against none where the file system has no locks. (Windows' locks keep every
/// other handle from the file's bytes, this process's own too.)
pub(crate) fn lock(
    path: &Path,
    how: fn(&std::fs::File) -> std::io::Result<()>,
) -> Option<std::fs::File> {
    if cfg!(windows) {
        return None;
    }
    let pack = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(path)
        .ok()?;
    how(&pack).ok()?;
    Some(pack)
}

/// `records` written into the `LakeTraces` slot of the raw pack at `path`, in place ([`fill_slot`]).
pub fn fill_pack(path: &Path, records: &Records) -> Result<(), String> {
    fill_with(path, records, &[])
}

/// [`fill_pack`], with `behind` behind the records.
fn fill_with(path: &Path, records: &Records, behind: &[u8]) -> Result<(), String> {
    let bytes = [&encode(records), behind].concat();
    fill_slot(path, SectionKind::LakeTraces, &bytes, records.len() as u64)
}

// ----- slean-lake's records, by the pack holding them -----

/// The pack holding a record, and its key there.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum Holder {
    /// The module's own `.slean` (built here): its slot is written.
    Own(PathBuf),
    /// Its package's CDN pack: read only.
    Package(PathBuf),
}

/// A pack's records as this process last read or wrote them, by the pack's path. (All threads of a build come here for each module's, and each for its own: spec 010 FR117.)
static PACKS: Shares<PathBuf, (Option<Version>, Cell)> = Shares::new();

/// A package pack's by the version of its file, too: a CDN install links one package pack into every
/// package it holds, read once. (A module's own `.slean`, written again by a build, is not shared.)
static BY_FILE: Shares<Version, Cell> = Shares::new();

/// What a module's own files say of the packs that may hold it, by its own `.slean`'s path.
static OWN: Shares<PathBuf, Own> = Shares::new();

/// (Read by all threads of a build at once, a package's for each of its modules.)
type Cell = Arc<RwLock<State>>;

/// What a pack's cell knows.
enum State {
    Unread,
    NoSlot,
    /// Its records, and of a module's own pack whether the module has stayed as it was, by what stood behind them then ([`Kept::stayed_of`]).
    Held(Records, Option<u64>),
}

impl From<Option<(Records, Vec<u8>)>> for State {
    fn from(r: Option<(Records, Vec<u8>)>) -> State {
        let held =
            |(records, behind): (Records, Vec<u8>)| State::Held(records, Kept::stayed_of(&behind));
        r.map_or(State::NoSlot, held)
    }
}

/// The build directory of a record's path, its package's name and its path in the build directory
/// ([`slean_base::layout::in_build`]).
fn split(path: &Path) -> Option<(PathBuf, String, String)> {
    split_if(path, is_record_path)
}

/// [`split`] for a file of the build directory that `accept` takes (by its path there).
pub(crate) fn split_if(path: &Path, accept: fn(&str) -> bool) -> Option<(PathBuf, String, String)> {
    let found = slean_base::layout::in_build(path)?;
    accept(&found.file).then_some((found.build, found.package, found.file))
}

/// The module that `rel` is a file of, or Lake's record of one (`lib/lean/A/B.trace`, `ir/A/B.c.hash`: `A/B`).
/// A package may say `leanLibDir := "lib/lean/"`, and its files are at `lib/lean//A/B.trace` then: the module's path begins
/// with no slash, since a directory that's joined with it would be left for the root of the disk.
pub(crate) fn module_of(rel: &str) -> Option<&str> {
    let file = rel
        .strip_prefix("lib/lean/")
        .or_else(|| rel.strip_prefix("ir/"))?;
    Part::module_of(file.trim_start_matches('/'))
}

/// spec 017 DEC-10: the packs that may hold the files of module `module` (`A/B`) of the build
/// directory `build`, in the order they're asked (the records' [`holder`], the `.ilean` files'
/// [`crate::ilean`]): the module's own `.slean`, then the package's CDN pack, `cdn.package.slean`.
pub(crate) fn packs_of(build: &Path, module: &str) -> [Holder; 2] {
    let lib = build.join("lib").join("lean");
    [
        Holder::Own(Part::Slean.at(lib.join(module))),
        Holder::Package(lib.join(crate::cdn::install::PACK_FILE)),
    ]
}

/// The pack holding the record at `path`, and its key there: the module's own `.slean` when the
/// module is that (with a slot) and the record is of what it holds ([`is_own`]), else the CDN's `cdn.package.slean` (with a slot). None when the module is its `.olean` files (`crate::held::own_by`): the records of
/// the build that wrote those are files too. (Read from the `.slean` an earlier build of slean's had
/// left, they said that stock Lake's later files were up to date with that build's source, Dec 21.)
fn holder(path: &Path) -> Option<(Holder, String)> {
    let (build, pkg, rel) = split(path)?;
    let module = module_of(&rel)?;
    for h in packs_of(&build, module) {
        match h {
            Holder::Own(own) => match own_files(&own) {
                Own::Pack(own) => {
                    let has_a_slot = is_own(&rel) && records_of(&own, Whose::Own).is_some();
                    return has_a_slot.then_some((Holder::Own(own), rel));
                }
                Own::Files | Own::Nothing | Own::Other(_) => return None,
                Own::Unsaid => {}
            },
            Holder::Package(pack) => {
                if records_of(&pack, Whose::Shared).is_some() {
                    return Some((Holder::Package(pack), format!("{pkg}/{rel}")));
                }
            }
        }
    }
    None
}

/// What the files of the module whose own `.slean` would be `own` say of the packs that may hold it,
/// asked once until its records are written again ([`write`]).
fn own_files(own: &Path) -> Own {
    OWN.get(own).unwrap_or_else(|| {
        let says = own_by(&Part::Olean.beside(own), &crate::held::Observed);
        OWN.insert(own.to_path_buf(), says.clone());
        says
    })
}

/// spec 017 FR73: whether the module of the record at `path` is its own `.slean`, which a slean with another
/// number made: to Lake, a module without outputs.
pub fn another_s(path: &Path) -> bool {
    let own = split(path).and_then(|(build, _, rel)| {
        let module = module_of(&rel)?;
        Some(Part::Slean.at(build.join("lib/lean").join(module)))
    });
    own.is_some_and(|own| matches!(own_files(&own), Own::Other(_)))
}

/// Whose pack's records are asked for ([`records_of`]).
#[derive(Clone, Copy, PartialEq)]
enum Whose {
    /// A module's own.
    Own,
    /// A package's, as this process saw it first at its path.
    Shared,
    /// A package's, as it is now.
    Now,
}

/// The cell of a pack's records, read on first use (once for the links of one package's file), when it has a slot.
fn records_of(pack: &Path, whose: Whose) -> Option<Cell> {
    let known = PACKS.get(pack);
    let version = match (whose, &known) {
        (Whose::Own, _) | (Whose::Shared, Some(_)) => None,
        _ => slean_olean::file::open(pack).ok().map(|f| f.number()),
    };
    let cell = match known {
        Some((of, cell)) if whose != Whose::Now || of == version => cell,
        known => {
            if let Some((Some(before), _)) = known {
                BY_FILE.remove(&before);
            }
            let new = || Arc::new(RwLock::new(State::Unread));
            let cell = match version {
                Some(v) => BY_FILE.change(v, |its| its.or_insert_with(new).clone()),
                None => new(),
            };
            // (another thread may have come for it meanwhile: then both go by that one's)
            PACKS.change(pack.to_path_buf(), |its| {
                let its = its.or_insert_with(|| (version, cell.clone()));
                if its.0 != version {
                    *its = (version, cell);
                }
                its.1.clone()
            })
        }
    };
    let has_slot = |state: &State| match state {
        State::Unread => None,
        State::NoSlot => Some(false),
        State::Held(..) => Some(true),
    };
    let known = has_slot(&cell.read().unwrap_or_else(|e| e.into_inner()));
    let has_slot = known.or_else(|| {
        let mut state = cell.write().unwrap_or_else(|e| e.into_inner());
        if matches!(*state, State::Unread) {
            // Read under the cell's lock: the links of one file read it once.
            *state = read_whole(pack).into();
        }
        has_slot(&state)
    });
    (has_slot == Some(true)).then_some(cell)
}

/// Has the module's own pack at `own` read again at its next use, and which of the module's files say
/// what it is asked again.
fn read_again(own: &Path) {
    OWN.remove(own);
    if let Some((_, cell)) = PACKS.get(own) {
        *cell.write().unwrap_or_else(|e| e.into_inner()) = State::Unread;
    }
}

/// The files of the module of the record at `path` were written by another process (`leantar`): what is known of
/// them here is asked again.
pub fn written_elsewhere(path: &Path) {
    if let Some((build, _, rel)) = split(path)
        && let Some(module) = module_of(&rel)
        && let [Holder::Own(own), ..] = packs_of(&build, module)
    {
        read_again(&own);
    }
}

impl Holder {
    fn whose(&self) -> Whose {
        match self {
            Holder::Own(_) => Whose::Own,
            Holder::Package(_) => Whose::Shared,
        }
    }
}

fn path_of(h: &Holder) -> &Path {
    match h {
        Holder::Own(p) | Holder::Package(p) => p,
    }
}

/// The record at `path` when a pack holds its module (`None` also when the pack holds no such
/// record: Lake's own file is read only for a module no pack with a slot holds).
pub fn get(path: &Path) -> Option<Record> {
    let (h, key) = holder(path)?;
    let cell = records_of(path_of(&h), h.whose())?;
    let state = cell.read().unwrap_or_else(|e| e.into_inner());
    let r = match &*state {
        State::Held(r, _) => r.get(&key).cloned(),
        _ => None,
    };
    drop(state);
    // A record written for a module a package's pack holds (read only) is Lake's file ([`put`]):
    // read there once it is newer than the pack's.
    if matches!(h, Holder::Package(_))
        && let Ok(meta) = slean_base::observe::metadata(path)
        && r.as_ref()
            .is_none_or(|r| FileId::of(&meta).written_at() > r.mtime)
    {
        return None;
    }
    r
}

/// [`get`] as the packs are now. This process knows what it read or wrote, which is all of it in
/// Lake; a process that outlives a build (a REPL, a file's worker) asks here.
pub fn get_now(path: &Path) -> Option<Record> {
    let (build, pkg, rel) = split(path)?;
    for h in packs_of(&build, module_of(&rel)?) {
        match h {
            Holder::Own(own) => match own_by(&Part::Olean.beside(&own), &Now) {
                Own::Pack(own) if is_own(&rel) => return read_pack(&own)?.remove(&rel),
                Own::Pack(_) => return None,
                Own::Files | Own::Nothing | Own::Other(_) => return None,
                Own::Unsaid => {}
            },
            Holder::Package(pack) => {
                if let Some(cell) = records_of(&pack, Whose::Now) {
                    return match &*cell.read().unwrap_or_else(|e| e.into_inner()) {
                        State::Held(r, _) => r.get(&format!("{pkg}/{rel}")).cloned(),
                        _ => None,
                    };
                }
            }
        }
    }
    None
}

/// `data` written as the record at `path` into its module's own `.slean`, in place: whether it
/// was (a module no own `.slean` with a slot holds keeps Lake's file).
pub fn put(path: &Path, data: &[u8]) -> bool {
    write(
        path,
        Some(Record {
            data: data.to_vec(),
            mtime: time_of(std::time::SystemTime::now()),
        }),
    )
}

/// The record at `path` cleared: from its module's own `.slean`, in place, or, for a module its
/// package's CDN pack holds (read only), nothing to clear there (a build of the module writes
/// its own `.slean`, which holds its records from then on). Whether a pack holds it; a file of
/// its own Lake left is removed either way.
pub fn clear(path: &Path) -> bool {
    write(path, None)
}

/// The records are read, changed and written with the pack's one cell locked, and its file against
/// other processes: those of a module may be written at once, by two builds, each into the pack that
/// holds them all.
fn write(path: &Path, record: Option<Record>) -> bool {
    // The module's own `.slean` may have been written again since it was read (a build).
    if let Some((build, _, rel)) = split(path)
        && let Some(module) = module_of(&rel)
    {
        read_again(&Part::Slean.at(build.join("lib/lean").join(module)));
    }
    let Some((h, key)) = holder(path) else {
        return false;
    };
    // A package's CDN pack is read only: a record written for one of its modules is Lake's file.
    if matches!(h, Holder::Package(_)) && record.is_some() {
        return false;
    }
    if slean_base::observe::symlink_metadata(path).is_ok() {
        slean_base::observe::mutate("remove", path);
        let _ = std::fs::remove_file(path);
    }
    let Holder::Own(pack) = &h else {
        return true;
    };
    let Some(cell) = records_of(pack, Whose::Own) else {
        return false;
    };
    let mut state = cell.write().unwrap_or_else(|e| e.into_inner());
    let _alone = lock(pack, std::fs::File::lock);
    // (as they are now, and nobody else changes them: of what isn't whole there's nothing to keep)
    let now = slean_base::observe::open(pack).ok();
    let mut now = now
        .and_then(|f| traces_in(&f))
        .map(Option::unwrap_or_default);
    if let Some((records, behind)) = &mut now {
        match record {
            Some(rec) => records.insert(key, rec),
            None => records.remove(&key),
        };
        slean_base::observe::mutate("write", pack);
        if let Err(e) = fill_with(pack, records, behind) {
            slean_base::eprintln!("warning: {e}");
            now = None;
        }
    }
    let is_there = now.is_some();
    *state = now.into();
    is_there
}

/// The key of the record at `path` in the pack that is its module, if it's one that such a pack has ([`is_own`]): none in a
/// package with directories of its own, whose records are Lake's files ([`slean_base::layout::in_build`]).
pub fn own_key(path: &Path) -> Option<String> {
    let (_, _, rel) = split(path)?;
    (module_of(&rel).is_some() && is_own(&rel)).then_some(rel)
}

/// spec 031 FR139: the module's pack `from` copied to the new file `to`, which is to take the place of the module's own. From the start it has
/// `records` as Lake's, each by its path ([`own_key`]) and what it says, and none of those at `without`; and `kept` ([`fill_new`]).
pub fn copy_with(
    from: &Path,
    to: &Path,
    records: &[(PathBuf, String)],
    without: &[PathBuf],
    kept: &Kept,
) -> std::io::Result<()> {
    // (the bytes alone: a file of a cache that nobody may write is one that nobody could fill)
    let mut copy = std::fs::File::create_new(to)?;
    std::io::copy(&mut slean_base::observe::open(from)?, &mut copy)?;
    drop(copy);
    fill_new(to, records, without, kept)
}

/// Gives the module's pack `pack`, which nobody else has yet, `records` as Lake's, each by its path and what it says, and none of
/// those at `without`; and `kept`, what slean's own Lake writes down of the module. (Nothing where it has no slot.)
pub fn fill_new(
    pack: &Path,
    records: &[(PathBuf, String)],
    without: &[PathBuf],
    kept: &Kept,
) -> std::io::Result<()> {
    let Some(mut now) = read_pack(pack) else {
        return Ok(());
    };
    for key in without.iter().filter_map(|path| own_key(path)) {
        now.remove(&key);
    }
    let mtime = time_of(std::time::SystemTime::now());
    for (path, says) in records {
        let data = says.clone().into_bytes();
        now.extend(own_key(path).map(|key| (key, Record { data, mtime })));
    }
    fill_with(pack, &now, &kept.to_bytes()).map_err(std::io::Error::other)
}

/// What a module's own pack says of the module, as it was read, all of it at once.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Written {
    /// What its trace says.
    pub trace: Vec<u8>,
    /// What slean's Lake has written down ([`Kept::to_bytes`]).
    behind: Vec<u8>,
}

/// spec 043 FR34: what the pack at `own`, a module's own, says of the module, and what slean's Lake has written down of it there:
/// none where the module's trace, which would be at `trace`, is a file of its own ([`own_key`]), and none where that pack isn't the module any more (`crate::held::own_by`):
/// stock Lake has built it since, or taken it from its cache, and leaves the pack there. (It's asked now: another process may have done so since this one
/// asked.)
pub fn kept_in(own: &Path, trace: &Path) -> Option<(Written, Kept)> {
    if !is_the_module(own) {
        return None;
    }
    let (mut records, behind) = read_whole(own)?;
    let trace = records.remove(&own_key(trace)?)?.data;
    let kept = Kept::from_bytes(&behind)?;
    Some((Written { trace, behind }, kept))
}

/// spec 043 FR34: a module's trace, by its path, as [`get`] gives it, and whether the module has stayed as it was since its last run ([`Kept::stayed`]), then with the last find that this
/// run knew of ([`Kept::finds`]): both of one read. A trace that's a file, or a package's, is of a module that never stays.
pub fn trace_of(path: &Path) -> Option<(Record, Option<u64>)> {
    let (Holder::Own(own), key) = holder(path)? else {
        return Some((get(path)?, None));
    };
    let cell = records_of(&own, Whose::Own)?;
    let state = cell.read().unwrap_or_else(|e| e.into_inner());
    match &*state {
        State::Held(r, stayed) => Some((r.get(&key)?.clone(), *stayed)),
        _ => None,
    }
}

/// spec 043 FR34: which versions there were of the module whose own pack is at `own`, as [`kept_in`] has them.
pub fn grown_in(own: &Path, trace: &Path) -> Option<Grown> {
    let (records, behind) = read_whole(own)?;
    records.get(&own_key(trace)?)?;
    Kept::grown_of(&behind)
}

/// spec 043 FR34: the module whose own pack is at `own`, and of which that says `was`, is right with other imports, too: its trace, at `trace`, says `says`
/// from now on, and it's one that stayed as it was ([`Kept::stayed`]). Whether that's so: not where another build has put its own there, though it has the same trace: what its
/// run asked, and which find it knew of, is another's then, and this one hasn't decided by that.
///
/// All of it is done to one file, which `own` still has to lead to in the end; and that has to be the module then: stock Lake may have built it meanwhile.
pub fn put_trace(own: &Path, trace: &Path, was: &Written, says: String) -> std::io::Result<bool> {
    let Some(key) = own_key(trace) else {
        return Ok(false);
    };
    let mut f = to_fill(own)?;
    // (Windows' locks keep every other handle from the file's bytes, this process's own too)
    if !cfg!(windows) {
        f.lock()?;
    }
    let Some((mut records, behind)) = traces_in(&f).flatten() else {
        return Ok(false);
    };
    let is_it = behind == was.behind;
    let Some(behind) = Kept::once_it_stayed(&behind).filter(|_| is_it) else {
        return Ok(false);
    };
    match records.get_mut(&key) {
        Some(record) if record.data == was.trace => {
            *record = Record {
                data: says.into_bytes(),
                mtime: time_of(std::time::SystemTime::now()),
            };
        }
        _ => return Ok(false),
    }
    slean_base::observe::mutate("write", own);
    let bytes = [encode(&records), behind].concat();
    let rows = records.len() as u64;
    let filled = fill_slot_in(&mut f, SectionKind::LakeTraces, &bytes, rows);
    // (compared while it's open: the number of a file that's gone can be another one's)
    let is_there = filled.and_then(|()| {
        let is = slean_olean::file::place_of(&f, &f.metadata()?)?;
        Ok(slean_olean::file::place_at(own).is_ok_and(|at| at == is))
    });
    // The file's lock goes before anybody is told: who reads a pack's records holds what the process knows of them, and may wait for that lock.
    drop(f);
    written_elsewhere(trace);
    Ok(is_there? && is_the_module(own))
}

/// Whether the pack `own` is the module that it's named for, as all lies there now.
fn is_the_module(own: &Path) -> bool {
    matches!(
        own_by(&Part::Olean.beside(own), &crate::held::Observed),
        Own::Pack(_)
    )
}

/// spec 031 FR139: whether the module's own pack `own` is what [`copy_with`] makes of `from` with `records`: the same bytes but for Lake's
/// records, and each of these there, as `same` tells it of what it says and what it is to say. One read of the file answers all of it.
pub fn is_copy_with(
    from: &Path,
    own: &Path,
    records: &[(PathBuf, String)],
    same: impl Fn(&str, &str) -> bool,
) -> bool {
    let Ok(there) = slean_base::observe::read(own) else {
        return false;
    };
    let held = records_in(&there);
    let has = |(path, says): &(PathBuf, String)| {
        let record = held
            .as_ref()
            .zip(own_key(path))
            .and_then(|(held, key)| held.get(&key));
        let said = record.and_then(|r| std::str::from_utf8(&r.data).ok());
        said.is_some_and(|said| same(said, says))
    };
    records.iter().all(has)
        && slean_base::observe::read(from)
            .is_ok_and(|from| without_lake_records(from) == without_lake_records(there))
}

/// The records in the raw pack `bytes`: none in one without a slot, or whose slot is being filled ([`traces_in`]).
fn records_in(bytes: &[u8]) -> Option<Records> {
    let (_, entry) = payload_of(bytes)?;
    let entry = bytes.get(entry..entry + DIR_ENTRY_LEN)?;
    let at = |field| usize::try_from(u64_at(entry, field)).ok();
    let (offset, stored) = (at(24)?, at(32)?);
    let its = bytes.get(offset..offset.checked_add(stored)?)?;
    let is_whole = its.is_empty() || crate::write::section_id(its) == entry[40..56];
    is_whole
        .then(|| parse(its))
        .flatten()
        .map(|(records, _)| records)
}

/// Every record the packs under `dir` hold, at the path Lake would have written it as a file:
/// each package pack's records of its own package, and each module pack's, which stand for all of
/// its module's (spec 031 FR117); for tools comparing builds (`xtask lake-slean-check`).
pub fn records_under(dir: &Path) -> BTreeMap<PathBuf, Record> {
    let mut packs = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in rd.flatten() {
            let p = e.path();
            if e.file_type().is_ok_and(|t| t.is_dir()) {
                if e.file_name() != ".git" {
                    stack.push(p);
                }
            } else if Part::Slean.is(&p) {
                packs.push(p);
            }
        }
    }
    packs.sort();
    let mut out = BTreeMap::new();
    // The package packs first: a module's own pack stands for all of its module's records.
    let (package, own): (Vec<_>, Vec<_>) = packs.into_iter().partition(|p| {
        p.file_name()
            .is_some_and(|n| n == crate::cdn::install::PACK_FILE)
    });
    for p in package {
        let Some((build, pkg, _)) = split(&Part::Trace.beside(&p)) else {
            continue;
        };
        for (key, r) in read_pack(&p).unwrap_or_default() {
            if let Some(rel) = key.strip_prefix(&format!("{pkg}/")) {
                out.insert(build.join(rel), r);
            }
        }
    }
    for p in own {
        let Some((build, _, rel)) = split(&Part::Trace.beside(&p)) else {
            continue;
        };
        let (Some(module), Some(records)) = (module_of(&rel), read_pack(&p)) else {
            continue;
        };
        let module = module.to_string();
        out.retain(|path: &PathBuf, _| {
            path.strip_prefix(&build)
                .ok()
                .and_then(|r| r.to_str())
                .and_then(module_of)
                != Some(module.as_str())
        });
        for (key, r) in records {
            out.insert(build.join(key), r);
        }
    }
    out
}

/// Forgets the packs under `dir`, as a process that starts now: another test's stay.
#[cfg(test)]
fn forget(dir: &Path) {
    let (mut own, mut packs) = (vec![], vec![]);
    OWN.for_each(|pack, _| own.push(pack.clone()));
    PACKS.for_each(|pack, _| packs.push(pack.clone()));
    let is_below = |pack: &PathBuf| pack.starts_with(dir);
    own.iter()
        .filter(|pack| is_below(pack))
        .for_each(|pack| _ = OWN.remove(pack));
    for pack in packs.iter().filter(|pack| is_below(pack)) {
        if let Some((Some(version), _)) = PACKS.remove(pack) {
            BY_FILE.remove(&version);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Whether a pack with a slot holds the module of the record at `path`: its record is read there,
    /// never from a file of its own.
    fn held(path: &Path) -> bool {
        holder(path).is_some()
    }

    /// spec 003 FR18: a pack whose header counts more directory entries than its file holds, or
    /// whose directory holds a section longer than the file or ending past the address space, has
    /// no slot: nothing is sized by those counts (a reader allocated the directory the header
    /// claimed).
    #[test]
    fn a_slot_past_the_file_is_refused() {
        let dir = std::env::temp_dir().join(format!("slean-slot-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let p = dir.join("A.slean");
        let raw = crate::write::to_bytes(crate::format::Profile::Module, "test", &[]).0;
        write_with_slots(&raw, &p).unwrap();
        assert_eq!(read_slot(&p, SectionKind::LakeTraces), Some(Vec::new()));
        let good = std::fs::read(&p).unwrap();
        let mut many = good.clone();
        many[84..88].copy_from_slice(&u32::MAX.to_le_bytes());
        std::fs::write(&p, &many).unwrap();
        assert_eq!(
            read_slot(&p, SectionKind::LakeTraces),
            None,
            "a directory past the file"
        );
        let mut long = good.clone();
        long[HEADER_LEN + 32..HEADER_LEN + 40].copy_from_slice(&(1u64 << 40).to_le_bytes());
        std::fs::write(&p, &long).unwrap();
        assert_eq!(
            read_slot(&p, SectionKind::LakeTraces),
            None,
            "a section longer than the file"
        );
        let mut far = good;
        far[HEADER_LEN + 24..HEADER_LEN + 32].copy_from_slice(&u64::MAX.to_le_bytes());
        far[HEADER_LEN + 32..HEADER_LEN + 40].copy_from_slice(&1u64.to_le_bytes());
        std::fs::write(&p, &far).unwrap();
        assert_eq!(
            read_slot(&p, SectionKind::LakeTraces),
            None,
            "a section past the end of the address space"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    fn rec(data: &[u8], mtime: (i64, u32)) -> Record {
        Record {
            data: data.to_vec(),
            mtime,
        }
    }

    /// spec 017 FR60: records round-trip through the section's bytes, in key order; an empty
    /// section holds none; bytes cut short, altered or of another layout hold none.
    #[test]
    fn records_round_trip_and_damaged_bytes_hold_none() {
        let mut records = Records::new();
        records.insert("lib/lean/A/B.trace".into(), rec(b"{}", (1_700_000_000, 5)));
        records.insert(
            "lib/lean/A/B.olean.hash".into(),
            rec(b"0123456789abcdef", (-3, 999_999_999)),
        );
        records.insert("ir/A/B.c.hash".into(), rec(b"", (0, 0)));
        let b = encode(&records);
        assert_eq!(decode(&b), Some(records.clone()));
        assert_eq!(decode(&[]), Some(Records::new()));
        assert_eq!(decode(&b[..b.len() - 1]), None, "cut short");
        let mut altered = b.clone();
        altered[20] ^= 1;
        assert_eq!(decode(&altered), None, "altered");
        let mut other = b;
        other[7] = b'2';
        assert_eq!(decode(&other), None, "another layout");
        assert!(is_record_path("lib/lean/A.trace") && is_record_path("ir/A.c.hash"));
        assert!(!is_record_path("lib/lean/A.ilean") && !is_record_path("lib/lean/A.slean"));
        assert_eq!(
            time_of(std::time::UNIX_EPOCH - std::time::Duration::new(3, 1)),
            (-4, 999_999_999)
        );
        assert_eq!(module_of("lib/lean/A/B.olean.server.hash"), Some("A/B"));
        assert_eq!(module_of("ir/A/B.c.hash"), Some("A/B"));
        assert_eq!(module_of("lib/lean/Top.trace"), Some("Top"));
        assert_eq!(module_of("lib/lean//A/B.trace"), Some("A/B"));
        assert_eq!(module_of("lib/libFoo.a.trace"), None, "no module's");
    }

    /// spec 017 FR60, spec 043 FR34: a write into a module's slot that a stop cut short anywhere leaves the module's records and what's written down behind them as they were
    /// before or as they are to be, both of one write, or neither: never the new trace of one that stayed with the mark that it ran. (By the records' own digest it would.)
    #[test]
    fn a_write_that_was_cut_short_leaves_nothing() {
        let dir = std::env::temp_dir().join(format!("slean-cut-short-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let p = dir.join("A.slean");
        let raw = crate::write::to_bytes(crate::format::Profile::Module, "test", &[]).0;
        write_with_slots(&raw, &p).unwrap();
        let key = "lib/lean/A.trace".to_string();
        let grown = Some(Grown::found([1, 1]));
        let kept = Kept {
            finds: 3,
            grown,
            ..Kept::default()
        };
        let fill = |says: &str, behind: &[u8]| {
            let records = Records::from([(key.clone(), rec(says.as_bytes(), (1, 0)))]);
            fill_with(&p, &records, behind).unwrap();
            std::fs::read(&p).unwrap()
        };
        let ran = kept.to_bytes();
        let stayed = Kept::once_it_stayed(&ran).unwrap();
        // (the new inputs' trace is another one, of the same length and of another)
        for says in [
            "{\"depHash\": \"2\"}",
            "{\"depHash\": \"2\", \"longer\": 1}",
        ] {
            let old = fill("{\"depHash\": \"1\"}", &ran);
            let new = fill(says, &stayed);
            let of = |bytes: &[u8]| {
                std::fs::write(&p, bytes).unwrap();
                read_whole(&p).unwrap()
            };
            let (before, after) = (of(&old), of(&new));
            assert_eq!(Kept::stayed_of(&before.1), None);
            assert_eq!(Kept::stayed_of(&after.1), Some(3));
            // the section's bytes go first, from their start, and the entry in the directory behind them
            let entry = slot(&std::fs::File::open(&p).unwrap(), SectionKind::LakeTraces).unwrap();
            let (entry, start) = (entry.entry_at as usize, entry.offset as usize);
            let old: Vec<u8> = [old.clone(), vec![0; new.len().saturating_sub(old.len())]].concat();
            let mut torn = 0;
            for end in start..=new.len() {
                let mut cut = old.clone();
                cut[start..end].copy_from_slice(&new[start..end]);
                let is = of(&cut);
                assert!(is == before || is == Default::default(), "{end}: {is:?}");
                // (what the records' own digest says of it)
                let its = read_slot(&p, SectionKind::LakeTraces).unwrap();
                let by_itself = decode(&its).zip(parse(&its));
                torn += usize::from(by_itself.is_some_and(|(records, (_, behind))| {
                    records == after.0 && Kept::stayed_of(behind).is_none()
                }));
            }
            assert_eq!(torn > 0, says.len() == "{\"depHash\": \"1\"}".len());
            for end in entry..=entry + 56 {
                let mut cut = new.clone();
                cut[end..entry + 56].copy_from_slice(&old[end..entry + 56]);
                std::fs::write(&p, &cut).unwrap();
                let is = read_whole(&p).unwrap_or_default();
                assert!(is == after || is == Default::default(), "{end}: {is:?}");
            }
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 017 FR45: the record of a module whose last component has a `.` of its own is that
    /// module's (its own `.slean` holds it), whatever kind of file it is.
    #[test]
    fn a_record_s_module_keeps_a_last_component_with_a_dot() {
        for (rel, module) in [
            ("lib/lean/Fc/Arxiv/2607.27197.trace", "Fc/Arxiv/2607.27197"),
            (
                "lib/lean/Fc/Arxiv/2607.27197.olean.server.hash",
                "Fc/Arxiv/2607.27197",
            ),
            ("ir/Fc/Arxiv/2607.27197.c.o.export", "Fc/Arxiv/2607.27197"),
            (
                "lib/lean/Fc/ErdosProblems/103.ilean.hash",
                "Fc/ErdosProblems/103",
            ),
        ] {
            assert_eq!(module_of(rel), Some(module), "{rel}");
        }
    }

    /// A module pack as `lean -o` writes it: one table, then the slot.
    fn module_pack_bytes() -> Vec<u8> {
        let sections = vec![
            crate::write::Section {
                kind: SectionKind::Str,
                level: 0,
                rows: 1,
                bytes: vec![7u8; 100],
            },
            slot_section(),
        ];
        crate::write::to_bytes(crate::format::Profile::Module, "t", &sections).0
    }

    /// spec 017 FR69: a module's C is between the two sections filled in place: Lake's records, filled
    /// again and again after it, leave it as it is, and it is outside the content id. A pack that
    /// holds records and no C, copied with its slots, gets no section for it (one after the records
    /// would be written over them).
    #[test]
    fn a_module_s_c_is_between_the_sections_filled_in_place() {
        let d = std::env::temp_dir().join(format!("slean-pack-c-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        let pack = |name: &str, c: Option<&[u8]>| {
            let table = |kind, bytes: &[u8]| crate::write::Section {
                kind,
                level: 0,
                rows: 1,
                bytes: bytes.to_vec(),
            };
            let mut sections = vec![
                table(SectionKind::Str, &[7u8; 100]),
                table(SectionKind::Ilean, b"ilean"),
            ];
            sections.extend(c.map(|c| crate::c_text::section(c).unwrap()));
            sections.push(slot_section());
            let bytes = crate::write::to_bytes(crate::format::Profile::Module, "t", &sections).0;
            let path = d.join(name);
            std::fs::write(&path, &bytes).unwrap();
            (path, bytes[48..80].to_vec())
        };
        let ((with, id), (without, same_id)) =
            (pack("A.slean", Some(b"int a;\n")), pack("B.slean", None));
        assert_eq!(id, same_id);
        let c = |p: &Path| crate::c_text::of(p);
        // (a package's pack says nobody's C)
        let of_package = d.join("package.slean");
        let mut bytes = std::fs::read(&with).unwrap();
        bytes[crate::format::PROFILE_AT] = crate::format::Profile::Package as u8;
        std::fs::write(&of_package, bytes).unwrap();
        assert!(c(&with).is_some() && crate::c_text::id(&with).is_some());
        assert!(c(&of_package).is_none() && crate::c_text::id(&of_package).is_none());
        for n in [1000, 3, 50] {
            let records: Records = (0..n)
                .map(|i| (format!("lib/lean/{i}.trace"), rec(&[i as u8; 40], (i, 0))))
                .collect();
            for p in [&with, &without] {
                fill_pack(p, &records).unwrap();
                assert_eq!(read_pack(p), Some(records.clone()));
            }
            assert_eq!(c(&with).as_deref(), Some(&b"int a;\n"[..]));
            assert_eq!(c(&without), None);
            let copy = d.join("C.slean");
            write_with_slots(&std::fs::read(&without).unwrap(), &copy).unwrap();
            assert_eq!(read_pack(&copy), Some(records));
            assert_eq!(read_slot(&copy, SectionKind::CText), None);
        }
        assert_eq!(c(&d.join("none.slean")), None);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 040 FR11: two builds of a module are compared without what Lake keeps in its pack, whose
    /// traces hold times and messages, and with everything else: another byte of a section shows. What
    /// is no pack is compared whole.
    #[test]
    fn two_builds_of_a_module_differ_only_in_lakes_records() {
        let d = std::env::temp_dir().join(format!("slean-pack-builds-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        let p = d.join("M.slean");
        std::fs::write(&p, module_pack_bytes()).unwrap();
        let built = |trace: &[u8], at: (i64, u32)| {
            let mut records = Records::new();
            records.insert("lib/lean/M.trace".into(), rec(trace, at));
            fill_pack(&p, &records).unwrap();
            std::fs::read(&p).unwrap()
        };
        let first = built(b"{\"log\": []}", (5, 6));
        let second = built(b"{\"log\": [], \"took\": 21}", (7, 8));
        assert_ne!(first, second);
        let without = |pack: &[u8]| without_lake_records(pack.to_vec());
        assert_eq!(without(&first), without(&second));
        assert_eq!(
            without(&module_pack_bytes()),
            without(&first),
            "nothing in the slot yet"
        );
        let mut other = second.clone();
        let at = other.windows(100).position(|w| w == [7u8; 100]).unwrap();
        other[at] = 8;
        assert_ne!(without(&other), without(&second));
        assert_eq!(without(b"no pack"), b"no pack");
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 017 DEC-10 item 4, FR60: a pack's slot is outside its content id, filled in place
    /// (the content id and the other sections unchanged, the pack still open), filled again with
    /// fewer records, and read back.
    #[test]
    fn a_slot_is_filled_in_place_outside_the_content_id() {
        let d = std::env::temp_dir().join(format!("slean-pack-slot-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        let p = d.join("M.slean");
        let bytes = module_pack_bytes();
        let id_of = |b: &[u8]| b[48..80].to_vec();
        let without_slot = crate::write::to_bytes(
            crate::format::Profile::Module,
            "t",
            &[crate::write::Section {
                kind: SectionKind::Str,
                level: 0,
                rows: 1,
                bytes: vec![7u8; 100],
            }],
        )
        .0;
        assert_eq!(
            id_of(&bytes),
            id_of(&without_slot),
            "the slot is not in the id"
        );
        std::fs::write(&p, &bytes).unwrap();
        assert_eq!(read_pack(&p), Some(Records::new()), "an empty slot");
        let mut records = Records::new();
        records.insert("lib/lean/M.trace".into(), rec(b"{\"x\": 1}", (5, 6)));
        records.insert(
            "lib/lean/M.olean.hash".into(),
            rec(b"0123456789abcdef", (5, 6)),
        );
        fill_pack(&p, &records).unwrap();
        assert_eq!(read_pack(&p), Some(records.clone()));
        let after = std::fs::read(&p).unwrap();
        assert_eq!(id_of(&after), id_of(&bytes), "the content id unchanged");
        let pack = crate::raw::Pack::of_bytes(after).unwrap();
        assert_eq!(pack.section(SectionKind::Str).unwrap().0, &[7u8; 100][..]);
        records.remove("lib/lean/M.trace");
        fill_pack(&p, &records).unwrap();
        assert_eq!(read_pack(&p), Some(records.clone()));
        assert!(crate::raw::Pack::of_bytes(std::fs::read(&p).unwrap()).is_ok());
        // A pack without a slot holds no records and cannot be filled; written with one (a CDN
        // install's), it opens with the same content id and sections, and is filled.
        std::fs::write(&p, &without_slot).unwrap();
        assert_eq!(read_pack(&p), None);
        assert!(fill_pack(&p, &Records::new()).is_err());
        let q = d.join("P.slean");
        write_with_slots(&without_slot, &q).unwrap();
        let with = std::fs::read(&q).unwrap();
        assert_eq!(id_of(&with), id_of(&without_slot));
        let pack = crate::raw::Pack::of_bytes(with).unwrap();
        assert_eq!(pack.section(SectionKind::Str).unwrap().0, &[7u8; 100][..]);
        assert_eq!(read_pack(&q), Some(Records::new()));
        fill_pack(&q, &records).unwrap();
        assert_eq!(read_pack(&q), Some(records.clone()));
        write_with_slots(&std::fs::read(&q).unwrap(), &p).unwrap();
        assert_eq!(read_pack(&p), Some(records.clone()), "a slot kept as it is");
        // Both trailing sections (a CDN install's): `Ilean` filled first, then `LakeTraces` after
        // it; filling `Ilean` again leaves `LakeTraces` empty after it, to be filled again.
        assert_eq!(read_slot(&q, SectionKind::Ilean), Some(Vec::new()));
        fill_slot(&q, SectionKind::Ilean, b"ileans", 1).unwrap();
        fill_pack(&q, &records).unwrap();
        assert_eq!(read_slot(&q, SectionKind::Ilean).unwrap(), b"ileans");
        assert_eq!(read_pack(&q), Some(records.clone()));
        fill_slot(&q, SectionKind::Ilean, b"more ileans", 1).unwrap();
        assert_eq!(read_pack(&q), Some(Records::new()));
        fill_pack(&q, &records).unwrap();
        assert_eq!(read_slot(&q, SectionKind::Ilean).unwrap(), b"more ileans");
        assert_eq!(read_pack(&q), Some(records));
        let with = std::fs::read(&q).unwrap();
        assert_eq!(id_of(&with), id_of(&without_slot));
        assert!(crate::raw::Pack::of_bytes(with).is_ok());
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 017 FR60, spec 031 FR117: a record is read from its module's own `.slean` when it has
    /// one, else from its package's CDN pack (under the package's name); written and cleared in
    /// the own `.slean` (removing a file Lake left); a module of no pack with a slot keeps Lake's
    /// files.
    #[test]
    fn records_are_read_and_written_through_the_pack_holding_their_module() {
        let d = std::env::temp_dir().join(format!("slean-pack-traces-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let build = d.join("ws/.lake/packages/dep/.lake/build");
        let lib = build.join("lib/lean");
        std::fs::create_dir_all(lib.join("A")).unwrap();
        let package = lib.join(crate::cdn::install::PACK_FILE);
        std::fs::write(&package, module_pack_bytes()).unwrap();
        let mut held_records = Records::new();
        held_records.insert("dep/lib/lean/A/B.trace".into(), rec(b"cdn", (1, 0)));
        held_records.insert("dep/lib/lean/A/C.trace".into(), rec(b"cdn c", (1, 0)));
        fill_pack(&package, &held_records).unwrap();
        forget(&d);
        let b_trace = lib.join("A/B.trace");
        assert_eq!(get(&b_trace).map(|r| r.data), Some(b"cdn".to_vec()));
        assert!(held(&b_trace));
        assert!(get(&lib.join("A/B.olean.hash")).is_none(), "none held");
        // Read only: nothing written into the package pack; a clear removes Lake's file.
        assert!(!put(&lib.join("A/C.olean.hash"), b"0123456789abcdef"));
        std::fs::write(lib.join("A/C.olean.hash"), b"left").unwrap();
        assert!(clear(&lib.join("A/C.olean.hash")));
        assert!(!lib.join("A/C.olean.hash").exists());
        // Built here: its own `.slean` holds its records from then on.
        std::fs::write(lib.join("A/B.slean"), module_pack_bytes()).unwrap();
        std::fs::write(lib.join("A/B.olean.hash"), b"left behind").unwrap();
        assert!(put(&b_trace, b"built"));
        assert!(put(&lib.join("A/B.olean.hash"), b"fedcba9876543210"));
        assert!(!lib.join("A/B.olean.hash").exists(), "Lake's file removed");
        assert_eq!(get(&b_trace).map(|r| r.data), Some(b"built".to_vec()));
        forget(&d);
        let own = read_pack(&lib.join("A/B.slean")).unwrap();
        assert_eq!(
            own.keys().collect::<Vec<_>>(),
            ["lib/lean/A/B.olean.hash", "lib/lean/A/B.trace"]
        );
        assert!(clear(&lib.join("A/B.olean.hash")));
        assert!(get(&lib.join("A/B.olean.hash")).is_none());
        // As files: the package pack's records of its package, but those of a module with a pack
        // of its own, whose records stand for all of its module's.
        let files: Vec<(PathBuf, Vec<u8>)> = records_under(&d)
            .into_iter()
            .map(|(p, r)| (p, r.data))
            .collect();
        assert_eq!(
            files,
            [
                (lib.join("A/B.trace"), b"built".to_vec()),
                (lib.join("A/C.trace"), b"cdn c".to_vec()),
            ]
        );
        // Built again as `.olean` files, by stock Lake: its records are files, not those of the build
        // before, in its own `.slean`.
        std::fs::write(lib.join("A/B.olean"), b"stock Lean's").unwrap();
        std::fs::write(&b_trace, b"stock Lake's").unwrap();
        forget(&d);
        assert!(!held(&b_trace) && get(&b_trace).is_none());
        assert!(!put(&b_trace, b"built") && !clear(&b_trace));
        assert_eq!(std::fs::read(&b_trace).unwrap(), b"stock Lake's");
        // A module of no pack (the root package's, `.olean` files): Lake's files.
        let root = d.join("ws/.lake/build/lib/lean");
        std::fs::create_dir_all(&root).unwrap();
        assert!(!held(&root.join("R.trace")) && !put(&root.join("R.trace"), b"{}"));
        // A module whose own `.slean` has no slot (written before it): Lake's files.
        let old = crate::write::to_bytes(crate::format::Profile::Module, "t", &[]).0;
        std::fs::write(lib.join("A/D.slean"), old).unwrap();
        assert!(!held(&lib.join("A/D.trace")) && !put(&lib.join("A/D.trace"), b"{}"));
        forget(&d);
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 031 FR139: a module's pack out of Lake's artifact cache is copied with the records of the build that puts it there: those
    /// replace what the cached one says, what is to be without is, the others and every other section stay; the cached one stays
    /// as it was. A file that's there already isn't written over, and a pack without a slot is copied as it is.
    #[test]
    fn a_pack_is_copied_with_other_records() {
        let d = std::env::temp_dir().join(format!("slean-pack-copied-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let lib = d.join("ws/.lake/build/lib/lean");
        std::fs::create_dir_all(&lib).unwrap();
        let (cached, copy) = (d.join("cached.slean"), lib.join("M.slean.part"));
        std::fs::write(&cached, module_pack_bytes()).unwrap();
        let mut first = Records::new();
        first.insert("lib/lean/M.trace".into(), rec(b"the first build's", (1, 0)));
        first.insert("lib/lean/M.olean.hash".into(), rec(b"old", (1, 0)));
        first.insert("lib/lean/M.ilean.hash".into(), rec(b"kept", (1, 0)));
        fill_pack(&cached, &first).unwrap();
        let before = std::fs::read(&cached).unwrap();
        let trace = (lib.join("M.trace"), "this build's".to_string());
        // (a record that no pack has: Lake's file)
        let apart = (d.join("elsewhere/M.trace"), "no record".to_string());
        assert_eq!(
            (own_key(&trace.0).as_deref(), own_key(&apart.0)),
            (Some("lib/lean/M.trace"), None)
        );
        let nothing = Kept::default();
        let without = [lib.join("M.olean.hash")];
        copy_with(&cached, &copy, &[trace, apart], &without, &nothing).unwrap();
        let now = read_pack(&copy).unwrap();
        let says: Vec<_> = (now.iter())
            .map(|(key, r)| (key.as_str(), r.data.as_slice()))
            .collect();
        let kept: &[u8] = b"kept";
        assert_eq!(
            says,
            [
                ("lib/lean/M.ilean.hash", kept),
                ("lib/lean/M.trace", b"this build's")
            ]
        );
        assert!(
            now["lib/lean/M.trace"].mtime > (1, 0),
            "when it was put there"
        );
        let own = lib.join("M.slean");
        std::fs::copy(&copy, &own).unwrap();
        let is = |says: &str| {
            let records = [(lib.join("M.trace"), says.to_string())];
            is_copy_with(&cached, &own, &records, |said, says| said == says)
        };
        assert!(is("this build's") && !is("another's"));
        let of_none = [(d.join("elsewhere/M.trace"), "no record".to_string())];
        assert!(!is_copy_with(&cached, &own, &of_none, |_, _| true));
        let mut other = std::fs::read(&own).unwrap();
        let at = other.windows(100).position(|w| w == [7u8; 100]).unwrap();
        other[at] = 8;
        std::fs::write(&own, other).unwrap();
        assert!(!is("this build's"), "another module's bytes");
        assert!(!is_copy_with(&cached, &lib.join("N.slean"), &[], |_, _| {
            true
        }));
        assert_eq!(std::fs::read(&cached).unwrap(), before);
        assert_eq!(
            without_lake_records(std::fs::read(&copy).unwrap()),
            without_lake_records(before)
        );
        assert!(
            copy_with(&cached, &copy, &[], &[], &nothing).is_err(),
            "it's there"
        );
        let (bare, there) = (d.join("bare.slean"), lib.join("N.slean.part"));
        std::fs::write(&bare, "no pack").unwrap();
        copy_with(&bare, &there, &[], &[], &nothing).unwrap();
        assert_eq!(std::fs::read(&there).unwrap(), b"no pack");
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 017 FR60: what Lake knows of a module's files lies beside them, as stock Lake's, whatever the module's own pack
    /// says of them: that may have been true of others. Of what the pack holds, it has the records itself.
    #[test]
    fn a_file_s_record_is_beside_it() {
        let d = std::env::temp_dir().join(format!("slean-pack-beside-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let build = d.join("ws/.lake/build");
        std::fs::create_dir_all(build.join("lib/lean/A")).unwrap();
        let pack = build.join("lib/lean/A/B.slean");
        std::fs::write(&pack, module_pack_bytes()).unwrap();
        let of_files = [
            "ir/A/B.c.hash",
            "ir/A/B.c.trace",
            "ir/A/B.c.o.export.hash",
            "ir/A/B.c.o.export.trace",
            "ir/A/B.c.o.noexport.trace",
            "ir/A/B.bc.o.hash",
            "ir/A/B.ltar.trace",
            "lib/lean/A/B.ir.hash",
            "lib/lean/A/B.ir.sig.hash",
            "lib/lean/A/B.ir.trace",
        ];
        let records = of_files.map(|f| (f.to_string(), rec(b"another's", (1, 0))));
        fill_pack(&pack, &Records::from(records)).unwrap();
        for f in of_files {
            let f = build.join(f);
            assert!(get(&f).is_none() && get_now(&f).is_none(), "{f:?}");
            assert!(!put(&f, b"its own") && !clear(&f), "{f:?}");
        }
        for f in ["trace", "olean.hash", "olean.private.hash", "ilean.hash"] {
            let f = build.join(format!("lib/lean/A/B.{f}"));
            assert!(put(&f, b"its own"), "{f:?}");
            assert_eq!(get_now(&f).map(|r| r.data), Some(b"its own".to_vec()));
            assert!(clear(&f) && get(&f).is_none(), "{f:?}");
        }
        forget(&d);
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 011 FR33: a process that outlives a build finds a package's records as its pack is now ([`get_now`]):
    /// those of another file at its path, though it has the size and the modification time of the one before, and
    /// those filled in since. Lake goes by what it saw first ([`get`]). Red first: whoever had asked once had
    /// the first file's for good.
    #[test]
    fn a_packages_records_are_those_of_its_file_now() {
        let d = std::env::temp_dir().join(format!("slean-pack-now-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let lib = d.join("dep/.lake/build/lib/lean");
        std::fs::create_dir_all(&lib).unwrap();
        let package = lib.join(crate::cdn::install::PACK_FILE);
        let pack = |data: &[u8]| {
            let mut records = Records::new();
            records.insert("dep/lib/lean/A.trace".into(), rec(data, (1, 0)));
            let part = d.join("part");
            std::fs::write(&part, module_pack_bytes()).unwrap();
            fill_pack(&part, &records).unwrap();
            let f = std::fs::File::options().write(true).open(&part).unwrap();
            f.set_modified(std::time::UNIX_EPOCH).unwrap();
            std::fs::rename(&part, &package).unwrap();
        };
        let trace = lib.join("A.trace");
        let now = || get_now(&trace).map(|r| r.data);
        pack(b"one");
        forget(&d);
        assert_eq!(get(&trace).map(|r| r.data), Some(b"one".to_vec()));
        assert_eq!(now(), Some(b"one".to_vec()));
        pack(b"two");
        assert_eq!(get(&trace).map(|r| r.data), Some(b"one".to_vec()));
        assert_eq!(now(), Some(b"two".to_vec()));
        fill_pack(&package, &Records::new()).unwrap();
        assert_eq!(now(), None);
        std::fs::remove_file(&package).unwrap();
        assert_eq!(now(), None);
        forget(&d);
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 010 FR117, spec 017 FR60: all threads of a build ask for the records of their own modules at once, of modules of their own and of a package's, whose file several packages have: each gets its
    /// own, and a package's pack is read once, by whichever path they come.
    #[test]
    fn many_threads_ask_for_the_records_of_many_modules() {
        const MODULES: usize = 200;
        let d = std::env::temp_dir().join(format!("slean-pack-many-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let lib = |package: &str| d.join(package).join(".lake/build/lib/lean");
        let packages = ["one", "two", "three"];
        let mut records = Records::new();
        for (package, m) in packages
            .iter()
            .flat_map(|p| (0..MODULES).map(move |m| (p, m)))
        {
            let says = format!("{package} {m}");
            let key = format!("{package}/lib/lean/M{m}.trace");
            records.insert(key, rec(says.as_bytes(), (1, 0)));
        }
        let first = lib(packages[0]).join(crate::cdn::install::PACK_FILE);
        for package in packages {
            std::fs::create_dir_all(lib(package)).unwrap();
            if package == packages[0] {
                std::fs::write(&first, module_pack_bytes()).unwrap();
                fill_pack(&first, &records).unwrap();
            } else {
                let its = lib(package).join(crate::cdn::install::PACK_FILE);
                std::fs::hard_link(&first, its).unwrap();
            }
            // (every fifth one was built here)
            for m in (0..MODULES).step_by(5) {
                let own = lib(package).join(format!("M{m}.slean"));
                std::fs::write(&own, module_pack_bytes()).unwrap();
                let mut its = Records::new();
                let says = format!("own {package} {m}");
                let key = format!("lib/lean/M{m}.trace");
                its.insert(key, rec(says.as_bytes(), (1, 0)));
                fill_pack(&own, &its).unwrap();
            }
        }
        forget(&d);
        slean_base::sync::scope(|s| {
            for t in 0..16 {
                let lib = &lib;
                s.spawn(move || {
                    for i in 0..3 * MODULES {
                        let i = (i * 7 + t) % (3 * MODULES);
                        let (package, m) = (packages[i % 3], i / 3);
                        let own = if m.is_multiple_of(5) { "own " } else { "" };
                        let is = get(&lib(package).join(format!("M{m}.trace"))).unwrap();
                        assert_eq!(is.data, format!("{own}{package} {m}").into_bytes());
                    }
                });
            }
        });
        let cell = |package: &str| {
            let pack = lib(package).join(crate::cdn::install::PACK_FILE);
            records_of(&pack, Whose::Shared).unwrap()
        };
        let [one, two, three] = packages.map(cell);
        assert!(Arc::ptr_eq(&one, &two) && Arc::ptr_eq(&one, &three));
        forget(&d);
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 017 FR60: the records written at once into the pack that holds them all, by the threads of
    /// two processes, are all there, at every moment. Red first: each writer read the pack's records and
    /// wrote them back with its own; one lost the other's, or the section's bytes were one's and its
    /// directory entry the other's, which holds no record, and Lake built the module again.
    #[test]
    fn records_written_at_once_are_all_there() {
        const WRITER: &str = "RECORDS_WRITER";
        const ROUNDS: usize = 200;
        let records = [
            ["lib/lean/A.trace", "lib/lean/A.olean.hash"],
            ["lib/lean/A.olean.private.hash", "lib/lean/A.ilean.hash"],
        ];
        if let Ok(what) = std::env::var(WRITER) {
            let (process, build) = what.split_once(':').unwrap();
            let build = Path::new(build);
            let pack = build.join("lib/lean/A.slean");
            slean_base::sync::scope(|s| {
                for key in records[process.parse::<usize>().unwrap()] {
                    let pack = &pack;
                    s.spawn(move || {
                        for round in 0..ROUNDS {
                            let data = round.to_string().repeat(1 + round % 50).into_bytes();
                            assert!(put(&build.join(key), &data), "{key}, round {round}");
                            let there = read_pack(pack).unwrap().remove(key).map(|r| r.data);
                            assert_eq!(there, Some(data), "{key}, round {round}");
                        }
                    });
                }
            });
            return;
        }
        let d = std::env::temp_dir().join(format!("slean-pack-at-once-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let build = d.join("ws/.lake/build");
        std::fs::create_dir_all(build.join("lib/lean")).unwrap();
        std::fs::write(build.join("lib/lean/A.slean"), module_pack_bytes()).unwrap();
        // (Windows has no lock that leaves the file's bytes to other handles.)
        let processes = if cfg!(windows) { 1 } else { records.len() };
        let writers: Vec<_> = (0..processes)
            .map(|i| {
                std::process::Command::new(std::env::current_exe().unwrap())
                    .args([
                        "--exact",
                        "lake_traces::tests::records_written_at_once_are_all_there",
                    ])
                    .env(WRITER, format!("{i}:{}", build.display()))
                    .stdout(std::process::Stdio::piped())
                    .stderr(std::process::Stdio::piped())
                    .spawn()
                    .unwrap()
            })
            .collect();
        for w in writers {
            let w = w.wait_with_output().unwrap();
            assert!(w.status.success(), "{}", String::from_utf8_lossy(&w.stdout));
        }
        let there = read_pack(&build.join("lib/lean/A.slean")).unwrap();
        let mut keys = records[..processes].concat();
        keys.sort_unstable();
        assert_eq!(there.keys().collect::<Vec<_>>(), keys);
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 017 FR60: `without_lake_records` leaves out a raw module pack's trailing
    /// `LakeTraces` slot (and any un-truncated tail past a shorter refill) while keeping every
    /// compiled section and `SectionKind::Ilean`.
    #[test]
    fn lake_traces_slot_lies_past_the_modules_sections() {
        let end_of = |bytes: &[u8]| without_lake_records(bytes.to_vec()).len();
        let d = std::env::temp_dir().join(format!("slean-payload-end-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        let ws = b"/tmp/share-checkout-one";
        let pack = d.join("A.slean");
        let base = crate::write::to_bytes(
            crate::format::Profile::Module,
            "t",
            &[
                crate::write::Section {
                    kind: SectionKind::Str,
                    level: 0,
                    rows: 1,
                    bytes: vec![7u8; 100],
                },
                crate::write::Section {
                    kind: SectionKind::Ilean,
                    level: 0,
                    rows: 0,
                    bytes: Vec::new(),
                },
                slot_section(),
            ],
        )
        .0;
        std::fs::write(&pack, base).unwrap();
        // Fill `Ilean` with path-free JSON, then fill `LakeTraces` with a trace naming `ws`.
        let ilean_bytes = br#"{"version":4,"module":"A","directImports":[],"references":{}}"#;
        fill_slot(&pack, SectionKind::Ilean, ilean_bytes, 1).unwrap();
        let mut trace_rec = BTreeMap::new();
        trace_rec.insert(
            "lib/lean/A.trace".to_string(),
            Record {
                mtime: (1, 0),
                data: format!(
                    "{{\"log\":[\"LEAN_PATH={}/lib\"]}}",
                    std::str::from_utf8(ws).unwrap()
                )
                .into_bytes(),
            },
        );
        fill_pack(&pack, &trace_rec).unwrap();
        let bytes = std::fs::read(&pack).unwrap();
        let end = end_of(&bytes);
        assert!(
            end < bytes.len(),
            "LakeTraces must lie past the module's sections"
        );
        assert!(
            !bytes[..end].windows(ws.len()).any(|w| w == ws),
            "LakeTraces workspace path must lie outside scanned prefix"
        );
        assert!(
            bytes[end..].windows(ws.len()).any(|w| w == ws),
            "workspace path is indeed inside LakeTraces"
        );
        assert!(
            bytes[..end]
                .windows(ilean_bytes.len())
                .any(|w| w == ilean_bytes),
            "Ilean section remains inside scanned prefix"
        );
        // Refilling with a shorter trace still excludes the stale tail past `end`.
        trace_rec.get_mut("lib/lean/A.trace").unwrap().data = b"{}".to_vec();
        fill_pack(&pack, &trace_rec).unwrap();
        let bytes2 = std::fs::read(&pack).unwrap();
        let end2 = end_of(&bytes2);
        assert_eq!(end2, end);
        assert!(!bytes2[..end2].windows(ws.len()).any(|w| w == ws));
        // A path embedded in `Ilean` (a real module output) IS caught inside `..end`.
        fill_slot(&pack, SectionKind::Ilean, ws, 1).unwrap();
        let bytes3 = std::fs::read(&pack).unwrap();
        let end3 = end_of(&bytes3);
        assert!(bytes3[..end3].windows(ws.len()).any(|w| w == ws));
        // Non-pack bytes scan whole.
        assert_eq!(end_of(ws), ws.len());
        let _ = std::fs::remove_dir_all(&d);
    }
}
