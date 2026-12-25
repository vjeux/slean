//! Writing a pack: the sections in canonical order, each on a [`SECTION_ALIGN`] boundary, the
//! directory, and the header with the content id (BLAKE3-256 of every section's bytes in
//! directory order).

use crate::format::*;
use crate::tables::{DeclTables, ListTable, ValueTable};

/// One section ready to write.
pub struct Section {
    pub kind: SectionKind,
    pub level: u8,
    pub rows: u64,
    pub bytes: Vec<u8>,
}

fn put_u16(b: &mut Vec<u8>, v: u16) {
    b.extend_from_slice(&v.to_le_bytes());
}
fn put_u32(b: &mut Vec<u8>, v: u32) {
    b.extend_from_slice(&v.to_le_bytes());
}
fn put_u64(b: &mut Vec<u8>, v: u64) {
    b.extend_from_slice(&v.to_le_bytes());
}

/// The value table's three sections; an error for a reference to a row past the 29 bits a
/// reference has ([`ref32`], spec 017 FR71).
pub fn value_sections(v: &ValueTable) -> Result<[Section; 3], crate::raw::Error> {
    // 12-byte rows: kind, tag, 0 u16, refs_at, scalars_at. A row's references run to the next
    // row's `refs_at` (the reference count for the last one), its scalars likewise.
    let mut rows = Vec::with_capacity(v.rows.len() * VALUE_ROW_LEN);
    for r in &v.rows {
        rows.push(r.kind);
        rows.push(r.tag);
        put_u16(&mut rows, 0);
        put_u32(&mut rows, r.refs_at);
        put_u32(&mut rows, r.scalars_at);
    }
    let mut wide = Vec::new();
    let mut refs = Vec::with_capacity(v.refs.len() * 4);
    for &w in &v.refs {
        let r = Ref::decode(w).expect("a ref");
        put_u32(&mut refs, ref32::encode(r, &mut wide, v.most.refs)?);
    }
    for w in wide {
        put_u64(&mut refs, w);
    }
    Ok([
        Section {
            kind: SectionKind::Value,
            level: 0,
            rows: v.rows.len() as u64,
            bytes: rows,
        },
        Section {
            kind: SectionKind::ValueRefs,
            level: 0,
            rows: v.refs.len() as u64,
            bytes: refs,
        },
        Section {
            kind: SectionKind::ValueScalars,
            level: 0,
            rows: v.scalars.len() as u64,
            bytes: v.scalars.clone(),
        },
    ])
}

/// The list table's section: `len + 1` u32 offsets, then the ids.
pub fn list_section(l: &ListTable) -> Section {
    let mut b = Vec::with_capacity((l.offsets.len() + l.ids.len()) * 4);
    for &o in &l.offsets {
        put_u32(&mut b, o);
    }
    for &i in &l.ids {
        put_u32(&mut b, i);
    }
    Section {
        kind: SectionKind::List,
        level: 0,
        rows: l.len() as u64,
        bytes: b,
    }
}

/// The constant and module sections.
pub fn decl_sections(d: &DeclTables) -> [Section; 2] {
    let mut c = Vec::with_capacity(d.consts.len() * CONST_ROW_LEN);
    for r in &d.consts {
        put_u32(&mut c, r.name);
        c.push(r.kind);
        c.push(r.flags);
        c.push(r.level);
        c.push(0);
        put_u32(&mut c, r.level_params);
        put_u32(&mut c, r.ty);
        put_u32(&mut c, r.value);
        put_u32(&mut c, r.extra);
        put_u32(&mut c, r.module);
        put_u32(&mut c, 0);
    }
    let mut m = Vec::with_capacity(d.modules.len() * MODULE_ROW_LEN);
    for r in &d.modules {
        put_u32(&mut m, r.name);
        put_u32(&mut m, r.is_module as u32);
        put_u32(&mut m, r.imports);
        for (s, e) in r.consts {
            put_u32(&mut m, s);
            put_u32(&mut m, e);
        }
        put_u32(&mut m, r.extra_const_names);
        for e in r.entries {
            put_u32(&mut m, e);
        }
        for i in r.ir {
            put_u32(&mut m, i);
        }
        put_u32(&mut m, r.package);
    }
    [
        Section {
            kind: SectionKind::Const,
            level: 0,
            rows: d.consts.len() as u64,
            bytes: c,
        },
        Section {
            kind: SectionKind::Module,
            level: 0,
            rows: d.modules.len() as u64,
            bytes: m,
        },
    ]
}

fn align_up(n: usize) -> usize {
    n.div_ceil(SECTION_ALIGN) * SECTION_ALIGN
}

/// A pack's content id: BLAKE3-256 of its profile and toolchain, then each raw section's kind,
/// level, rows, length and own digest ([`slean_base::hash::digest`]), in directory order. A compact
/// pack ([`crate::compact`]) records its raw sections' id, so the id is the same in every
/// encoding; each section is hashed once (its directory id is its hash's first 16 bytes), on a
/// thread each ([`section_hashes`]), and the id covers every byte of the header that is not
/// padding or derived from the directory.
pub fn content_id_of<'a>(
    profile: u8,
    toolchain: &[u8; 32],
    sections: impl IntoIterator<Item = (SectionKind, u8, u64, u64, &'a [u8; 32])>,
) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(&[profile]);
    hasher.update(toolchain);
    // (what the packs of two sleans hold is never taken for one another: spec 017 FR73)
    hasher.update(slean_base::made::number());
    for (kind, level, rows, len, hash) in sections {
        if !kind.in_content_id() {
            continue;
        }
        hasher.update(&(kind as u16).to_le_bytes());
        hasher.update(&[level]);
        hasher.update(&rows.to_le_bytes());
        hasher.update(&len.to_le_bytes());
        hasher.update(hash);
    }
    *hasher.finalize().as_bytes()
}

/// For tests and checks alone (the feature `testing`): the bytes of a raw pack that was changed on purpose, with its ids made right again, each section's in the directory
/// and then the content id, so that what reads a pack is asked and not only the door (spec 017 FR74). A pack whose header or directory
/// doesn't read any more is left as it is: it's refused at the door either way.
#[cfg(feature = "testing")]
pub fn sealed_again(bytes: Vec<u8>) -> Vec<u8> {
    use crate::format::{DIR_ENTRY_LEN, HEADER_LEN};
    let Ok(pack) = crate::raw::Pack::of_bytes(bytes.clone()) else {
        return bytes;
    };
    let mut b = bytes;
    let hashes: Vec<[u8; 32]> = pack
        .sections
        .iter()
        .map(|s| slean_base::hash::digest(&b[s.range.clone()]))
        .collect();
    for (i, h) in hashes.iter().enumerate() {
        // (a directory entry's id is its section's digest's first 16 bytes, at its byte 40)
        let at = HEADER_LEN + i * DIR_ENTRY_LEN + 40;
        b[at..at + 16].copy_from_slice(&h[..16]);
    }
    let mut toolchain = [0u8; 32];
    toolchain.copy_from_slice(&b[16..48]);
    let sections = pack.sections.iter().zip(&hashes);
    let id = content_id_of(
        b[12],
        &toolchain,
        sections.map(|(s, h)| (s.kind, s.level, s.rows, s.logical, h)),
    );
    b[48..80].copy_from_slice(&id);
    b
}

/// The digest of each section, on a thread each (the process's kept ones, spec 044 FR28).
pub fn section_hashes<'a>(sections: impl IntoIterator<Item = &'a [u8]>) -> Vec<[u8; 32]> {
    let sections: Vec<&[u8]> = sections.into_iter().collect();
    slean_base::concurrency::par_map(sections.len(), |i| slean_base::hash::digest(sections[i]))
}

/// A section as the directory places it: its stored bytes, and (for a compact section) the
/// raw section's length and id.
pub struct Placed<'a> {
    pub kind: SectionKind,
    pub level: u8,
    pub codec: Codec,
    pub rows: u64,
    /// The raw section's length.
    pub logical: u64,
    /// The raw section's id (the first 16 bytes of its BLAKE3 hash).
    pub id: [u8; 16],
    pub bytes: &'a [u8],
}

/// Where sections of these stored lengths start in a pack (each on a [`SECTION_ALIGN`]
/// boundary after the header and the directory), and the pack's length.
pub fn layout(lens: &[usize]) -> (Vec<usize>, usize) {
    let dir_end = HEADER_LEN + lens.len() * DIR_ENTRY_LEN;
    let mut offsets = Vec::with_capacity(lens.len());
    let mut at = align_up(dir_end);
    for &l in lens {
        offsets.push(at);
        at = align_up(at + l);
    }
    (offsets, at)
}

/// A directory entry: a section's kind, level, codec, rows, raw and stored lengths, and id.
pub struct Entry {
    pub kind: SectionKind,
    pub level: u8,
    pub codec: Codec,
    pub rows: u64,
    pub logical: u64,
    pub stored: u64,
    pub id: [u8; 16],
}

/// A pack's header (`profile`, `encoding`, `toolchain`, the content id `id`, this slean's number) and
/// directory, for sections at `offsets` ([`layout`]): the first `HEADER_LEN + n * DIR_ENTRY_LEN` bytes.
pub fn head(
    profile: u8,
    encoding: Codec,
    toolchain: &[u8; 32],
    id: &[u8; 32],
    sections: &[Entry],
    offsets: &[usize],
) -> Vec<u8> {
    let mut out = Vec::with_capacity(HEADER_LEN + sections.len() * DIR_ENTRY_LEN);
    out.extend_from_slice(&MAGIC);
    put_u32(&mut out, REVISION);
    out.push(profile);
    out.push(encoding as u8);
    put_u16(&mut out, 0);
    out.extend_from_slice(toolchain);
    out.extend_from_slice(id);
    put_u32(&mut out, 0);
    put_u32(&mut out, sections.len() as u32);
    debug_assert_eq!(out.len(), MADE_AT);
    out.extend_from_slice(slean_base::made::number());
    out.resize(HEADER_LEN, 0);
    for (s, &off) in sections.iter().zip(offsets) {
        let start = out.len();
        put_u16(&mut out, s.kind as u16);
        out.push(s.level);
        out.push(s.codec as u8);
        put_u32(&mut out, 0);
        put_u64(&mut out, s.rows);
        put_u64(&mut out, s.logical);
        put_u64(&mut out, off as u64);
        put_u64(&mut out, s.stored);
        out.extend_from_slice(&s.id);
        out.resize(start + DIR_ENTRY_LEN, 0);
    }
    out
}

/// The bytes of a pack: the header (`profile`, `encoding`, `toolchain`, the content id `id`),
/// the directory, then each section on a [`SECTION_ALIGN`] boundary.
pub fn container(
    profile: u8,
    encoding: Codec,
    toolchain: &[u8; 32],
    id: &[u8; 32],
    sections: &[Placed<'_>],
) -> Vec<u8> {
    let lens: Vec<usize> = sections.iter().map(|s| s.bytes.len()).collect();
    let (offsets, at) = layout(&lens);
    let entries: Vec<Entry> = sections
        .iter()
        .map(|s| Entry {
            kind: s.kind,
            level: s.level,
            codec: s.codec,
            rows: s.rows,
            logical: s.logical,
            stored: s.bytes.len() as u64,
            id: s.id,
        })
        .collect();
    let mut out = head(profile, encoding, toolchain, id, &entries, &offsets);
    out.reserve(at - out.len());
    for (s, &off) in sections.iter().zip(&offsets) {
        out.resize(off, 0);
        out.extend_from_slice(s.bytes);
    }
    out.resize(at, 0);
    out
}

/// The 16-byte id of a raw section's bytes (its digest's first 16).
pub fn section_id(bytes: &[u8]) -> [u8; 16] {
    slean_base::hash::digest(bytes)[..16]
        .try_into()
        .expect("16 bytes")
}

/// The whole pack's bytes and its content id.
pub fn to_bytes(profile: Profile, toolchain: &str, sections: &[Section]) -> (Vec<u8>, [u8; 32]) {
    let mut tc = [0u8; 32];
    let t = toolchain.as_bytes();
    tc[..t.len().min(32)].copy_from_slice(&t[..t.len().min(32)]);
    bytes_as(profile as u8, &tc, sections)
}

/// [`to_bytes`], with the profile and the toolchain as a pack's header has them.
#[cfg(not(feature = "testing"))]
pub(crate) fn bytes_as(profile: u8, tc: &[u8; 32], sections: &[Section]) -> (Vec<u8>, [u8; 32]) {
    bytes_of(profile, tc, sections)
}

/// For tests and checks (the feature `testing`): a pack of sections that were changed on purpose, its content id right.
#[cfg(feature = "testing")]
pub fn bytes_as(profile: u8, tc: &[u8; 32], sections: &[Section]) -> (Vec<u8>, [u8; 32]) {
    bytes_of(profile, tc, sections)
}

fn bytes_of(profile: u8, tc: &[u8; 32], sections: &[Section]) -> (Vec<u8>, [u8; 32]) {
    let hashes = section_hashes(sections.iter().map(|s| s.bytes.as_slice()));
    let id = content_id_of(
        profile,
        tc,
        sections
            .iter()
            .zip(&hashes)
            .map(|(s, h)| (s.kind, s.level, s.rows, s.bytes.len() as u64, h)),
    );
    let placed: Vec<Placed<'_>> = sections
        .iter()
        .zip(&hashes)
        .map(|(s, h)| Placed {
            kind: s.kind,
            level: s.level,
            codec: Codec::Raw,
            rows: s.rows,
            logical: s.bytes.len() as u64,
            id: h[..16].try_into().expect("16 bytes"),
            bytes: &s.bytes,
        })
        .collect();
    (container(profile, Codec::Raw, tc, &id, &placed), id)
}
