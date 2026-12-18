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

/// The value table's three sections.
pub fn value_sections(v: &ValueTable) -> [Section; 3] {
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
        put_u32(&mut refs, ref32::encode(r, &mut wide));
    }
    for w in wide {
        put_u64(&mut refs, w);
    }
    [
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
    ]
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
        put_u32(&mut m, 0);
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

/// The whole pack's bytes and its content id.
pub fn to_bytes(profile: Profile, toolchain: &str, sections: &[Section]) -> (Vec<u8>, [u8; 32]) {
    let mut hasher = blake3::Hasher::new();
    for s in sections {
        hasher.update(&(s.kind as u16).to_le_bytes());
        hasher.update(&[s.level]);
        hasher.update(&s.rows.to_le_bytes());
        hasher.update(&(s.bytes.len() as u64).to_le_bytes());
        hasher.update(&s.bytes);
    }
    let id: [u8; 32] = *hasher.finalize().as_bytes();
    let dir_end = HEADER_LEN + sections.len() * DIR_ENTRY_LEN;
    let mut offsets = Vec::with_capacity(sections.len());
    let mut at = align_up(dir_end);
    for s in sections {
        offsets.push(at);
        at = align_up(at + s.bytes.len());
    }
    let mut out = Vec::with_capacity(at);
    out.extend_from_slice(&MAGIC);
    put_u32(&mut out, REVISION);
    out.push(profile as u8);
    out.push(Codec::Raw as u8);
    put_u16(&mut out, 0);
    let mut tc = [0u8; 32];
    let t = toolchain.as_bytes();
    tc[..t.len().min(32)].copy_from_slice(&t[..t.len().min(32)]);
    out.extend_from_slice(&tc);
    out.extend_from_slice(&id);
    put_u32(&mut out, 0); // bases
    put_u32(&mut out, sections.len() as u32);
    out.resize(HEADER_LEN, 0);
    for (s, &off) in sections.iter().zip(&offsets) {
        let start = out.len();
        put_u16(&mut out, s.kind as u16);
        out.push(s.level);
        out.push(Codec::Raw as u8);
        put_u32(&mut out, 0);
        put_u64(&mut out, s.rows);
        put_u64(&mut out, s.bytes.len() as u64);
        put_u64(&mut out, off as u64);
        put_u64(&mut out, s.bytes.len() as u64);
        let sid = blake3::hash(&s.bytes);
        out.extend_from_slice(&sid.as_bytes()[..16]);
        out.resize(start + DIR_ENTRY_LEN, 0);
    }
    for (s, &off) in sections.iter().zip(&offsets) {
        out.resize(off, 0);
        out.extend_from_slice(&s.bytes);
    }
    out.resize(at, 0);
    (out, id)
}
