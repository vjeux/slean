//! Writing a [`Frozen`] store to bytes and mapping it back without copying the node arrays,
//! so that a database of a whole library opens in milliseconds (slean-db embeds this format).
//!
//! Layout (little-endian, every section 4096-byte aligned):
//!
//! ```text
//! header: magic "SLTERMv4", u32 0x01020304, u32 `HASH_VERSION`, u32 layout sizes (name,
//!         level, expr nodes),
//!         u32 counts per kind (8), u32 section count, then (offset u64, len u64) per section
//! names, levels, exprs   node arrays, raw `#[repr(C)]` records, padded to whole chunks
//! str entries, arena     `StrEntry` records (offset u64, len u32, 0 u32, hash u64) padded to
//!                        whole chunks, offset u64::MAX for unused slots; then the bytes
//! list entries, arena    `ListEntry` records (byte offset u64, len u32, flags u8, 3 zero
//!                        bytes, hash u64) padded likewise; then the `LevelId`s
//! nats, mdatas, syntaxes encoded records, decoded when the store is opened (they are few)
//! indexes (one per kind) open-addressing tables of (hash >> 32 as u32, id + 1 as u32)
//! ```
//!
//! Opening checks the header and section bounds, maps the node arrays and the string and
//! level-list entries in place (reads add the arena address to their offsets, see
//! `StrEntry::as_str_in`), and decodes the boxed objects; it touches no per-object data.
//! [`Frozen::validate`] checks every arena offset, every string's UTF-8 and every child id: run
//! it on files that were not written by this process's own tools.

use crate::chunked::{CHUNK_LEN, Chunked};
use crate::ids::*;
use crate::mdata::{DataValue, KVMap, NatValue, Preresolved, SourceInfo, Substring, SyntaxNode};
use crate::node::*;
use crate::store::{
    BoxEntry, Data, Frozen, FrozenIndex, K_EXPR, K_LEVEL, K_LIST, K_MDATA, K_NAME, K_NAT, K_STR,
    K_SYNTAX, KINDS, ListEntry, StrEntry,
};
use num_bigint::BigUint;
use std::io::{self, Write};
use std::sync::Arc;
use std::sync::atomic::AtomicU32;

/// v4 (Dec 12, 2026): expression nodes keep their support in `d` (spec 014 DEC-9).
const MAGIC: &[u8; 8] = b"SLTERMv4";
const ENDIAN: u32 = 0x0102_0304;
const ALIGN: usize = 4096;

const S_NAMES: usize = 0;
const S_LEVELS: usize = 1;
const S_EXPRS: usize = 2;
const S_STR_ENTRIES: usize = 3;
const S_STR_ARENA: usize = 4;
const S_LIST_ENTRIES: usize = 5;
const S_LIST_ARENA: usize = 6;
const S_NATS: usize = 7;
const S_MDATAS: usize = 8;
const S_SYNTAXES: usize = 9;
const S_INDEX: usize = 10;
const SECTIONS: usize = S_INDEX + KINDS;

/// The offset of an unused string or level-list slot in a mapped store.
const HOLE: u64 = u64::MAX;

const _: () = assert!(
    std::mem::size_of::<StrEntry>() == 24
        && std::mem::offset_of!(StrEntry, len) == 8
        && std::mem::offset_of!(StrEntry, hash) == 16
);
const _: () = assert!(
    std::mem::size_of::<ListEntry>() == 24
        && std::mem::offset_of!(ListEntry, len) == 8
        && std::mem::offset_of!(ListEntry, flags) == 12
        && std::mem::offset_of!(ListEntry, hash) == 16
);

/// Ids rounded up to whole chunks.
fn padded(c: u32) -> usize {
    (c as usize).div_ceil(CHUNK_LEN) * CHUNK_LEN
}

/// Whether a string entry is an unused slot (`base`: see `StrEntry::as_str_in`).
fn str_hole(e: &StrEntry, base: *const u8) -> bool {
    if base.is_null() {
        e.ptr.is_null()
    } else {
        e.ptr as usize as u64 == HOLE
    }
}

/// Whether a level-list entry is an unused slot.
fn list_hole(e: &ListEntry, base: *const u8) -> bool {
    if base.is_null() {
        e.ptr.is_null()
    } else {
        e.ptr as usize as u64 == HOLE
    }
}

/// The bytes a mapped store points into (an `Mmap`, a `Vec<u8>`, ...).
pub type Backing = Arc<dyn AsRef<[u8]> + Send + Sync>;

/// Number of ids reserved per kind (an upper bound on the objects: unused slots are holes).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TermCounts {
    /// Names.
    pub names: u32,
    /// Strings.
    pub strs: u32,
    /// Universe levels.
    pub levels: u32,
    /// Lists of universe levels.
    pub level_lists: u32,
    /// Expressions.
    pub exprs: u32,
    /// Natural numbers of at least 64 bits.
    pub nats: u32,
    /// Metadata maps.
    pub mdatas: u32,
    /// Syntax nodes.
    pub syntaxes: u32,
}

/// An open-addressing table of ids in a mapped store.
pub(crate) struct FlatIndex {
    slots: *const [u32; 2],
    mask: usize,
}

// SAFETY: the slots are immutable memory kept alive by the store's backing.
unsafe impl Send for FlatIndex {}
unsafe impl Sync for FlatIndex {}

impl FlatIndex {
    #[inline]
    pub(crate) fn find(&self, hash: u64, eq: impl Fn(u32) -> bool) -> Option<u32> {
        let tag = (hash >> 32) as u32;
        let mut i = hash as usize & self.mask;
        loop {
            // SAFETY: `i <= mask` and the table has `mask + 1` slots (checked at open).
            let [t, idp1] = unsafe { *self.slots.add(i) };
            if idp1 == 0 {
                return None;
            }
            if t == tag && eq(idp1 - 1) {
                return Some(idp1 - 1);
            }
            i = (i + 1) & self.mask;
        }
    }
}

fn pad_to(out: &mut Vec<u8>, align: usize) {
    out.resize(out.len().next_multiple_of(align), 0);
}

fn put_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn put_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn put_var(out: &mut Vec<u8>, mut v: u64) {
    while v >= 0x80 {
        out.push((v as u8) | 0x80);
        v >>= 7;
    }
    out.push(v as u8);
}

/// The raw bytes of `n` records of `T`, padded with zeroed records to whole chunks.
fn node_bytes<T: Copy>(table: &Chunked<T>, n: u32, out: &mut Vec<u8>) {
    let padded = (n as usize).div_ceil(CHUNK_LEN) * CHUNK_LEN;
    let size = std::mem::size_of::<T>();
    let start = out.len();
    out.reserve(padded * size);
    table.for_each_slot(n, |_, e| {
        // SAFETY: `T` is a plain `#[repr(C)]` record of integers without padding bytes that
        // matter (zeroed slots are written as zeros), viewed as bytes.
        let b = unsafe { std::slice::from_raw_parts(e as *const T as *const u8, size) };
        out.extend_from_slice(b);
    });
    out.resize(start + padded * size, 0);
}

fn nat_value(out: &mut Vec<u8>, v: NatValue) {
    match v {
        NatValue::Small(x) => {
            out.push(0);
            put_var(out, x);
        }
        NatValue::Big(id) => {
            out.push(1);
            put_var(out, u64::from(id.0));
        }
    }
}

fn substring(out: &mut Vec<u8>, s: &Substring) {
    put_var(out, u64::from(s.str.0));
    put_var(out, s.start);
    put_var(out, s.stop);
}

fn source_info(out: &mut Vec<u8>, i: &SourceInfo) {
    match i {
        SourceInfo::Original {
            leading,
            pos,
            trailing,
            end_pos,
        } => {
            out.push(0);
            substring(out, leading);
            put_var(out, *pos);
            substring(out, trailing);
            put_var(out, *end_pos);
        }
        SourceInfo::Synthetic {
            pos,
            end_pos,
            canonical,
        } => {
            out.push(1);
            put_var(out, *pos);
            put_var(out, *end_pos);
            out.push(*canonical as u8);
        }
        SourceInfo::None => out.push(2),
    }
}

impl Frozen {
    /// Whether the store was opened from a mapped file ([`Frozen::open_mapped`]).
    pub fn is_mapped(&self) -> bool {
        self.backing.is_some()
    }

    /// The number of ids reserved per kind.
    pub fn counts(&self) -> TermCounts {
        let d = &self.data;
        TermCounts {
            names: d.len(K_NAME),
            strs: d.len(K_STR),
            levels: d.len(K_LEVEL),
            level_lists: d.len(K_LIST),
            exprs: d.len(K_EXPR),
            nats: d.len(K_NAT),
            mdatas: d.len(K_MDATA),
            syntaxes: d.len(K_SYNTAX),
        }
    }

    /// Serialize the store (see the module documentation for the layout).
    pub fn write_to(&self, w: &mut impl Write) -> io::Result<()> {
        w.write_all(&self.to_bytes())
    }

    /// The serialized store.
    pub fn to_bytes(&self) -> Vec<u8> {
        let d = &self.data;
        let n: [u32; KINDS] = std::array::from_fn(|k| d.len(k));
        let mut sections: Vec<Vec<u8>> = vec![Vec::new(); SECTIONS];

        node_bytes(&d.names, n[K_NAME], &mut sections[S_NAMES]);
        node_bytes(&d.levels, n[K_LEVEL], &mut sections[S_LEVELS]);
        node_bytes(&d.exprs, n[K_EXPR], &mut sections[S_EXPRS]);

        // String and level-list entries in their `#[repr(C)]` layout, with arena offsets in
        // place of pointers (`HOLE` for unused slots), padded to whole chunks.
        {
            let mut e = Vec::with_capacity(padded(n[K_STR]) * 24);
            let mut a = Vec::new();
            d.strs.for_each_slot(n[K_STR], |_, s| {
                if str_hole(s, d.str_base) {
                    put_u64(&mut e, HOLE);
                    put_u32(&mut e, 0);
                    put_u32(&mut e, 0);
                    put_u64(&mut e, 0);
                } else {
                    put_u64(&mut e, a.len() as u64);
                    put_u32(&mut e, s.len);
                    put_u32(&mut e, 0);
                    put_u64(&mut e, s.hash);
                    a.extend_from_slice(s.as_str_in(d.str_base).as_bytes());
                }
            });
            e.resize(padded(n[K_STR]) * 24, 0);
            sections[S_STR_ENTRIES] = e;
            sections[S_STR_ARENA] = a;
        }
        {
            let mut e = Vec::with_capacity(padded(n[K_LIST]) * 24);
            let mut a: Vec<u8> = Vec::new();
            d.lists.for_each_slot(n[K_LIST], |_, l| {
                if list_hole(l, d.list_base) {
                    put_u64(&mut e, HOLE);
                    put_u32(&mut e, 0);
                    put_u32(&mut e, 0);
                    put_u64(&mut e, 0);
                } else {
                    put_u64(&mut e, a.len() as u64);
                    put_u32(&mut e, l.len);
                    put_u32(&mut e, u32::from(l.flags));
                    put_u64(&mut e, l.hash);
                    for id in l.as_slice_in(d.list_base) {
                        put_u32(&mut a, id.0);
                    }
                }
            });
            e.resize(padded(n[K_LIST]) * 24, 0);
            sections[S_LIST_ENTRIES] = e;
            sections[S_LIST_ARENA] = a;
        }
        {
            let out = &mut sections[S_NATS];
            d.nats.for_each_slot(n[K_NAT], |_, b| {
                if b.ptr.is_null() {
                    out.push(0);
                } else {
                    out.push(1);
                    put_u64(out, b.hash);
                    let limbs: Vec<u64> = b.get().iter_u64_digits().collect();
                    put_var(out, limbs.len() as u64);
                    for l in limbs {
                        put_u64(out, l);
                    }
                }
            });
        }
        {
            let out = &mut sections[S_MDATAS];
            d.mdatas.for_each_slot(n[K_MDATA], |_, b| {
                if b.ptr.is_null() {
                    out.push(0);
                    return;
                }
                out.push(1);
                put_u64(out, b.hash);
                let m = b.get();
                put_var(out, m.0.len() as u64);
                for (k, v) in &m.0 {
                    put_var(out, u64::from(k.0));
                    match v {
                        DataValue::String(s) => {
                            out.push(0);
                            put_var(out, u64::from(s.0));
                        }
                        DataValue::Bool(b) => {
                            out.push(1);
                            out.push(*b as u8);
                        }
                        DataValue::Name(x) => {
                            out.push(2);
                            put_var(out, u64::from(x.0));
                        }
                        DataValue::Nat(x) => {
                            out.push(3);
                            nat_value(out, *x);
                        }
                        DataValue::Int { neg, mag } => {
                            out.push(4);
                            out.push(*neg as u8);
                            nat_value(out, *mag);
                        }
                        DataValue::Syntax(s) => {
                            out.push(5);
                            put_var(out, u64::from(s.0));
                        }
                    }
                }
            });
        }
        {
            let out = &mut sections[S_SYNTAXES];
            d.syntaxes.for_each_slot(n[K_SYNTAX], |_, b| {
                if b.ptr.is_null() {
                    out.push(0);
                    return;
                }
                out.push(1);
                put_u64(out, b.hash);
                match b.get() {
                    SyntaxNode::Missing => out.push(0),
                    SyntaxNode::Node { info, kind, args } => {
                        out.push(1);
                        source_info(out, info);
                        put_var(out, u64::from(kind.0));
                        put_var(out, args.len() as u64);
                        for a in args {
                            put_var(out, u64::from(a.0));
                        }
                    }
                    SyntaxNode::Atom { info, val } => {
                        out.push(2);
                        source_info(out, info);
                        put_var(out, u64::from(val.0));
                    }
                    SyntaxNode::Ident {
                        info,
                        raw_val,
                        val,
                        preresolved,
                    } => {
                        out.push(3);
                        source_info(out, info);
                        substring(out, raw_val);
                        put_var(out, u64::from(val.0));
                        put_var(out, preresolved.len() as u64);
                        for p in preresolved {
                            match p {
                                Preresolved::Namespace(x) => {
                                    out.push(0);
                                    put_var(out, u64::from(x.0));
                                }
                                Preresolved::Decl(x, fs) => {
                                    out.push(1);
                                    put_var(out, u64::from(x.0));
                                    put_var(out, fs.len() as u64);
                                    for f in fs {
                                        put_var(out, u64::from(f.0));
                                    }
                                }
                            }
                        }
                    }
                }
            });
        }
        // Indexes: every non-hole id by its stored hash.
        for (k, sec) in sections[S_INDEX..].iter_mut().enumerate() {
            let mut hashes: Vec<(u32, u64)> = Vec::new();
            match k {
                K_NAME => d.names.for_each_slot(n[k], |i, x| {
                    if !x.is_hole() {
                        hashes.push((i, x.hash));
                    }
                }),
                K_STR => d.strs.for_each_slot(n[k], |i, x| {
                    if !str_hole(x, d.str_base) {
                        hashes.push((i, x.hash));
                    }
                }),
                K_LEVEL => d.levels.for_each_slot(n[k], |i, x| {
                    if x.kind() != LevelKind::Hole {
                        hashes.push((i, x.hash()));
                    }
                }),
                K_LIST => d.lists.for_each_slot(n[k], |i, x| {
                    if !list_hole(x, d.list_base) {
                        hashes.push((i, x.hash));
                    }
                }),
                K_EXPR => d.exprs.for_each_slot(n[k], |i, x| {
                    if !x.is_hole() {
                        hashes.push((i, x.hash()));
                    }
                }),
                K_NAT => d.nats.for_each_slot(n[k], |i, x| {
                    if !x.ptr.is_null() {
                        hashes.push((i, x.hash));
                    }
                }),
                K_MDATA => d.mdatas.for_each_slot(n[k], |i, x| {
                    if !x.ptr.is_null() {
                        hashes.push((i, x.hash));
                    }
                }),
                _ => d.syntaxes.for_each_slot(n[k], |i, x| {
                    if !x.ptr.is_null() {
                        hashes.push((i, x.hash));
                    }
                }),
            }
            // Load factor at most 0.8, at least 0.4 (linear probing on 8-byte slots).
            let cap = (hashes.len() + hashes.len() / 4)
                .max(16)
                .next_power_of_two();
            let mask = cap - 1;
            let mut slots = vec![[0u32; 2]; cap];
            for (id, h) in hashes {
                let mut i = h as usize & mask;
                while slots[i][1] != 0 {
                    i = (i + 1) & mask;
                }
                slots[i] = [(h >> 32) as u32, id + 1];
            }
            sec.reserve(cap * 8);
            for [t, idp1] in slots {
                put_u32(sec, t);
                put_u32(sec, idp1);
            }
        }

        // Header, then the sections.
        let mut out = Vec::new();
        out.extend_from_slice(MAGIC);
        put_u32(&mut out, ENDIAN);
        put_u32(&mut out, crate::hash::HASH_VERSION);
        put_u32(&mut out, std::mem::size_of::<NameNode>() as u32);
        put_u32(&mut out, std::mem::size_of::<LevelNode>() as u32);
        put_u32(&mut out, std::mem::size_of::<ExprNode>() as u32);
        for &c in &n {
            put_u32(&mut out, c);
        }
        put_u32(&mut out, SECTIONS as u32);
        let table = out.len();
        out.resize(table + SECTIONS * 16, 0);
        for (i, s) in sections.iter().enumerate() {
            pad_to(&mut out, ALIGN);
            let off = out.len() as u64;
            out[table + 16 * i..table + 16 * i + 8].copy_from_slice(&off.to_le_bytes());
            out[table + 16 * i + 8..table + 16 * i + 16]
                .copy_from_slice(&(s.len() as u64).to_le_bytes());
            out.extend_from_slice(s);
        }
        out
    }

    /// Map a store written by [`Frozen::write_to`]. The node arrays and the indexes stay in
    /// `bytes`, which must be aligned to 8 bytes (a file mapping is page-aligned).
    pub fn open_mapped(bytes: Backing) -> Result<Frozen, String> {
        let b: &[u8] = (*bytes).as_ref();
        let err = |m: &str| format!("slean-term store: {m}");
        if b.len() >= 64 && b[..6] == MAGIC[..6] && b[..8] != MAGIC[..] {
            return Err(err(&format!(
                "written in format {}, this build reads {}: rebuild the file",
                String::from_utf8_lossy(&b[6..8]),
                String::from_utf8_lossy(&MAGIC[6..8])
            )));
        }
        if b.len() < 64 || &b[..8] != MAGIC {
            return Err(err("not a store file"));
        }
        if b.as_ptr() as usize % 8 != 0 {
            return Err(err("bytes are not 8-byte aligned"));
        }
        let u32_at = |o: usize| u32::from_le_bytes(b[o..o + 4].try_into().unwrap());
        let u64_at = |o: usize| u64::from_le_bytes(b[o..o + 8].try_into().unwrap());
        if u32_at(8) != ENDIAN {
            return Err(err("byte order"));
        }
        if u32_at(12) != crate::hash::HASH_VERSION {
            return Err(err(&format!(
                "written with hash version {}, this build uses {}: rebuild the file",
                u32_at(12),
                crate::hash::HASH_VERSION
            )));
        }
        if u32_at(16) as usize != std::mem::size_of::<NameNode>()
            || u32_at(20) as usize != std::mem::size_of::<LevelNode>()
            || u32_at(24) as usize != std::mem::size_of::<ExprNode>()
        {
            return Err(err("node layout differs from this build"));
        }
        let n: [u32; KINDS] = std::array::from_fn(|k| u32_at(28 + 4 * k));
        if n.iter().any(|&c| c >= LOCAL_BIT) {
            return Err(err("count out of range"));
        }
        let nsec = u32_at(28 + 4 * KINDS) as usize;
        if nsec != SECTIONS {
            return Err(err("section count"));
        }
        let table = 32 + 4 * KINDS;
        if b.len() < table + SECTIONS * 16 {
            return Err(err("truncated section table"));
        }
        let mut sec: Vec<&[u8]> = Vec::with_capacity(SECTIONS);
        for i in 0..SECTIONS {
            let off = u64_at(table + 16 * i) as usize;
            let len = u64_at(table + 16 * i + 8) as usize;
            if off % 8 != 0 || off.checked_add(len).is_none_or(|e| e > b.len()) {
                return Err(err("section out of bounds"));
            }
            sec.push(&b[off..off + len]);
        }
        let check = |s: &[u8], c: u32, size: usize, what: &str| -> Result<(), String> {
            if s.len() != padded(c) * size {
                return Err(err(&format!("{what} section size")));
            }
            Ok(())
        };
        check(
            sec[S_NAMES],
            n[K_NAME],
            std::mem::size_of::<NameNode>(),
            "name",
        )?;
        check(
            sec[S_LEVELS],
            n[K_LEVEL],
            std::mem::size_of::<LevelNode>(),
            "level",
        )?;
        check(
            sec[S_EXPRS],
            n[K_EXPR],
            std::mem::size_of::<ExprNode>(),
            "expr",
        )?;
        if sec[S_STR_ENTRIES].len() != padded(n[K_STR]) * 24
            || sec[S_LIST_ENTRIES].len() != padded(n[K_LIST]) * 24
            || sec[S_LIST_ARENA].len() % 4 != 0
        {
            return Err(err("entry section size"));
        }

        // Strings and level lists: the entries are mapped as they are, holding offsets into
        // the arenas (checked by `validate`, not here, so that opening touches neither).
        let strs = Chunked::mapped(sec[S_STR_ENTRIES].as_ptr() as *const StrEntry, n[K_STR]);
        let lists = Chunked::mapped(sec[S_LIST_ENTRIES].as_ptr() as *const ListEntry, n[K_LIST]);
        let arena_lens = [sec[S_STR_ARENA].len(), sec[S_LIST_ARENA].len()];

        let mut r = Reader {
            b: sec[S_NATS],
            pos: 0,
        };
        let nats = Chunked::<BoxEntry<BigUint>>::new();
        for i in 0..n[K_NAT] {
            if r.byte()? == 0 {
                continue;
            }
            let hash = r.u64()?;
            let k = r.var()? as usize;
            let mut limbs = Vec::with_capacity(k.min(1 << 20));
            for _ in 0..k {
                limbs.push(r.u64()?);
            }
            nats.write(i, BoxEntry::new(crate::terms::nat_from_limbs(&limbs), hash));
        }
        let mut r = Reader {
            b: sec[S_MDATAS],
            pos: 0,
        };
        let mdatas = Chunked::<BoxEntry<KVMap>>::new();
        for i in 0..n[K_MDATA] {
            if r.byte()? == 0 {
                continue;
            }
            let hash = r.u64()?;
            let k = r.var()? as usize;
            let mut kvs = Vec::with_capacity(k.min(1 << 16));
            for _ in 0..k {
                let key = NameId(r.id()?);
                let v = match r.byte()? {
                    0 => DataValue::String(StrId(r.id()?)),
                    1 => DataValue::Bool(r.byte()? != 0),
                    2 => DataValue::Name(NameId(r.id()?)),
                    3 => DataValue::Nat(r.nat_value()?),
                    4 => {
                        let neg = r.byte()? != 0;
                        DataValue::Int {
                            neg,
                            mag: r.nat_value()?,
                        }
                    }
                    5 => DataValue::Syntax(SyntaxId(r.id()?)),
                    _ => return Err(err("data value tag")),
                };
                kvs.push((key, v));
            }
            mdatas.write(i, BoxEntry::new(KVMap(kvs), hash));
        }
        let mut r = Reader {
            b: sec[S_SYNTAXES],
            pos: 0,
        };
        let syntaxes = Chunked::<BoxEntry<SyntaxNode>>::new();
        for i in 0..n[K_SYNTAX] {
            if r.byte()? == 0 {
                continue;
            }
            let hash = r.u64()?;
            let node = match r.byte()? {
                0 => SyntaxNode::Missing,
                1 => {
                    let info = r.source_info()?;
                    let kind = NameId(r.id()?);
                    let k = r.var()? as usize;
                    let mut args = Vec::with_capacity(k.min(1 << 16));
                    for _ in 0..k {
                        args.push(SyntaxId(r.id()?));
                    }
                    SyntaxNode::Node { info, kind, args }
                }
                2 => {
                    let info = r.source_info()?;
                    SyntaxNode::Atom {
                        info,
                        val: StrId(r.id()?),
                    }
                }
                3 => {
                    let info = r.source_info()?;
                    let raw_val = r.substring()?;
                    let val = NameId(r.id()?);
                    let k = r.var()? as usize;
                    let mut preresolved = Vec::with_capacity(k.min(1 << 16));
                    for _ in 0..k {
                        preresolved.push(match r.byte()? {
                            0 => Preresolved::Namespace(NameId(r.id()?)),
                            1 => {
                                let x = NameId(r.id()?);
                                let m = r.var()? as usize;
                                let mut fs = Vec::with_capacity(m.min(1 << 16));
                                for _ in 0..m {
                                    fs.push(StrId(r.id()?));
                                }
                                Preresolved::Decl(x, fs)
                            }
                            _ => return Err(err("preresolved tag")),
                        });
                    }
                    SyntaxNode::Ident {
                        info,
                        raw_val,
                        val,
                        preresolved,
                    }
                }
                _ => return Err(err("syntax tag")),
            };
            syntaxes.write(i, BoxEntry::new(node, hash));
        }

        let mut index = Vec::with_capacity(KINDS);
        for s in &sec[S_INDEX..] {
            let cap = s.len() / 8;
            if cap == 0 || !cap.is_power_of_two() || s.len() % 8 != 0 {
                return Err(err("index size"));
            }
            index.push(FlatIndex {
                slots: s.as_ptr() as *const [u32; 2],
                mask: cap - 1,
            });
        }
        let index: [FlatIndex; KINDS] = match index.try_into() {
            Ok(a) => a,
            Err(_) => unreachable!(),
        };

        let data = Data {
            names: Chunked::mapped(sec[S_NAMES].as_ptr() as *const NameNode, n[K_NAME]),
            strs,
            levels: Chunked::mapped(sec[S_LEVELS].as_ptr() as *const LevelNode, n[K_LEVEL]),
            lists,
            exprs: Chunked::mapped(sec[S_EXPRS].as_ptr() as *const ExprNode, n[K_EXPR]),
            nats,
            mdatas,
            syntaxes,
            next: std::array::from_fn(|k| AtomicU32::new(n[k])),
            bulk_written: AtomicU32::new(0),
            bulk_built: AtomicU32::new(0),
            str_base: sec[S_STR_ARENA].as_ptr(),
            list_base: sec[S_LIST_ARENA].as_ptr(),
        };
        Ok(Frozen {
            data,
            index: FrozenIndex::Flat(index, arena_lens),
            backing: Some(bytes),
            deferred_exprs: None,
        })
    }

    /// Check that every id stored in the store refers to an existing object of its kind (a
    /// mapped file is otherwise trusted as written).
    pub fn validate(&self) -> Result<(), String> {
        let c = self.counts();
        let ok = |id: u32, n: u32| id < n;
        let mut bad = None;
        self.for_each_name(|i, x| {
            if let NameView::Str(p, s) = x.view()
                && (!ok(p.0, c.names) || !ok(s.0, c.strs))
            {
                bad = Some(format!("name {}", i.0));
            }
            if let NameView::Num(p, _) = x.view()
                && !ok(p.0, c.names)
            {
                bad = Some(format!("name {}", i.0));
            }
        });
        self.data.levels.for_each_slot(c.levels, |i, x| {
            let good = x.kind() == LevelKind::Hole
                || match x.view() {
                    LevelView::Zero => true,
                    LevelView::Succ(a) => ok(a.0, c.levels),
                    LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                        ok(a.0, c.levels) && ok(b.0, c.levels)
                    }
                    LevelView::Param(n) | LevelView::MVar(n) => ok(n.0, c.names),
                };
            if !good {
                bad = Some(format!("level {i}"));
            }
        });
        self.for_each_expr(|i, x| {
            let good = match x.view() {
                ExprView::BVar(_) | ExprView::NatSmall(_) => true,
                ExprView::FVar(_) => true,
                ExprView::MVar(n) => ok(n.0, c.names),
                ExprView::Sort(l) => ok(l.0, c.levels),
                ExprView::Const(n, ls) => ok(n.0, c.names) && ok(ls.0, c.level_lists),
                ExprView::App(f, a) => ok(f.0, c.exprs) && ok(a.0, c.exprs),
                ExprView::Lam(n, t, b, _) | ExprView::Pi(n, t, b, _) => {
                    ok(n.0, c.names) && ok(t.0, c.exprs) && ok(b.0, c.exprs)
                }
                ExprView::Let(n, t, v, b, _) => {
                    ok(n.0, c.names) && ok(t.0, c.exprs) && ok(v.0, c.exprs) && ok(b.0, c.exprs)
                }
                ExprView::NatBig(n) => ok(n.0, c.nats),
                ExprView::Str(s) => ok(s.0, c.strs),
                ExprView::MData(m, e) => ok(m.0, c.mdatas) && ok(e.0, c.exprs),
                ExprView::Proj(n, _, e) => ok(n.0, c.names) && ok(e.0, c.exprs),
            };
            if !good {
                bad = Some(format!("expr {}", i.0));
            }
        });
        // A mapped store's string and level-list entries hold arena offsets: check them before
        // reading through them.
        if let FrozenIndex::Flat(_, [str_len, list_len]) = &self.index {
            let (sb, lb) = (self.data.str_base, self.data.list_base);
            let mut bad_entry = None;
            self.data.strs.for_each_slot(c.strs, |i, e| {
                if str_hole(e, sb) {
                    return;
                }
                let off = e.ptr as usize;
                let in_bounds = off
                    .checked_add(e.len as usize)
                    .is_some_and(|end| end <= *str_len);
                // SAFETY: in bounds of the arena (checked just before).
                if !in_bounds
                    || std::str::from_utf8(unsafe {
                        std::slice::from_raw_parts(sb.add(off), e.len as usize)
                    })
                    .is_err()
                {
                    bad_entry = Some(format!("string {i}"));
                }
            });
            self.data.lists.for_each_slot(c.level_lists, |i, e| {
                if list_hole(e, lb) {
                    return;
                }
                let off = e.ptr as usize;
                let end = off.checked_add(4 * e.len as usize);
                if off % 4 != 0 || end.is_none_or(|end| end > *list_len) {
                    bad_entry = Some(format!("level list {i}"));
                }
            });
            if let Some(b) = bad_entry {
                return Err(format!("slean-term store: {b} is out of its arena"));
            }
        }
        let lb = self.data.list_base;
        self.data.lists.for_each_slot(c.level_lists, |i, l| {
            if !list_hole(l, lb) && l.as_slice_in(lb).iter().any(|x| !ok(x.0, c.levels)) {
                bad = Some(format!("level list {i}"));
            }
        });
        match bad {
            Some(b) => Err(format!("slean-term store: {b} refers to a missing object")),
            None => Ok(()),
        }
    }
}

struct Reader<'a> {
    b: &'a [u8],
    pos: usize,
}

impl Reader<'_> {
    fn byte(&mut self) -> Result<u8, String> {
        let v = *self
            .b
            .get(self.pos)
            .ok_or_else(|| "slean-term store: truncated record".to_string())?;
        self.pos += 1;
        Ok(v)
    }
    fn u64(&mut self) -> Result<u64, String> {
        let s = self
            .b
            .get(self.pos..self.pos + 8)
            .ok_or_else(|| "slean-term store: truncated record".to_string())?;
        self.pos += 8;
        Ok(u64::from_le_bytes(s.try_into().unwrap()))
    }
    fn var(&mut self) -> Result<u64, String> {
        let mut v = 0u64;
        let mut shift = 0;
        loop {
            let b = self.byte()?;
            if shift >= 64 {
                return Err("slean-term store: varint overflow".into());
            }
            v |= u64::from(b & 0x7f) << shift;
            if b & 0x80 == 0 {
                return Ok(v);
            }
            shift += 7;
        }
    }
    fn id(&mut self) -> Result<u32, String> {
        u32::try_from(self.var()?).map_err(|_| "slean-term store: id out of range".into())
    }
    fn nat_value(&mut self) -> Result<NatValue, String> {
        Ok(match self.byte()? {
            0 => NatValue::Small(self.var()?),
            1 => NatValue::Big(NatId(self.id()?)),
            _ => return Err("slean-term store: nat value tag".into()),
        })
    }
    fn substring(&mut self) -> Result<Substring, String> {
        Ok(Substring {
            str: StrId(self.id()?),
            start: self.var()?,
            stop: self.var()?,
        })
    }
    fn source_info(&mut self) -> Result<SourceInfo, String> {
        Ok(match self.byte()? {
            0 => {
                let leading = self.substring()?;
                let pos = self.var()?;
                let trailing = self.substring()?;
                SourceInfo::Original {
                    leading,
                    pos,
                    trailing,
                    end_pos: self.var()?,
                }
            }
            1 => {
                let pos = self.var()?;
                let end_pos = self.var()?;
                SourceInfo::Synthetic {
                    pos,
                    end_pos,
                    canonical: self.byte()? != 0,
                }
            }
            2 => SourceInfo::None,
            _ => return Err("slean-term store: source info tag".into()),
        })
    }
}
