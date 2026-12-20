//! Writing a [`Frozen`] store to bytes and mapping it back without copying the node arrays
//! (slean-db embeds this format).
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
//! `StrEntry::as_str_in`), decodes the boxed objects, and checks the file before handing out
//! the store (spec 003 FR14): every node kind byte (before any node is read as one), then
//! [`Frozen::validate`]: every arena offset, every string's UTF-8, every child id and the index
//! slots that lead to entries. A corrupted or crafted file is refused with an error; the checks
//! take about 0.3 s on a store of 107 M expressions.

use crate::chunked::{CHUNK_LEN, Chunked};
use crate::ids::*;
use crate::mdata::{DataValue, KVMap, NatValue, Preresolved, SourceInfo, Substring, SyntaxNode};
use crate::node::*;
use crate::store::{
    BoxEntry, Data, Frozen, FrozenIndex, K_BYTES, K_EXPR, K_LEVEL, K_LIST, K_MDATA, K_NAME, K_NAT,
    K_STR, K_SYNTAX, KINDS, ListEntry, StrEntry,
};
use num_bigint::BigUint;
use std::io::{self, Write};
use std::sync::Arc;
use std::sync::atomic::AtomicU32;

/// v5 (Lean v4.38): byte array literals (`BytesId`, `ExprKind::ByteArrayLit`).
const MAGIC: &[u8; 8] = b"SLTERMv5";
const ENDIAN: u32 = 0x0102_0304;
const ALIGN: usize = 4096;

pub(crate) const S_NAMES: usize = 0;
pub(crate) const S_LEVELS: usize = 1;
pub(crate) const S_EXPRS: usize = 2;
pub(crate) const S_STR_ENTRIES: usize = 3;
pub(crate) const S_STR_ARENA: usize = 4;
pub(crate) const S_LIST_ENTRIES: usize = 5;
pub(crate) const S_LIST_ARENA: usize = 6;
pub(crate) const S_NATS: usize = 7;
pub(crate) const S_MDATAS: usize = 8;
pub(crate) const S_SYNTAXES: usize = 9;
pub(crate) const S_BYTES: usize = 10;
pub(crate) const S_INDEX: usize = 11;
pub(crate) const SECTIONS: usize = S_INDEX + KINDS;

/// The offset of an unused string or level-list slot in a mapped store.
pub(crate) const HOLE: u64 = u64::MAX;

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
pub(crate) fn padded(c: u32) -> usize {
    (c as usize).div_ceil(CHUNK_LEN) * CHUNK_LEN
}

/// Whether a string entry is an unused slot (`base`: see `StrEntry::as_str_in`).
pub(crate) fn str_hole(e: &StrEntry, base: *const u8) -> bool {
    if base.is_null() {
        e.ptr.is_null()
    } else {
        e.ptr as usize as u64 == HOLE
    }
}

/// Whether a level-list entry is an unused slot.
pub(crate) fn list_hole(e: &ListEntry, base: *const u8) -> bool {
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
    /// Byte arrays.
    pub bytes: u32,
}

/// An open-addressing table of ids in a mapped store.
pub(crate) struct FlatIndex {
    slots: *const [u32; 2],
    mask: usize,
    /// The ids its kind has: a slot holding a larger one is never followed.
    len: u32,
}

// SAFETY: the slots are immutable memory kept alive by the store's backing.
unsafe impl Send for FlatIndex {}
unsafe impl Sync for FlatIndex {}

impl FlatIndex {
    /// The id equal to the key of `hash` by `eq`. A lookup probes each slot at most once and
    /// compares only ids below the kind's count, so a corrupted table makes it miss rather
    /// than read out of bounds or loop (spec 003 FR14); the slots of the kinds whose entries
    /// point elsewhere (strings, level lists, boxes) are checked when the store is opened.
    #[inline]
    pub(crate) fn find(&self, hash: u64, eq: impl Fn(u32) -> bool) -> Option<u32> {
        let tag = (hash >> 32) as u32;
        let mut i = hash as usize & self.mask;
        for _ in 0..=self.mask {
            // SAFETY: `i <= mask` and the table has `mask + 1` slots (checked at open).
            let [t, idp1] = unsafe { *self.slots.add(i) };
            if idp1 == 0 {
                return None;
            }
            if t == tag && idp1 <= self.len && eq(idp1 - 1) {
                return Some(idp1 - 1);
            }
            i = (i + 1) & self.mask;
        }
        None
    }

    /// Where its slots start in `bytes`, the mapping they are in, and how many bytes they
    /// take.
    fn range_in(&self, bytes: &[u8]) -> std::ops::Range<usize> {
        let start = self.slots as usize - bytes.as_ptr() as usize;
        start..start + 8 * (self.mask + 1)
    }
}

pub(crate) fn pad_to(out: &mut Vec<u8>, align: usize) {
    out.resize(out.len().next_multiple_of(align), 0);
}

pub(crate) fn put_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

pub(crate) fn put_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

pub(crate) fn put_var(out: &mut Vec<u8>, mut v: u64) {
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
            bytes: d.len(K_BYTES),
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
        let [nats, mdatas, syntaxes, bytes] = boxed_sections(d, &n);
        sections[S_NATS] = nats;
        sections[S_MDATAS] = mdatas;
        sections[S_SYNTAXES] = syntaxes;
        sections[S_BYTES] = bytes;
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
                K_SYNTAX => d.syntaxes.for_each_slot(n[k], |i, x| {
                    if !x.ptr.is_null() {
                        hashes.push((i, x.hash));
                    }
                }),
                _ => d.bytes.for_each_slot(n[k], |i, x| {
                    if !x.ptr.is_null() {
                        hashes.push((i, x.hash));
                    }
                }),
            }
            *sec = index_section(hashes.len(), hashes);
        }

        assemble(&n, &sections)
    }

    /// Map a store written by [`Frozen::write_to`]. The node arrays and the indexes stay in
    /// `bytes`, which must be aligned to 8 bytes (a file mapping is page-aligned).
    pub fn open_mapped(bytes: Backing) -> Result<Frozen, String> {
        let b: &[u8] = (*bytes).as_ref();
        let err = |m: &str| format!("slean-term store: {m}");
        const HEADER_LEN: usize = 32 + 4 * KINDS;
        if b.len() >= HEADER_LEN && b[..6] == MAGIC[..6] && b[..8] != MAGIC[..] {
            return Err(err(&format!(
                "written in format {}, this build reads {}: rebuild the file",
                String::from_utf8_lossy(&b[6..8]),
                String::from_utf8_lossy(&MAGIC[6..8])
            )));
        }
        if b.len() < HEADER_LEN || &b[..8] != MAGIC {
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
        // A node's kind is its first byte, and a level's or an expression's is an enum: a byte
        // outside the enum is refused before any node is read as one (spec 003 FR14).
        let kinds_in = |s: &[u8], size: usize, last: u8| {
            let per = (s.len() / size).div_ceil(threads()).max(1) * size;
            std::thread::scope(|sc| {
                let hs: Vec<_> = s
                    .chunks(per)
                    .map(|part| sc.spawn(move || part.chunks_exact(size).all(|x| x[0] <= last)))
                    .collect();
                hs.into_iter().all(|h| h.join().expect("kind check thread"))
            })
        };
        if !kinds_in(sec[S_NAMES], std::mem::size_of::<NameNode>(), NAME_NUM)
            || !kinds_in(
                sec[S_LEVELS],
                std::mem::size_of::<LevelNode>(),
                LevelKind::MVar as u8,
            )
            || !kinds_in(
                sec[S_EXPRS],
                std::mem::size_of::<ExprNode>(),
                ExprKind::ByteArrayLit as u8,
            )
        {
            return Err(err("node kind out of range"));
        }

        // Strings and level lists: the entries are mapped as they are, holding offsets into
        // the arenas (checked by `validate`, not here, so that opening touches neither).
        let strs = Chunked::mapped(sec[S_STR_ENTRIES].as_ptr() as *const StrEntry, n[K_STR]);
        let lists = Chunked::mapped(sec[S_LIST_ENTRIES].as_ptr() as *const ListEntry, n[K_LIST]);
        let arena_lens = [sec[S_STR_ARENA].len(), sec[S_LIST_ARENA].len()];

        let (nats, mdatas, syntaxes, bytes_tbl) = read_boxed(
            [sec[S_NATS], sec[S_MDATAS], sec[S_SYNTAXES], sec[S_BYTES]],
            &n,
        )?;

        let mut index = Vec::with_capacity(KINDS);
        for (k, s) in sec[S_INDEX..].iter().enumerate() {
            let cap = s.len() / 8;
            if cap == 0 || !cap.is_power_of_two() || s.len() % 8 != 0 {
                return Err(err("index size"));
            }
            index.push(FlatIndex {
                slots: s.as_ptr() as *const [u32; 2],
                mask: cap - 1,
                len: n[k],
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
            bytes: bytes_tbl,
            next: std::array::from_fn(|k| AtomicU32::new(n[k])),
            bulk_written: AtomicU32::new(0),
            bulk_built: AtomicU32::new(0),
            str_base: sec[S_STR_ARENA].as_ptr(),
            list_base: sec[S_LIST_ARENA].as_ptr(),
        };
        let store = Frozen {
            data,
            index: FrozenIndex::Flat(index, arena_lens),
            backing: Some(bytes),
            deferred_exprs: None,
        };
        // Every id, arena offset and index slot is checked before the store is handed out
        // (spec 003 FR14): reads through them are unchecked.
        store.validate()?;
        Ok(store)
    }

    /// Checks that every id stored in the store refers to an existing object of its kind,
    /// and, for a mapped store, that every string and level-list entry lies in its arena and
    /// every string is UTF-8 ([`Frozen::open_mapped`] runs it before handing out the store:
    /// spec 003 FR14).
    pub fn validate(&self) -> Result<(), String> {
        let c = self.counts();
        let d = &self.data;
        let (sb, lb) = (d.str_base, d.list_base);
        // A mapped store's string and level-list entries hold arena offsets: check them before
        // anything reads through them.
        if let FrozenIndex::Flat(_, [str_len, list_len]) = &self.index {
            let mut bad_entry = None;
            d.strs.for_each_slot(c.strs, |i, e| {
                if str_hole(e, sb) || bad_entry.is_some() {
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
            d.lists.for_each_slot(c.level_lists, |i, e| {
                if list_hole(e, lb) || bad_entry.is_some() {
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
        // Which ids hold an object: a reference to an unused slot (a hole) is as bad as one
        // past the end (a hole string or list reads outside its arena, a hole box is null).
        let names = Bits::of(c.names, |i| {
            d.names.try_get(i).is_some_and(|x| !x.is_hole())
        });
        let strs = Bits::of(c.strs, |i| {
            d.strs.try_get(i).is_some_and(|e| !str_hole(e, sb))
        });
        let levels = Bits::of(c.levels, |i| {
            d.levels
                .try_get(i)
                .is_some_and(|x| x.kind() != LevelKind::Hole)
        });
        let lists = Bits::of(c.level_lists, |i| {
            d.lists.try_get(i).is_some_and(|e| !list_hole(e, lb))
        });
        let exprs = Bits::of_par(c.exprs, |i| {
            d.exprs.try_get(i).is_some_and(|x| !x.is_hole())
        });
        let nats = boxed_bits(&d.nats, c.nats);
        let mdatas = boxed_bits(&d.mdatas, c.mdatas);
        let syntaxes = boxed_bits(&d.syntaxes, c.syntaxes);
        let bytes_bits = boxed_bits(&d.bytes, c.bytes);
        // A mapped index's slots: a lookup compares the entry of the id a slot holds, so for
        // the kinds whose entries point elsewhere the id must hold an object (an expression
        // or a name is compared in place: `FlatIndex::find` bounds their ids).
        if let (FrozenIndex::Flat(index, _), Some(backing)) = (&self.index, &self.backing) {
            let bytes: &[u8] = (**backing).as_ref();
            let kinds: [(usize, &Bits, &str); 6] = [
                (K_STR, &strs, "string"),
                (K_LIST, &lists, "level list"),
                (K_NAT, &nats, "natural number"),
                (K_MDATA, &mdatas, "metadata"),
                (K_SYNTAX, &syntaxes, "syntax"),
                (K_BYTES, &bytes_bits, "byte array"),
            ];
            for (k, live, what) in kinds {
                let slots = &bytes[index[k].range_in(bytes)];
                let bad = slots.chunks_exact(8).any(|s| {
                    let idp1 = u32::from_le_bytes(s[4..8].try_into().unwrap());
                    idp1 != 0 && !live.has(idp1 - 1)
                });
                if bad {
                    return Err(format!(
                        "slean-term store: the {what} index refers to a missing object"
                    ));
                }
            }
        }
        let mut bad: Option<String> = None;
        let mut note = |what: &str, i: u32| {
            if bad.is_none() {
                bad = Some(format!("{what} {i}"));
            }
        };
        if let Some(i) = first_bad(&names, |i| match d.names.get(i).view() {
            NameView::Anonymous => true,
            NameView::Str(p, s) => names.has(p.0) && strs.has(s.0),
            NameView::Num(p, _) => names.has(p.0),
        }) {
            note("name", i);
        }
        for i in levels.iter() {
            let good = match d.levels.get(i).view() {
                LevelView::Zero => true,
                LevelView::Succ(a) => levels.has(a.0),
                LevelView::Max(a, b) | LevelView::IMax(a, b) => levels.has(a.0) && levels.has(b.0),
                LevelView::Param(n) | LevelView::MVar(n) => names.has(n.0),
            };
            if !good {
                note("level", i);
            }
        }
        for i in lists.iter() {
            if d.lists
                .get(i)
                .as_slice_in(lb)
                .iter()
                .any(|l| !levels.has(l.0))
            {
                note("level list", i);
            }
        }
        if let Some(i) = first_bad(&exprs, |i| match d.exprs.get(i).view() {
            ExprView::BVar(_) | ExprView::NatSmall(_) | ExprView::FVar(_) => true,
            ExprView::MVar(n) => names.has(n.0),
            ExprView::Sort(l) => levels.has(l.0),
            ExprView::Const(n, ls) => names.has(n.0) && lists.has(ls.0),
            ExprView::App(f, a) => exprs.has(f.0) && exprs.has(a.0),
            ExprView::Lam(n, t, b, _) | ExprView::Pi(n, t, b, _) => {
                names.has(n.0) && exprs.has(t.0) && exprs.has(b.0)
            }
            ExprView::Let(n, t, v, b, _) => {
                names.has(n.0) && exprs.has(t.0) && exprs.has(v.0) && exprs.has(b.0)
            }
            ExprView::NatBig(n) => nats.has(n.0),
            ExprView::Str(s) => strs.has(s.0),
            ExprView::ByteArray(b) => bytes_bits.has(b.0),
            ExprView::MData(m, e) => mdatas.has(m.0) && exprs.has(e.0),
            ExprView::Proj(n, _, e) => names.has(n.0) && exprs.has(e.0),
        }) {
            note("expr", i);
        }
        let nat_ok = |v: &NatValue| match v {
            NatValue::Small(_) => true,
            NatValue::Big(n) => nats.has(n.0),
        };
        for i in mdatas.iter() {
            let good = d.mdatas.get(i).get().0.iter().all(|(k, v)| {
                names.has(k.0)
                    && match v {
                        DataValue::String(s) => strs.has(s.0),
                        DataValue::Bool(_) => true,
                        DataValue::Name(n) => names.has(n.0),
                        DataValue::Nat(v) | DataValue::Int { mag: v, .. } => nat_ok(v),
                        DataValue::Syntax(s) => syntaxes.has(s.0),
                    }
            });
            if !good {
                note("metadata", i);
            }
        }
        let sub_ok = |s: &Substring| strs.has(s.str.0);
        let info_ok = |info: &SourceInfo| match info {
            SourceInfo::Original {
                leading, trailing, ..
            } => sub_ok(leading) && sub_ok(trailing),
            SourceInfo::Synthetic { .. } | SourceInfo::None => true,
        };
        for i in syntaxes.iter() {
            let good = match d.syntaxes.get(i).get() {
                SyntaxNode::Missing => true,
                SyntaxNode::Node { info, kind, args } => {
                    info_ok(info) && names.has(kind.0) && args.iter().all(|a| syntaxes.has(a.0))
                }
                SyntaxNode::Atom { info, val } => info_ok(info) && strs.has(val.0),
                SyntaxNode::Ident {
                    info,
                    raw_val,
                    val,
                    preresolved,
                } => {
                    info_ok(info)
                        && sub_ok(raw_val)
                        && names.has(val.0)
                        && preresolved.iter().all(|p| match p {
                            Preresolved::Namespace(n) => names.has(n.0),
                            Preresolved::Decl(n, fs) => {
                                names.has(n.0) && fs.iter().all(|f| strs.has(f.0))
                            }
                        })
                }
            };
            if !good {
                note("syntax", i);
            }
        }
        match bad {
            Some(b) => Err(format!("slean-term store: {b} refers to a missing object")),
            None => Ok(()),
        }
    }
}

/// One bit per id: whether the slot holds an object.
struct Bits(Vec<u64>, u32);

/// Threads for the passes over a whole kind (the expressions are most of a store).
fn threads() -> usize {
    std::thread::available_parallelism().map_or(1, |t| t.get().min(8))
}

impl Bits {
    /// The ids `0..n` that `live` accepts.
    fn of(n: u32, live: impl Fn(u32) -> bool) -> Bits {
        let mut v = vec![0u64; (n as usize).div_ceil(64)];
        for i in 0..n {
            if live(i) {
                v[(i / 64) as usize] |= 1 << (i % 64);
            }
        }
        Bits(v, n)
    }

    /// [`Bits::of`], decided a word of 64 ids at a time on a few threads.
    fn of_par(n: u32, live: impl Fn(u32) -> bool + Sync) -> Bits {
        let mut v = vec![0u64; (n as usize).div_ceil(64)];
        let per = v.len().div_ceil(threads()).max(1);
        let live = &live;
        std::thread::scope(|s| {
            for (k, words) in v.chunks_mut(per).enumerate() {
                s.spawn(move || {
                    for (j, w) in words.iter_mut().enumerate() {
                        let first = ((k * per + j) * 64) as u64;
                        for b in 0..64u64 {
                            let i = first + b;
                            if i < u64::from(n) && live(i as u32) {
                                *w |= 1 << b;
                            }
                        }
                    }
                });
            }
        });
        Bits(v, n)
    }

    #[inline]
    fn has(&self, i: u32) -> bool {
        i < self.1 && self.0[(i / 64) as usize] & (1 << (i % 64)) != 0
    }

    fn iter(&self) -> impl Iterator<Item = u32> + '_ {
        (0..self.1).filter(|&i| self.has(i))
    }
}

/// The holes of a table of boxed objects (null boxes, or chunks never written).
fn boxed_bits<T>(t: &Chunked<BoxEntry<T>>, n: u32) -> Bits {
    Bits::of(n, |i| t.try_get(i).is_some_and(|b| !b.ptr.is_null()))
}

/// The first live id that `ok` refuses, checked on a few threads (the expressions are most
/// of a store, and the names most of the rest).
fn first_bad(live: &Bits, ok: impl Fn(u32) -> bool + Sync) -> Option<u32> {
    let n = live.1;
    let threads = threads();
    let per = n.div_ceil(threads as u32).max(1);
    let ok = &ok;
    std::thread::scope(|s| {
        let hs: Vec<_> = (0..threads as u32)
            .map(|t| {
                s.spawn(move || {
                    let start = (u64::from(t) * u64::from(per)).min(u64::from(n)) as u32;
                    let end = (u64::from(start) + u64::from(per)).min(u64::from(n)) as u32;
                    (start..end).find(|&i| live.has(i) && !ok(i))
                })
            })
            .collect();
        hs.into_iter()
            .filter_map(|h| h.join().expect("validation thread"))
            .min()
    })
}

pub(crate) struct Reader<'a> {
    pub(crate) b: &'a [u8],
    pub(crate) pos: usize,
}

impl Reader<'_> {
    pub(crate) fn byte(&mut self) -> Result<u8, String> {
        let v = *self
            .b
            .get(self.pos)
            .ok_or_else(|| "slean-term store: truncated record".to_string())?;
        self.pos += 1;
        Ok(v)
    }
    pub(crate) fn u64(&mut self) -> Result<u64, String> {
        let s = self
            .b
            .get(self.pos..self.pos + 8)
            .ok_or_else(|| "slean-term store: truncated record".to_string())?;
        self.pos += 8;
        Ok(u64::from_le_bytes(s.try_into().unwrap()))
    }
    pub(crate) fn var(&mut self) -> Result<u64, String> {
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
    pub(crate) fn id(&mut self) -> Result<u32, String> {
        u32::try_from(self.var()?).map_err(|_| "slean-term store: id out of range".into())
    }
    pub(crate) fn nat_value(&mut self) -> Result<NatValue, String> {
        Ok(match self.byte()? {
            0 => NatValue::Small(self.var()?),
            1 => NatValue::Big(NatId(self.id()?)),
            _ => return Err("slean-term store: nat value tag".into()),
        })
    }
    pub(crate) fn substring(&mut self) -> Result<Substring, String> {
        Ok(Substring {
            str: StrId(self.id()?),
            start: self.var()?,
            stop: self.var()?,
        })
    }
    pub(crate) fn source_info(&mut self) -> Result<SourceInfo, String> {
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

/// The boxed objects of a store (natural numbers, metadata maps, syntax, byte arrays), as
/// `to_bytes` writes them: one record per slot.
pub(crate) fn boxed_sections(d: &Data, n: &[u32; KINDS]) -> [Vec<u8>; 4] {
    let mut sections: [Vec<u8>; 4] = Default::default();
    {
        let out = &mut sections[0];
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
        let out = &mut sections[1];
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
        let out = &mut sections[2];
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
    {
        let out = &mut sections[3];
        d.bytes.for_each_slot(n[K_BYTES], |_, b| {
            if b.ptr.is_null() {
                out.push(0);
            } else {
                out.push(1);
                put_u64(out, b.hash);
                let data = b.get();
                put_var(out, data.len() as u64);
                out.extend_from_slice(data);
            }
        });
    }
    sections
}

/// An index of a store's objects of one kind: `(id, hash)` of every non-hole object (`count` of
/// them), in id
/// order, in an open-addressing table of `(hash >> 32 as u32, id + 1 as u32)` slots.
pub(crate) fn index_section(count: usize, hashes: impl IntoIterator<Item = (u32, u64)>) -> Vec<u8> {
    let mut sec = Vec::new();
    // Load factor at most 0.8, at least 0.4 (linear probing on 8-byte slots).
    let cap = (count + count / 4).max(16).next_power_of_two();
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
        put_u32(&mut sec, t);
        put_u32(&mut sec, idp1);
    }
    sec
}

/// A store file from its sections (the header, then the sections, each aligned).
pub(crate) fn assemble(n: &[u32; KINDS], sections: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(MAGIC);
    put_u32(&mut out, ENDIAN);
    put_u32(&mut out, crate::hash::HASH_VERSION);
    put_u32(&mut out, std::mem::size_of::<NameNode>() as u32);
    put_u32(&mut out, std::mem::size_of::<LevelNode>() as u32);
    put_u32(&mut out, std::mem::size_of::<ExprNode>() as u32);
    for &c in n {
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

/// The boxed objects of a store: natural numbers, metadata maps, syntax, byte arrays.
pub(crate) type Boxed = (
    Chunked<BoxEntry<BigUint>>,
    Chunked<BoxEntry<KVMap>>,
    Chunked<BoxEntry<SyntaxNode>>,
    Chunked<BoxEntry<Vec<u8>>>,
);

/// The boxed objects of a store from their records ([`boxed_sections`]).
pub(crate) fn read_boxed(secs: [&[u8]; 4], n: &[u32; KINDS]) -> Result<Boxed, String> {
    let err = |m: &str| format!("slean-term store: {m}");
    let mut r = Reader { b: secs[0], pos: 0 };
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
    let mut r = Reader { b: secs[1], pos: 0 };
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
    let mut r = Reader { b: secs[2], pos: 0 };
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
    let mut r = Reader { b: secs[3], pos: 0 };
    let bytes_tbl = Chunked::<BoxEntry<Vec<u8>>>::new();
    for i in 0..n[K_BYTES] {
        if r.byte()? == 0 {
            continue;
        }
        let hash = r.u64()?;
        let k = usize::try_from(r.var()?).map_err(|_| err("byte array length"))?;
        let slice = r
            .pos
            .checked_add(k)
            .and_then(|end| r.b.get(r.pos..end))
            .ok_or_else(|| err("truncated byte array"))?;
        r.pos += k;
        bytes_tbl.write(i, BoxEntry::new(slice.to_vec(), hash));
    }
    Ok((nats, mdatas, syntaxes, bytes_tbl))
}
