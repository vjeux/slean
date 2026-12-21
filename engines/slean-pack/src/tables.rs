//! The builders of a pack's own tables: generic closure-free values ([`ValueTable`]), id lists
//! ([`ListTable`]), constants and modules. Rows are hash-consed: the same content gets the same
//! row, and a row is appended only after every row it references (children first).

use crate::format::{ConstRow, ModuleRow, Ref, ValueRow};
use rustc_hash::FxHashMap;
use std::collections::hash_map::Entry;

/// FNV-style mixing of a row's content (a hash only picks candidates: equality is checked).
#[inline]
fn mix(h: u64, w: u64) -> u64 {
    (h ^ w).wrapping_mul(0x0100_0000_01b3).rotate_left(29)
}

/// The value table: rows, their references and their scalar bytes.
#[derive(Default)]
pub struct ValueTable {
    pub rows: Vec<ValueRow>,
    pub refs: Vec<u64>,
    pub scalars: Vec<u8>,
    /// Content hash -> first row with it, then a chain through `next`.
    dedup: FxHashMap<u64, u32>,
    next: Vec<u32>,
}

impl ValueTable {
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// The row holding this content, appended if new. Every `Ref::Value` in `refs` must already
    /// be a row (children first).
    pub fn intern(&mut self, kind: u8, tag: u8, refs: &[Ref], scalars: &[u8]) -> u32 {
        if refs.len() <= 16 {
            let mut stack = [0u64; 16];
            for (dst, r) in stack.iter_mut().zip(refs) {
                *dst = r.encode();
            }
            return self.intern_encoded(kind, tag, &stack[..refs.len()], scalars);
        }
        let words: Vec<u64> = refs.iter().map(|r| r.encode()).collect();
        self.intern_encoded(kind, tag, &words, scalars)
    }

    /// Zero-allocation variant of [`Self::intern`] taking pre-encoded [`Ref::encode`] words.
    pub fn intern_encoded(&mut self, kind: u8, tag: u8, words: &[u64], scalars: &[u8]) -> u32 {
        let h = Self::content_hash(kind, tag, words, scalars);
        self.intern_hashed(h, kind, tag, words, scalars)
    }

    /// The hash [`ValueTable::intern_encoded`] finds a row's candidates by.
    pub fn content_hash(kind: u8, tag: u8, words: &[u64], scalars: &[u8]) -> u64 {
        let mut h = mix(0xcbf2_9ce4_8422_2325, ((kind as u64) << 8) | tag as u64);
        for &w in words {
            h = mix(h, w);
        }
        let mut chunks = scalars.chunks_exact(8);
        for c in &mut chunks {
            h = mix(h, u64::from_le_bytes(c.try_into().unwrap()));
        }
        let rem = chunks.remainder();
        if !rem.is_empty() {
            let mut b = [0u8; 8];
            b[..rem.len()].copy_from_slice(rem);
            h = mix(h, u64::from_le_bytes(b));
        }
        mix(h, scalars.len() as u64)
    }

    /// [`ValueTable::intern_encoded`] of a row whose [`ValueTable::content_hash`] is `h`.
    pub fn intern_hashed(
        &mut self,
        h: u64,
        kind: u8,
        tag: u8,
        words: &[u64],
        scalars: &[u8],
    ) -> u32 {
        let Self {
            rows,
            refs,
            scalars: scalar_buf,
            dedup,
            next,
        } = self;
        match dedup.entry(h) {
            Entry::Occupied(mut occ) => {
                let head = *occ.get();
                let mut cand = head;
                loop {
                    let ci = cand as usize;
                    let r = rows[ci];
                    if r.kind == kind
                        && r.tag == tag
                        && r.count as usize == words.len()
                        && &refs[r.refs_at as usize..r.refs_at as usize + r.count as usize] == words
                    {
                        let s_start = r.scalars_at as usize;
                        let s_end = rows
                            .get(ci + 1)
                            .map_or(scalar_buf.len(), |n| n.scalars_at as usize);
                        if &scalar_buf[s_start..s_end] == scalars {
                            return cand;
                        }
                    }
                    let nxt = next[ci];
                    if nxt == u32::MAX {
                        break;
                    }
                    cand = nxt;
                }
                let id = rows.len() as u32;
                let refs_at = refs.len() as u32;
                refs.extend_from_slice(words);
                let scalars_at = scalar_buf.len() as u32;
                scalar_buf.extend_from_slice(scalars);
                rows.push(ValueRow {
                    kind,
                    tag,
                    count: words.len() as u32,
                    refs_at,
                    scalars_at,
                });
                occ.insert(id);
                next.push(head);
                id
            }
            Entry::Vacant(vac) => {
                let id = rows.len() as u32;
                let refs_at = refs.len() as u32;
                refs.extend_from_slice(words);
                let scalars_at = scalar_buf.len() as u32;
                scalar_buf.extend_from_slice(scalars);
                rows.push(ValueRow {
                    kind,
                    tag,
                    count: words.len() as u32,
                    refs_at,
                    scalars_at,
                });
                vac.insert(id);
                next.push(u32::MAX);
                id
            }
        }
    }
}

impl ValueTable {
    /// Row `i`'s references.
    pub fn row_refs(&self, i: usize) -> &[u64] {
        let r = self.rows[i];
        &self.refs[r.refs_at as usize..r.refs_at as usize + r.count as usize]
    }

    /// Row `i`'s scalar bytes.
    pub fn row_scalars(&self, i: usize) -> &[u8] {
        let end = self
            .rows
            .get(i + 1)
            .map_or(self.scalars.len(), |n| n.scalars_at as usize);
        &self.scalars[self.rows[i].scalars_at as usize..end]
    }

    /// Appends a row no other row of the table has the content of (rows interned elsewhere,
    /// written in another order): the table it makes holds them as interning them would, but
    /// interns no more.
    pub fn push_unique(&mut self, kind: u8, tag: u8, words: &[u64], scalars: &[u8]) {
        self.rows.push(ValueRow {
            kind,
            tag,
            count: words.len() as u32,
            refs_at: self.refs.len() as u32,
            scalars_at: self.scalars.len() as u32,
        });
        self.refs.extend_from_slice(words);
        self.scalars.extend_from_slice(scalars);
    }

    /// [`ValueTable::push_unique`] of each row of `other`, in order (a value it refers to is one
    /// of this table's rows already, under the id it has in this table).
    pub fn append_unique(&mut self, other: &ValueTable) {
        let (refs, scalars) = (self.refs.len() as u32, self.scalars.len() as u32);
        self.rows.extend(other.rows.iter().map(|r| ValueRow {
            refs_at: r.refs_at + refs,
            scalars_at: r.scalars_at + scalars,
            ..*r
        }));
        self.refs.extend_from_slice(&other.refs);
        self.scalars.extend_from_slice(&other.scalars);
    }
}

/// Lists of 32-bit ids (names of `all`, `ctors`, level parameters, extra constant names).
#[derive(Default)]
pub struct ListTable {
    pub offsets: Vec<u32>,
    pub ids: Vec<u32>,
    /// Content hash -> first list index with it, chained through `next` (zero per-list heap allocs).
    dedup: FxHashMap<u64, u32>,
    next: Vec<u32>,
}

impl ListTable {
    pub fn new() -> ListTable {
        ListTable {
            offsets: vec![0],
            ids: Vec::new(),
            dedup: FxHashMap::default(),
            next: Vec::new(),
        }
    }

    pub fn len(&self) -> usize {
        self.offsets.len() - 1
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn intern(&mut self, ids: &[u32]) -> u32 {
        let mut h = mix(0xcbf2_9ce4_8422_2325, ids.len() as u64);
        for &x in ids {
            h = mix(h, x as u64);
        }
        let Self {
            offsets,
            ids: id_buf,
            dedup,
            next,
        } = self;
        match dedup.entry(h) {
            Entry::Occupied(mut occ) => {
                let head = *occ.get();
                let mut cand = head;
                loop {
                    let ci = cand as usize;
                    let start = offsets[ci] as usize;
                    let end = offsets[ci + 1] as usize;
                    if &id_buf[start..end] == ids {
                        return cand;
                    }
                    let nxt = next[ci];
                    if nxt == u32::MAX {
                        break;
                    }
                    cand = nxt;
                }
                let i = (offsets.len() - 1) as u32;
                id_buf.extend_from_slice(ids);
                offsets.push(id_buf.len() as u32);
                occ.insert(i);
                next.push(head);
                i
            }
            Entry::Vacant(vac) => {
                let i = (offsets.len() - 1) as u32;
                id_buf.extend_from_slice(ids);
                offsets.push(id_buf.len() as u32);
                vac.insert(i);
                next.push(u32::MAX);
                i
            }
        }
    }
}

/// The constant and module tables, in the order rows are added.
#[derive(Default)]
pub struct DeclTables {
    pub consts: Vec<ConstRow>,
    pub modules: Vec<ModuleRow>,
}
