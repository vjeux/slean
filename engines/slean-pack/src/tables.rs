//! The builders of a pack's own tables: generic closure-free values ([`ValueTable`]), id lists
//! ([`ListTable`]), constants and modules. Rows are hash-consed: the same content gets the same
//! row, and a row is appended only after every row it references (children first).

use crate::format::{ConstRow, ModuleRow, Ref, ValueRow};
use rustc_hash::FxHashMap;

/// FNV-style mixing of a row's content (a hash only picks candidates: equality is checked).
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

    fn row_refs(&self, i: usize) -> &[u64] {
        let r = &self.rows[i];
        &self.refs[r.refs_at as usize..r.refs_at as usize + r.count as usize]
    }

    fn row_scalars(&self, i: usize) -> &[u8] {
        let start = self.rows[i].scalars_at as usize;
        let end = self
            .rows
            .get(i + 1)
            .map_or(self.scalars.len(), |n| n.scalars_at as usize);
        &self.scalars[start..end]
    }

    /// The row holding this content, appended if new. Every `Ref::Value` in `refs` must already
    /// be a row (children first).
    pub fn intern(&mut self, kind: u8, tag: u8, refs: &[Ref], scalars: &[u8]) -> u32 {
        let words: Vec<u64> = refs.iter().map(|r| r.encode()).collect();
        let mut h = mix(0xcbf2_9ce4_8422_2325, ((kind as u64) << 8) | tag as u64);
        for &w in &words {
            h = mix(h, w);
        }
        for c in scalars.chunks(8) {
            let mut b = [0u8; 8];
            b[..c.len()].copy_from_slice(c);
            h = mix(h, u64::from_le_bytes(b));
        }
        h = mix(h, scalars.len() as u64);
        let mut cand = self.dedup.get(&h).copied();
        while let Some(c) = cand {
            let r = self.rows[c as usize];
            if r.kind == kind
                && r.tag == tag
                && self.row_refs(c as usize) == words.as_slice()
                && self.row_scalars(c as usize) == scalars
            {
                return c;
            }
            cand = match self.next[c as usize] {
                u32::MAX => None,
                n => Some(n),
            };
        }
        let id = self.rows.len() as u32;
        let refs_at = self.refs.len() as u32;
        self.refs.extend_from_slice(&words);
        let scalars_at = self.scalars.len() as u32;
        self.scalars.extend_from_slice(scalars);
        self.rows.push(ValueRow {
            kind,
            tag,
            count: words.len() as u32,
            refs_at,
            scalars_at,
        });
        let prev = self.dedup.insert(h, id).unwrap_or(u32::MAX);
        self.next.push(prev);
        id
    }
}

/// Lists of 32-bit ids (names of `all`, `ctors`, level parameters, extra constant names).
#[derive(Default)]
pub struct ListTable {
    pub offsets: Vec<u32>,
    pub ids: Vec<u32>,
    dedup: FxHashMap<Vec<u32>, u32>,
}

impl ListTable {
    pub fn new() -> ListTable {
        ListTable {
            offsets: vec![0],
            ids: Vec::new(),
            dedup: FxHashMap::default(),
        }
    }

    pub fn len(&self) -> usize {
        self.offsets.len() - 1
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn intern(&mut self, ids: &[u32]) -> u32 {
        if let Some(&i) = self.dedup.get(ids) {
            return i;
        }
        let i = self.len() as u32;
        self.ids.extend_from_slice(ids);
        self.offsets.push(self.ids.len() as u32);
        self.dedup.insert(ids.to_vec(), i);
        i
    }
}

/// The constant and module tables, in the order rows are added.
#[derive(Default)]
pub struct DeclTables {
    pub consts: Vec<ConstRow>,
    pub modules: Vec<ModuleRow>,
}
