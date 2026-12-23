//! The builders of a pack's own tables: generic closure-free values ([`ValueTable`]), id lists
//! ([`ListTable`]), constants and modules. Rows are hash-consed: the same content gets the same
//! row, and a row is appended only after every row it references (children first).

use crate::format::{ConstRow, ModuleRow, NONE, Ref, SectionKind, ValueRow, ref32};
use crate::raw::Error;
use rustc_hash::FxHashMap;
use std::collections::hash_map::Entry;

/// spec 017 FR71: what the numbers a pack stores stay below. Each is an index, an offset or a
/// length kept in 32 bits or fewer, and cut to its low bits it would be another row's: a writer
/// that needs a larger one stops with [`Error::Full`]. A test makes them small.
#[derive(Clone, Copy, Debug)]
pub struct Most {
    /// A row's index in its table ([`NONE`] is no row's).
    pub rows: u32,
    /// Where a row's bytes, references or ids start or end in its table.
    pub places: u32,
    /// A row's index in a value's reference ([`ref32`]).
    pub refs: u32,
}

impl Most {
    pub const PACK: Most = Most {
        rows: NONE,
        places: u32::MAX,
        refs: ref32::MAX_INDEX + 1,
    };
}

/// spec 017 FR71: `at` as a number of `table`, checked to be below `most`.
pub(crate) fn number(table: SectionKind, at: usize, most: u32) -> Result<u32, Error> {
    slean_term::number(at, most).ok_or(Error::Full { table, most })
}

/// FNV-style mixing of a row's content (a hash only picks candidates: equality is checked).
#[inline]
fn mix(h: u64, w: u64) -> u64 {
    (h ^ w).wrapping_mul(0x0100_0000_01b3).rotate_left(29)
}

/// The value table: rows, their references and their scalar bytes.
pub struct ValueTable {
    pub rows: Vec<ValueRow>,
    pub refs: Vec<u64>,
    pub scalars: Vec<u8>,
    /// What its numbers stay below.
    pub(crate) most: Most,
    /// Content hash -> first row with it, then a chain through `next`.
    dedup: FxHashMap<u64, u32>,
    next: Vec<u32>,
}

impl Default for ValueTable {
    fn default() -> Self {
        ValueTable::below(Most::PACK)
    }
}

impl ValueTable {
    /// An empty table whose numbers stay below `most`.
    pub fn below(most: Most) -> ValueTable {
        ValueTable {
            rows: Vec::new(),
            refs: Vec::new(),
            scalars: Vec::new(),
            most,
            dedup: FxHashMap::default(),
            next: Vec::new(),
        }
    }

    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// The row holding this content, appended if new. Every `Ref::Value` in `refs` must already
    /// be a row (children first).
    pub fn intern(
        &mut self,
        kind: u8,
        tag: u8,
        refs: &[Ref],
        scalars: &[u8],
    ) -> Result<u32, Error> {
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
    pub fn intern_encoded(
        &mut self,
        kind: u8,
        tag: u8,
        words: &[u64],
        scalars: &[u8],
    ) -> Result<u32, Error> {
        let h = Self::content_hash(kind, tag, words, scalars);
        let Self {
            rows,
            refs,
            scalars: scalar_buf,
            most,
            dedup,
            next,
        } = self;
        let entry = dedup.entry(h);
        // The first row of the hash, once none of them has this content.
        let head = match &entry {
            Entry::Occupied(occ) => {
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
                            return Ok(cand);
                        }
                    }
                    let nxt = next[ci];
                    if nxt == u32::MAX {
                        break;
                    }
                    cand = nxt;
                }
                head
            }
            Entry::Vacant(_) => u32::MAX,
        };
        let (id, row) = new_row((rows, refs, scalar_buf), most, (kind, tag), words, scalars)?;
        refs.extend_from_slice(words);
        scalar_buf.extend_from_slice(scalars);
        rows.push(row);
        next.push(head);
        entry.insert_entry(id);
        Ok(id)
    }

    /// The hash [`ValueTable::intern_encoded`] finds a row's candidates by.
    fn content_hash(kind: u8, tag: u8, words: &[u64], scalars: &[u8]) -> u64 {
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
}

/// The row of `words` and `scalars` after a table's `rows`, `refs` and `bytes`, and its index:
/// each number below `most` (spec 017 FR71), as are the ends of its references and scalars (the
/// next row's starts, or the table's length, which a reader ends the last row at).
fn new_row(
    (rows, refs, bytes): (&[ValueRow], &[u64], &[u8]),
    most: &Most,
    (kind, tag): (u8, u8),
    words: &[u64],
    scalars: &[u8],
) -> Result<(u32, ValueRow), Error> {
    use SectionKind::{Value, ValueRefs, ValueScalars};
    number(ValueRefs, refs.len() + words.len(), most.places)?;
    number(ValueScalars, bytes.len() + scalars.len(), most.places)?;
    let row = ValueRow {
        kind,
        tag,
        count: number(ValueRefs, words.len(), most.places)?,
        refs_at: number(ValueRefs, refs.len(), most.places)?,
        scalars_at: number(ValueScalars, bytes.len(), most.places)?,
    };
    Ok((number(Value, rows.len(), most.rows)?, row))
}

/// Lists of 32-bit ids (names of `all`, `ctors`, level parameters, extra constant names).
pub struct ListTable {
    pub offsets: Vec<u32>,
    pub ids: Vec<u32>,
    /// What its numbers stay below.
    most: Most,
    /// Content hash -> first list index with it, chained through `next` (zero per-list heap allocs).
    dedup: FxHashMap<u64, u32>,
    next: Vec<u32>,
}

impl Default for ListTable {
    fn default() -> Self {
        ListTable::new()
    }
}

impl ListTable {
    pub fn new() -> ListTable {
        ListTable::below(Most::PACK)
    }

    /// An empty table whose numbers stay below `most`.
    pub fn below(most: Most) -> ListTable {
        ListTable {
            offsets: vec![0],
            ids: Vec::new(),
            most,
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

    pub fn intern(&mut self, ids: &[u32]) -> Result<u32, Error> {
        let mut h = mix(0xcbf2_9ce4_8422_2325, ids.len() as u64);
        for &x in ids {
            h = mix(h, x as u64);
        }
        let Self {
            offsets,
            ids: id_buf,
            most,
            dedup,
            next,
        } = self;
        let entry = dedup.entry(h);
        // The first list of the hash, once none of them has these ids.
        let head = match &entry {
            Entry::Occupied(occ) => {
                let head = *occ.get();
                let mut cand = head;
                loop {
                    let ci = cand as usize;
                    let start = offsets[ci] as usize;
                    let end = offsets[ci + 1] as usize;
                    if &id_buf[start..end] == ids {
                        return Ok(cand);
                    }
                    let nxt = next[ci];
                    if nxt == u32::MAX {
                        break;
                    }
                    cand = nxt;
                }
                head
            }
            Entry::Vacant(_) => u32::MAX,
        };
        let i = number(SectionKind::List, offsets.len() - 1, most.rows)?;
        let end = number(SectionKind::List, id_buf.len() + ids.len(), most.places)?;
        id_buf.extend_from_slice(ids);
        offsets.push(end);
        next.push(head);
        entry.insert_entry(i);
        Ok(i)
    }
}

/// The constant and module tables, in the order rows are added.
#[derive(Default)]
pub struct DeclTables {
    pub consts: Vec<ConstRow>,
    pub modules: Vec<ModuleRow>,
}

impl DeclTables {
    /// The row the next constant gets: where a module's constants start, and where they end.
    pub fn next_const(&self, most: &Most) -> Result<u32, Error> {
        number(SectionKind::Const, self.consts.len(), most.rows)
    }

    /// The row the next module gets.
    pub fn next_module(&self, most: &Most) -> Result<u32, Error> {
        number(SectionKind::Module, self.modules.len(), most.rows)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::format::value_kind::CTOR;
    use SectionKind::{Const, List, Module, Value, ValueRefs, ValueScalars};

    /// Row `i` of [`values`]: `refs` references and `bytes` scalar bytes.
    fn row(i: u8, refs: usize, bytes: usize) -> (Vec<u64>, Vec<u8>) {
        (vec![Ref::Scalar(i.into()).encode(); refs], vec![i; bytes])
    }

    /// spec 017 FR71: a value whose row, or the end of whose references or scalar bytes, is past
    /// the table's numbers is an error, and the table keeps the rows it had; with one number more
    /// it is a row.
    #[test]
    fn a_value_table_out_of_numbers_is_an_error_never_another_row() {
        // The third row's index is 2, and its references and bytes end at three times its own.
        for (table, refs, bytes, last) in [
            (Value, 1, 1, 2),
            (ValueRefs, 3, 1, 9),
            (ValueScalars, 1, 3, 9),
        ] {
            for most in [last + 1, last] {
                let limits = match table {
                    Value => Most {
                        rows: most,
                        ..Most::PACK
                    },
                    _ => Most {
                        places: most,
                        ..Most::PACK
                    },
                };
                let fits = most > last;
                let (mut t, mut all) = (ValueTable::below(limits), ValueTable::default());
                let mut third = Ok(0);
                for i in 0..3 {
                    let (w, b) = row(i, refs, bytes);
                    third = t.intern_encoded(CTOR, 0, &w, &b);
                    if fits || i < 2 {
                        all.intern_encoded(CTOR, 0, &w, &b).unwrap();
                    }
                }
                let full = Err(Error::Full { table, most });
                assert_eq!(third, if fits { Ok(2) } else { full });
                assert_eq!(t.len(), if fits { 3 } else { 2 }, "{table:?}");
                assert_eq!((&t.rows, &t.refs), (&all.rows, &all.refs));
                assert_eq!(t.scalars, all.scalars);
            }
        }
    }

    /// spec 017 FR71: a list whose index or whose ids' end is past the table's numbers is an
    /// error, and so is a constant's or a module's row; with one number more each is written.
    #[test]
    fn a_list_or_a_declaration_out_of_numbers_is_an_error() {
        for (rows, places, full) in [(3, 7, None), (2, 7, Some(2)), (3, 6, Some(6))] {
            let mut t = ListTable::below(Most {
                rows,
                places,
                ..Most::PACK
            });
            let got: Vec<_> = (0..3).map(|i| t.intern(&[i, i + 1])).collect();
            assert_eq!(got[..2], [Ok(0), Ok(1)]);
            let want = full.map_or(Ok(2), |most| Err(Error::Full { table: List, most }));
            assert_eq!(got[2], want);
            assert_eq!(t.len(), if full.is_some() { 2 } else { 3 });
            assert_eq!(t.intern(&[1, 2]), Ok(1));
        }
        let mut d = DeclTables::default();
        d.modules.push(ModuleRow::default());
        d.modules.push(ModuleRow::default());
        let most = |rows| Most { rows, ..Most::PACK };
        assert_eq!(d.next_const(&most(1)), Ok(0));
        assert_eq!(d.next_module(&most(3)), Ok(2));
        let full = |table, most| Err(Error::Full { table, most });
        assert_eq!(d.next_module(&most(2)), full(Module, 2));
        assert_eq!(d.next_const(&most(0)), full(Const, 0));
    }
}
