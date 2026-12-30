//! Two of a file's tables while it's made: generic closure-free values ([`ValueTable`]) and lists of ids ([`ListTable`]). The same content gets the same
//! row, and a row is appended only after every row it references (children first).

use crate::format::{NONE, Ref, SectionKind};
use crate::raw::Error;
use hashbrown::HashTable;
use slean_base::hash::{FNV1A_OFFSET, fold};

/// spec 017 FR71: what the numbers a pack stores stay below. Each is an index, an offset or a
/// length kept in 32 bits or fewer, and cut to its low bits it would be another row's: a writer
/// that needs a larger one stops with [`Error::Full`]. A test makes them small.
#[derive(Clone, Copy, Debug)]
pub struct Most {
    /// A row's index in its table ([`NONE`] is no row's).
    pub rows: u32,
    /// Where a row's bytes, references or ids start or end in its table.
    pub places: u32,
}

impl Most {
    pub const PACK: Most = Most {
        rows: NONE,
        places: u32::MAX,
    };
}

impl Default for Most {
    fn default() -> Most {
        Most::PACK
    }
}

/// spec 017 FR71: `at` as a number of `table`, checked to be below `most`.
pub(crate) fn number(table: SectionKind, at: usize, most: u32) -> Result<u32, Error> {
    slean_term::number(at, most).ok_or(Error::Full { table, most })
}

/// Finds a table's rows by their contents. It has nothing but their numbers, 5 bytes for each place that it has: whoever asks has the rows.
#[derive(Default)]
pub(crate) struct ByContent(HashTable<u32>);

impl ByContent {
    /// (a table goes by the highest bits and by the lowest)
    fn mixed(hash: u64) -> u64 {
        slean_base::hash::mix_hash(hash, 0)
    }

    /// The row that `is` the one, among those whose contents have the hash `of`.
    #[inline]
    pub fn find(&self, of: u64, is: impl Fn(u32) -> bool) -> Option<u32> {
        self.0.find(Self::mixed(of), |r| is(*r)).copied()
    }

    /// Adds `row`, the first number that isn't here yet, whose contents have the hash `of`; `hash` gives that of any row before it.
    #[inline]
    pub fn add(&mut self, of: u64, row: u32, hash: impl Fn(u32) -> u64) {
        if self.0.len() == self.0.capacity() {
            self.grow(row, hash);
        }
        self.0.insert_unique(Self::mixed(of), row, |_| {
            unreachable!("there's room for it")
        });
    }

    /// Room for twice as many as there are. (The old one goes first, so there are never two: of a hundred million rows each is 700 MB.)
    #[cold]
    fn grow(&mut self, rows: u32, hash: impl Fn(u32) -> u64) {
        self.0 = HashTable::new();
        let mut all = HashTable::with_capacity(2 * (rows as usize).max(32));
        for r in 0..rows {
            all.insert_unique(Self::mixed(hash(r)), r, |_| {
                unreachable!("there's room for all")
            });
        }
        self.0 = all;
    }
}

/// A value: its references and its scalars end where the next one's begin.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct OneValue {
    kind: u8,
    tag: u8,
    refs_at: u32,
    scalars_at: u32,
}

/// The value table: rows, their references and their scalar bytes.
#[derive(Default)]
pub struct ValueTable {
    rows: Vec<OneValue>,
    /// Each in 32 bits: what it refers to in the upper three, the row or the number below. One without room there is in `wide`, and here is its place ([`WIDE`]).
    refs: Vec<u32>,
    /// As [`Ref::encode`] has them.
    wide: Vec<u64>,
    scalars: Vec<u8>,
    /// What its numbers stay below.
    most: Most,
    by_content: ByContent,
}

/// How many bits of a word of [`ValueTable::refs`] are the row or the number.
const BITS: u32 = 29;
const WIDE: u32 = 7;

/// The upper three bits of `r` in such a word, and what's to be in the others.
fn word_of(r: Ref) -> (u32, u64) {
    match r {
        Ref::Scalar(v) => (0, v),
        Ref::Value(i) => (1, i.into()),
        Ref::Name(i) => (2, i.into()),
        Ref::Level(i) => (3, i.into()),
        Ref::Expr(i) => (4, i.into()),
        Ref::Str(i) => (5, i.into()),
        Ref::Nat(i) => (6, i.into()),
    }
}

impl ValueTable {
    /// An empty table whose numbers stay below `most`.
    pub fn below(most: Most) -> ValueTable {
        ValueTable {
            most,
            ..Default::default()
        }
    }

    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// The row `r`: its kind, its tag, what it refers to, and its scalars.
    pub fn row(&self, r: u32) -> (u8, u8, impl Iterator<Item = Ref>, &[u8]) {
        let r = r as usize;
        let row = self.rows[r];
        let next = self.rows.get(r + 1);
        let refs = next.map_or(self.refs.len(), |n| n.refs_at as usize);
        let scalars = next.map_or(self.scalars.len(), |n| n.scalars_at as usize);
        let refs = self.refs[row.refs_at as usize..refs]
            .iter()
            .map(|w| self.of_word(*w));
        (
            row.kind,
            row.tag,
            refs,
            &self.scalars[row.scalars_at as usize..scalars],
        )
    }

    fn of_word(&self, w: u32) -> Ref {
        let i = w & ((1 << BITS) - 1);
        match w >> BITS {
            0 => Ref::Scalar(i.into()),
            1 => Ref::Value(i),
            2 => Ref::Name(i),
            3 => Ref::Level(i),
            4 => Ref::Expr(i),
            5 => Ref::Str(i),
            6 => Ref::Nat(i),
            _ => Ref::decode(self.wide[i as usize]).expect("one that was put in"),
        }
    }

    /// No other one comes: what finds one by its contents goes.
    pub(crate) fn is_whole(&mut self) {
        self.by_content = ByContent::default();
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
        use SectionKind::{Value, ValueRefs, ValueScalars};
        let of = content_hash(kind, tag, refs.iter().copied(), scalars);
        let is = |r: u32| {
            let its = self.row(r);
            // (none is most often none at an address that nothing lies at, and to compare zero bytes there takes a processor with masked loads as long as 200 others)
            let has_its_scalars =
                its.3.len() == scalars.len() && (scalars.is_empty() || its.3 == scalars);
            (its.0, its.1) == (kind, tag) && has_its_scalars && its.2.eq(refs.iter().copied())
        };
        if let Some(r) = self.by_content.find(of, is) {
            return Ok(r);
        }
        // (where the row ends is a number, too: the next one's begin, or the table's length)
        let most = self.most;
        number(ValueRefs, self.refs.len() + refs.len(), most.places)?;
        number(
            ValueScalars,
            self.scalars.len() + scalars.len(),
            most.places,
        )?;
        let row = OneValue {
            kind,
            tag,
            refs_at: number(ValueRefs, self.refs.len(), most.places)?,
            scalars_at: number(ValueScalars, self.scalars.len(), most.places)?,
        };
        let r = number(Value, self.rows.len(), most.rows)?;
        let (refs_were, wide_were) = (self.refs.len(), self.wide.len());
        for x in refs {
            let word = match word_of(*x) {
                (what, v) if v < 1 << BITS => Ok(what << BITS | v as u32),
                _ => {
                    self.wide.push(x.encode());
                    let place = number(ValueRefs, self.wide.len() - 1, 1 << BITS);
                    place.map(|place| WIDE << BITS | place)
                }
            };
            match word {
                Ok(word) => self.refs.push(word),
                Err(e) => {
                    self.refs.truncate(refs_were);
                    self.wide.truncate(wide_were);
                    return Err(e);
                }
            }
        }
        self.scalars.extend_from_slice(scalars);
        self.rows.push(row);
        let mut by_content = std::mem::take(&mut self.by_content);
        by_content.add(of, r, |r| {
            let its = self.row(r);
            content_hash(its.0, its.1, its.2, its.3)
        });
        self.by_content = by_content;
        Ok(r)
    }
}

/// The hash by which [`ValueTable::intern`] finds a row.
fn content_hash(kind: u8, tag: u8, refs: impl Iterator<Item = Ref>, scalars: &[u8]) -> u64 {
    let h = fold(FNV1A_OFFSET, u64::from(kind) << 8 | u64::from(tag));
    let h = refs.fold(h, |h, r| fold(h, r.encode()));
    let (words, rest) = scalars.as_chunks::<8>();
    let h = words.iter().fold(h, |h, w| fold(h, u64::from_le_bytes(*w)));
    let mut last = [0; 8];
    last[..rest.len()].copy_from_slice(rest);
    fold(fold(h, u64::from_le_bytes(last)), scalars.len() as u64)
}

/// Lists of 32-bit ids (names of `all`, `ctors`, level parameters, extra constant names).
pub struct ListTable {
    pub offsets: Vec<u32>,
    pub ids: Vec<u32>,
    /// What its numbers stay below.
    most: Most,
    by_content: ByContent,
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
            by_content: ByContent::default(),
        }
    }

    pub fn len(&self) -> usize {
        self.offsets.len() - 1
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The list `r`.
    pub fn row(&self, r: u32) -> &[u32] {
        let at = |i: usize| self.offsets[i] as usize;
        &self.ids[at(r as usize)..at(r as usize + 1)]
    }

    /// No other one comes: what finds one by its contents goes.
    pub(crate) fn is_whole(&mut self) {
        self.by_content = ByContent::default();
    }

    /// The row of the list `ids`, appended if new.
    pub fn intern(&mut self, ids: &[u32]) -> Result<u32, Error> {
        let hash = |ids: &[u32]| {
            let h = fold(FNV1A_OFFSET, ids.len() as u64);
            ids.iter().fold(h, |h, x| fold(h, (*x).into()))
        };
        if let Some(r) = self.by_content.find(hash(ids), |r| self.row(r) == ids) {
            return Ok(r);
        }
        let r = number(SectionKind::List, self.len(), self.most.rows)?;
        let end = number(
            SectionKind::List,
            self.ids.len() + ids.len(),
            self.most.places,
        )?;
        self.ids.extend_from_slice(ids);
        self.offsets.push(end);
        let mut by_content = std::mem::take(&mut self.by_content);
        by_content.add(hash(ids), r, |r| hash(self.row(r)));
        self.by_content = by_content;
        Ok(r)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::format::value_kind::CTOR;
    use SectionKind::{List, Value, ValueRefs, ValueScalars};

    /// Row `i` of [`values`]: `refs` references and `bytes` scalar bytes.
    fn row(i: u8, refs: usize, bytes: usize) -> (Vec<Ref>, Vec<u8>) {
        (vec![Ref::Scalar(i.into()); refs], vec![i; bytes])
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
                    third = t.intern(CTOR, 0, &w, &b);
                    if fits || i < 2 {
                        all.intern(CTOR, 0, &w, &b).unwrap();
                    }
                }
                let full = Err(Error::Full { table, most });
                assert_eq!(third, if fits { Ok(2) } else { full });
                assert_eq!(t.len(), if fits { 3 } else { 2 }, "{table:?}");
                assert_eq!((&t.rows, &t.refs), (&all.rows, &all.refs));
                assert_eq!((&t.wide, &t.scalars), (&all.wide, &all.scalars));
            }
        }
    }

    /// spec 017 FR71: a list whose index or whose ids' end is past the table's numbers is an
    /// error; with one number more it's a row.
    #[test]
    fn a_list_out_of_numbers_is_an_error() {
        for (rows, places, full) in [(3, 7, None), (2, 7, Some(2)), (3, 6, Some(6))] {
            let mut t = ListTable::below(Most { rows, places });
            let got: Vec<_> = (0..3).map(|i| t.intern(&[i, i + 1])).collect();
            assert_eq!(got[..2], [Ok(0), Ok(1)]);
            let want = full.map_or(Ok(2), |most| Err(Error::Full { table: List, most }));
            assert_eq!(got[2], want);
            assert_eq!(t.len(), if full.is_some() { 2 } else { 3 });
            assert_eq!(t.intern(&[1, 2]), Ok(1));
        }
    }

    /// spec 017 FR53: a value of any content comes back as it was, equal ones have one row, and no two others, whatever it refers to: rows from 2^29 on and scalars of
    /// 63 bits, which have no room in a word, too. The same of lists.
    #[test]
    fn a_value_has_one_row_which_says_it() {
        let mut r = slean_base::random::Random::new(1);
        let (mut t, mut lists) = (ValueTable::default(), ListTable::new());
        type Row = (u8, u8, Vec<Ref>, Vec<u8>);
        let (mut rows, mut all): (Vec<Row>, Vec<Vec<u32>>) = Default::default();
        let mut wide = 0;
        for i in 0..100_000 {
            let mut one = |_| {
                let v = match r.below(6u32) {
                    0 => u32::MAX - r.below(3u32),
                    1 => (1 << BITS) - 1 + r.below(3u32),
                    _ => r.below(5u32),
                };
                match r.below(8u32) {
                    0 => Ref::Value(v),
                    1 => Ref::Name(v),
                    2 => Ref::Level(v),
                    3 => Ref::Expr(v),
                    4 => Ref::Str(v),
                    5 => Ref::Nat(v),
                    6 => Ref::Scalar(v.into()),
                    _ => Ref::Scalar((1 << 63) - 1 - u64::from(v)),
                }
            };
            let refs: Vec<Ref> = (0..i % 4).map(&mut one).collect();
            wide += refs.iter().filter(|x| word_of(**x).1 >= 1 << BITS).count();
            let scalars: Vec<u8> = (0..r.below(3u32) * 5)
                .map(|_| r.below(2u32) as u8)
                .collect();
            let row = (r.below(3u32) as u8, r.below(3u32) as u8, refs, scalars);
            let at = t.intern(row.0, row.1, &row.2, &row.3).unwrap() as usize;
            match rows.get(at) {
                Some(was) => assert_eq!(*was, row, "{i}"),
                None => {
                    assert_eq!(at, rows.len(), "{i}");
                    rows.push(row);
                }
            }
            let list: Vec<u32> = (0..r.below(4u32))
                .map(|_| u32::MAX - r.below(9u32))
                .collect();
            let at = lists.intern(&list).unwrap() as usize;
            match all.get(at) {
                Some(was) => assert_eq!(*was, list, "{i}"),
                None => {
                    assert_eq!(at, all.len(), "{i}");
                    all.push(list);
                }
            }
        }
        assert!(
            rows.len() > 20_000 && rows.len() < 90_000 && wide > 1_000,
            "{}, {wide}",
            rows.len()
        );
        let once: std::collections::HashSet<String> =
            rows.iter().map(|v| format!("{v:?}")).collect();
        assert_eq!((once.len(), t.len()), (rows.len(), rows.len()));
        let once: std::collections::HashSet<&Vec<u32>> = all.iter().collect();
        assert_eq!(
            (once.len(), lists.len(), all.len()),
            (1 + 9 + 81 + 729, 1 + 9 + 81 + 729, 820)
        );
        t.is_whole();
        for (at, row) in (0..).zip(&rows) {
            let (kind, tag, refs, scalars) = t.row(at);
            assert_eq!((kind, tag, refs.collect(), scalars.to_vec()), *row);
        }
        assert!((0..).zip(&all).all(|(at, list)| lists.row(at) == list));
    }
}
