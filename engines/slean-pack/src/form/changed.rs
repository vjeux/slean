//! For tests and checks alone (the feature `testing`): a file that somebody has changed on purpose, everything right again that it says of its bytes ([`Apart`]), and
//! one of rows that somebody has put together by hand ([`ByHand`]). So what reads its rows is asked, and not only the door (spec 017 FR74). The first goes by the
//! format's description ([`super::layout`]) and by none of the reader's code.

use super::gathered::Gathered;
use super::layout::{self, Array, Group, Table};
use crate::adapter::PartInfo;
use crate::format::{ConstRow, ModuleRow, Profile, Ref};
use crate::raw::{Error, Pack};
use crate::tables::Most;
use slean_term::{Builder, ExprId, Store, Terms as _};

/// A file apart: what its head and its front say, and its pieces, unpacked.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Apart {
    /// The head and the front.
    says: Vec<u8>,
    pub pieces: Vec<Vec<u8>>,
    /// What lies behind the last piece.
    behind: Vec<u8>,
}

fn word(b: &[u8], at: usize) -> Option<usize> {
    let its = b.get(at..at.checked_add(4)?)?.first_chunk()?;
    Some(u32::from_le_bytes(*its) as usize)
}

/// The piece whose bytes in the file are `packed`, and which has `long` bytes itself. `None` where it can't have so many: nobody makes room for them then.
fn unpacked(packed: &[u8], long: usize) -> Option<Vec<u8>> {
    if long > packed.len().checked_mul(layout::MOST_FROM_ONE)? {
        return None;
    }
    if packed.len() == long {
        return Some(packed.to_vec());
    }
    let mut room = vec![0; long.checked_add(super::lz4::margin(packed.len()))?];
    let from = room.len().checked_sub(packed.len())?;
    room[from..].copy_from_slice(packed);
    super::lz4::unpack(&mut room, packed.len(), long).then_some(())?;
    room.truncate(long);
    Some(room)
}

impl Apart {
    /// `None` where `file` hasn't this form, or not in all that this goes by.
    pub fn of(file: &[u8]) -> Option<Apart> {
        if file.get(..8)? != &layout::MAGIC[..] {
            return None;
        }
        let from = layout::HEAD.checked_add(word(file, layout::FRONT_LENGTH_AT)?)?;
        let mut its = Apart {
            says: file.get(..from)?.to_vec(),
            pieces: Vec::new(),
            behind: Vec::new(),
        };
        let (rows, n) = its.array(Array::Pieces, Table::Name)?;
        let mut at = from;
        for i in 0..n {
            let row = rows + i * layout::PIECE_ROW;
            let piece = file.get(at..at.checked_add(word(file, row)?)?)?;
            at += piece.len();
            its.pieces.push(unpacked(piece, word(file, row + 4)?)?);
        }
        its.behind = file[at..].to_vec();
        Some(its)
    }

    /// Where the array `what` of `table` lies in what the head and the front say, and how many entries it has.
    fn array(&self, what: Array, table: Table) -> Option<(usize, usize)> {
        let b = &self.says;
        let row = |i: usize| layout::HEAD + 4 + i * layout::ARRAY_ROW;
        let is_it = |r: &usize| b.get(*r..*r + 2) == Some(&[what as u8, table as u8]);
        let mut rows = (0..word(b, layout::HEAD)?).map(row);
        let r = rows.by_ref().take_while(|r| *r < b.len()).find(is_it)?;
        Some((layout::HEAD.checked_add(word(b, r + 8)?)?, word(b, r + 4)?))
    }

    /// Which piece has the row `row` of `table`, and the row's place there.
    pub fn place(&self, table: Table, row: u32) -> Option<(usize, usize)> {
        let (runs, n) = self.array(Array::Runs, table)?;
        let of = |i: usize, column: usize| word(&self.says, runs + i * layout::RUN_ROW + column);
        let i = (0..n)
            .rev()
            .find(|&i| of(i, 0).is_some_and(|first| first <= row as usize))?;
        let (from, each) = (row as usize - of(i, 0)?, self.each(runs, i)?);
        Some((of(i, 4)? + from / each, from % each))
    }

    /// How many rows each piece of run `i` has but the last, of the runs that lie at `runs`. `None` where that's more than a number.
    fn each(&self, runs: usize, i: usize) -> Option<usize> {
        let shift = *self.says.get(runs + i * layout::RUN_ROW + 8)?;
        1usize.checked_shl(shift.into())
    }

    /// The pieces of `table`.
    pub fn pieces_of(&self, table: Table) -> std::ops::Range<usize> {
        let its = || {
            let (runs, n) = self.array(Array::Runs, table)?;
            let of = |i: usize| word(&self.says, runs + i * layout::RUN_ROW + 4);
            Some(of(0)?..of(n.checked_sub(1)?)?)
        };
        its().unwrap_or(0..0)
    }

    /// Where each piece lies in the file that this is of, packed as it is there.
    pub fn places(&self) -> Vec<std::ops::Range<usize>> {
        let its = || {
            let (rows, n) = self.array(Array::Pieces, Table::Name)?;
            let mut at = self.says.len();
            let place = |i| {
                let from = at;
                at += word(&self.says, rows + i * layout::PIECE_ROW)?;
                Some(from..at)
            };
            (0..n).map(place).collect::<Option<_>>()
        };
        its().unwrap_or_default()
    }

    /// The file of these, its pieces as they are and nothing packed: their lengths, their checksums and the file's identity are what they are now.
    pub fn file(&self) -> Vec<u8> {
        let mut says = self.says.clone();
        let (rows, _) = self
            .array(Array::Pieces, Table::Name)
            .expect("it was a file");
        for (i, piece) in self.pieces.iter().enumerate() {
            let row = rows + i * layout::PIECE_ROW;
            let length = (piece.len() as u32).to_le_bytes();
            says[row..row + 4].copy_from_slice(&length);
            says[row + 4..row + 8].copy_from_slice(&length);
            let mut padded = piece.clone();
            padded.resize(layout::padded(piece.len()), 0);
            says[row + 8..row + layout::PIECE_ROW]
                .copy_from_slice(&slean_base::hash::digest(&padded)[..16]);
        }
        let identity = [&says[..layout::IDENTITY_AT], &says[layout::HEAD..]].concat();
        says[layout::IDENTITY_AT..layout::HEAD]
            .copy_from_slice(&slean_base::hash::digest(&identity));
        [says, self.pieces.concat(), self.behind.clone()].concat()
    }

    /// Makes the expression `row` one of a kind that there isn't.
    pub fn no_expression(&mut self, row: u32) -> Option<()> {
        let (piece, place) = self.place(Table::Expr, row)?;
        let b = self.pieces.get_mut(piece)?;
        // (the rows' control bytes lie behind the far numbers: how many of these, their lengths, themselves)
        let mut from = 0;
        let n = layout::number(b, &mut from)? as usize;
        let length = |i: usize| {
            let how = b.get(from + i / 4)? >> (2 * (i % 4)) & 3;
            Some(usize::from(layout::far::SHORT[usize::from(how)]))
        };
        let numbers = (0..n).map(length).sum::<Option<usize>>()?;
        let its = b.get_mut(from + n.div_ceil(4) + numbers + place)?;
        // (its kind is in the upper four bits, and 14 is none)
        *its = *its & 0x0f | 14 << 4;
        Some(())
    }

    /// The array `what` of the front, which is of no table, each entry `long` bytes.
    pub fn entries(&mut self, what: Array, long: usize) -> Option<&mut [u8]> {
        let (at, n) = self.array(what, Table::Name)?;
        self.says.get_mut(at..at + n * long)
    }

    /// How many rows each piece of `table` has, with the piece's number. `None` where the runs say more pieces than the file has.
    fn rows_of(&self, table: Table) -> Option<Vec<(usize, usize)>> {
        let (runs, n) = self.array(Array::Runs, table)?;
        let of = |i: usize, column: usize| word(&self.says, runs + i * layout::RUN_ROW + column);
        let mut all = Vec::new();
        for i in 1..n {
            let (from, to, first) = (of(i - 1, 0)?, of(i, 0)?, of(i - 1, 4)?);
            let each = self.each(runs, i - 1)?;
            let pieces = to.checked_sub(from)?.div_ceil(each);
            if first + pieces > self.pieces.len() || all.len() + pieces > self.pieces.len() {
                return None;
            }
            let rows = (from..to).step_by(each).map(|at| each.min(to - at));
            all.extend((first..).zip(rows));
        }
        Some(all)
    }

    /// The shapes of the values ([`layout::value::ShapeRow`]).
    pub fn shapes(&mut self) -> Option<&mut [u8]> {
        let (at, n) = self.array(Array::Shapes, Table::Value)?;
        self.says.get_mut(at..at + n * layout::value::SHAPE_ROW)
    }

    /// Makes it right again what the front says of how much room the values' objects take, by what the shapes and the pieces say now.
    pub fn values_begin_again(&mut self) -> Option<()> {
        use layout::value::{GIVEN, RARE, SHAPE_ROW, object_words};
        let shapes = self.shapes()?.to_vec();
        let (mut before, mut words) = (vec![0], 0);
        for (piece, rows) in self.rows_of(Table::Value)? {
            let (b, mut at) = (self.pieces.get(piece)?, 0);
            // (of nothing a piece has more than it has bytes)
            let count = |at: &mut usize| {
                let n = usize::try_from(layout::number(b, at)?).ok()?;
                (n <= b.len()).then_some(n)
            };
            let far: Option<Vec<usize>> = (0..8).map(|_| count(&mut at)).collect();
            for (kind, n) in (0..).zip(far?) {
                // (how long each one is, and then they themselves)
                let length = |i: usize| {
                    let how = b.get(at + i / 4)? >> (2 * (i % 4)) & 3;
                    Some(usize::from(layout::far::of_kind(kind)[usize::from(how)]))
                };
                let lengths = (0..n).map(length).sum::<Option<usize>>()?;
                at += n.div_ceil(4) + lengths;
            }
            let says = b.get(at..at + rows)?;
            at += rows;
            for &shape in says {
                let shape = match shape {
                    RARE => count(&mut at)?,
                    shape => shape.into(),
                };
                let shape = shapes.chunks_exact(SHAPE_ROW).nth(shape)?;
                let mut said = |k: usize| match u16::from_le_bytes([shape[k], shape[k + 1]]) {
                    GIVEN => count(&mut at),
                    n => Some(n.into()),
                };
                let (refs, scalars) = (said(2)?, said(4)?);
                words += object_words(shape[0], refs, scalars);
            }
            before.push(words as u32);
        }
        let (at, n) = self.array(Array::Begins, Table::Value)?;
        let its = self.says.get_mut(at..at + 4 * n)?;
        for (its, words) in its.chunks_exact_mut(4).zip(&before) {
            its.copy_from_slice(&words.to_le_bytes());
        }
        (n == before.len()).then_some(())
    }

    /// The word `word` ([`layout::module`]) of the row that the front has of the module `row`.
    pub fn word_of_module(&mut self, row: u32, word: usize) -> Option<&mut [u8]> {
        let rows = self.entries(Array::Modules, layout::module::ROW)?;
        rows.chunks_exact_mut(layout::module::ROW)
            .nth(row as usize)?
            .get_mut(4 * word..4 * word + 4)
    }

    /// Changes the pieces of `table`, whose rows have `n` columns ([`layout::columns`]): `change` gets the columns of each piece, a number for each of its rows.
    pub fn change_columns(
        &mut self,
        table: Table,
        n: usize,
        mut change: impl FnMut(&mut [Vec<u64>]),
    ) -> Option<()> {
        for piece in self.pieces_of(table) {
            let (b, mut at) = (self.pieces.get_mut(piece)?, 0);
            let mut all = Vec::new();
            while at < b.len() {
                all.push(layout::number(b, &mut at)?);
            }
            let whole = |column: &[u64]| {
                let mut last = 0u64;
                let mut next = |more: &u64| {
                    last = last.wrapping_add(layout::unfolded(*more) as u64);
                    last
                };
                column.iter().map(&mut next).collect::<Vec<_>>()
            };
            let mut columns: Vec<_> = all.chunks(all.len() / n).map(whole).collect();
            change(&mut columns);
            b.clear();
            for column in columns {
                let mut last = 0;
                for v in column {
                    layout::put_number(b, layout::folded(v.wrapping_sub(last) as i64));
                    last = v;
                }
            }
        }
        Some(())
    }

    /// Makes every constant one of a kind that there isn't.
    pub fn no_constants(&mut self) -> Option<()> {
        // (the second column: the kind 31, and the flags 7)
        self.change_columns(Table::Const, layout::constant::COLUMNS, |columns| {
            columns[1].fill(0xff)
        })
    }
}

/// A value: its kind, its tag, what it refers to, and its scalars.
pub type OneValue = (u8, u8, Vec<Ref>, Vec<u8>);

/// The library's file of the module that the file `pack` has, the value in each of whose rows is what `change` makes of it. No two of them may be the same then.
pub fn with_values(
    pack: &Pack,
    mut change: impl FnMut(u32, &mut OneValue),
) -> Result<Vec<u8>, crate::adapter::Error> {
    let store = Store::new();
    let mut all = Gathered::new(store.builder());
    crate::merge::add(&mut all, pack, None, Most::PACK)?;
    let values = std::mem::take(&mut all.values);
    let values = (0..values.len() as u32).map(|r| {
        let (kind, tag, refs, scalars) = values.row(r);
        let mut one = (kind, tag, refs.collect(), scalars.to_vec());
        change(r, &mut one);
        one
    });
    let values = values.collect();
    Ok(as_they_are(all, values, Vec::new())?)
}

/// The library's file of the rows `all`, `values` and `lists` (none of which `all` has any of), in one group of each kind that has a table of its own.
fn as_they_are(
    mut all: Gathered<'_>,
    values: Vec<OneValue>,
    lists: Vec<Vec<u32>>,
) -> Result<Vec<u8>, Error> {
    for (r, (kind, tag, refs, scalars)) in (0..).zip(&values) {
        assert_eq!(
            all.values.intern(*kind, *tag, refs, scalars)?,
            r,
            "one that was there"
        );
    }
    for (r, list) in (0..).zip(&lists) {
        assert_eq!(all.lists.intern(list)?, r, "one that was there");
    }
    let ends =
        [Group::Statement, Group::Code, Group::Rest].map(|group| (group as u8, all.counts()));
    let made = super::write::of_rows(&all.finished(), &ends, Default::default(), Profile::Package)?;
    Ok(made.file(*slean_base::made::number()))
}

/// The rows of a library that somebody has put together by hand, for what no official file has: each at the place in its table that it has here.
#[derive(Default)]
pub struct ByHand {
    pub values: Vec<OneValue>,
    pub lists: Vec<Vec<u32>>,
    pub consts: Vec<ConstRow>,
    pub parts: Vec<PartInfo>,
    pub modules: Vec<ModuleRow>,
}

impl ByHand {
    /// Its file, with the terms that `make` makes, each under the number that it has there; and what `make` gave.
    pub fn file<T>(self, make: impl FnOnce(&mut Builder<'_>) -> T) -> Result<(Vec<u8>, T), Error> {
        let store = Store::new();
        let mut all = Gathered::new(store.builder());
        let made = make(&mut all.terms);
        for e in 0..all.terms.used().exprs {
            let its = all.terms.expr_view(ExprId(e));
            assert_eq!(all.expr(&its)?, ExprId(e));
        }
        (all.consts, all.parts, all.modules) = (self.consts, self.parts, self.modules);
        Ok((as_they_are(all, self.values, self.lists)?, made))
    }
}

/// The file `file`, which says that it's one of `profile`.
pub fn called(mut file: Vec<u8>, profile: Profile) -> Vec<u8> {
    file[layout::KIND_AT] = profile as u8;
    super::write::identify(&mut file).expect("a file");
    file
}

/// The bytes of the file `whole` that was changed to `changed`, everything right again that it says of its bytes: of a file with pieces the lengths and the checksums of
/// what's there now, and how much room its values' objects take; but if that's what somebody has changed, it stays. One whose head or front can't be read any more is
/// left as it is: it's refused at the door either way.
pub fn sealed_again(changed: Vec<u8>) -> Vec<u8> {
    let rows = || {
        changed.starts_with(&layout::MAGIC).then_some(())?;
        let from = layout::HEAD.checked_add(word(&changed, layout::FRONT_LENGTH_AT)?)?;
        let its = Apart {
            says: changed.get(..from)?.to_vec(),
            pieces: Vec::new(),
            behind: Vec::new(),
        };
        let (rows, n) = its.array(Array::Pieces, Table::Name)?;
        (rows + n * layout::PIECE_ROW <= from).then_some((its, rows, n, from))
    };
    let Some((mut its, rows, n, mut at)) = rows() else {
        return changed;
    };
    let (from, of_values) = (at, its.pieces_of(Table::Value));
    for i in 0..n {
        let row = rows + i * layout::PIECE_ROW;
        let packed =
            word(&its.says, row).and_then(|packed| changed.get(at..at.checked_add(packed)?));
        let Some(packed) = packed else {
            return changed;
        };
        at += packed.len();
        let mut padded = packed.to_vec();
        padded.resize(layout::padded(packed.len()), 0);
        its.says[row + 8..row + layout::PIECE_ROW]
            .copy_from_slice(&slean_base::hash::digest(&padded)[..16]);
        let long = word(&its.says, row + 4).filter(|_| of_values.contains(&i));
        let piece = long.and_then(|long| unpacked(packed, long));
        its.pieces.push(piece.unwrap_or_default());
    }
    let identity = |says: &[u8]| {
        let of = [&says[..layout::IDENTITY_AT], &says[layout::HEAD..]].concat();
        slean_base::hash::digest(&of)
    };
    let mut again = its.clone();
    // (with what was changed there right again it'd be the file that it was)
    let is_another = |says: &[u8]| identity(says)[..] != changed[layout::IDENTITY_AT..layout::HEAD];
    if again.values_begin_again().is_some() && is_another(&again.says) {
        its = again;
    }
    let identity = identity(&its.says);
    its.says[layout::IDENTITY_AT..layout::HEAD].copy_from_slice(&identity);
    [&its.says, &changed[from..]].concat()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::adapter;
    use crate::raw::Pack;
    use slean_olean::image::Image;

    /// Two modules' own files with their code, and a library of both, which is packed in another way.
    fn files() -> Vec<Vec<u8>> {
        let lib = slean_test_env::stock_toolchain().unwrap_or_else(|e| panic!("{e}"));
        let module = |name: &str| {
            let module = slean_base::names::printed(name).collect();
            let its = slean_base::modname::path(
                &lib.join("lib/lean"),
                &module,
                slean_base::part::Part::Olean,
            );
            let code = [its.with_extension("ir.sig"), its.with_extension("ir")];
            let code = Image::open_chain(&code).unwrap();
            let ilean = std::fs::read(its.with_extension("ilean")).unwrap();
            let beside = vec![
                crate::ilean::section(&ilean),
                crate::c_text::section(&ilean),
            ];
            adapter::module_pack(
                &module,
                &Image::open_module(&its).unwrap(),
                Some(&code),
                beside,
            )
            .unwrap()
        };
        let mut all: Vec<_> = ["Init.Data.Option.BasicAux", "Init.Data.Nat.Sqrt.Basic"]
            .map(module)
            .into();
        let packs: Vec<Pack> = all
            .iter()
            .map(|b| Pack::of_bytes(b.clone()).unwrap())
            .collect();
        all.push(crate::merge::package(&packs.iter().collect::<Vec<_>>()).unwrap());
        all
    }

    /// Whether `file` opens, and each of its pieces is what the front says of it.
    fn is_right(file: &[u8]) -> bool {
        Pack::of_bytes(file.to_vec()).is_ok_and(|pack| pack.is_what_it_says())
    }

    /// spec 017 FR74: a file that's taken apart and put together with nothing packed is one that every reader takes, and says what it said: else a check that changes one
    /// would ask only whether it's refused.
    #[test]
    fn a_file_with_nothing_packed_says_the_same() {
        for file in files() {
            let apart = Apart::of(&file).expect("a file");
            let open = apart.file();
            assert!(open.len() > file.len(), "some of it was packed");
            assert!(is_right(&file) && is_right(&open));
            // (its front says the same but for the pieces' lengths and checksums)
            let again = Apart::of(&open).expect("a file");
            assert!(
                again.pieces == apart.pieces
                    && again.behind == apart.behind
                    && again.file() == open
            );
            let modules = |file: Vec<u8>| {
                let pack = Pack::of_bytes(file).unwrap();
                let all = adapter::module_files(&pack).unwrap();
                all.into_iter().map(|(_, bytes)| bytes).collect::<Vec<_>>()
            };
            let its = modules(file);
            assert!(!its.is_empty() && its == modules(open));
            // (a piece that somebody has made longer, or shorter: the front says how long it is now)
            for i in [0, apart.pieces.len() / 2, apart.pieces.len() - 1] {
                let (mut longer, mut shorter) = (apart.clone(), apart.clone());
                longer.pieces[i].push(0);
                shorter.pieces[i].pop();
                assert!(
                    is_right(&longer.file()) && is_right(&shorter.file()),
                    "the piece {i}"
                );
            }
        }
    }

    /// spec 017 FR74: whoever seals a file again that somebody has made up goes by nothing that the file says more of than it has: how many rows a run has and how many of them a piece, how long a
    /// piece is once it's unpacked. Such a file is refused at the door, and its front is sealed as it is.
    #[test]
    fn a_made_up_file_says_no_more_than_it_has() {
        for file in files() {
            let apart = Apart::of(&file).unwrap();
            let (runs, n) = apart.array(Array::Runs, Table::Value).unwrap();
            let (last, pieces) = (
                runs + (n - 1) * layout::RUN_ROW,
                apart.rows_of(Table::Value).unwrap(),
            );
            assert!(!pieces.is_empty());
            // (how many rows there are, and that each piece of the last run has so many: 2 to the power of this)
            for (rows, shift) in [
                (1u32 << 26, 0),
                (u32::MAX, 0),
                (u32::MAX, 13),
                (0, 13),
                (1 << 26, 64),
                (1 << 26, 255),
            ] {
                let mut changed = file.clone();
                changed[last..last + 4].copy_from_slice(&rows.to_le_bytes());
                changed[last - layout::RUN_ROW + 8] = shift;
                let its = Apart::of(&changed).unwrap();
                assert_eq!(its.rows_of(Table::Value), None, "{rows} rows, {shift}");
                let sealed = sealed_again(changed.clone());
                assert!(sealed[layout::HEAD..] == changed[layout::HEAD..]);
                // (what its front says is what's asked, so it's sealed)
                let why = Pack::of_bytes(sealed).err().map(|e| e.to_string());
                let of_the_runs = |why: &String| why.contains("runs of the table Value");
                assert!(
                    why.as_ref().is_some_and(of_the_runs),
                    "{rows} rows, {shift}: {why:?}"
                );
            }
            // (anything else that the front says, and the pieces: whoever seals it again gives a file back)
            for case in 0..3000 {
                let random = &mut slean_base::random::Random::of_case(74, case);
                let mut changed = file.clone();
                for _ in 0..1 + random.below(3) {
                    let end = match random.chance(3, 4) {
                        true => apart.says.len(),
                        false => changed.len(),
                    };
                    let at = layout::HEAD + random.below(end - layout::HEAD);
                    changed[at] = match random.chance(1, 2) {
                        true => changed[at] ^ 1 << random.below(8),
                        false => [0, 1, 0x7F, 0x80, 0xFF][random.below(5)],
                    };
                }
                assert_eq!(sealed_again(changed).len(), file.len(), "case {case}");
            }
            let (rows, n) = apart.array(Array::Pieces, Table::Name).unwrap();
            assert!(n > pieces[0].0);
            let mut changed = file.clone();
            let row = rows + pieces[0].0 * layout::PIECE_ROW;
            changed[row + 4..row + 8].copy_from_slice(&u32::MAX.to_le_bytes());
            assert!(Apart::of(&changed).is_none());
            assert!(Pack::of_bytes(sealed_again(changed)).is_err());
        }
    }

    /// spec 017 FR74: a byte that somebody has changed anywhere behind the front is told, and once the file is sealed again it isn't: what reads the rows is asked then. A file that nobody has
    /// changed stays as it was, and so does one that ends too early.
    #[test]
    fn a_changed_file_sealed_again_is_taken() {
        for file in files() {
            let apart = Apart::of(&file).expect("a file");
            // (any bytes are a piece that isn't packed; a packed one may not be one any more)
            for (file, least) in [(file, 1), (apart.file(), 40)] {
                assert_eq!(sealed_again(file.clone()), file, "nothing was changed");
                let from = apart.says.len();
                let end = file.len() - apart.behind.len();
                let mut taken = 0;
                for at in (from..end).step_by((end - from) / 40) {
                    let mut changed = file.clone();
                    changed[at] ^= 4;
                    assert!(!is_right(&changed), "the byte {at} of {}", file.len());
                    let sealed = sealed_again(changed.clone());
                    assert!(
                        sealed[from..] == changed[from..],
                        "what was changed is there"
                    );
                    taken += usize::from(is_right(&sealed));
                }
                assert!(taken >= least, "{taken}");
                let mut version = file.clone();
                version[layout::HEAD - 1] ^= 1;
                assert!(
                    !is_right(&version) && sealed_again(version) == file,
                    "its identity is its front's"
                );
                let short = file[..end - 1].to_vec();
                assert_eq!(sealed_again(short.clone()), short);
                let head = file[..layout::HEAD / 2].to_vec();
                assert_eq!(sealed_again(head.clone()), head);
                let mut another = file.clone();
                (another[0], another[from]) = (b'X', !another[from]);
                assert_eq!(sealed_again(another.clone()), another);
            }
        }
    }
}
