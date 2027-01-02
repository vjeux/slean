//! Where each of a pack's terms lies as an object: in a region of addresses, so many bytes from its start. That follows from the
//! row's number, and from where the row begins in what its table's rows share. No table says it, and no file: a pack has no
//! address in it (spec 017 FR51), and one pack is read at other addresses in another process.

#![forbid(unsafe_code)]

use crate::cuts::{Begins, Cuts};
use slean_pack::format::SectionKind;
use slean_pack::raw::{Error, Pack, Values};
use slean_pack::terms::TermTables;
use slean_term::{LevelView, NameId};
use std::ops::Range;

/// The stretches of a region, each for one kind of objects, one behind the other. A page may have objects of several, but for the strings: these begin a page of their
/// own, so that what lies there refers to nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(usize)]
pub(crate) enum Seg {
    /// 32 bytes for each name.
    Names,
    /// 32 bytes for each level.
    Levels,
    /// 24 bytes for each level that a list of a constant's levels has: the list's cell.
    Cells,
    /// 56 bytes for each expression: it, and the literal that it is.
    Exprs,
    /// The values, each as long as it is ([`Values::begins`]). None of a file that has others than such as only say what they are ([`Values::are_plain`]).
    Values,
    /// For each string its header, its text and 0 to 16 bytes.
    Strs,
}

pub(crate) const SEGS: [Seg; 6] = [
    Seg::Names,
    Seg::Levels,
    Seg::Cells,
    Seg::Exprs,
    Seg::Values,
    Seg::Strs,
];

pub(crate) const NAME: usize = 32;
pub(crate) const NUMBER: usize = 32;
pub(crate) const LEVEL: usize = 32;
pub(crate) const CELL: usize = 24;
/// (Not 64: a table that goes by addresses as they are would have eight times as many in one place.)
pub(crate) const EXPR: usize = 56;
/// What a string has before its text.
pub(crate) const STR: usize = 32;

struct Strings<'p>(TermTables<'p>);

impl Begins for Strings<'_> {
    fn of(&self, i: usize) -> Result<usize, Error> {
        // fits: a row's number, or how many there are
        self.0.string_begins(i as u32)
    }
}

struct LevelLists<'p>(TermTables<'p>);

impl Begins for LevelLists<'_> {
    fn of(&self, i: usize) -> Result<usize, Error> {
        // fits: as above
        self.0.level_list_begins(i as u32)
    }
}

/// Where string `i` lies in its stretch, its text beginning at `text` in the table: 32 bytes of header, the text, and a NUL
/// have room before the next one.
fn string_at(i: usize, text: usize) -> usize {
    48 * i + text / 8 * 8
}

/// A pack's tables of terms, and where their rows lie.
pub(crate) struct Plan<'p> {
    pub(crate) terms: TermTables<'p>,
    /// Its values, if they lie in the region.
    pub(crate) values: Option<Values<'p>>,
    strings: Cuts<Strings<'p>>,
    level_lists: Cuts<LevelLists<'p>>,
    /// Where each stretch begins, and the last one ends.
    starts: [usize; SEGS.len() + 1],
}

impl<'p> Plan<'p> {
    /// Where they lie where the system gives pages of `page` bytes.
    pub(crate) fn of(pack: &'p Pack, page: usize) -> Result<Plan<'p>, Error> {
        let terms = TermTables::of(pack)?;
        let (n_strings, text) = terms.strings()?;
        let (n_lists, listed) = terms.level_lists()?;
        let (n_names, n_exprs) = (terms.n_names as usize, terms.n_exprs as usize);
        let values = pack.values()?;
        let values = values.are_plain().then_some(values);
        let of_values = match values {
            Some(values) => values.begins(values.len())?,
            None => 0,
        };
        let size = |seg: Seg| match seg {
            Seg::Names => NAME * n_names,
            Seg::Levels => LEVEL * terms.n_levels as usize,
            Seg::Cells => CELL * listed,
            Seg::Exprs => EXPR * n_exprs,
            Seg::Values => of_values,
            Seg::Strs => string_at(n_strings as usize, text) + 8,
        };
        let mut starts = [0usize; SEGS.len() + 1];
        for (i, &seg) in SEGS.iter().enumerate() {
            if seg == Seg::Strs {
                starts[i] = starts[i].next_multiple_of(page);
            }
            starts[i + 1] = (starts[i] + size(seg)).next_multiple_of(8);
        }
        let strings = Strings(terms);
        let lists = LevelLists(terms);
        Ok(Plan {
            terms,
            values,
            strings: Cuts::new(SectionKind::Str, strings, n_strings as usize, text)?,
            level_lists: Cuts::new(SectionKind::Levels, lists, n_lists as usize, listed)?,
            starts,
        })
    }

    /// How long the region is.
    pub(crate) fn size(&self) -> usize {
        self.starts[SEGS.len()]
    }

    /// Where the stretch `seg` lies.
    #[inline]
    pub(crate) fn stretch(&self, seg: Seg) -> Range<usize> {
        self.starts[seg as usize]..self.starts[seg as usize + 1]
    }

    #[inline]
    pub(crate) fn start(&self, seg: Seg) -> usize {
        self.starts[seg as usize]
    }

    /// Where name `id` lies; `None` for the anonymous one, which is a scalar.
    #[inline]
    pub(crate) fn name(&self, id: u32) -> Result<Option<usize>, Error> {
        self.terms.check_name(id)?;
        Ok((id != NameId::ANONYMOUS.0).then_some(self.start(Seg::Names) + NAME * id as usize))
    }

    /// Where level `id` lies; `None` for the level zero, which is a scalar.
    pub(crate) fn level(&self, id: u32) -> Result<Option<usize>, Error> {
        Ok(match self.terms.level(id)? {
            LevelView::Zero => None,
            _ => Some(self.start(Seg::Levels) + LEVEL * id as usize),
        })
    }

    #[inline]
    pub(crate) fn expr(&self, id: u32) -> Result<usize, Error> {
        self.terms.check_expr(id)?;
        Ok(self.start(Seg::Exprs) + EXPR * id as usize)
    }

    /// Where value `id` lies.
    #[inline]
    pub(crate) fn value(&self, id: u32) -> Result<usize, Error> {
        let values = self.values.ok_or(Error::Range {
            table: SectionKind::Value,
            id: id.into(),
        })?;
        Ok(self.start(Seg::Values) + values.begins(id)?)
    }

    /// Where string `id` lies, up to the NUL behind it.
    pub(crate) fn string(&self, id: u32) -> Result<Range<usize>, Error> {
        let text = self.strings.range(id as usize)?;
        let at = self.start(Seg::Strs) + string_at(id as usize, text.start);
        Ok(at..at + STR + text.len() + 1)
    }

    /// The strings that have bytes in `from..to` of their stretch.
    pub(crate) fn strings_in(&self, from: usize, to: usize) -> Result<Range<u32>, Error> {
        let holding = |at| self.strings.holding(at, string_at);
        let first = holding(from)?.unwrap_or(0);
        let last = holding(to - 1)?.map_or(first, |i| i + 1);
        // fits: rows' numbers
        Ok(first as u32..last as u32)
    }

    /// Where the list of levels `id` begins; `None` for an empty one, which is a scalar.
    pub(crate) fn level_list(&self, id: u32) -> Result<Option<usize>, Error> {
        let at = self.level_lists.range(id as usize)?;
        Ok((!at.is_empty()).then_some(self.start(Seg::Cells) + CELL * at.start))
    }

    /// The levels of list `id`, by where they are among those of all lists.
    pub(crate) fn listed(&self, id: u32) -> Result<Range<usize>, Error> {
        self.level_lists.range(id as usize)
    }

    /// Whether the `k`-th level of all lists is the last of its own.
    pub(crate) fn ends_list(&self, k: usize) -> Result<bool, Error> {
        let Some(i) = self.level_lists.holding(k, |_, at| at)? else {
            return Ok(true);
        };
        Ok(self.level_lists.range(i)?.end == k + 1)
    }
}
