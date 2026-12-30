//! Where each row of a table begins in what its rows share: one after the other, since the file says of each piece how much those before it have, and the piece how
//! long each row is (spec 017 FR51). Where an object lies is worked out from that.

#![forbid(unsafe_code)]

use slean_pack::format::SectionKind;
use slean_pack::raw::Error;
use std::ops::Range;

/// Where rows begin, each at or after the one before.
pub(crate) trait Begins {
    /// Of row `i`; of the one after the last, where that ends.
    fn of(&self, i: usize) -> Result<usize, Error>;
}

/// The rows of a table by where they begin.
pub(crate) struct Cuts<B> {
    begins: B,
    /// How many there are.
    n: usize,
    table: SectionKind,
}

impl<B: Begins> Cuts<B> {
    /// Those of the `n` rows of `table`, of what is `end` long.
    pub(crate) fn new(
        table: SectionKind,
        begins: B,
        n: usize,
        end: usize,
    ) -> Result<Cuts<B>, Error> {
        let cuts = Cuts { begins, n, table };
        match cuts.begins.of(n)? == end {
            true => Ok(cuts),
            false => Err(Error::Cut { table }),
        }
    }

    #[cold]
    fn bad(&self, i: usize) -> Error {
        Error::Range {
            table: self.table,
            id: i as u64,
        }
    }

    /// Where row `i` begins and ends.
    #[inline]
    pub(crate) fn range(&self, i: usize) -> Result<Range<usize>, Error> {
        if i >= self.n {
            return Err(self.bad(i));
        }
        Ok(self.begins.of(i)?..self.begins.of(i + 1)?)
    }

    /// The last row that is at or before `off`, `place` saying where one is that begins there: a number that grows with
    /// where a row begins and with the row's own. `None` where there's no row, or the first is after `off`.
    pub(crate) fn holding(
        &self,
        off: usize,
        place: impl Fn(usize, usize) -> usize,
    ) -> Result<Option<usize>, Error> {
        let is_after = |i: usize| Ok(place(i, self.begins.of(i)?) > off);
        if self.n == 0 || is_after(0)? {
            return Ok(None);
        }
        last_but(0, self.n, is_after).map(Some)
    }
}

/// The last of `from..to` that `is_after` doesn't say yes of: it does of all after that, and not of `from`.
fn last_but(
    mut from: usize,
    mut to: usize,
    is_after: impl Fn(usize) -> Result<bool, Error>,
) -> Result<usize, Error> {
    while to - from > 1 {
        let mid = from + (to - from) / 2;
        match is_after(mid)? {
            true => to = mid,
            false => from = mid,
        }
    }
    Ok(from)
}

#[cfg(test)]
mod tests {
    use super::*;

    impl Begins for Vec<usize> {
        fn of(&self, i: usize) -> Result<usize, Error> {
            Ok(self[i])
        }
    }

    fn cuts(begins: Vec<usize>) -> Result<Cuts<Vec<usize>>, Error> {
        let (n, end) = (begins.len() - 1, *begins.last().unwrap());
        Cuts::new(SectionKind::Str, begins, n, end)
    }

    /// spec 017 FR83: the row that holds a place is found, whatever empty rows there are.
    #[test]
    fn a_place_is_the_last_rows_before_it() {
        let begins: Vec<usize> = (0..=1000).map(|i| i / 3 * 7).collect();
        let cuts = cuts(begins.clone()).unwrap();
        for off in 0..begins[cuts.n] {
            let got = cuts.holding(off, |_, at| at).unwrap();
            assert_eq!(got, begins[..cuts.n].iter().rposition(|&b| b <= off));
        }
        assert_eq!(cuts.holding(2, |i, at| at + i + 3).unwrap(), None);
        assert_eq!(cuts.range(5).unwrap(), 7..14);
        assert!(cuts.range(1000).is_err());
    }

    /// spec 017 FR51: a table that ends elsewhere than it says is refused.
    #[test]
    fn a_table_that_ends_elsewhere_is_refused() {
        let begins: Vec<usize> = (0..=100).collect();
        assert!(cuts(begins.clone()).is_ok());
        assert!(Cuts::new(SectionKind::Str, begins, 7, 8).is_err());
    }
}
