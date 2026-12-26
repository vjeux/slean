//! Where each row of a table begins in what its rows share. The rows of a sound pack begin one after the other; where an
//! object lies is worked out from that, so it's checked before anything goes by it (spec 017 FR51).

#![forbid(unsafe_code)]

use slean_pack::format::SectionKind;
use slean_pack::raw::Error;
use std::ops::Range;

/// Where rows begin, as a table says it.
pub(crate) trait Begins {
    /// Of row `i`; of the one after the last, where that ends.
    fn of(&self, i: usize) -> usize;
}

/// The rows of a table by where they begin.
pub(crate) struct Cuts<B> {
    begins: B,
    /// How many there are.
    n: usize,
    table: SectionKind,
}

impl<B: Begins> Cuts<B> {
    /// Those of the `n` rows of `table`, of what is `end` long: an error where one doesn't begin at or after the one before.
    pub(crate) fn new(
        table: SectionKind,
        begins: B,
        n: usize,
        end: usize,
    ) -> Result<Cuts<B>, Error> {
        let cuts = Cuts { begins, n, table };
        let mut last = 0;
        for i in 0..=n {
            let at = cuts.begins.of(i);
            if at < last {
                return Err(cuts.bad(i));
            }
            last = at;
        }
        match last == end {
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
        Ok(self.begins.of(i)..self.begins.of(i + 1))
    }

    /// The last row that is at or before `off`, `place` saying where one is that begins there: a number that grows with
    /// where a row begins and with the row's own. `None` where there's no row, or the first is after `off`.
    pub(crate) fn holding(
        &self,
        off: usize,
        place: impl Fn(usize, usize) -> usize,
    ) -> Option<usize> {
        let is_after = |i: usize| place(i, self.begins.of(i)) > off;
        (self.n > 0 && !is_after(0)).then(|| last_but(0, self.n, is_after))
    }
}

/// The last of `from..to` that `is_after` doesn't say yes of: it does of all after that, and not of `from`.
fn last_but(mut from: usize, mut to: usize, is_after: impl Fn(usize) -> bool) -> usize {
    while to - from > 1 {
        let mid = from + (to - from) / 2;
        match is_after(mid) {
            true => to = mid,
            false => from = mid,
        }
    }
    from
}

#[cfg(test)]
mod tests {
    use super::*;

    impl Begins for Vec<usize> {
        fn of(&self, i: usize) -> usize {
            self[i]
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
            let got = cuts.holding(off, |_, at| at);
            assert_eq!(got, begins[..cuts.n].iter().rposition(|&b| b <= off));
        }
        assert_eq!(cuts.holding(2, |i, at| at + i + 3), None);
        assert_eq!(cuts.range(5).unwrap(), 7..14);
        assert!(cuts.range(1000).is_err());
    }

    /// spec 017 FR51: a table whose rows don't begin one after the other is refused, and one that ends elsewhere than it says.
    #[test]
    fn rows_out_of_order_are_refused() {
        let good: Vec<usize> = (0..=100).collect();
        assert!(cuts(good.clone()).is_ok());
        for bad in 2..100 {
            let mut begins = good.clone();
            begins[bad] = 0;
            assert!(cuts(begins).is_err());
        }
        assert!(Cuts::new(SectionKind::Str, good, 7, 8).is_err());
    }
}
