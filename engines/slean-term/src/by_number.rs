//! Tables by the number of a term, a level or a name: [`ByNumber`] and [`Sparse`] for as long as the store's numbers stand for the
//! same, and [`EpochTable`] for one question after another.

use crate::ids::LOCAL_BIT;

/// So many places are one page.
const PAGE: usize = 64;

/// A place for each number that a store gives. It gives them one by one, so what's known of a term is found without a hash, and what's
/// known of the next one lies beside it. A page of places is there once one of them was asked for by [`ByNumber::entry`]: of a large
/// store's terms few come up.
///
/// A base's numbers and its overlay's ([`LOCAL_BIT`]) have pages of their own.
pub struct ByNumber<T> {
    pages: [Vec<Option<Box<[T; PAGE]>>>; 2],
    /// So many are there.
    held: usize,
}

impl<T> Default for ByNumber<T> {
    fn default() -> Self {
        ByNumber {
            pages: [Vec::new(), Vec::new()],
            held: 0,
        }
    }
}

impl<T: Default> ByNumber<T> {
    /// What's at `id`; `None` if its page isn't there.
    #[inline]
    pub fn get(&self, id: u32) -> Option<&T> {
        let i = (id & !LOCAL_BIT) as usize;
        let pages = &self.pages[usize::from(id & LOCAL_BIT != 0)];
        let page = pages.get(i / PAGE)?.as_deref()?;
        Some(&page[i % PAGE])
    }

    /// The place of `id`.
    #[inline]
    pub fn entry(&mut self, id: u32) -> &mut T {
        debug_assert!(id != u32::MAX, "a number that no store gives");
        let i = (id & !LOCAL_BIT) as usize;
        let pages = &mut self.pages[usize::from(id & LOCAL_BIT != 0)];
        if i / PAGE >= pages.len() {
            pages.resize_with(i / PAGE + 1, || None);
        }
        let page = pages[i / PAGE].get_or_insert_with(|| {
            self.held += 1;
            Box::new(std::array::from_fn(|_| T::default()))
        });
        &mut page[i % PAGE]
    }

    /// The bytes that it holds.
    pub fn bytes(&self) -> usize {
        let room: usize = self.pages.iter().map(Vec::capacity).sum();
        self.held * size_of::<[T; PAGE]>() + room * size_of::<usize>()
    }
}

/// Values by a number, where many numbers have none: a place takes four bytes, and only a value takes its own. With each number go two
/// marks, for whoever has the table to say what they mean.
///
/// spec 027 FR47: it answers as a map and two sets do. `proofs/epoch-table` proves that of these functions, as they are here
/// (`sparse_is_maps`).
pub struct Sparse<T> {
    /// Where in `values` a number's value is, and one more (0: it has none), with its marks in the highest two bits.
    places: ByNumber<u32>,
    values: Vec<T>,
}

impl<T> Default for Sparse<T> {
    fn default() -> Self {
        Sparse {
            places: ByNumber::default(),
            values: Vec::new(),
        }
    }
}

impl<T> Sparse<T> {
    /// One mark.
    pub const FIRST: u32 = 1 << 31;
    /// The other.
    pub const SECOND: u32 = 1 << 30;
    const MARKS: u32 = Self::FIRST | Self::SECOND;

    /// `id`'s value.
    #[inline]
    pub fn get(&self, id: u32) -> Option<&T> {
        let at = *self.places.get(id)? & !Self::MARKS;
        self.values.get((at as usize).checked_sub(1)?)
    }

    /// Whether `id` has the mark `mark`.
    #[inline]
    pub fn has(&self, id: u32, mark: u32) -> bool {
        self.places.get(id).is_some_and(|at| at & mark != 0)
    }

    /// `id` has the mark `mark` from now on: whether it had it.
    #[inline]
    pub fn mark(&mut self, id: u32, mark: u32) -> bool {
        let at = self.places.entry(id);
        let had = *at & mark != 0;
        *at |= mark;
        had
    }

    /// `id`'s value is `value` from now on: the one that it had.
    pub fn set(&mut self, id: u32, value: T) -> Option<T> {
        let at = self.places.entry(id);
        match (*at & !Self::MARKS) as usize {
            0 => {
                self.values.push(value);
                assert!(self.values.len() < Self::SECOND as usize, "too many values");
                *at |= self.values.len() as u32;
                None
            }
            i => Some(std::mem::replace(&mut self.values[i - 1], value)),
        }
    }

    /// The bytes that it holds, but for what its values have elsewhere.
    pub fn bytes(&self) -> usize {
        self.places.bytes() + self.values.capacity() * size_of::<T>()
    }
}

/// Values by a number, for as long as one question lasts. There are many questions, and each looks at some hundred terms: the next one
/// clears nothing, as every entry has the epoch in which it was made ([`EpochTable::clear`]).
///
/// spec 027 FR47: it answers as a map does. `proofs/epoch-table` proves that of these functions, as they are here (`table_is_map`).
pub struct EpochTable<V> {
    /// From 1 on.
    epoch: u32,
    entries: ByNumber<(u32, V)>,
}

impl<V> Default for EpochTable<V> {
    fn default() -> Self {
        EpochTable {
            epoch: 1,
            entries: ByNumber::default(),
        }
    }
}

impl<V: Copy + Default> EpochTable<V> {
    /// `id`'s value, if it has one.
    #[inline]
    pub fn get(&self, id: u32) -> Option<V> {
        let &(epoch, v) = self.entries.get(id)?;
        (epoch == self.epoch).then_some(v)
    }

    /// `id`'s value, the default one if it had none.
    #[inline]
    pub fn entry(&mut self, id: u32) -> &mut V {
        let at = self.entries.entry(id);
        if at.0 != self.epoch {
            *at = (self.epoch, V::default());
        }
        &mut at.1
    }

    /// Forgets every value.
    pub fn clear(&mut self) {
        match self.epoch.checked_add(1) {
            Some(next) => self.epoch = next,
            None => *self = EpochTable::default(),
        }
    }

    /// The bytes that it holds.
    pub fn bytes(&self) -> usize {
        self.entries.bytes()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_base::random::Random;
    use std::fmt::Write as _;

    /// What has to come up, and how often it did.
    #[derive(Debug, Default)]
    struct Seen {
        found: usize,
        of_an_earlier_question: usize,
        without_a_page: usize,
        new: usize,
        again: usize,
        cleared: usize,
        epochs_over: usize,
    }

    /// spec 027 FR47, spec 006 FR19: the table is the one that `proofs/epoch-table` proves to answer as a map does, in stock Lean, on its
    /// three axioms. The model gives each answer that this one gives here, and has the same epoch, pages and places: for questions with a
    /// few numbers and with many, of a base and of an overlay, the first and the last one that there can be, and past the last epoch.
    #[test]
    fn the_table_is_the_proved_one() {
        let mut trace = String::new();
        let mut seen = Seen::default();
        for case in 0..20 {
            let r = &mut Random::of_case(47, case);
            let mut t = EpochTable::<u32>::default();
            writeln!(trace, "new").unwrap();
            for question in 0..12 {
                let numbers = *r.pick(&[40, 300, 5000]);
                // (an address for each page up to there: once is enough)
                let last = case == 0 && question > 10;
                for _ in 0..1 + r.below(80) {
                    let i = match last {
                        // (no store gives the last one of an overlay's)
                        true => LOCAL_BIT - 2 - r.below(3) as u32,
                        false => r.below(numbers) as u32,
                    };
                    let id = i | if r.chance(1, 2) { LOCAL_BIT } else { 0 };
                    if r.chance(1, 2) {
                        let is = t.get(id);
                        let said = is.map_or("-".into(), |v| v.to_string());
                        writeln!(trace, "get {id} {said}").unwrap();
                        *(match (is, t.entries.get(id)) {
                            (Some(_), _) => &mut seen.found,
                            (None, None) => &mut seen.without_a_page,
                            (None, Some(_)) => &mut seen.of_an_earlier_question,
                        }) += 1;
                    } else {
                        let new = r.below(1000) as u32;
                        let was = t.get(id);
                        let old = std::mem::replace(t.entry(id), new);
                        writeln!(trace, "entry {id} {old} {new}").unwrap();
                        *(if was.is_some() {
                            &mut seen.again
                        } else {
                            &mut seen.new
                        }) += 1;
                    }
                }
                let mut held = 0;
                for (l, pages) in t.entries.pages.iter().enumerate() {
                    for (p, page) in pages.iter().enumerate() {
                        let Some(page) = page else { continue };
                        held += 1;
                        write!(trace, "page {l} {p}").unwrap();
                        for (epoch, value) in page.iter() {
                            write!(trace, " {epoch} {value}").unwrap();
                        }
                        trace.push('\n');
                    }
                }
                assert_eq!(held, t.entries.held);
                writeln!(trace, "pages {held}\nepoch {}", t.epoch).unwrap();
                let far = u32::MAX - r.below(3) as u32;
                if r.chance(1, 6) && t.epoch < far {
                    // (as so many questions that ask nothing would leave it)
                    let more = far - t.epoch;
                    t.epoch += more;
                    writeln!(trace, "questions {more}").unwrap();
                }
                seen.epochs_over += usize::from(t.epoch == u32::MAX);
                seen.cleared += 1;
                t.clear();
                writeln!(trace, "clear\nepoch {}", t.epoch).unwrap();
            }
        }
        println!("{}{seen:?}", tied(&trace));
        let Seen {
            found,
            of_an_earlier_question,
            without_a_page,
            new,
            again,
            cleared,
            epochs_over,
        } = seen;
        let often = [
            found,
            of_an_earlier_question,
            without_a_page,
            new,
            again,
            cleared,
            epochs_over,
        ];
        assert!(often.iter().all(|&n| n > 20), "{seen:?}");
    }

    /// The model's word on `trace`: nothing differs, and its two theorems rest on Lean's three axioms.
    fn tied(trace: &str) -> String {
        let (theorems, said) = slean_test_env::tied("epoch-table", trace);
        let standard = |t: &String| t.ends_with(slean_test_env::STANDARD_AXIOMS);
        assert!(
            theorems.len() == 2 && theorems.iter().all(standard),
            "{theorems:?}"
        );
        assert!(said.ends_with("; 0 differ\n"), "{said}");
        said
    }

    /// spec 027 FR47, spec 006 FR19: so is the other table, with each answer, its places, bit by bit, and its values: for a few numbers and
    /// for many, of a base and of an overlay, with marks before a value and after it.
    #[test]
    fn the_sparse_table_is_the_proved_one() {
        let mut trace = String::new();
        // How often each of the four was asked, and said no and yes (or nothing and a value).
        let mut seen = [[0; 2]; 4];
        for case in 0..60 {
            let r = &mut Random::of_case(37, case);
            let mut t = Sparse::<u32>::default();
            writeln!(trace, "sparse new").unwrap();
            let numbers = *r.pick(&[4, 40, 300, 5000]);
            let marks = [Sparse::<u32>::FIRST, Sparse::<u32>::SECOND];
            for _ in 0..r.below(200) {
                let id = r.below(numbers) as u32 | if r.chance(1, 2) { LOCAL_BIT } else { 0 };
                let nth = r.below(2) as usize;
                let word = |v: Option<u32>| v.map_or("-".into(), |v| v.to_string());
                let (asked, yes) = match r.below(4) {
                    0 => {
                        let is = t.get(id).copied();
                        writeln!(trace, "sparse get {id} {}", word(is)).unwrap();
                        (0, is.is_some())
                    }
                    1 => {
                        let has = t.has(id, marks[nth]);
                        writeln!(trace, "sparse has {id} {} {has}", nth + 1).unwrap();
                        (1, has)
                    }
                    2 => {
                        let had = t.mark(id, marks[nth]);
                        writeln!(trace, "sparse mark {id} {} {had}", nth + 1).unwrap();
                        (2, had)
                    }
                    _ => {
                        let v = r.below(1000) as u32;
                        let was = t.set(id, v);
                        writeln!(trace, "sparse set {id} {v} {}", word(was)).unwrap();
                        (3, was.is_some())
                    }
                };
                seen[asked][usize::from(yes)] += 1;
            }
            for (l, pages) in t.places.pages.iter().enumerate() {
                for (p, page) in pages.iter().enumerate() {
                    let Some(page) = page else { continue };
                    let places = page.map(|at| at.to_string()).join(" ");
                    writeln!(trace, "sparse page {l} {p} {places}").unwrap();
                }
            }
            let values = t.values.iter().map(u32::to_string);
            let values = values.collect::<Vec<_>>().join(" ");
            writeln!(
                trace,
                "sparse pages {}\nsparse values {values}",
                t.places.held
            )
            .unwrap();
        }
        println!("{}{seen:?}", tied(&trace));
        assert!(seen.as_flattened().iter().all(|&n| n > 100), "{seen:?}");
    }
}
