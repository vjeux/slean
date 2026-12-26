//! Tables by the number of a term, a level or a name: [`ByNumber`] for as long as the store's numbers stand for the same, and
//! [`EpochTable`] for one question after another.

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
        let (theorems, said) = slean_test_env::tied("epoch-table", &trace);
        assert!(
            theorems.len() == 1 && theorems[0].ends_with(slean_test_env::STANDARD_AXIOMS),
            "{theorems:?}"
        );
        assert!(said.ends_with("; 0 differ\n"), "{said}");
        println!("{said}{seen:?}");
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
}
