//! Which modules with a file of their own may have a name: a table of all that a process has met, by the names' hashes (spec 012 FR45).
//!
//! A project that's being built has each module in a file of its own, and an import thousands of these. Each file has an index of a few names, and whoever looks for one can't go through all of them.
//! So each file is entered once, by the first import that has it: its module, with the upper half of the hash of each name that it has a constant or a function of. Whoever looks for a name finds
//! here which modules may have it, takes those that are his import's, and asks their files' indexes. What it says is no answer by itself: a module's file may have been built again since, without that
//! name. (One that has only names that the file before it had adds nothing.)
//!
//! Nobody who looks waits for anybody: entries are only added, a table that's full is followed by one with twice the slots, and the one before it stays. (As the interner of slean-ir has it,
//! proofs/interner.) Whoever adds some has the part's lock. proofs/NamesOfOwnFiles.lean

use crate::raw::{Error, Key, Pack};
use slean_base::mem::{for_the_process, with_room};
use slean_base::shares::Shares;
use slean_base::sync::{LazyLock, Mutex, OnceLock};
use std::hash::{BuildHasher as _, RandomState};
use std::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering};

/// The modules by the halves of their names' hashes.
pub(crate) struct Modules([Part; PARTS]);

/// How many parts there are, each of the halves with one beginning, with a lock each for those who add some. It changes no answer.
const PARTS: usize = 64;

struct Part {
    /// 0 is a free slot, and an entry is half a hash and a module's number plus one. Each table has twice the slots of the one before, and is never more than half full.
    tables: [OnceLock<Box<[AtomicU64]>>; 21],
    /// The table that has them all.
    table: AtomicUsize,
    adds: Mutex<Adds>,
}

/// What a thread holds while it adds some.
struct Adds {
    /// How many entries there are.
    len: usize,
    /// The halves that several modules have.
    several: Vec<u32>,
}

/// How many slots the table `at` has.
fn slots(at: usize) -> usize {
    1 << (at + 8)
}

/// Where an entry of `half` is looked for first. It goes by what the process has drawn as well: whoever writes a file chooses the halves in it, and by these alone he could have all of them in one
/// row, which each new one goes through (262,144 names took 58 s: spec 017 FR51). It changes no answer.
fn first_of(half: u32) -> usize {
    static DRAWN: LazyLock<RandomState> = LazyLock::new(RandomState::new);
    DRAWN.hash_one(half) as usize
}

/// The slots of `table` in which an entry of `half` can be: it's in front of the first free one.
fn slots_of(table: &[AtomicU64], half: u32) -> impl Iterator<Item = &AtomicU64> {
    let (first, last) = (first_of(half), table.len() - 1);
    (0..table.len()).map(move |i| &table[first.wrapping_add(i) & last])
}

fn half_of(entry: u64) -> u32 {
    (entry >> 32) as u32
}

/// Puts `entry` into `table`.
fn put(table: &[AtomicU64], entry: u64) {
    let mut its = slots_of(table, half_of(entry));
    let free = its.find(|slot| slot.load(Ordering::Relaxed) == 0);
    free.expect("a table with room")
        .store(entry, Ordering::Release);
}

impl Part {
    const fn new() -> Part {
        Part {
            tables: [const { OnceLock::new() }; 21],
            table: AtomicUsize::new(0),
            adds: Mutex::new(Adds {
                len: 0,
                several: Vec::new(),
            }),
        }
    }

    /// The modules that were entered with `half`, each once.
    #[inline]
    fn with(&self, half: u32) -> impl Iterator<Item = u32> {
        let table = self.tables[self.table.load(Ordering::Acquire)].get();
        let all = table.map_or(&[][..], |table| table);
        let its = (!all.is_empty()).then(|| slots_of(all, half));
        let its = its
            .into_iter()
            .flatten()
            .map(|slot| slot.load(Ordering::Acquire));
        let its = its.take_while(|entry| *entry != 0);
        its.filter(move |entry| half_of(*entry) == half)
            .map(|entry| entry as u32 - 1)
    }

    /// The table `at`, with all that the one before it has.
    fn grown(&self, at: usize) -> Box<[AtomicU64]> {
        let free = std::iter::repeat_with(AtomicU64::default);
        let table: Box<[AtomicU64]> = free.take(slots(at)).collect();
        let before = at.checked_sub(1).and_then(|at| self.tables[at].get());
        let entries = before
            .into_iter()
            .flatten()
            .map(|slot| slot.load(Ordering::Relaxed));
        entries
            .filter(|entry| *entry != 0)
            .for_each(|entry| put(&table, entry));
        table
    }

    /// The module `module` has names with these halves, all of this part, each once.
    fn enter(&self, module: u32, halves: &[u32]) {
        let mut adds = self.adds.lock().unwrap_or_else(|e| e.into_inner());
        for &half in halves {
            let (mut others, mut is_there) = (0, false);
            self.with(half).for_each(|its| {
                others += 1;
                is_there |= its == module;
            });
            if is_there {
                continue;
            }
            // (with one more it's noted already)
            if others == 1 {
                with_room(&mut adds.several).push(half);
            }
            adds.len += 1;
            // (who looks into the table before a new one meanwhile doesn't find this one: its file isn't entered yet)
            let at = self.table.load(Ordering::Relaxed);
            let grows = 2 * adds.len > slots(at);
            let at = at + usize::from(grows);
            put(
                self.tables[at].get_or_init(|| for_the_process(|| self.grown(at))),
                u64::from(half) << 32 | u64::from(module) + 1,
            );
            if grows {
                self.table.store(at, Ordering::Release);
            }
        }
    }
}

/// The part that has `half`.
fn part(half: u32) -> usize {
    half as usize >> (32 - PARTS.ilog2())
}

impl Modules {
    const fn new() -> Modules {
        Modules([const { Part::new() }; PARTS])
    }

    /// The modules that were entered with a name whose hash has the upper half `half`, each once.
    #[inline]
    pub(crate) fn with(&self, half: u32) -> impl Iterator<Item = u32> {
        self.0[part(half)].with(half)
    }

    /// The module `module` has names with these halves, which are in order, each once.
    fn enter(&self, module: u32, halves: &[u32]) {
        for its in halves.chunk_by(|a, b| part(*a) == part(*b)) {
            self.0[part(its[0])].enter(module, its);
        }
    }

    /// The halves that several of the modules that were entered have, each once.
    pub(crate) fn several(&self) -> Vec<u32> {
        let its = |part: &Part| {
            part.adds
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .several
                .clone()
        };
        self.0.iter().flat_map(its).collect()
    }
}

/// Those of the process, by their names' numbers, which are the caller's ([`entered`]).
pub(crate) static MODULES: Modules = Modules::new();

/// The number of the file `pack`, which an import has for the module with the number `module`: given to the two once that module has all names of the file here ([`MODULES`]).
pub(crate) fn entered(pack: &Pack, module: u32) -> Result<u32, Error> {
    static ALL: Shares<(Key, u32), u32> = Shares::new();
    static GIVEN: AtomicU32 = AtomicU32::new(0);
    let key = (pack.key(), module);
    if let Some(number) = ALL.get(&key) {
        return Ok(number);
    }
    // (another thread may be at the same one: whatever it has entered is there already for this one)
    MODULES.enter(module, &pack.form().halves()?);
    let new = || GIVEN.fetch_add(1, Ordering::Relaxed);
    Ok(ALL.change(key, |its| *its.or_insert_with(new)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    /// spec 017 FR51: whoever writes a file chooses the halves of its names' hashes. However he does, they don't lie in one row of a table.
    #[test]
    fn halves_that_somebody_chose_lie_in_no_one_row() {
        // (all of one part, and in a table with twice as many slots their lowest bits say one of 128)
        const SLOTS: u32 = 1 << 17;
        let its: Vec<u32> = (0..SLOTS / 2).map(|i| i / 128 * SLOTS + i % 128).collect();
        let part = Part::new();
        part.enter(7, &its);
        let table = part.tables[part.table.load(Ordering::Relaxed)].get();
        let table = table.expect("the last one");
        assert_eq!(table.len(), SLOTS as usize);
        let is_free = |slot: &AtomicU64| slot.load(Ordering::Relaxed) == 0;
        let longest = table.split(is_free).map(<[AtomicU64]>::len).max();
        assert!(longest < Some(1000), "{longest:?} side by side");
        assert!(its.iter().all(|half| part.with(*half).eq([7])));
    }

    /// spec 012 FR45: whoever looks for half a hash finds each module that was entered with it, once, and no other, while others are entered on many threads and the tables grow; and the halves that
    /// several modules have are told, each once. A module that comes again with a new file keeps what it had.
    #[test]
    fn each_module_is_found_by_its_names() {
        static ALL: Modules = Modules::new();
        const N: u32 = 4_000;
        // (halves that many have, some at the end of a part's table and of all, where an entry's place goes round; and of a module's second file some that the first one hadn't)
        let halves = |module: u32, more: u32| {
            let own = (0..40 + more).map(|i| (module * 50 + i).wrapping_mul(0x9e37_79b9));
            let mut its: BTreeSet<u32> = own.skip(more as usize).collect();
            its.extend([
                (module / 7).wrapping_mul(0x0100_0001),
                u32::MAX - module % 3,
                255,
                module % 11 + 250,
            ]);
            its
        };
        slean_base::desks::each(2 * N as usize, |i| {
            let (module, more) = (i as u32 % N, i as u32 / N * 5);
            let its: Vec<u32> = halves(module, more).into_iter().collect();
            ALL.enter(module, &its);
            for half in its {
                assert_eq!(ALL.with(half).filter(|its| *its == module).count(), 1);
            }
        });
        let mut all = std::collections::BTreeMap::<u32, BTreeSet<u32>>::new();
        for module in 0..N {
            for half in halves(module, 0).union(&halves(module, 5)) {
                all.entry(*half).or_default().insert(module);
            }
        }
        for (half, modules) in &all {
            let found: Vec<u32> = ALL.with(*half).collect();
            assert_eq!(found.len(), modules.len(), "{half}");
            assert_eq!(
                &found.into_iter().collect::<BTreeSet<_>>(),
                modules,
                "{half}"
            );
        }
        let mut several = ALL.several();
        several.sort_unstable();
        let want: Vec<u32> = all
            .iter()
            .filter(|its| its.1.len() > 1)
            .map(|its| *its.0)
            .collect();
        assert_eq!(several, want);
        assert_eq!(ALL.with(0x1234_5678).count(), 0);
    }
}
