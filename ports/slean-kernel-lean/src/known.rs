//! What the kernel knows of objects of Lean's by their identity: a value of its own for each (spec 014 FR108).
//!
//! An object is found by its address, so the table keeps it, and nothing else gets that address. It goes once nobody else has it: then nobody
//! can ask about it again. Every declaration of every session of a build asks here and notes something, so the table lies in parts, each with a
//! lock of its own, held for one look or one change. That whoever has an object is told what was noted of it last, for any number of parts,
//! threads and steps, is proved in `proofs/KnownInParts.lean`.

use lean_obj::{Obj, Shared};
use slean_base::hash::table::FxHashMap;
use slean_base::regions;
use slean_base::sync::{Mutex, MutexGuard};

/// A `T` for each object that something was noted of, for as long as somebody has that object.
pub(crate) struct Known<T> {
    parts: [Part<T>; PARTS],
}

const PARTS: usize = 64;

/// The fewest that a part looks through for those that nobody else has any more: 256 in all parts together.
const FEW: usize = 256 / PARTS;

/// (No two of them in one line of the processor's cache.)
#[repr(align(64))]
struct Part<T>(Mutex<Table<T>>);

struct Table<T> {
    /// By the objects' addresses. `None`: nothing was ever noted here.
    noted: Option<FxHashMap<usize, Noted<T>>>,
    /// How many the last [`Table::tidy`] left.
    left: usize,
}

struct Noted<T> {
    object: Shared<Obj>,
    of: T,
    /// Whether it's counted who has the object. One that isn't may lie in a region (spec 003 FR17): what lies there says so.
    counted: bool,
    /// How many regions had been freed when it was put here ([`regions::generation`]).
    freed: u64,
}

/// When something gets noted.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum If {
    /// Always, in place of what was.
    Any,
    /// Where nothing was.
    New,
}

impl<T> Known<T> {
    pub(crate) const fn new() -> Known<T> {
        Known {
            parts: [const {
                Part(Mutex::new(Table {
                    noted: None,
                    left: 0,
                }))
            }; PARTS],
        }
    }

    /// The part that has what lies at the address `at`.
    fn part(&self, at: usize) -> &Part<T> {
        // (by all of the address: what one session has lies side by side)
        let hash = (at as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        // fits: its highest eight bits
        &self.parts[(hash >> 56) as usize % PARTS]
    }

    /// `look` at what was noted last of the object `o`. `None` where nothing was.
    pub(crate) fn of<R>(&self, o: &Obj, look: impl FnOnce(&T) -> R) -> Option<R> {
        let table = self.part(o.addr()).lock();
        let noted = table.noted.as_ref()?.get(&o.addr())?;
        Some(look(&noted.of))
    }

    /// `of` is what is known of the object `o` from now on.
    pub(crate) fn note(&self, o: &Obj, of: T, when: If) {
        let new = Noted {
            object: Shared::new(o.clone()),
            of,
            counted: o.rc() != 0,
            freed: regions::generation(),
        };
        let gone = self.part(o.addr()).lock().note(o.addr(), new, when);
        gone.into_iter().for_each(Noted::release);
    }

    /// `look` at everything that is noted, in no order.
    pub(crate) fn each(&self, mut look: impl FnMut(&T)) {
        for part in &self.parts {
            let table = part.lock();
            let all = table.noted.iter().flat_map(|noted| noted.values());
            all.for_each(|n| look(&n.of));
        }
    }

    /// Lets go of the objects that nobody else has any more.
    pub(crate) fn let_go(&self) {
        for part in &self.parts {
            let gone = part.lock().tidy();
            gone.into_iter().for_each(Noted::release);
        }
    }
}

impl<T> Part<T> {
    /// (Whoever holds one takes no other, and releases nothing meanwhile: that can take long, and what is freed so can ask here again.)
    fn lock(&self) -> MutexGuard<'_, Table<T>> {
        self.0.lock().unwrap_or_else(|e| e.into_inner())
    }
}

impl<T> Table<T> {
    /// What goes for it: what was there, and now and then what nobody has any more.
    fn note(&mut self, at: usize, new: Noted<T>, when: If) -> Vec<Noted<T>> {
        let noted = self.noted.get_or_insert_default();
        if when == If::New && noted.contains_key(&at) {
            return vec![new];
        }
        let before = noted.insert(at, new);
        let many = noted.len() >= 2 * self.left.max(FEW);
        let mut gone = if many { self.tidy() } else { Vec::new() };
        gone.extend(before);
        gone
    }

    /// Takes out what nobody else has any more.
    fn tidy(&mut self) -> Vec<Noted<T>> {
        let Some(noted) = &mut self.noted else {
            return Vec::new();
        };
        let alone = noted.iter().filter(|(_, n)| n.is_left());
        let alone: Vec<usize> = alone.map(|(&at, _)| at).collect();
        let gone = alone.iter().filter_map(|at| noted.remove(at)).collect();
        self.left = noted.len();
        gone
    }
}

impl<T> Noted<T> {
    /// Whether nobody else has the object any more. (Then nobody gets it again: nobody is given it from here, nor from the maps that wait to be made, if it's one of these.) Of one whose owners
    /// aren't counted that's never known, and nothing is read of it: its region may be gone.
    fn is_left(&self) -> bool {
        self.counted && lean_obj::later::is_left(self.object.get())
    }

    /// Releases what it holds. Where a region was freed since, some of that may lie in it, which nothing may touch any
    /// more (spec 003 FR17): then it is forgotten.
    fn release(self) {
        regions::let_go(self.freed, self);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_obj::{LString, Value as _};
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

    fn object(i: usize) -> Obj {
        LString::new(&i.to_string()).into_obj()
    }

    fn many<T>(k: &Known<T>) -> usize {
        let mut n = 0;
        k.each(|_| n += 1);
        n
    }

    /// spec 003 FR17: of an object that isn't counted, as those of a module's file are, nothing is read when the table is tidied: its region may be
    /// gone, or have another file's bytes, whose first word says that one has it.
    #[test]
    fn nobody_asks_an_object_of_a_region_who_has_it() {
        let noted = |counted| Noted {
            object: Shared::new(object(0)),
            of: (),
            counted,
            freed: regions::generation(),
        };
        // (as those bytes would say it)
        assert!(noted(true).is_left() && !noted(false).is_left());
        let known: Known<()> = Known::new();
        for o in [Obj::boxed(3), object(1)] {
            known.note(&o, (), If::Any);
            let part = known.part(o.addr()).lock();
            let its = part.noted.as_ref().and_then(|all| all.get(&o.addr()));
            assert_eq!(its.map(|n| n.counted), Some(!o.is_scalar()));
        }
    }

    /// spec 014 FR108, spec 044 FR47: an object that nobody else has any more goes, with what was noted of it; one that somebody has stays,
    /// and what was noted of it last.
    #[test]
    fn an_object_goes_with_its_last_owner() {
        let known: Known<Shared<Obj>> = Known::new();
        let of = object(0);
        let mut owned = Vec::new();
        for i in 0..200 {
            let o = object(i);
            known.note(&o, Shared::new(of.clone()), If::Any);
            if i % 4 == 0 {
                owned.push(o);
            }
        }
        known.let_go();
        assert_eq!(many(&known), 50);
        assert!(owned.iter().all(|o| known.of(o, |_| ()).is_some()));
        assert!(!of.is_likely_unshared());
        owned.clear();
        known.let_go();
        assert_eq!(many(&known), 0);
        assert!(of.is_likely_unshared());
    }

    /// spec 014 FR108: what is noted takes the place of what was, or doesn't, as was asked for.
    #[test]
    fn what_was_noted_last_is_said() {
        let known = Known::new();
        let (a, b) = (object(1), object(2));
        let says = |o: &Obj| known.of(o, |&n: &i32| n);
        assert_eq!((says(&a), says(&b)), (None, None));
        known.note(&a, 1, If::New);
        known.note(&a, 2, If::New);
        assert_eq!((says(&a), says(&b)), (Some(1), None));
        known.note(&a, 3, If::Any);
        assert_eq!((says(&a), says(&b)), (Some(3), None));
    }

    /// spec 014 FR108: nothing stays for good though nobody ever tidies: each part does it itself, now and then.
    #[test]
    fn a_table_that_nobody_tidies_stays_small() {
        let known = Known::new();
        for i in 0..100_000 {
            known.note(&object(i), i, If::Any);
        }
        assert!(many(&known) <= 2 * 256, "{} are left", many(&known));
    }

    /// spec 014 FR108: whoever has an object is told what was noted of it last, while other threads note, ask, hand objects on to each other and
    /// tidy; and nothing that was noted gets lost or freed twice.
    #[test]
    fn whoever_has_an_object_is_told_what_was_noted_of_it() {
        struct Counted(usize, Arc<AtomicUsize>);
        impl Drop for Counted {
            fn drop(&mut self) {
                self.1.fetch_sub(1, Ordering::SeqCst);
            }
        }
        static KNOWN: Known<Counted> = Known::new();
        let alive = Arc::new(AtomicUsize::new(0));
        let counted = |n| {
            alive.fetch_add(1, Ordering::SeqCst);
            Counted(n, alive.clone())
        };
        let (threads, rounds) = (8, 4_000);
        let over = AtomicBool::new(false);
        // (what one thread made and noted, the next one asks about)
        let (to, from): (Vec<_>, Vec<_>) = (0..threads)
            .map(|_| std::sync::mpsc::channel::<(Shared<Obj>, usize)>())
            .unzip();
        slean_base::sync::scope(|s| {
            let work = |me: usize, from: std::sync::mpsc::Receiver<(Shared<Obj>, usize)>| {
                let to = to[(me + 1) % threads].clone();
                let (counted, says) = (&counted, |o: &Obj| KNOWN.of(o, |c| c.0));
                move || {
                    let mut mine: Vec<(Shared<Obj>, usize)> = Vec::new();
                    for i in 0..rounds {
                        let (n, o) = (me + threads * i, Shared::new(object(i)));
                        assert_eq!(says(o.get()), None, "somebody else's at this address");
                        KNOWN.note(o.get(), counted(n), If::New);
                        mine.push((o, n));
                        if i % 3 == 0 {
                            let (o, was) = mine.swap_remove(i * 7 % mine.len());
                            assert_eq!(says(o.get()), Some(was));
                            KNOWN.note(o.get(), counted(n), If::Any);
                            // (one that has ended takes no more: then the object goes)
                            let _ = to.send((o, n));
                        }
                        mine.extend(from.try_iter());
                        if mine.len() > 50 {
                            mine.drain(..25);
                        }
                        for (o, n) in &mine {
                            assert_eq!(says(o.get()), Some(*n));
                        }
                    }
                }
            };
            let workers: Vec<_> = from
                .into_iter()
                .enumerate()
                .map(|(me, from)| s.spawn(work(me, from)))
                .collect();
            s.spawn(|| {
                while !over.load(Ordering::SeqCst) {
                    KNOWN.let_go();
                }
            });
            let ended: Vec<_> = workers.into_iter().map(|w| w.join()).collect();
            over.store(true, Ordering::SeqCst);
            assert!(ended.iter().all(|e| e.is_ok()));
        });
        drop(to);
        KNOWN.let_go();
        assert_eq!((many(&KNOWN), alive.load(Ordering::SeqCst)), (0, 0));
    }
}
