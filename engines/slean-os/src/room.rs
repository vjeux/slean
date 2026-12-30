//! Room for bytes that are made once and read by everybody from then on: what a process has unpacked of a file (spec 017 DEC-15). A signal's
//! handler makes some of them, so nobody asks the heap: the room comes from the system, a stretch of addresses at a time, and stays until all of
//! it is given back.

use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

/// Places with numbers, each empty until somebody puts bytes there.
///
/// One thread makes a place's bytes, and who comes meanwhile waits until it's done. It asks nobody for anything while it makes them, or for places that come before that
/// one in an order that all go by: so no two wait for each other. In a signal's handler nobody waits ([`crate::late::answers`]): the thread that it has interrupted may be
/// the maker, or the maker may be gone, in a process that has forked. There the bytes are made as well, in a part of the room of their own, and those that are there first
/// are what everybody has.
pub struct Room {
    /// Of each place where its bytes are, in units, and how many ([`BITS`]); or one of [`EMPTY`], [`BEGUN`] and [`NEVER`].
    places: Box<[AtomicU64]>,
    /// Where each stretch begins, 0 while nobody has needed it. Each is twice as long as the one before it, the first one [`FIRST`].
    stretches: [AtomicUsize; STRETCHES],
    /// How much of all stretches was given to somebody.
    taken: AtomicU64,
}

/// What each part begins at a multiple of.
const UNIT: usize = 8;
/// A place's word has the length of its bytes in so many bits, and above them where they begin: an address below 2^48, as every system gives them.
const BITS: u32 = 64 - 48 + UNIT.trailing_zeros();
/// The length of one that's longer than the bits say. Its bytes begin with how long they are.
const LONG: usize = (1 << BITS) - 1;

/// Nobody has asked for the place's bytes.
const EMPTY: u64 = 0;
/// Somebody makes them.
const BEGUN: u64 = 1;
/// They can't be made.
const NEVER: u64 = 2;

/// How long the first stretch is.
const FIRST: usize = 1 << 16;
/// So many are longer together than all addresses.
const STRETCHES: usize = 32;

/// Whoever has begun with a place. It has said so there, and takes that back at its end, by one swap: nobody else's word is ever touched.
struct Begun<'a> {
    word: &'a AtomicU64,
    /// What the place says from then on, if it has no bytes by then: that they can't be made, as after a panic too. Or nothing: the next one who comes tries it again.
    leaves: u64,
}

impl Drop for Begun<'_> {
    fn drop(&mut self) {
        let _ =
            (self.word).compare_exchange(BEGUN, self.leaves, Ordering::Release, Ordering::Relaxed);
    }
}

/// Why a place has no bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Not {
    /// They can't be made, by whoever tried it first.
    Made,
    /// The system has no more memory.
    Memory,
}

impl Room {
    /// `places` empty places.
    pub fn new(places: usize) -> Room {
        Room {
            places: (0..places).map(|_| AtomicU64::new(EMPTY)).collect(),
            stretches: [const { AtomicUsize::new(0) }; STRETCHES],
            taken: AtomicU64::new(0),
        }
    }

    /// What's at the place `place`, if somebody has put something there.
    #[inline(always)]
    pub fn get(&self, place: usize) -> Option<&[u8]> {
        self.there(self.places.get(place)?.load(Ordering::Acquire))
    }

    /// What's at the place `place`, which the room has: the first bytes, as many as `make` says, of `len` that it writes on, unless somebody else has been there
    /// first. Whatever these say before that. Where `make` says `None` the place never has any. `pause`: what a thread does again and again while it waits for another one.
    pub fn make(
        &self,
        place: usize,
        len: usize,
        mut pause: impl FnMut(),
        make: impl FnOnce(&mut [u8]) -> Option<usize>,
    ) -> Result<&[u8], Not> {
        let word = &self.places[place];
        let begin = || {
            let its = word.compare_exchange(EMPTY, BEGUN, Ordering::Acquire, Ordering::Relaxed);
            its.is_ok()
        };
        let mut begun = loop {
            match word.load(Ordering::Acquire) {
                EMPTY if begin() => {
                    let leaves = NEVER;
                    break Some(Begun { word, leaves });
                }
                EMPTY => {}
                BEGUN if crate::late::answers() => break None,
                BEGUN => pause(),
                its => return self.there(its).ok_or(Not::Made),
            }
        };
        let Some((at, end)) = self.take(len) else {
            if let Some(begun) = &mut begun {
                begun.leaves = EMPTY;
            }
            return Err(Not::Memory);
        };
        // SAFETY: a part of the room's own that nobody else was given, nor will be while somebody uses it ([`Room::take`]), with room for a length before `len`
        // bytes; memory from the system, in which something may have been written that nobody has any more.
        let made = make(unsafe { core::slice::from_raw_parts_mut((at + UNIT) as *mut u8, len) });
        // What's behind those that are used is the next one's, if nobody was given anything meanwhile. (Whoever was has kept a word at least: so the count isn't the
        // same again. The next one writes there: it has to see that this one is done.)
        let used = made.map_or(0, |used| used.min(len));
        let left = (len - used) / UNIT * UNIT;
        let given = &self.taken;
        let _ =
            given.compare_exchange(end, end - left as u64, Ordering::Release, Ordering::Relaxed);
        let its = match made.map(|used| used.min(len)) {
            None => NEVER,
            Some(used) if used < LONG => ((at / UNIT + 1) << BITS | used) as u64,
            Some(used) => {
                // SAFETY: the part's first word.
                unsafe { *(at as *mut usize) = used };
                ((at / UNIT) << BITS | LONG) as u64
            }
        };
        // (where two have made them, those that came first are everybody's: the others say the same. And where the one that had begun got no memory, the place is empty)
        let mut before = BEGUN;
        loop {
            match word.compare_exchange(before, its, Ordering::AcqRel, Ordering::Acquire) {
                Ok(_) => return self.there(its).ok_or(Not::Made),
                Err(now @ (EMPTY | BEGUN)) => before = now,
                Err(first) => return self.there(first).ok_or(Not::Made),
            }
        }
    }

    /// The bytes that `word` says, which was in one of the places.
    #[inline(always)]
    fn there(&self, word: u64) -> Option<&[u8]> {
        if word <= NEVER {
            return None;
        }
        let (mut at, mut len) = ((word >> BITS) as usize * UNIT, word as usize & LONG);
        // SAFETY: bytes of the room's own that were written before the word said where they are, and that nobody writes again. They stay as long as the room.
        unsafe {
            if len == LONG {
                len = *(at as *const usize);
                at += UNIT;
            }
            Some(core::slice::from_raw_parts(at as *const u8, len))
        }
    }

    /// A part of a stretch that nobody has, `len` bytes and a word before them: its address, and how much of all stretches was given with it. `None` where the system
    /// has no more memory.
    fn take(&self, len: usize) -> Option<(usize, u64)> {
        let size = len.checked_add(UNIT)?.checked_next_multiple_of(UNIT)?;
        let mut taken = self.taken.load(Ordering::Relaxed);
        loop {
            let mut from = taken as usize;
            let at = loop {
                // (the stretches before one have as many addresses as it has, but for the first one's)
                let which = (from / FIRST + 1).ilog2() as usize;
                let (stretch, long) = (self.stretches.get(which)?, FIRST << which);
                let at = from - (long - FIRST);
                if size <= long - at {
                    break stretch_at(stretch, long)? + at;
                }
                // (one that would go past its stretch's end begins the next one)
                from += long - at;
            };
            // (nothing is counted but what's given: so the count is never one again that it was before)
            let end = (from + size) as u64;
            match self
                .taken
                .compare_exchange(taken, end, Ordering::Acquire, Ordering::Relaxed)
            {
                Ok(_) => return Some((at, end)),
                Err(now) => taken = now,
            }
        }
    }
}

/// Where the stretch `its` begins, `long` bytes, which the system gives where nobody has asked yet.
fn stretch_at(its: &AtomicUsize, long: usize) -> Option<usize> {
    let there = its.load(Ordering::Acquire);
    if there != 0 {
        return Some(there);
    }
    let new = crate::pages::new(long)?;
    // SAFETY: what was just given, which nobody knows of.
    let let_go = || unsafe { crate::pages::free(new, long) };
    if (new + long) >> 48 != 0 {
        let_go();
        return None;
    }
    match its.compare_exchange(0, new, Ordering::AcqRel, Ordering::Acquire) {
        Ok(_) => Some(new),
        Err(there) => {
            let_go();
            Some(there)
        }
    }
}

impl Drop for Room {
    fn drop(&mut self) {
        for (which, stretch) in self.stretches.iter_mut().enumerate() {
            match *stretch.get_mut() {
                0 => {}
                // SAFETY: the room's own: whoever has something of it has borrowed the room.
                at => unsafe { crate::pages::free(at, FIRST << which) },
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicU32;

    fn pause() {
        std::thread::yield_now();
    }

    fn made(place: usize) -> Vec<u8> {
        vec![place as u8; 3 * place]
    }

    /// Threads that ask for the same places get the same bytes, each place's own, and nobody writes on another's. One thread makes them, and the others wait.
    #[test]
    fn one_thread_makes_what_all_ask_for() {
        let (room, times) = (Room::new(3000), AtomicU32::new(0));
        let make = |place: usize| {
            room.make(place, 3 * place + 8, pause, |to| {
                times.fetch_add(1, Ordering::Relaxed);
                to[..3 * place].copy_from_slice(&made(place));
                Some(3 * place)
            })
        };
        std::thread::scope(|s| {
            for _ in 0..8 {
                s.spawn(|| {
                    (0..3000).for_each(|place| assert_eq!(make(place), Ok(&made(place)[..])))
                });
            }
        });
        assert_eq!(times.load(Ordering::Relaxed), 3000);
        for place in 0..3000 {
            assert_eq!(room.get(place), Some(&made(place)[..]));
            assert_eq!(room.make(place, 1, pause, |_| None), Ok(&made(place)[..]));
        }
    }

    /// One that doesn't get to its end is no longer waited for: whoever comes meanwhile, or later, is told that there's nothing.
    #[test]
    fn who_waits_for_one_that_fails_is_told() {
        let (room, begun) = (Room::new(1), AtomicU32::new(0));
        std::thread::scope(|s| {
            let maker = s.spawn(|| {
                room.make(0, 4, pause, |_| {
                    while begun.load(Ordering::Relaxed) < 4 {
                        std::thread::yield_now();
                    }
                    std::panic::resume_unwind(Box::new(()))
                })
                .is_ok()
            });
            for _ in 0..4 {
                s.spawn(|| {
                    while room.places[0].load(Ordering::Relaxed) == EMPTY {
                        std::thread::yield_now();
                    }
                    begun.fetch_add(1, Ordering::Relaxed);
                    assert_eq!(room.make(0, 4, pause, |_| Some(4)), Err(Not::Made));
                });
            }
            assert!(maker.join().is_err());
        });
        assert_eq!(room.make(0, 4, pause, |_| Some(4)), Err(Not::Made));
    }

    /// In a signal's handler nobody waits: neither for the thread that it has interrupted, nor for another one. What comes first is everybody's.
    #[test]
    fn a_signal_s_handler_waits_for_nobody() {
        let room = Room::new(2);
        let outer = room.make(0, 4, pause, |to| {
            let its = crate::late::answering(|| {
                room.make(0, 4, || panic!("it waits"), |to| Some(to.len()))
                    .map(<[u8]>::as_ptr)
            });
            to.fill(0);
            assert_eq!(its, Ok(room.get(0).unwrap().as_ptr()));
            Some(4)
        });
        assert_eq!(outer.map(<[u8]>::as_ptr), Ok(room.get(0).unwrap().as_ptr()));
        assert_eq!(outer, Ok(&[0; 4][..]));
        // (the maker is another thread, which never comes back)
        room.places[1].store(BEGUN, Ordering::Relaxed);
        let its =
            crate::late::answering(|| room.make(1, 4, || panic!("it waits"), |to| Some(to.len())));
        assert_eq!(its, Ok(&[0; 4][..]));
    }

    /// One that has begun and gets no memory leaves the place to the next one, and takes nothing away from it: threads that come for the same place, half of them for
    /// more than there is, and never does one of the others find a place that can't be made.
    #[test]
    fn who_gets_no_memory_takes_nothing_away() {
        let room = Room::new(20_000);
        std::thread::scope(|s| {
            for t in 0..8 {
                let room = &room;
                s.spawn(move || {
                    for place in 0..20_000 {
                        match t % 2 {
                            0 => {
                                let its = room.make(place, usize::MAX, pause, |_| Some(1));
                                assert!(matches!(its, Err(Not::Memory) | Ok([7, 7, 7])), "{its:?}");
                            }
                            _ => {
                                let make = |to: &mut [u8]| {
                                    to.fill(7);
                                    Some(3)
                                };
                                assert_eq!(room.make(place, 3, pause, make), Ok(&[7; 3][..]));
                            }
                        }
                    }
                });
            }
        });
        let alone = Room::new(1);
        assert_eq!(
            alone.make(0, usize::MAX, pause, |_| Some(1)),
            Err(Not::Memory)
        );
        assert_eq!(alone.places[0].load(Ordering::Relaxed), EMPTY);
    }

    /// What can't be made isn't tried again. Where there's no memory for it, it is.
    #[test]
    fn what_cannot_be_made_is_tried_once() {
        let room = Room::new(2);
        assert_eq!(room.make(0, 10, pause, |_| None), Err(Not::Made));
        assert_eq!(room.make(0, 10, pause, |_| panic!("again")), Err(Not::Made));
        assert_eq!((room.get(0), room.get(1), room.get(2)), (None, None, None));
        assert_eq!(
            room.make(1, usize::MAX, pause, |_| Some(1)),
            Err(Not::Memory)
        );
        assert_eq!(room.make(1, 0, pause, |_| Some(1)), Ok(&[][..]));
    }

    /// Bytes that are longer than a place's word can say, beside short ones, over many stretches: and no more memory than they need, twice over.
    #[test]
    fn long_bytes_have_their_length_before_them() {
        let long = 9 << 21;
        let room = Room::new(8);
        let lens = [LONG - 1, LONG, LONG + 1, long, 5, long, long - 1, 0];
        for (place, len) in lens.into_iter().enumerate() {
            let made = room.make(place, len, pause, |to| {
                to.iter_mut()
                    .step_by(4096)
                    .for_each(|b| *b = place as u8 + 1);
                Some(len)
            });
            assert_eq!(made.map(<[u8]>::len), Ok(len));
        }
        for place in 0..8 {
            let there = room.get(place).unwrap();
            assert!(there.iter().step_by(4096).all(|b| *b == place as u8 + 1));
        }
        let small = Room::new(1);
        small.make(0, 1000, pause, |_| Some(1000)).unwrap();
        assert_eq!(
            small
                .stretches
                .iter()
                .filter(|s| s.load(Ordering::Relaxed) != 0)
                .count(),
            1
        );
    }

    /// What was asked for and isn't used is the next one's: threads that ask for much and use little take what they use, and none writes on another's.
    #[test]
    fn what_is_not_used_is_the_next_one_s() {
        const EACH: usize = 1000;
        let room = Room::new(8 * EACH);
        std::thread::scope(|s| {
            for t in 0..8 {
                let room = &room;
                s.spawn(move || {
                    for place in t * EACH..(t + 1) * EACH {
                        let long = 1 + place % 100;
                        let its = room.make(place, 9000, pause, |to| {
                            to.fill(place as u8);
                            (place % 7 != 0).then_some(long)
                        });
                        match place % 7 {
                            0 => assert_eq!(its, Err(Not::Made)),
                            _ => assert_eq!(its, Ok(&vec![place as u8; long][..])),
                        }
                    }
                });
            }
        });
        for place in (0..8 * EACH).filter(|place| place % 7 != 0) {
            assert_eq!(
                room.get(place),
                Some(&vec![place as u8; 1 + place % 100][..])
            );
        }
        // (one thread alone keeps just what it uses)
        let alone = Room::new(100);
        for place in 0..100 {
            alone.make(place, 9000, pause, |_| Some(10)).unwrap();
        }
        assert_eq!(alone.taken.load(Ordering::Relaxed), 100 * 24);
    }

    /// Each part is one place's alone, whatever lengths somebody asks for: what no system has room for is refused, and what's given afterwards is nobody else's.
    #[test]
    fn lengths_that_no_system_has_come_to_nothing() {
        let room = Room::new(8);
        let made = |place: usize, len: usize| {
            room.make(place, len, pause, |to| Some(to.len()))
                .map(<[u8]>::as_ptr_range)
        };
        let first = made(0, 100).unwrap();
        // (112 bytes are given by now. The first of these is counted twice: so it's 2^64 and 16 more behind the last)
        for place in 1..4 {
            assert_eq!(
                room.make(place, (1 << 62) - 32, pause, |_| Some(0)),
                Err(Not::Memory)
            );
        }
        for place in 4..8 {
            let Ok(other) = made(place, 20) else { continue };
            assert!(
                other.end <= first.start || first.end <= other.start,
                "{first:?} is place 0's, and {other:?} place {place}'s"
            );
        }
    }

    /// So it is however often somebody asks for more than there is.
    #[test]
    fn asking_again_and_again_for_too_much_gives_nobody_another_s_bytes() {
        let room = Room::new(2);
        room.make(0, 100, pause, |to| Some(to.len())).unwrap();
        // (what isn't given isn't counted: so the count doesn't come round, however often somebody asks)
        let all = room.taken.load(Ordering::Relaxed);
        for size in [1 << 48, 1 << 62, usize::MAX - 2 * UNIT, usize::MAX] {
            assert_eq!(room.take(size), None);
        }
        assert_eq!(room.taken.load(Ordering::Relaxed), all);
    }
}
