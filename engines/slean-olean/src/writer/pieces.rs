//! The elements that are left of an array, written in pieces on several threads (spec 017 FR85, `proofs/FileInPieces.lean`). A piece is a run
//! of elements that a thread goes through by itself, into a buffer of its own. Of equal objects in two pieces the earlier piece's stays, as in
//! one walk, and what stays lies one piece behind the other, each in its own order.
//!
//! It goes in rounds. An object that all pieces come to is gone through and kept by each of them until the round is over. So all of them
//! share one allowance ([`Gate`]), by what the file holds already. The piece that passes it stops, and so does one that comes to what only the
//! one thread may read, and with it all behind it. What was whole before that is kept, and the one thread goes on.

use super::put::{hash_as, hash_of, held, is_same, lies_at, put, words};
use super::table::{Kept, Written, divided};
use super::{Child, Compactor, Cut, Node, Shared, Step, Writes, cost, walk};
use crate::error::{Result, corrupt};
use hashbrown::HashTable;
use slean_base::concurrency::budget;
use slean_base::desks::{each as on_all, is_anybody_free};
use slean_base::hash::table::FxHashMap;
use slean_base::mem::available;
use slean_base::sync::Mutex;
use std::hash::Hash;
use std::sync::atomic::{AtomicIsize, AtomicUsize, Ordering::Relaxed};

/// The word of an object that a piece has itself, by its number there: no address is as far up, and a scalar's word is odd.
const MINE: u64 = 1 << 62;

fn mine(word: u64) -> Option<u32> {
    (word & (MINE | 1) == MINE).then_some((word >> 1) as u32)
}

/// An object of one of the pieces: the piece, and its number there.
type Of = (u32, u32);

/// How the rest of an array is taken up next: how many of its elements, in how many pieces, and how many bytes these may hold together.
#[derive(Clone, Copy)]
pub(super) struct Round {
    elements: usize,
    pieces: usize,
    room: usize,
}

/// What the pieces of a round share.
struct Gate {
    room: usize,
    /// How many bytes they hold, as far as they've said, and the most so far.
    held: AtomicIsize,
    most: AtomicIsize,
    /// The first piece that stopped before its end: none behind it is of use.
    stopped: AtomicUsize,
}

impl Gate {
    fn stop(&self, piece: usize) {
        self.stopped.fetch_min(piece, Relaxed);
    }

    /// The piece `piece` holds `more` bytes more.
    fn holds(&self, piece: usize, more: isize) {
        let held = self.held.fetch_add(more, Relaxed) + more;
        self.most.fetch_max(held, Relaxed);
        if held > self.room as isize {
            self.stop(piece);
        }
    }
}

/// What a piece holds of an object of `size` bytes while it's gone through (what was read of it, the words of what it holds, itself), and
/// what stays of it.
fn at_first(size: usize) -> isize {
    (4 * size + 192) as isize
}
fn after(size: usize) -> isize {
    (size + 32) as isize
}

/// What a thread went through.
struct Piece<Id> {
    /// Its objects, one behind the other: their words are the file's, or [`MINE`].
    buf: Vec<u8>,
    /// Of each where it begins, and a hash that's the same for an equal one of another piece.
    objects: Vec<(u64, usize)>,
    /// The words of its elements, of as many as it came to the end of.
    elements: Vec<u64>,
    /// The objects that it remembers: none, if it stopped.
    known: FxHashMap<Id, u64>,
    /// How much it went through ([`cost`]).
    work: usize,
}

impl<Id> Piece<Id> {
    fn object(&self, i: u32) -> &[u8] {
        let i = i as usize;
        let end = self.objects.get(i + 1).map_or(self.buf.len(), |o| o.1);
        &self.buf[self.objects[i].1..end]
    }
}

/// A piece's walk, over the file as it was before the round.
struct Walk<'a, Id> {
    piece: Piece<Id>,
    equal: HashTable<u32>,
    file: &'a Compactor<Id>,
    /// Which piece it is, and what it holds that `gate` hasn't heard of.
    number: usize,
    gate: &'a Gate,
    untold: isize,
}

impl<Id> Walk<'_, Id> {
    fn holds(&mut self, more: isize) {
        self.untold += more;
        // (by and by, so that the threads don't wait for one word)
        if self.untold.unsigned_abs() > (self.gate.room / 1024).min(1 << 16) {
            let more = std::mem::take(&mut self.untold);
            self.gate.holds(self.number, more);
        }
    }
}

impl<Id: Copy + Eq + Hash + Send + Sync> Writes<Id> for Walk<'_, Id> {
    fn known(&self, id: Id) -> Option<u64> {
        let own = self.piece.known.get(&id).copied();
        own.or_else(|| self.file.known(id))
    }

    fn keep(&mut self, id: Id, word: u64) {
        self.piece.known.insert(id, word);
        self.holds(32);
    }

    fn write(&mut self, node: &Node<'_, Id>, held: &[u64]) -> Result<u64> {
        let Piece {
            buf, objects, work, ..
        } = &mut self.piece;
        let at = put(buf, node, held, 0, false)?;
        let size = buf.len() - at;
        *work += cost(size);
        // (one that holds an object of the piece's own isn't in the file: that one would be, too)
        if held.iter().all(|w| mine(*w).is_none())
            && let Some(there) = self.file.place(hash_of(&buf[at..]), &buf[at..])
        {
            buf.truncate(at);
            self.holds(-at_first(size));
            return Ok(self.file.base + there);
        }
        let hash = hash_as(&buf[at..], |w| mine(w).map_or(w, |i| objects[i as usize].0));
        let same = |&i: &u32| {
            let (h, there) = objects[i as usize];
            h == hash && is_same(&buf[there..at], &buf[at..])
        };
        let there = self.equal.find(hash, same).copied();
        let i = match there {
            Some(i) => {
                buf.truncate(at);
                self.holds(-at_first(size));
                i
            }
            None => {
                let i = u32::try_from(objects.len())
                    .map_err(|_| corrupt("a module's file with too many objects"))?;
                objects.push((hash, at));
                self.equal
                    .insert_unique(hash, i, |i| objects[*i as usize].0);
                self.holds(after(size) - at_first(size));
                i
            }
        };
        Ok(MINE | u64::from(i) << 1)
    }

    fn shares(&self, _: &Node<'_, Id>) -> bool {
        true
    }

    fn work(&self) -> usize {
        self.piece.work
    }
}

/// The run `elements` by itself, over `file`: as many of them as it comes to the end of.
fn alone<Id: Copy + Eq + Hash + Send + Sync>(
    file: &Compactor<Id>,
    graph: &dyn Shared<Id = Id>,
    elements: &[Child<Id>],
    number: usize,
    gate: &Gate,
) -> Piece<Id> {
    let mut to = Walk {
        piece: Piece {
            buf: Vec::new(),
            objects: Vec::new(),
            elements: Vec::new(),
            known: FxHashMap::default(),
            work: 0,
        },
        equal: HashTable::new(),
        file,
        number,
        gate,
        untold: 0,
    };
    let look = |to: &mut Walk<'_, Id>, id| {
        to.holds(at_first(graph.size(id)));
        if gate.stopped.load(Relaxed) <= number {
            return Ok(None);
        }
        let node = graph.plain(id)?;
        Ok(node.map(|node| Step::Node(node, graph.held_once(id))))
    };
    for child in elements {
        let whole = (to.piece.buf.len(), to.piece.objects.len());
        let word = match *child {
            Child::Scalar(word) => Some(word),
            // (one with an error is left to the one thread, too, which finds the same one)
            Child::Obj(id) => walk(&mut to, id, look, |_, _, _, _| Vec::new()).unwrap_or(None),
        };
        let Some(word) = word else {
            gate.stop(number);
            to.piece.buf.truncate(whole.0);
            to.piece.objects.truncate(whole.1);
            // (some of these are among what's gone)
            to.piece.known = FxHashMap::default();
            break;
        };
        to.piece.elements.push(word);
    }
    gate.holds(number, to.untold);
    to.piece
}

/// The objects whose hash another piece has, too, in the pieces' order: only of these can two be equal.
fn in_two<Id: Sync>(pieces: &[Piece<Id>]) -> Vec<Of> {
    const PARTS: usize = 256;
    let part = |hash: u64| (hash >> 40) as usize % PARTS;
    let by_part = on_all(pieces.len(), |k| {
        let mut parts: Vec<Vec<(u64, u32)>> = vec![Vec::new(); PARTS];
        for (i, &(hash, _)) in pieces[k].objects.iter().enumerate() {
            parts[part(hash)].push((hash, i as u32));
        }
        parts
    });
    let found = on_all(PARTS, |p| {
        // (of each hash the first that has it, until a second one comes)
        let mut first: FxHashMap<u64, Option<Of>> = FxHashMap::default();
        first.reserve(by_part.iter().map(|parts| parts[p].len()).sum());
        let mut two = Vec::new();
        for (k, parts) in by_part.iter().enumerate() {
            for &(hash, i) in &parts[p] {
                let me = (k as u32, i);
                match first.entry(hash) {
                    std::collections::hash_map::Entry::Vacant(e) => {
                        e.insert(Some(me));
                    }
                    std::collections::hash_map::Entry::Occupied(mut e) => {
                        two.extend(e.insert(None));
                        two.push(me);
                    }
                }
            }
        }
        two
    });
    let mut all = found.concat();
    all.sort_unstable();
    all
}

/// Of each piece the objects that an earlier piece has, too, each with that one.
fn there_before<Id: Sync>(pieces: &[Piece<Id>]) -> Vec<FxHashMap<u32, Of>> {
    let mut gone = vec![FxHashMap::<u32, Of>::default(); pieces.len()];
    let mut first: HashTable<(u64, Of)> = HashTable::new();
    for me in in_two(pieces) {
        let object = |(k, i): Of| pieces[k as usize].object(i);
        let hash = pieces[me.0 as usize].objects[me.1 as usize].0;
        // (what an object holds comes before it: which one that is has been settled)
        let stands = |k: u32, w: u64| match mine(w) {
            Some(i) => Err(*gone[k as usize].get(&i).unwrap_or(&(k, i))),
            None => Ok(w),
        };
        let equal = |&(h, other): &(u64, Of)| {
            let (a, b) = (object(other), object(me));
            let (x, y) = (held(a), held(b));
            h == hash
                && a.len() == b.len()
                && x == y
                && words(&a[x.clone()])
                    .map(|w| stands(other.0, w))
                    .eq(words(&b[y.clone()]).map(|w| stands(me.0, w)))
                && a[..x.start] == b[..y.start]
                && (x.is_empty() && is_same(a, b) || !x.is_empty() && a[x.end..] == b[y.end..])
        };
        match first.find(hash, equal) {
            Some(&(_, before)) => {
                gone[me.0 as usize].insert(me.1, before);
            }
            None => {
                first.insert_unique(hash, (hash, me), |e| e.0);
            }
        }
    }
    gone
}

impl<Id: Copy + Eq + Hash + Send + Sync> Compactor<Id> {
    /// How the `left` elements of an array are taken up next, if in pieces, after its first `done` took `work`.
    pub(super) fn round(&self, work: usize, done: usize, left: usize) -> Option<Round> {
        /// A piece of less isn't worth a thread's while.
        const PIECE: usize = 1 << 18;
        /// What the pieces may hold together where the file has less than half of it yet.
        const LEAST: usize = 1 << 24;
        // (where Lean writes equal big numbers apart, their addresses in memory tell them apart; so with closures)
        if !self.share_mpz || self.allow_closures || left < 2 {
            return None;
        }
        match self.cut {
            Cut::Never => None,
            Cut::Always(pieces, room) => Some(Round {
                elements: left,
                pieces,
                room,
            }),
            Cut::ByWork => {
                // (asked at every element of every array: most have their answer here)
                if work < LEAST / 4 || self.work < self.again {
                    return None;
                }
                let (threads, each) = (budget(), work / done);
                if threads < 2 || each.saturating_mul(left) < LEAST / 2 {
                    return None;
                }
                let has = self.buf.len() + cost(0) * self.known.len();
                let free = usize::try_from(available()).unwrap_or(usize::MAX);
                let room = (2 * has).max(LEAST).min(free / 4);
                // (by those before, they'd fill half of it; fewer after a round that was in vain)
                let elements = (room / 2 / each >> self.stops.min(16)).clamp(2, left);
                let pieces = elements.saturating_mul(each) / PIECE;
                Some(Round {
                    elements,
                    pieces: pieces.clamp(2, 2 * threads),
                    room,
                })
            }
        }
    }

    /// Writes the next ones of `left`, those that the pieces of `round` come to the end of: their words.
    pub(super) fn in_pieces(
        &mut self,
        graph: &dyn Shared<Id = Id>,
        left: &[Child<Id>],
        round: Round,
    ) -> Vec<u64> {
        /// How much the one thread goes through at least before the next round.
        const WAIT: usize = 1 << 22;
        if matches!(self.cut, Cut::ByWork) && !is_anybody_free() {
            // (nobody has a thread for it)
            self.again = self.work + WAIT;
            return Vec::new();
        }
        let next = &left[..round.elements];
        let runs: Vec<_> = next.chunks(next.len().div_ceil(round.pieces)).collect();
        let gate = Gate {
            room: round.room,
            held: AtomicIsize::new(0),
            most: AtomicIsize::new(0),
            stopped: AtomicUsize::new(usize::MAX),
        };
        let file = &*self;
        let mut pieces = on_all(runs.len(), |k| alone(file, graph, runs[k], k, &gate));
        let (held, stopped) = (gate.most.into_inner(), gate.stopped.into_inner());
        self.held_by_pieces = self.held_by_pieces.max(held.unsigned_abs());
        let work = |pieces: &[Piece<Id>]| pieces.iter().map(|p| p.work).sum::<usize>();
        let all = work(&pieces);
        pieces.truncate(stopped.saturating_add(1));
        let kept = work(&pieces);
        let (words, twice) = self.put_behind(pieces);
        self.work += kept;
        // Where most of what they did was in vain, thrown away or done by several, or they stopped after little, the one thread goes through more
        // than that before the next round, twice as much each time. The element that stopped them is its own in any case.
        let in_vain = all - kept + twice;
        let stopped = stopped != usize::MAX;
        if 2 * in_vain > all || stopped && kept < WAIT / 4 {
            self.stops += 1;
            self.again = self.work + ((all + WAIT) << self.stops.min(16));
        } else {
            self.stops = 0;
            self.again = self.work + usize::from(stopped);
        }
        slean_base::logln!(
            "write-pieces",
            "{} of {} elements in {} pieces, which held {held} of {} bytes; {in_vain} of {all} in vain",
            words.len(),
            left.len(),
            runs.len(),
            round.room,
        );
        words
    }

    /// Puts what `pieces` have behind the file: the words of their elements, and how much of it more than one had ([`cost`]).
    fn put_behind(&mut self, pieces: Vec<Piece<Id>>) -> (Vec<u64>, usize) {
        let gone = there_before(&pieces);
        let stays = |k: usize, i: u32| gone[k].is_empty() || !gone[k].contains_key(&i);
        // where each piece's objects lie in what stays of the piece
        let places = on_all(pieces.len(), |k| {
            let mut end = 0;
            let of = |i: usize| {
                let at = end;
                if stays(k, i as u32) {
                    end += pieces[k].object(i as u32).len();
                }
                at
            };
            let places: Vec<usize> = (0..pieces[k].objects.len()).map(of).collect();
            (places, end)
        });
        let first = self.buf.len();
        let mut end = first;
        let mut starts = Vec::with_capacity(pieces.len());
        let mut twice = 0;
        for (k, (_, size)) in places.iter().enumerate() {
            starts.push(end);
            end += size;
            twice += pieces[k].buf.len() - size + cost(0) * gone[k].len();
        }
        let base = self.base;
        let word = |k: usize, w: u64| match mine(w) {
            Some(i) => {
                let (k, i) = *gone[k].get(&i).unwrap_or(&(k as u32, i));
                base + (starts[k as usize] + places[k as usize].0[i as usize]) as u64
            }
            None => w,
        };
        let elements = (pieces.iter().enumerate())
            .flat_map(|(k, p)| p.elements.iter().map(move |w| (k, *w)))
            .map(|(k, w)| word(k, w))
            .collect();
        // (memory that the system gives as zeros: each part is first touched by the thread that fills it)
        if end > self.buf.capacity() {
            const COPIED: usize = 1 << 24;
            let mut buf = vec![0; end.max(2 * first)];
            par_map_each(buf[..first].chunks_mut(COPIED).collect(), |i, to| {
                to.copy_from_slice(&self.buf[i * COPIED..][..to.len()]);
            });
            buf.truncate(end);
            self.buf = buf;
        } else {
            self.buf.resize(end, 0);
        }
        let mut room = &mut self.buf[first..];
        let mut rooms = Vec::with_capacity(pieces.len());
        for (piece, (_, size)) in pieces.into_iter().zip(&places) {
            let (its, others) = room.split_at_mut(*size);
            rooms.push((piece, its));
            room = others;
        }
        let found = par_map_each(rooms, |k, (piece, room)| {
            let its = &places[k].0;
            let entry = |i: u32| {
                let object = piece.object(i);
                let to = &mut room[its[i as usize]..][..object.len()];
                to.copy_from_slice(object);
                for w in to[held(object)].as_chunks_mut::<8>().0 {
                    *w = word(k, u64::from_le_bytes(*w)).to_le_bytes();
                }
                let at = starts[k] + its[i as usize];
                lies_at(to, base, at);
                Written {
                    hash: hash_of(to),
                    at: at as u64,
                }
            };
            let all = 0..piece.objects.len() as u32;
            let written = divided(all.filter(|&i| stays(k, i)).map(entry));
            // (the file remembers what the piece does, as if the one thread had been there)
            let known = piece.known.iter().map(|(&id, &w)| Kept {
                id,
                word: word(k, w),
            });
            (written, divided(known))
        });
        let (written, kept): (Vec<_>, Vec<_>) = found.into_iter().unzip();
        self.known.add(written);
        self.kept.add(kept);
        (elements, twice)
    }
}

/// `f` of each of `items`, on several threads ([`on_all`]), which has it to itself.
pub(super) fn par_map_each<T: Send, R: Send>(
    items: Vec<T>,
    f: impl Fn(usize, T) -> R + Sync,
) -> Vec<R> {
    let items: Vec<_> = items.into_iter().map(Some).map(Mutex::new).collect();
    on_all(items.len(), |i| {
        let mut item = items[i].lock().unwrap_or_else(|e| e.into_inner());
        f(i, item.take().expect("each once"))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR85: a piece's own objects are told from addresses and scalars.
    #[test]
    fn a_pieces_own_words_are_no_others() {
        for i in [0, 1, u32::MAX] {
            assert_eq!(mine(MINE | u64::from(i) << 1), Some(i));
        }
        let addresses = [0x1000, 0x7f00_0000_0000, 0xFFFF_FFFF_FFF8];
        let scalars = [1, 3, u64::MAX, MINE | 1, u64::MAX >> 1];
        assert!(addresses.iter().chain(&scalars).all(|w| mine(*w).is_none()));
    }
}
