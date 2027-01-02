//! spec 043 FR20, spec 017 FR59: the reads that Lean code makes itself of some fields of a few shapes of
//! object. A field's read is a load: nothing tells of it, as a call would. The environment is an
//! object where that matters. Whoever records what a command read misses what code read of it with
//! no function of Lean's library in between (`open private`, `import all Lean.Environment`, a kernel
//! error, which holds an environment): every proof and every extension's state are in its fields.
//! And whoever left something in a field to be made when it is first read has to make it now.
//!
//! [`watch`] names the fields and the shapes. The interpreter asks at each read, and just-in-time
//! code compiled from then on tests the object's header where it reads such a field: the size, the
//! number of fields and the tag. Reads of one object right behind each other are asked about once
//! ([`of_one`]), and nearly every other shape goes by after one comparison ([`apart`]): a loop reads
//! two fields of its range at each turn. A pair has the header of many structures, so what one or two
//! of its fields hold ([`Held`]) is asked next, before anybody is told: a loop whose state is a pair
//! of numbers goes by. Code that is not compiled here never asks, nor does an object file's: a process
//! with native code of the kind has nothing left to be made, and records nothing
//! ([`slean_base::natives::foreign_code`]).
//!
//! **What may be asked of an object.** Lean's compiler lets go of an object's parts one by one before
//! it writes others in their place, so there are objects some of whose fields hold what is gone. A
//! field that is read only for that is no read, for nobody learns what's in it. And where another one
//! is read of an object that may have lost a part, nobody looks at anything but that field: the
//! object may be the structure that's watched ([`Read`]).
//!
//! **What only moves.** A function that changes one field of a structure reads all the others, and puts them into a new
//! one. Whoever watches a field for what somebody does with its value needn't be told of that ([`Watched::moves`]): the
//! value is at the same place of an object with the same header then, and who reads it there is told. ([`moving`];
//! proofs/MovedField.lean)
//!
//! **Who goes through an object whatever it is** and copies it (`shareCommon`), or writes it into a module's file, has all
//! of its fields and reads none that tells: such a function asks for the object as a whole ([`read_whole`]).

use crate::abi::{self, Held, Obj};
use crate::code::{FxMap, FxSet};
use crate::jit::constructor_header_rest;
use crate::name::Name;
use crate::types::{CtorInfo, Expr, FnBody, Instr, JoinPointId, Terminal, VarId};
use slean_base::sync::OnceLock;
use std::sync::atomic::{AtomicU32, Ordering};

/// A field that is watched, of the objects with this second half of a header ([`header`]) whose fields hold these things; and the number that
/// who watches it knows it by.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Watched {
    pub field: u32,
    pub header: u32,
    pub known_by: &'static [Held],
    pub number: u32,
    /// Whether it's told, too, of a read whose value only moves ([`moving`]). One that isn't is known by its header
    /// and by what it holds itself.
    pub moves: bool,
    /// Whether it's told, too, where a function goes through all of the object ([`read_whole`]).
    pub whole: bool,
}

impl Watched {
    /// Its bit among those who aren't told of a read whose value only moves ([`Reads::moved`]).
    fn bit(&self) -> u64 {
        1 << self.number
    }

    /// Whether it's told of a read whose value only moves for those of `moved`.
    pub(crate) fn is_told(&self, moved: u64) -> bool {
        self.moves || moved & self.bit() == 0
    }

    /// What it's known by that may be asked at a read that is `how`.
    pub(crate) fn asked(&self, how: Read) -> impl Iterator<Item = &'static Held> {
        let i = self.field;
        let may_be = move |h: &&Held| how == Read::Whole || u32::from(h.field) == i;
        self.known_by.iter().filter(may_be)
    }
}

/// The headers of the objects whose field `i` is watched: 0 for none, and after the last.
static HEADERS: [[AtomicU32; SHAPES]; 16] = [const { [const { AtomicU32::new(0) }; SHAPES] }; 16];

/// How many headers a field can be watched with.
const SHAPES: usize = 16;

/// Whether `header` is among `headers`.
#[inline(always)]
fn has(headers: &[AtomicU32; SHAPES], header: u32, order: Ordering) -> bool {
    let its = headers.iter().map(|h| h.load(order));
    its.take_while(|h| *h != 0).any(|h| h == header)
}

/// The headers of the objects of which somebody is told where a function goes through all their fields ([`Watched::whole`]):
/// 0 after the last.
static WHOLE: [AtomicU32; SHAPES] = [const { AtomicU32::new(0) }; SHAPES];

/// Puts `header` among `headers`, if it isn't there.
fn put(headers: &[AtomicU32; SHAPES], header: u32) {
    let has = headers.iter().any(|h| {
        let was = h.compare_exchange(0, header, Ordering::SeqCst, Ordering::SeqCst);
        was.unwrap_or_else(|other| other) == header || was == Ok(0)
    });
    assert!(has, "{SHAPES} headers a field");
}

/// What is watched of each field, the first places first: two structures may have one header.
static WATCHED: [[OnceLock<Watched>; STRUCTURES]; 16] =
    [const { [const { OnceLock::new() }; STRUCTURES] }; 16];

/// How many structures' fields at one position can be watched. (That all who are ever told have theirs is held by slean-ir-capi's
/// `all_that_can_be_watched_has_a_place`.)
const STRUCTURES: usize = 20;

/// The fields, a bit each, that code compiled so far reads.
static COMPILED: AtomicU32 = AtomicU32::new(0);

/// Who is told: which field that's watched ([`Watched::number`]); the object, borrowed, or null where nobody may look into it, and it
/// may be another structure's (one that something else holds, or that's never freed, has all its parts: only from an object that nothing else holds is one taken); and what the field holds, borrowed. The code goes on with that, so it's whole in either case, and whoever
/// is told may look into it.
static TOLD: OnceLock<Told> = OnceLock::new();

pub type Told = fn(u32, Obj, Obj);

/// The fields whose watchers aren't told of what only moves ([`Watched::moves`]).
fn but_moves() -> impl Iterator<Item = &'static Watched> {
    let watched = WATCHED.iter().flatten().filter_map(OnceLock::get);
    watched.filter(|w| !w.moves)
}

/// The second half of the header of an object of the constructor `cidx` of its type (a structure's is 0), with `objs` object
/// fields and `scalars` bytes of others.
pub fn header(cidx: u8, objs: u8, scalars: usize) -> u32 {
    let size = 8 + 8 * objs as usize + scalars.next_multiple_of(8);
    constructor_header_rest(u32::from(cidx), u32::from(objs), size)
}

/// The second half of the header of an object of the constructor `i`.
pub(crate) fn header_of(i: &CtorInfo) -> u32 {
    let size = 8 + 8 * (i.size + i.usize) as usize + (i.ssize as usize).next_multiple_of(8);
    constructor_header_rest(i.cidx, i.size, size)
}

/// Tells `told`, the same at each call, from now on of the reads of each field of `reads` (one of the first
/// 16, with [`SHAPES`] headers and [`STRUCTURES`] at most). Whether all of them are: not when code compiled before reads such a field.
pub fn watch(reads: &[Watched], told: Told) -> bool {
    let _ = TOLD.set(told);
    for w in reads.iter().filter(|w| !w.moves) {
        let by_itself = w.known_by.iter().all(|h| u32::from(h.field) == w.field);
        assert!(by_itself && w.number < u64::BITS);
    }
    let mut all = true;
    for read in reads {
        let places = &WATCHED[read.field as usize];
        // (another thread may take the place meanwhile)
        let is_new = places.iter().find_map(|p| match p.get() {
            None if p.set(*read).is_ok() => Some(true),
            _ => (p.get() == Some(read)).then_some(false),
        });
        if !is_new.expect("a place for one more structure") {
            continue;
        }
        // (behind what else is known of it, for whoever finds the header)
        put(&HEADERS[read.field as usize], read.header);
        if read.whole {
            put(&WHOLE, read.header);
        }
        all &= COMPILED.load(Ordering::SeqCst) & (1 << read.field) == 0;
    }
    all
}

/// The structures whose field `i` is watched.
fn watched(i: u32) -> impl Iterator<Item = &'static Watched> {
    let places = WATCHED.get(i as usize).into_iter().flatten();
    places.map_while(OnceLock::get)
}

/// For code about to be compiled that reads field `i` of an object: the objects whose read it tells ([`tell`]).
pub(crate) fn to_test(i: u32) -> impl Iterator<Item = &'static Watched> {
    // (noted before these are read: `watch` sees the mark, or this sees what's watched)
    COMPILED.fetch_or(1u32.checked_shl(i).unwrap_or(0), Ordering::SeqCst);
    watched(i)
}

/// How many fields an object with this header has.
pub(crate) fn fields_of(header: u32) -> u32 {
    header >> 16 & 0xff
}

/// A number, and the least that these headers give multiplied by it, 32 bits of each product: nearly every other structure with as many `fields` or more has a header
/// that gives less. So one multiplication and one comparison, whose answer is nearly always the same, send an object with one of these headers to where it's asked
/// which it is, and let the others go by, however many headers there are.
///
/// Any number is right (proofs/AskedOnce.lean). A few are tried, and the one is taken that lets most go by: structures with few fields before those with many, and
/// those without scalars first, among them pairs, ranges and slices, of which nearly every loop reads.
pub(crate) fn apart(headers: &[u32], fields: u32) -> (u32, u32) {
    let shapes = (fields.max(2)..=12).flat_map(|objs| (0..=2).map(move |words| (objs, words)));
    // (each with how often one is met: a field more makes it half as often, and a word of scalars an eighth)
    let shapes = shapes.map(|(objs, words)| {
        let often = 1 + (1024 >> (objs + 3 * words));
        (header(0, objs as u8, 8 * words as usize), often)
    });
    let others: Vec<(u32, u32)> = shapes.filter(|(h, _)| !headers.contains(h)).collect();
    // (from here the first few serve the structures well that are watched in every process, of each version)
    let mut by = 151_127_u32;
    let tries = (0..64).map(|_| {
        by = by.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        let least = headers.iter().map(|h| h.wrapping_mul(by)).min();
        let least = least.expect("a header");
        let stay = others.iter().filter(|(h, _)| h.wrapping_mul(by) >= least);
        (stay.map(|(_, often)| often).sum::<u32>(), by, least)
    });
    let (_, by, least) = tries.min().expect("some tries");
    (by, least)
}

/// The reads at the beginning of `instrs` that are all of the object `y`, one right behind the other: each field, and the variable that gets it. (With nothing but loads
/// between them, whoever is told of each before the first is told what he'd be told at each: proofs/AskedOnce.lean.)
pub(crate) fn of_one(instrs: &[Instr], y: VarId) -> Vec<(u32, VarId)> {
    let mut is_y = true;
    let reads = instrs.iter().map_while(|i| match i {
        Instr::Vdecl(x, _, Expr::Proj(i, of)) if is_y && *of == y => {
            // (another object has the name from here on)
            is_y = *x != y;
            Some((*i, *x))
        }
        _ => None,
    });
    reads.collect()
}

/// In the field's number that code gives [`tell`]: the read is [`Read::Opened`], not [`Read::Whole`].
pub(crate) const OPENED: u32 = 1 << 31;

/// Tells of the read of field `i` of `o` ([`OPENED`]), an object with a header asked for, if it holds what is asked of such a one.
#[cold]
pub(crate) extern "C-unwind" fn tell(o: Obj, i: u32) {
    tell_those(o, i, |_| true);
}

/// The same, those of whom `is_told` says so.
fn tell_those(o: Obj, i: u32, is_told: impl Fn(&Watched) -> bool) {
    let how = match i & OPENED {
        0 => Read::Whole,
        _ => Read::Opened,
    };
    let Some(told) = TOLD.get() else {
        return;
    };
    let i = i & !OPENED;
    for w in watched(i).filter(|w| is_told(w)) {
        // SAFETY: a live object; and what the fields hold that are asked is live, all of them or the one that is read ([`Watched::asked`]).
        if unsafe { header_at(o) == w.header && w.asked(how).all(|h| h.is_in(o)) } {
            // (a part is taken only out of an object that nobody else holds, and nobody else comes to hold it afterwards)
            // SAFETY: a live object, whose count other threads may change if they hold it.
            let count = unsafe { abi::lean_rc_atomic(o).load(Ordering::Relaxed) };
            let looked_into = how == Read::Whole || !matches!(count, 1 | -1);
            // SAFETY: it has the header of a constructor's object with that field.
            let value = unsafe { abi::lean_ctor_get(o, i) };
            told(
                w.number,
                if looked_into { o } else { std::ptr::null_mut() },
                value,
            );
        }
    }
}

/// The second half of the header of `o`.
///
/// # Safety
/// `o` is a live object.
#[inline(always)]
pub(crate) unsafe fn header_at(o: Obj) -> u32 {
    // SAFETY: a live object's header is readable.
    let o = unsafe { &*o };
    constructor_header_rest(o.m_tag.into(), o.m_other.into(), o.m_cs_sz.into())
}

/// Field `i` of the object `o`, read by the interpreter: as [`Read::Whole`], or as [`Read::Opened`] where `opened` says
/// so; `moved`: for whom its value only moves ([`Reads::moved`]).
///
/// # Safety
/// `o` is a live constructor object with more than `i` object fields; if it isn't opened, all of them hold what's live.
#[inline(always)]
pub(crate) unsafe fn field(o: Obj, i: u32, opened: bool, moved: u64) -> Obj {
    // SAFETY: a live object (the caller's contract).
    unsafe {
        if let Some(headers) = HEADERS.get(i as usize)
            && headers[0].load(Ordering::Relaxed) != 0
        {
            let header = header_at(o);
            // (behind whom `watch` put what's known of it)
            if has(headers, header, Ordering::Acquire) {
                let i = if opened { i | OPENED } else { i };
                tell_those(o, i, |w| w.is_told(moved));
            }
        }
        abi::lean_ctor_get(o, i)
    }
}

/// Whether somebody is told of `o` where a function goes through all its fields ([`read_whole`]).
///
/// # Safety
/// `o` is a live constructor's object, all of whose fields hold what's live.
pub unsafe fn is_told_whole(o: Obj) -> bool {
    // SAFETY: the caller's word.
    let header = unsafe { header_at(o) };
    // (behind whom `watch` put what's known of it)
    has(&WHOLE, header, Ordering::Acquire)
        && (0..WATCHED.len() as u32).flat_map(watched).any(|w| {
            // SAFETY: the caller's word, for an object with that header.
            w.whole && w.header == header && unsafe { w.asked(Read::Whole).all(|h| h.is_in(o)) }
        })
}

/// A function goes through `o`, whatever it is: it has every field of it. Tells of those that are watched for that
/// ([`Watched::whole`]).
///
/// # Safety
/// As [`is_told_whole`]'s.
pub unsafe fn read_whole(o: Obj) {
    // SAFETY: the caller's word.
    unsafe {
        if is_told_whole(o) {
            (0..abi::lean_ctor_num_objs(o)).for_each(|i| tell_those(o, i, |w| w.whole));
        }
    }
}

/// What a read of an object's field is, by what the function does with the value and has done with the object.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Read {
    /// Only to let go of what's there.
    LetGo,
    /// Of an object that has all its parts.
    Whole,
    /// Of one that may have lost some.
    Opened,
}

/// The variables that `body` reads the field `w` into and whose values it only moves: it counts who holds one, gives it
/// to a join point, and puts it into the same field of an object with the same header, no more. (Any other use of one,
/// or of a parameter that it's given to, is a use of the value.)
fn moving(body: &FnBody, w: &Watched) -> FxSet<VarId> {
    let mut bodies = vec![body];
    let mut next = 0;
    while let Some(b) = bodies.get(next).copied() {
        bodies.extend(b.inner());
        next += 1;
    }
    let mut params = FxMap::default();
    let mut used = FxSet::default();
    for i in bodies.iter().flat_map(|b| &b.instrs) {
        match i {
            Instr::Inc { .. } | Instr::Dec { .. } => {}
            Instr::Jdecl(j, ps, _) => {
                if params.insert(*j, ps).is_some() {
                    return FxSet::default();
                }
            }
            Instr::Vdecl(_, _, Expr::Ctor(c, ys) | Expr::Reuse(_, c, _, ys)) => {
                let its_place = |k: u32| k == w.field && header_of(c) == w.header;
                let others = (0..).zip(ys).filter(|(k, _)| !its_place(*k));
                used.extend(others.filter_map(|(_, y)| y.var()));
                if let Instr::Vdecl(_, _, Expr::Reuse(cell, ..)) = i {
                    used.insert(*cell);
                }
            }
            i => i.uses(&mut |x| _ = used.insert(x)),
        }
    }
    let mut given = Vec::new();
    for b in &bodies {
        match &b.term {
            Terminal::Jmp(j, ys) => {
                let ps = params.get(j).map_or(&[][..], |ps| ps);
                given.extend(ps.iter().map(|p| p.x).zip(ys.iter().map(|y| y.var())));
            }
            end => end.uses(&mut |x| _ = used.insert(x)),
        }
    }
    while given.iter().fold(false, |more, (p, y)| match y {
        Some(y) if used.contains(p) => used.insert(*y) | more,
        _ => more,
    }) {}
    let read = |i: &Instr| match i {
        Instr::Vdecl(x, _, Expr::Proj(i, _)) if *i == w.field => Some(*x),
        _ => None,
    };
    let all = bodies.iter().flat_map(|b| &b.instrs).filter_map(read);
    all.filter(|x| !used.contains(x)).collect()
}

/// The reads of a function's ([`Read`]), by the variables that they give.
///
/// An object loses a part where the function lets go of a field's value, or gives it away, without having counted it: that may be done only to an
/// object that nothing else holds, so behind the question whether it's shared, or where a pass of slean's knew the answer. In that case what Lean's
/// compiler makes begins with a read to let go. Behind either, no other read of the object may ask about it.
#[derive(Default)]
pub(crate) struct Reads {
    /// The variables that something is done with, or asked of, but to let go of them.
    used: Vec<bool>,
    opened: FxSet<VarId>,
    /// Of each join point: what it's given, and the objects that may have lost a part at one of the jumps to it.
    params: FxMap<JoinPointId, Vec<VarId>>,
    at: FxMap<JoinPointId, FxSet<VarId>>,
    /// The join points gone through, and whether one of them has to be once more: a loop's, which its own body jumps to.
    done: FxSet<JoinPointId>,
    again: bool,
    /// For whom of [`but_moves`] a value only moves, a bit each ([`Watched::bit`]).
    moving: FxMap<VarId, u64>,
    /// The calls that give a place in the file which only goes on.
    pub places: FxMap<VarId, Vec<Name>>,
    /// The generators' numbers that are counted on from, and whether the code makes a generator anew.
    pub counts: crate::numbers::Counts,
}

impl Reads {
    pub fn of(body: &FnBody) -> Reads {
        let mut reads = Reads {
            places: crate::places::only_go_on(body),
            counts: crate::numbers::Counts::of(body),
            ..Reads::default()
        };
        for w in but_moves() {
            for x in moving(body, w) {
                *reads.moving.entry(x).or_default() |= w.bit();
            }
        }
        let mut given = Vec::new();
        let asks = reads.uses(body, &mut given);
        if !asks && given.iter().all(|x| reads.is_used(*x)) {
            return reads;
        }
        loop {
            reads.done.clear();
            reads.again = false;
            reads.go(body, FxSet::default());
            if !reads.again {
                return reads;
            }
        }
    }

    pub fn how(&self, x: VarId) -> Read {
        match self.is_used(x) {
            false => Read::LetGo,
            true if self.opened.contains(&x) => Read::Opened,
            true => Read::Whole,
        }
    }

    /// Whether `x` is read of an object that may have lost some of its parts.
    pub fn is_opened(&self, x: VarId) -> bool {
        self.opened.contains(&x)
    }

    /// For whom the value of `x` only moves ([`moving`]): 0 for nobody ([`Watched::is_told`]).
    pub(crate) fn moved(&self, x: VarId) -> u64 {
        self.moving.get(&x).copied().unwrap_or(0)
    }

    /// Whether somebody may look into the object when the field is read that `x` is bound to.
    pub fn looked_into(&self, x: VarId) -> bool {
        self.how(x) == Read::Whole
    }

    fn is_used(&self, x: VarId) -> bool {
        self.used.get(x as usize).is_some_and(|used| *used)
    }

    /// Notes what `b` uses, and in `given` the variables that a field's value is given to. Whether it asks if something else holds an object.
    fn uses(&mut self, b: &FnBody, given: &mut Vec<VarId>) -> bool {
        let mut note = |x: VarId| {
            let x = x as usize;
            if self.used.len() <= x {
                self.used.resize(x + 1, false);
            }
            self.used[x] = true;
        };
        let mut asks = false;
        for i in &b.instrs {
            match i {
                Instr::Dec { .. } => continue,
                Instr::Vdecl(x, _, Expr::Proj(..)) => given.push(*x),
                Instr::Vdecl(_, _, Expr::IsShared(_) | Expr::Reset(..)) => asks = true,
                _ => {}
            }
            i.uses(&mut note);
        }
        b.term.uses(&mut note);
        b.inner().fold(asks, |asks, b| self.uses(b, given) | asks)
    }

    /// Goes through `b`, where the objects `lost` may have lost a part.
    fn go(&mut self, b: &FnBody, mut lost: FxSet<VarId>) {
        for i in &b.instrs {
            let (x, e) = match i {
                Instr::Vdecl(x, _, e) => (x, e),
                Instr::Jdecl(j, params, _) => {
                    let params = params.iter().map(|p| p.x).collect();
                    self.params.insert(*j, params);
                    continue;
                }
                _ => continue,
            };
            let loses = match e {
                Expr::Proj(_, y) => {
                    if lost.contains(y) {
                        self.opened.insert(*x);
                    }
                    (!self.is_used(*x)).then_some(*y)
                }
                Expr::SProj(_, _, y) => {
                    if lost.contains(y) {
                        self.opened.insert(*x);
                    }
                    None
                }
                Expr::IsShared(y) | Expr::Reset(_, y) => Some(*y),
                _ => None,
            };
            // (in a loop another object may have had the name before)
            lost.remove(x);
            lost.extend(loses);
        }
        match &b.term {
            Terminal::Jmp(j, ys) => {
                let params = self.params.get(j).map_or(&[][..], |p| p);
                let given = params.iter().zip(ys);
                let given = given.filter(|(_, y)| y.var().is_some_and(|y| lost.contains(&y)));
                let given: Vec<VarId> = given.map(|(p, _)| *p).collect();
                params.iter().for_each(|p| _ = lost.remove(p));
                let known = self.at.entry(*j).or_default();
                let before = known.len();
                known.extend(lost.into_iter().chain(given));
                self.again |= known.len() > before && self.done.contains(j);
            }
            Terminal::Case { alts, .. } => {
                (alts.iter()).for_each(|a| self.go(a.body(), lost.clone()));
            }
            Terminal::Ret(_) | Terminal::Unreachable => {}
        }
        // (every jump to a join point that isn't in its own body is in what's behind its declaration)
        for i in b.instrs.iter().rev() {
            if let Instr::Jdecl(j, _, b) = i {
                self.done.insert(*j);
                let lost = self.at.get(j).cloned().unwrap_or_default();
                self.go(b, lost);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::code::FxSet;
    use crate::opt::own::{self, Sig};
    use crate::types::IrType::{Object, TObject, UInt8, UInt64};
    use crate::types::{Alt, Arg, CaseOf, Decl, DeclInfo, Param};

    fn read(x: VarId, i: u32, y: VarId) -> Instr {
        Instr::Vdecl(x, TObject, Expr::Proj(i, y))
    }

    fn count(x: VarId, up: bool) -> Instr {
        let (n, check, persistent) = (1, true, false);
        match up {
            true => Instr::Inc {
                x,
                n,
                check,
                persistent,
            },
            false => Instr::Dec {
                x,
                n,
                check,
                persistent,
            },
        }
    }

    fn body(instrs: Vec<Instr>, term: Terminal) -> FnBody {
        FnBody { instrs, term }
    }

    fn ret(x: VarId) -> Terminal {
        Terminal::Ret(Arg::Var(x))
    }

    fn param(x: VarId, borrow: bool) -> Param {
        let ty = TObject;
        Param { x, borrow, ty }
    }

    /// The bodies where `x_1` is shared, and where it isn't, behind the question.
    fn if_shared(x: VarId, y: VarId, shared: FnBody, alone: FnBody) -> FnBody {
        let bit = |cidx, b| {
            let info = CtorInfo {
                name: crate::name::Name::from_dotted("Bool"),
                cidx,
                size: 0,
                usize: 0,
                ssize: 0,
            };
            Alt::Ctor(info, b)
        };
        let end = Terminal::Case {
            tid: CaseOf::from(crate::name::Name::from_dotted("Bool")),
            x,
            x_ty: UInt8,
            alts: vec![bit(0, alone), bit(1, shared)],
        };
        body(vec![Instr::Vdecl(x, UInt8, Expr::IsShared(y))], end)
    }

    fn pair(x: VarId, a: VarId, b: VarId) -> Instr {
        let info = CtorInfo {
            name: crate::name::Name::from_dotted("Prod.mk"),
            cidx: 0,
            size: 2,
            usize: 0,
            ssize: 0,
        };
        Instr::Vdecl(x, Object, Expr::Ctor(info, vec![Arg::Var(a), Arg::Var(b)]))
    }

    /// spec 043 FR20: an object with one of the headers that are asked for never goes by, whichever these are. And of the structures that are watched in every process, as
    /// Lean's versions lay them out, each stays alone: an object of up to eight fields without scalars, which has another header, goes by, for else every loop that
    /// reads of one asks at each turn which it is.
    #[test]
    fn what_is_watched_stays_and_what_loops_read_goes_by() {
        let stays = |(by, least): (u32, u32), h: u32| h.wrapping_mul(by) >= least;
        let late = header(crate::abi::LeanMaxCtorTag, 3, 0);
        // (Lean's environment and the kernel's, and a module's data: up to 4.35.0, in 4.36.0, and from 4.37.0 on)
        for [env, kernel, module] in [[8, 6, 5], [13, 8, 5], [13, 8, 7]] {
            let [env, kernel, module] = [env, kernel, module].map(|objs| header(0, objs, 1));
            let constant = header(0, 3, 1);
            // (who watches the second field, one behind that, and both)
            for (all, first) in [
                (vec![constant, env, module, late], 2),
                (vec![kernel, module], 3),
                (vec![constant, env, kernel, module, late], 3),
            ] {
                for fields in first..=8 {
                    let its = all.iter().copied().filter(|h| fields_of(*h) >= fields);
                    let its: Vec<u32> = its.collect();
                    if its.len() < 2 {
                        // (compared as it is)
                        break;
                    }
                    let how = apart(&its, fields);
                    assert!(its.iter().all(|h| stays(how, *h)), "{its:x?} by {how:x?}");
                    for objs in fields..=8 {
                        let other = header(0, objs as u8, 0);
                        assert!(!stays(how, other), "{other:x} beside {its:x?} by {how:x?}");
                    }
                }
            }
        }
        let mut next = 1_u32;
        let mut random = || {
            next = next.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            next >> 8
        };
        for k in 0..2000 {
            let its: Vec<u32> = (0..1 + k % 12).map(|_| random() << 3).collect();
            let how = apart(&its, k % 16);
            assert!(its.iter().all(|h| stays(how, *h)), "{its:x?} by {how:x?}");
        }
    }

    /// The same: only what's read of one object, with nothing in between, is asked about at once.
    #[test]
    fn reads_of_one_object_right_behind_each_other_are_one_question() {
        let first = [read(2, 1, 1), read(3, 2, 1)];
        let reads = |rest: &[Instr]| of_one(&[&first[..], rest].concat(), 1);
        assert_eq!(reads(&[]), [(1, 2), (2, 3)]);
        assert_eq!(reads(&[read(4, 0, 1)]), [(1, 2), (2, 3), (0, 4)]);
        for between in [
            read(4, 0, 2),
            count(2, true),
            count(3, false),
            Instr::Del(9),
        ] {
            assert_eq!(reads(&[between, read(5, 0, 1)]), [(1, 2), (2, 3)]);
        }
        // (from the third one on it's another object's name)
        assert_eq!(
            reads(&[read(1, 0, 1), read(5, 3, 1)]),
            [(1, 2), (2, 3), (0, 1)]
        );
        assert_eq!(of_one(&first, 2), []);
    }

    /// What the check of ownership says of `reads` in the function `T.f` with these parameters.
    fn whole(params: Vec<Param>, body: &FnBody, reads: &Reads) -> Result<(), String> {
        let d = Decl::Fdecl {
            name: crate::name::Name::from_dotted("T.f"),
            params,
            ty: TObject,
            body: body.clone(),
            info: DeclInfo::default(),
        };
        let none = |_: &crate::name::Name| None::<std::rc::Rc<Sig>>;
        own::certify(&d, &Default::default(), &none).expect("counted right");
        own::whole(&d, &Default::default(), reads, &none)
    }

    /// Every read that isn't to let go as one of an object that has all its parts.
    fn taken_for_whole(b: &FnBody) -> Reads {
        let mut reads = Reads::of(b);
        reads.opened.clear();
        reads
    }

    /// spec 043 FR20: `x_1`, a pair that the function alone holds, loses its second part, which nobody looked at. Then its first one is read: to be let go
    /// of, too, as Lean's compiler has it; or to be used. Nobody may look into the pair then, and the check of ownership refuses that somebody does.
    #[test]
    fn nobody_looks_into_what_has_lost_a_part() {
        // `let x_4 := proj[1] x_1; dec x_4; let x_5 := proj[0] x_1; ..`: the pair is freed as its cell alone, `x_5` let go of or returned
        let alone = |last: &[Instr], end: Terminal| {
            let first = vec![read(4, 1, 1), count(4, false), read(5, 0, 1)];
            body([&first[..], last, &[Instr::Del(1)]].concat(), end)
        };
        let shared = || body(vec![], ret(1));
        let lets_go = if_shared(3, 1, shared(), alone(&[count(5, false)], ret(2)));
        let reads = Reads::of(&lets_go);
        assert_eq!([4, 5].map(|x| reads.how(x)), [Read::LetGo; 2]);
        let two = || vec![param(1, false), param(2, false)];
        // (the other way out leaves `x_2`: this test is about what is read)
        let of_one = |alone: FnBody| if_shared(3, 1, shared(), alone);
        let used = of_one(alone(&[], ret(5)));
        let reads = Reads::of(&used);
        assert_eq!([4, 5].map(|x| reads.how(x)), [Read::LetGo, Read::Opened]);
        let one = || vec![param(1, false)];
        assert_eq!(whole(one(), &used, &reads), Ok(()));
        let said = whole(one(), &used, &taken_for_whole(&used)).unwrap_err();
        assert_eq!(said, "x_1 may have lost its field 1");
        // before anything is let go of it's whole, also where the function knows that nothing else holds it
        let before = of_one(body(
            vec![read(5, 0, 1), read(4, 1, 1), count(4, false), Instr::Del(1)],
            ret(5),
        ));
        assert_eq!(whole(one(), &before, &taken_for_whole(&before)), Ok(()));
        let _ = two;
    }

    /// The same where nobody asks: a pair that the function has made itself, as when one function's code is put into another's.
    #[test]
    fn a_pair_that_the_function_made_loses_its_parts_too() {
        let b = body(
            vec![
                pair(3, 1, 2),
                read(4, 1, 3),
                count(4, false),
                read(5, 0, 3),
                Instr::Del(3),
            ],
            ret(5),
        );
        let reads = Reads::of(&b);
        assert_eq!([4, 5].map(|x| reads.how(x)), [Read::LetGo, Read::Opened]);
        let params = || vec![param(1, false), param(2, false)];
        assert_eq!(whole(params(), &b, &reads), Ok(()));
        let said = whole(params(), &b, &taken_for_whole(&b)).unwrap_err();
        assert_eq!(said, "x_3 may have lost its field 1");
    }

    /// spec 043 FR38: the same where a word is read of it that stands beside its parts, a name's hash: whoever asks which name that is looks through all of it.
    #[test]
    fn nobody_looks_into_it_where_its_word_is_read() {
        // `let x_4 := proj[1] x_3; dec x_4; let x_5 := sproj[2, 0] x_3; ..`, and with the word read first
        let word = || Instr::Vdecl(5, UInt64, Expr::SProj(2, 0, 3));
        let lets_go = |x, i| vec![read(x, i, 3), count(x, false)];
        let end = || vec![Instr::Del(3), Instr::Vdecl(7, Object, Expr::Box(UInt64, 5))];
        let of = |all: [Vec<Instr>; 5]| body(all.concat(), ret(7));
        let made = || {
            let mut with_a_word = pair(3, 1, 2);
            if let Instr::Vdecl(_, _, Expr::Ctor(i, _)) = &mut with_a_word {
                i.ssize = 8;
            }
            vec![with_a_word]
        };
        let after = of([made(), lets_go(4, 1), vec![word()], lets_go(6, 0), end()]);
        let before = of([made(), vec![word()], lets_go(4, 1), lets_go(6, 0), end()]);
        let params = || vec![param(1, false), param(2, false)];
        for (b, opened) in [(&after, true), (&before, false)] {
            let reads = Reads::of(b);
            assert_eq!(reads.is_opened(5), opened);
            assert_eq!(whole(params(), b, &reads), Ok(()));
        }
        let said = whole(params(), &after, &taken_for_whole(&after)).unwrap_err();
        assert_eq!(said, "x_3 may have lost its field 1");
    }

    /// Behind a jump: the pair itself, or what a join point is given of it; and in a loop, where what is lost at its end is lost at its beginning.
    #[test]
    fn what_is_lost_before_a_jump_is_lost_behind_it() {
        let jump = |j, x| Terminal::Jmp(j, vec![Arg::Var(x)]);
        let lose = |x: VarId, y: VarId| vec![read(x, 1, y), count(x, false)];
        // block_1 (x_7) := let x_8 := proj[0] x_7; let x_9 := proj[0] x_1; ..
        let block = |b| Instr::Jdecl(1, vec![param(7, false)], b);
        let behind = body(vec![read(8, 0, 7), read(9, 0, 1), count(8, true)], ret(9));
        for (given, expected) in [
            (1, [Read::Opened, Read::Opened]),
            (2, [Read::Whole, Read::Opened]),
        ] {
            let b = body(
                [vec![block(behind.clone())], lose(4, 1)].concat(),
                jump(1, given),
            );
            let reads = Reads::of(&b);
            assert_eq!([8, 9].map(|x| reads.how(x)), expected, "given x_{given}");
        }
        let nothing_lost = body(vec![block(behind.clone())], jump(1, 1));
        let reads = Reads::of(&nothing_lost);
        assert_eq!([8, 9].map(|x| reads.how(x)), [Read::Whole; 2]);
        // a loop: x_1 is whole at the first turn alone
        let turn = [vec![read(9, 0, 1), count(9, true)], lose(4, 1)].concat();
        let b = body(vec![block(body(turn, jump(1, 9)))], jump(1, 2));
        assert_eq!(Reads::of(&b).how(9), Read::Opened);
        // a loop whose object is a new one at each turn, as a program's state is that's taken apart and written anew
        let turn = [
            vec![read(8, 0, 7), count(8, true)],
            lose(4, 7),
            vec![pair(9, 8, 2)],
        ];
        let b = body(vec![block(body(turn.concat(), jump(1, 9)))], jump(1, 2));
        assert_eq!(Reads::of(&b).how(8), Read::Whole);
        // another object under the name of one that has lost a part
        let made = [lose(4, 1), vec![pair(1, 2, 2), read(5, 0, 1)]].concat();
        assert_eq!(Reads::of(&body(made, ret(5))).how(5), Read::Whole);
    }

    /// What is only counted down is let go of; what's counted up, given to a function, compared or put somewhere is used.
    #[test]
    fn a_read_to_let_go_is_told_from_the_others() {
        let f = || crate::name::Name::from_dotted("T.g");
        let uses: Vec<Vec<Instr>> = vec![
            vec![count(5, true)],
            vec![Instr::Vdecl(6, TObject, Expr::Fap(f(), vec![Arg::Var(5)]))],
            vec![Instr::Vdecl(6, UInt8, Expr::IsShared(5))],
            vec![Instr::Vdecl(6, TObject, Expr::Proj(0, 5))],
            vec![Instr::Set(2, 0, Arg::Var(5))],
        ];
        for u in uses {
            let b = body(
                [vec![read(5, 0, 1)], u.clone(), vec![count(5, false)]].concat(),
                ret(2),
            );
            assert_eq!(Reads::of(&b).how(5), Read::Whole, "{u:?}");
        }
        for u in [vec![], vec![count(5, false)]] {
            let b = body([vec![read(5, 0, 1)], u].concat(), ret(2));
            assert_eq!(Reads::of(&b).how(5), Read::LetGo);
        }
        let inner = body(vec![], ret(5));
        let b = body(
            vec![read(5, 0, 1), Instr::Jdecl(1, vec![], inner)],
            Terminal::Jmp(1, vec![]),
        );
        assert_eq!(Reads::of(&b).how(5), Read::Whole);
    }

    /// `ctor_0[S] ys`, of a structure with as many fields.
    fn made(x: VarId, name: &str, ys: &[VarId]) -> Instr {
        let info = CtorInfo {
            name: crate::name::Name::from_dotted(name),
            cidx: 0,
            size: ys.len() as u32,
            usize: 0,
            ssize: 0,
        };
        let ys = ys.iter().map(|y| Arg::Var(*y)).collect();
        Instr::Vdecl(x, Object, Expr::Ctor(info, ys))
    }

    /// spec 043 FR34: a value that a function reads from a field only moves where it goes to the same field of an
    /// object with the same header, straight or by a join point's parameter, however often; and not where anything else
    /// is done with it, or with the parameter.
    #[test]
    fn a_value_that_only_goes_along_moves() {
        let watched = Watched {
            field: 1,
            header: header(0, 3, 0),
            known_by: &[],
            number: 0,
            moves: false,
            whole: false,
        };
        // (`x_1` is the structure, `x_7` and `x_8` anything, `x_2` what's in the field)
        let same = |x, y| made(x, "S.mk", &[7, y, 8]);
        let reads = [read(2, 1, 1), count(2, true)];
        let straight = |more: &[Instr], end| body([&reads[..], more].concat(), end);
        let jump = |y| Terminal::Jmp(1, vec![Arg::Var(y), Arg::Var(7)]);
        let joined = |its: FnBody, end| {
            let j = Instr::Jdecl(1, vec![param(5, false), param(6, false)], its);
            body([&[j], &reads[..]].concat(), end)
        };
        let puts_back = || body(vec![same(4, 5)], ret(4));
        let twice = if_shared(3, 1, body(vec![], jump(2)), body(vec![], jump(8)));
        let loops = body(vec![same(4, 5), read(9, 1, 4)], jump(9));
        let call = |y| Instr::Vdecl(9, Object, Expr::Ap(7, vec![Arg::Var(y)]));
        for (what, b, moves) in [
            ("let go", straight(&[count(2, false)], ret(7)), vec![2]),
            ("put back", straight(&[same(3, 2)], ret(3)), vec![2]),
            (
                "two copies",
                straight(&[same(3, 2), same(4, 2)], ret(3)),
                vec![2],
            ),
            ("by a parameter", joined(puts_back(), jump(2)), vec![2]),
            (
                "or another value",
                joined(puts_back(), body(vec![], jump(2)).term),
                vec![2],
            ),
            ("round and round", joined(loops, jump(2)), vec![2, 9]),
            ("returned", straight(&[], ret(2)), vec![]),
            (
                "given to a function",
                straight(&[same(3, 2), call(2)], ret(3)),
                vec![],
            ),
            (
                "in another field",
                straight(&[made(3, "S.mk", &[2, 7, 8])], ret(3)),
                vec![],
            ),
            (
                "in two fields",
                straight(&[made(3, "S.mk", &[2, 2, 8])], ret(3)),
                vec![],
            ),
            (
                "in another structure",
                straight(&[made(3, "T.mk", &[7, 2])], ret(3)),
                vec![],
            ),
            (
                "asked",
                straight(
                    &[same(3, 2), Instr::Vdecl(4, UInt8, Expr::IsShared(2))],
                    ret(3),
                ),
                vec![],
            ),
            (
                "in place",
                straight(&[Instr::Set(1, 1, Arg::Var(2))], ret(1)),
                vec![],
            ),
            (
                "a parameter returned",
                joined(body(vec![same(4, 5)], ret(5)), jump(2)),
                vec![],
            ),
            (
                "another parameter",
                joined(
                    puts_back(),
                    Terminal::Jmp(1, vec![Arg::Var(7), Arg::Var(2)]),
                ),
                vec![2],
            ),
        ] {
            let mut its: Vec<VarId> = moving(&b, &watched).into_iter().collect();
            its.sort_unstable();
            assert_eq!(its, moves, "{what}: {b:?}");
        }
        // (one of two jumps gives the parameter something else)
        let b = joined(puts_back(), Terminal::Unreachable);
        let b = body(b.instrs, twice.term);
        assert_eq!(moving(&b, &watched), FxSet::from_iter([2]));
        // (a join point declared twice: nothing is said)
        let j = Instr::Jdecl(1, vec![param(5, false), param(6, false)], puts_back());
        let b = body([&[j.clone(), j], &reads[..]].concat(), jump(2));
        assert_eq!(moving(&b, &watched), FxSet::default());
    }
}
