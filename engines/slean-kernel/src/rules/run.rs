//! The run: a heap of objects, a stack of the functions' variables, and what waits for a value.
//!
//! An object stands for one closed term from when it's made. What it is can become known later ([`Kind::Was`]); the term is the same one.

use super::*;
use crate::limits::{nat_bytes, nat_max_size};

/// The words of the table of calls where it's largest. What the machine holds is copied once it's twice what was left at the last copy, and as much as this
/// besides: so all copies together write no more than three times what the run did, and what nobody needs any more goes.
pub(super) const CALLS: usize = WIDE * MOST_ROOM;

/// The most words that it may come to: where a function's variables begin, its instructions, and all that's numbered here are numbers of 32 bits. The
/// kernel answers from there on.
pub(super) const MOST: usize = 1 << 31;

pub(super) enum Waits {
    /// The function that goes on at this instruction, whose variables begin here, with the value in this variable.
    Call(u32, u32, Var),
    /// The same, at the instruction that asked for the value.
    Again(u32, u32),
    /// The object that this is the value of.
    Later(Word),
    /// The closed term of this number.
    Term(u32),
    /// Whoever calls this function with these again: the variables of the function whose variables begin here.
    Kept(u32, Xs, u32),
    /// More arguments, which lie on the stack from here on.
    More(u32),
}

/// What calls gave: [`WIDE`] words for each, the function with how many arguments it has, these, and last the result. Of those that share a
/// place, the last one is kept.
///
/// A call is kept only if each word that it was asked about stands for one term: not [`HOLE`].
pub(super) struct Calls {
    table: Vec<Word>,
    /// How many calls it has places for.
    room: usize,
    has: usize,
    /// The call that's looked for.
    key: Vec<Word>,
}

/// A call with more than ten arguments isn't kept.
const WIDE: usize = 12;

/// The places for calls: these at first, four times as many whenever half of them are taken, and so many at the most. (With a quarter of that three
/// projects' theorems take 0.2% more steps, with a 64th up to 17%, with 16 times as many none less.)
const FIRST_ROOM: usize = 1 << 6;
const MOST_ROOM: usize = 1 << 16;

impl Calls {
    pub(super) fn new() -> Calls {
        Calls {
            table: vec![NONE; WIDE * FIRST_ROOM],
            room: FIRST_ROOM,
            has: 0,
            key: Vec::new(),
        }
    }

    pub(super) fn bytes(&self) -> usize {
        size_of_val(&self.table[..])
    }

    /// Where the call `key` is, if it's kept.
    #[inline(always)]
    fn place_of(&self, key: &[Word]) -> usize {
        let hash = key.iter().fold(0u64, |h, x| {
            (h.rotate_left(5) ^ x).wrapping_mul(0x517c_c1b7_2722_0a95)
        });
        // (the room is a power of 2)
        ((hash >> 32) as usize & (self.room - 1)) * WIDE
    }

    /// What the call that was looked for last gave.
    #[inline(always)]
    fn get(&self) -> Option<Word> {
        let (at, n) = (self.place_of(&self.key), self.key.len());
        (self.table[at..at + n] == self.key[..]).then(|| self.table[at + WIDE - 1])
    }

    /// The call that was looked for last gave `is`.
    fn keep(&mut self, is: Word) {
        if self.has > self.room / 2 && self.room < MOST_ROOM {
            self.room *= 4;
            let old = std::mem::replace(&mut self.table, vec![NONE; WIDE * self.room]);
            self.has = 0;
            old.chunks_exact(WIDE)
                .filter(|c| c[0] != NONE)
                .for_each(|c| self.put(c));
        }
        let mut call = [NONE; WIDE];
        call[..self.key.len()].copy_from_slice(&self.key);
        call[WIDE - 1] = is;
        self.put(&call);
    }

    fn put(&mut self, call: &[Word]) {
        let n = 1 + args_in(call[0]);
        let at = self.place_of(&call[..n]);
        self.has += usize::from(self.table[at] == NONE);
        self.table[at..at + WIDE].copy_from_slice(call);
    }
}

/// The first word of a call of `f` with `n` arguments.
fn call_of(f: u32, n: usize) -> Word {
    (n as Word) << 32 | Word::from(f) << 1 | 1
}

fn args_in(first: Word) -> usize {
    (first >> 32) as usize
}

/// How what's called goes on.
enum Called {
    /// Its instructions run.
    Runs,
    /// This is its value.
    Is(Word),
    /// It's none that can be called here.
    No,
}

impl Machine {
    pub(super) fn get(&self, x: Var) -> Word {
        self.stack[self.base + x as usize]
    }

    fn set(&mut self, x: Var, is: Word) {
        self.stack[self.base + x as usize] = is;
    }

    fn arg(&self, xs: Xs, i: usize) -> Word {
        self.get(self.xs[xs.at as usize + i])
    }

    // ---- the heap ----

    pub(super) fn object(&self, x: Word) -> (Kind, u32, usize, usize) {
        let at = place(x);
        let (kind, what, n) = parts(self.heap[at]);
        (kind, what, at + 1, n)
    }

    fn new_object(&mut self, kind: Kind, what: u32, marks: Word, words: &[Word]) -> Word {
        let at = self.heap.len();
        self.heap.push(header(kind, what, words.len()) | marks);
        self.heap.extend(words);
        if words.is_empty() {
            self.heap.push(NONE);
        }
        (at as Word) << 1
    }

    fn make(&mut self, kind: Kind, what: u32, xs: Xs) -> Word {
        self.steps += (xs.n as usize / WORDS) as u64;
        let at = self.heap.len();
        self.heap.push(header(kind, what, xs.n as usize));
        for i in 0..xs.n as usize {
            self.heap.push(self.arg(xs, i));
        }
        if xs.n == 0 {
            self.heap.push(NONE);
        }
        (at as Word) << 1
    }

    fn is_closed(&mut self, x: Word) {
        if !is_small(x) {
            self.heap[place(x)] |= CLOSED;
        }
    }

    /// `x`, or what waited there, if that has its value.
    pub(super) fn value_of(&self, x: Word) -> Option<Word> {
        let mut x = x;
        while !is_small(x) {
            match self.object(x) {
                (Kind::Was, _, at, _) => x = self.heap[at],
                (Kind::Later | Kind::Term, ..) => return None,
                _ => break,
            }
        }
        Some(x)
    }

    /// The object `x`, which waited, has the value `is`.
    fn has_become(&mut self, x: Word, is: Word) {
        let at = place(x);
        let (_, _, n) = parts(self.heap[at]);
        let closed = self.heap[at] & CLOSED;
        self.heap[at] = header(Kind::Was, 0, n) | closed;
        self.heap[at + 1] = is;
        if closed != 0 {
            self.is_closed(is);
        }
    }

    /// The closed term `k`: its one object.
    fn closed_term(&mut self, k: u32) -> Word {
        if self.looked.len() <= k as usize {
            self.looked.resize(self.terms.len(), NONE);
        }
        if self.looked[k as usize] == NONE {
            self.looked[k as usize] = self.new_object(Kind::Term, k, CLOSED, &[]);
        }
        self.looked[k as usize]
    }

    /// The words that it holds, but for what calls gave.
    pub(super) fn words(&self) -> usize {
        const WAIT: usize = size_of::<Waits>().div_ceil(size_of::<Word>());
        let pairs = self.pairs.words();
        self.heap.len() + self.stack.len() + WAIT * self.waits.len() + self.program + pairs
    }

    /// Those of its program.
    fn program_words(&self) -> usize {
        let bytes = size_of_val(&self.code[..])
            + size_of_val(&self.xs[..])
            + size_of_val(&self.ways[..])
            + size_of_val(&self.functions[..])
            + size_of_val(&self.cons[..])
            + size_of_val(&self.terms[..])
            + size_of_val(&self.looked[..]);
        bytes / size_of::<Word>() + self.lists
    }

    /// Takes what somebody can still ask for to a new heap.
    #[cold]
    pub(super) fn copy(&mut self) {
        self.pairs = Default::default();
        let mut new: Vec<Word> = Vec::with_capacity(self.heap.len() / 2);
        new.extend([NONE; 2]);
        let old = &mut self.heap;
        let mut go = |x: &mut Word, new: &mut Vec<Word>| {
            while !is_small(*x) && *x != NONE {
                let at = place(*x);
                let (kind, _, n) = parts(old[at]);
                match kind {
                    Kind::Moved => {
                        *x = old[at + 1];
                        return;
                    }
                    Kind::Was => *x = old[at + 1],
                    _ => {
                        let to = (new.len() as Word) << 1;
                        new.extend_from_slice(&old[at..at + 1 + n.max(1)]);
                        old[at] = header(Kind::Moved, 0, n);
                        old[at + 1] = to;
                        *x = to;
                        return;
                    }
                }
            }
        };
        self.stack.iter_mut().for_each(|x| go(x, &mut new));
        self.looked.iter_mut().for_each(|x| go(x, &mut new));
        for w in &mut self.waits {
            if let Waits::Later(x) = w {
                go(x, &mut new);
            }
        }
        let mut at = 2;
        while at < new.len() {
            let (kind, _, n) = parts(new[at]);
            // (a number's limbs are no words)
            let words = if kind == Kind::Number { 0 } else { n };
            for i in at + 1..at + 1 + words {
                let mut x = new[i];
                go(&mut x, &mut new);
                new[i] = x;
            }
            at += 1 + n.max(1);
        }
        // (what a call gave stays if its arguments and its result do)
        let old = std::mem::replace(&mut self.heap, new);
        let moved = |mut x: Word| loop {
            if is_small(x) {
                return Some(x);
            }
            let at = place(x);
            match parts(old[at]).0 {
                Kind::Moved => return Some(old[at + 1]),
                Kind::Was => x = old[at + 1],
                _ => return None,
            }
        };
        let room = self.calls.table.len();
        let calls = std::mem::replace(&mut self.calls.table, vec![NONE; room]);
        self.calls.has = 0;
        for call in calls.chunks_exact(WIDE).filter(|c| c[0] != NONE) {
            let mut now = [NONE; WIDE];
            now[0] = call[0];
            let n = args_in(call[0]);
            let args = (1..=n).all(|i| {
                now[i] = moved(call[i]).filter(|x| *x != HOLE).unwrap_or(NONE);
                now[i] != NONE
            });
            if args && let Some(is) = moved(call[WIDE - 1]) {
                now[WIDE - 1] = is;
                self.calls.put(&now);
            }
        }
        // (a word that stays takes 5 to 14 ns and a place of the table 5 to 75, where a step takes 12 to 18: Dec 29, eleven files with 2 to 192 copies each)
        self.steps += ((self.heap.len() + self.stack.len()) / 2 + 2 * self.calls.room) as u64;
        self.full = 2 * self.words() + CALLS;
    }

    // ---- numbers ----

    /// The word for `n`; `None`: it's too long for an object, and the kernel has to answer.
    pub(super) fn number(&mut self, n: &Natural) -> Option<Word> {
        Some(match *n.limbs() {
            [] => small(0),
            [n] if n < CON => small(n),
            ref limbs if limbs.len() < MOST_WORDS => {
                let limbs = limbs.to_vec();
                self.steps += limbs.len() as u64;
                self.new_object(Kind::Number, 0, CLOSED, &limbs)
            }
            _ => return None,
        })
    }

    fn natural(&self, x: Word) -> Option<Natural> {
        if is_small(x) {
            return number_in(x).map(Natural::from);
        }
        let (kind, _, at, n) = self.object(x);
        (kind == Kind::Number).then(|| Natural::from_limbs(self.heap[at..at + n].to_vec()))
    }

    /// `None`: the kernel has to answer.
    pub(super) fn op(&mut self, op: NatOp, a: Word, b: Word) -> Option<Word> {
        let bit = |is: bool| Some(self.bools[usize::from(is)]);
        if let (Some(x), Some(y)) = (number_in(a), number_in(b)) {
            let n = match op {
                NatOp::Add => Some(x + y),
                NatOp::Sub => Some(x.saturating_sub(y)),
                NatOp::Mul => x.checked_mul(y),
                NatOp::Div => Some(x.checked_div(y).unwrap_or(0)),
                NatOp::Mod => Some(x.checked_rem(y).unwrap_or(x)),
                NatOp::Beq => return bit(x == y),
                NatOp::Ble => return bit(x <= y),
                NatOp::Land => Some(x & y),
                NatOp::Lor => Some(x | y),
                NatOp::Xor => Some(x ^ y),
                NatOp::Shr => Some(if y < 64 { x >> y } else { 0 }),
                NatOp::Pow | NatOp::Gcd | NatOp::Shl => None,
            };
            if let Some(n) = n.filter(|n| *n < CON) {
                return Some(small(n));
            }
        }
        let (x, y) = (self.natural(a)?, self.natural(b)?);
        // (what's too long the kernel refuses, with its own words)
        let few = |bytes: usize| (bytes <= nat_max_size()).then_some(());
        let n = match op {
            NatOp::Add => &x + &y,
            NatOp::Sub => &x - &y,
            NatOp::Mul => {
                few(nat_bytes(&x) + nat_bytes(&y))?;
                &x * &y
            }
            NatOp::Div => &x / &y,
            NatOp::Mod => &x % &y,
            NatOp::Gcd => x.gcd(&y),
            NatOp::Beq | NatOp::Ble => {
                // (it makes no number, and has as much to read each time)
                self.steps += ((x.limbs().len() + y.limbs().len()) / WORDS) as u64;
                return bit(if op == NatOp::Beq { x == y } else { x <= y });
            }
            NatOp::Land => &x & &y,
            NatOp::Lor => &x | &y,
            NatOp::Xor => &x ^ &y,
            NatOp::Shl => {
                let k = y.to_u32()? as usize;
                few(nat_bytes(&x) + k / 8 + 1)?;
                &x << k
            }
            NatOp::Shr => match y.to_usize() {
                Some(n) => &x >> n,
                None => Natural::ZERO,
            },
            NatOp::Pow => {
                let k = y.to_u32()? as usize;
                few(nat_bytes(&x).checked_mul(k)?)?;
                x.pow(k)
            }
        };
        few(nat_bytes(&n))?;
        self.steps += Self::work(op, [&x, &y, &n].map(|n| n.limbs().len() as u64));
        self.number(&n)
    }

    /// The steps that take about as long as an operation on numbers of so many limbs and its result.
    fn work(op: NatOp, [x, y, n]: [u64; 3]) -> u64 {
        // (a long product of parts by parts, a short one limb by limb)
        let product = |a: u64, b: u64| a.min(b).min(64) * a.max(b) / 16;
        let more = match op {
            NatOp::Mul => product(x, y),
            NatOp::Div | NatOp::Mod => product(y, x),
            NatOp::Pow => product(n, n),
            NatOp::Gcd => x * y / 64,
            _ => 0,
        };
        (x + y + n) / 4 + more
    }

    // ---- calls ----

    /// Looks whether the call of `f` with these was made before: its words, each as it is by now, go to the table's key. Says `false` where nobody
    /// can have made it: one of them stands for no one term, or isn't closed, or is an object that nobody was asked about yet (and is marked now).
    #[inline(always)]
    fn asks(&mut self, f: u32, n: usize, word: impl Fn(&Self, usize) -> Word) -> bool {
        if n + 2 > WIDE {
            return false;
        }
        self.calls.key.clear();
        self.calls.key.push(call_of(f, n));
        let mut before = true;
        for i in 0..n {
            let mut x = word(self, i);
            while !is_small(x) {
                let at = place(x);
                let head = self.heap[at];
                if head & CLOSED == 0 {
                    return false;
                }
                if parts(head).0 != Kind::Was {
                    before &= head & SEEN != 0;
                    self.heap[at] |= SEEN;
                    break;
                }
                x = self.heap[at + 1];
            }
            if x == HOLE {
                return false;
            }
            self.calls.key.push(x);
        }
        before
    }

    /// Whether each of these is closed, and one at least is an object: then what a call gives for them is worth keeping. (Whoever counts would
    /// keep a call for each number.)
    fn are_closed(&self, xs: Xs) -> bool {
        let mut objects = false;
        for i in 0..xs.n as usize {
            let x = self.arg(xs, i);
            if !is_small(x) {
                if self.heap[place(x)] & CLOSED == 0 {
                    return false;
                }
                objects = true;
            }
        }
        objects
    }

    fn push(&mut self, xs: Xs) {
        self.steps += (xs.n as usize / WORDS) as u64;
        for i in 0..xs.n as usize {
            self.stack.push(self.arg(xs, i));
        }
    }

    /// The arguments of `f` are the last on the stack: its instructions are next.
    pub(super) fn enter<'a, W: World<'a>>(&mut self, w: &mut W, f: u32) {
        if self.words() > self.full {
            self.copy();
        }
        if self.functions[f as usize].at.is_none() {
            self.make_function(w, f);
            self.program = self.program_words();
        }
        let f = &self.functions[f as usize];
        self.steps += (f.vars as usize / WORDS) as u64;
        self.base = self.stack.len() - f.params as usize;
        self.pc = f.at.expect("it's made") as usize;
        self.stack.resize(self.base + f.vars as usize, HOLE);
    }

    /// `f` gets the arguments on the stack from `from` on.
    fn apply<'a, W: World<'a>>(&mut self, w: &mut W, f: Word, from: usize) -> Called {
        if is_small(f) {
            return Called::No;
        }
        let (kind, g, its, has) = self.object(f);
        if kind != Kind::Closure {
            return Called::No;
        }
        let params = self.functions[g as usize].params as usize;
        let given = self.stack.len() - from;
        self.steps += ((has + given) / WORDS) as u64;
        if has + given < params {
            let new = self.heap.len();
            self.heap.push(header(Kind::Closure, g, has + given));
            self.heap.extend_from_within(its..its + has);
            self.heap.extend(self.stack.drain(from..));
            return Called::Is((new as Word) << 1);
        }
        let takes = params - has;
        let more = given - takes;
        if more > 0 {
            self.stack[from..].rotate_left(takes);
            self.waits.push(Waits::More(from as u32));
        }
        let args = from + more;
        self.stack.extend_from_slice(&self.heap[its..its + has]);
        self.stack[args..].rotate_right(has);
        self.enter(w, g);
        Called::Runs
    }

    /// The value of `x`, which waits, if it's there at once; else what computes it is next. The kernel has to answer where that has begun already:
    /// whoever needs its own value for that has none.
    pub(super) fn force<'a, W: World<'a>>(&mut self, w: &mut W, x: Word) -> Option<Word> {
        let (kind, what, at, n) = self.object(x);
        if self.heap[place(x)] & BEGUN != 0 {
            // (the program begins with [`Ins::Leave`])
            self.pc = 0;
            return None;
        }
        if kind == Kind::Term {
            return match self.see(w, what) {
                Ok(is) => {
                    self.has_become(x, is);
                    self.looked[what as usize] = is;
                    Some(is)
                }
                Err(f) => {
                    self.heap[place(x)] |= BEGUN;
                    self.waits.push(Waits::Later(x));
                    self.waits.push(Waits::Term(what));
                    self.enter(w, f);
                    None
                }
            };
        }
        self.heap[place(x)] |= BEGUN;
        self.waits.push(Waits::Later(x));
        self.stack.extend_from_slice(&self.heap[at..at + n]);
        self.enter(w, what);
        None
    }

    /// The value of the closed term `k`, or the function that gives it.
    fn see<'a, W: World<'a>>(&mut self, w: &mut W, k: u32) -> Result<Word, u32> {
        match self.look(w, k) {
            Look::Unknown => unreachable!("looked at"),
            Look::Is(f) => Err(f),
            Look::Number(n) => Ok(self.number(&n).expect("few enough limbs")),
            Look::Closure(f) => Ok(self.new_object(Kind::Closure, f, CLOSED, &[])),
            Look::Con(c, its) => {
                let its = its.iter().map(|x| {
                    if is_small(*x) {
                        *x
                    } else {
                        self.closed_term((x >> 1) as u32)
                    }
                });
                let its: Vec<Word> = its.collect();
                Ok(self.new_object(Kind::Con, c, CLOSED, &its))
            }
        }
    }

    /// The value of a text's literal, whose constructor is `x`: an object of its own, so that nothing has it for its value but what comes to this
    /// literal. The kernel takes a literal apart into the same terms each time. So of all that has it the fields are the same terms ([`Ins::Twin`]).
    /// It's the constructor that it was: a `String` of one's own can have several.
    ///
    /// `None`: the kernel has to answer. It takes a literal apart once, and goes on where that comes to a constructor. Here `x` is another literal's
    /// value, or it may be one: a constructor without fields doesn't show where it came from.
    fn text_of(&mut self, x: Word) -> Option<Word> {
        if is_small(x) || self.is_a_text(x) {
            return None;
        }
        let (Kind::Con, c, at, n) = self.object(x) else {
            return None;
        };
        let c = self.number_of(Con {
            of_a_text: true,
            ..self.cons[c as usize]
        });
        let fields = self.heap[at..at + n].to_vec();
        Some(self.new_object(Kind::Con, c, CLOSED, &fields))
    }

    /// Whether `x` is the value of a text's literal, and one that [`Machine::text_of`] made.
    fn is_a_text(&self, x: Word) -> bool {
        !is_small(x)
            && matches!(self.object(x), (Kind::Con, c, ..) if self.cons[c as usize].of_a_text)
    }

    /// Goes on until so many steps are taken in all; `None`: it isn't done by then.
    pub fn go<'a, W: World<'a>>(&mut self, w: &mut W, steps: u64) -> Option<Ended> {
        while self.steps < steps {
            if self.full > self.most {
                return Some(Ended::Left);
            }
            self.steps += 1;
            let ins = self.code[self.pc];
            self.pc += 1;
            macro_rules! now {
                ($x:expr) => {{
                    let x = self.get($x);
                    match self.value_of(x) {
                        Some(x) => x,
                        None => {
                            self.waits
                                .push(Waits::Again(self.pc as u32 - 1, self.base as u32));
                            let Some(x) = self.force(w, x) else {
                                continue;
                            };
                            self.waits.pop();
                            x
                        }
                    }
                }};
            }
            // what the function gives, if this is its end
            let mut gives = match ins {
                Ins::Word(x, is) => {
                    self.set(x, is);
                    continue;
                }
                Ins::Closed(x, k) => {
                    let is = self.closed_term(k);
                    self.set(x, is);
                    continue;
                }
                Ins::Con(x, c, xs) => {
                    let is = self.make(Kind::Con, c, xs);
                    self.set(x, is);
                    continue;
                }
                Ins::Closure(x, f, xs) => {
                    let is = self.make(Kind::Closure, f, xs);
                    if self.are_closed(xs) {
                        self.is_closed(is);
                    }
                    self.set(x, is);
                    continue;
                }
                Ins::Later(x, f, xs) => {
                    let asked = self.asks(f, xs.n as usize, |m, i| m.arg(xs, i));
                    let is = match asked.then(|| self.calls.get()).flatten() {
                        Some(is) => is,
                        None => {
                            let is = self.make(Kind::Later, f, xs);
                            if asked || self.are_closed(xs) {
                                self.is_closed(is);
                            }
                            if asked {
                                self.calls.keep(is);
                            }
                            is
                        }
                    };
                    self.set(x, is);
                    continue;
                }
                Ins::Call(x, f, xs) => {
                    let asked = self.asks(f, xs.n as usize, |m, i| m.arg(xs, i));
                    if let Some(is) = asked.then(|| self.calls.get()).flatten() {
                        self.set(x, is);
                        continue;
                    }
                    self.waits
                        .push(Waits::Call(self.pc as u32, self.base as u32, x));
                    if asked {
                        self.waits.push(Waits::Kept(f, xs, self.base as u32));
                    }
                    self.push(xs);
                    self.enter(w, f);
                    continue;
                }
                Ins::Apply(x, f, xs) => {
                    let f = now!(f);
                    self.waits
                        .push(Waits::Call(self.pc as u32, self.base as u32, x));
                    let from = self.stack.len();
                    self.push(xs);
                    match self.apply(w, f, from) {
                        Called::Runs => continue,
                        Called::Is(is) => is,
                        Called::No => return Some(Ended::Left),
                    }
                }
                Ins::Op(x, op, y, z) => {
                    let a = now!(y);
                    let b = now!(z);
                    let Some(is) = self.op(op, a, b) else {
                        return Some(Ended::Left);
                    };
                    self.set(x, is);
                    continue;
                }
                Ins::Proj(x, y, i, of) => {
                    let y = now!(y);
                    let is = match is_small(y) {
                        true => None,
                        false => match self.object(y) {
                            (Kind::Con, k, at, n)
                                if (i as usize) < n && self.cons[k as usize].induct == of =>
                            {
                                Some(self.heap[at + i as usize])
                            }
                            _ => None,
                        },
                    };
                    let Some(is) = is else {
                        return Some(Ended::Left);
                    };
                    self.set(x, is);
                    continue;
                }
                Ins::Twin(x, y, other) => {
                    let a = now!(x);
                    let b = now!(y);
                    if a != b || !self.is_a_text(a) {
                        self.pc = other as usize;
                    }
                    continue;
                }
                Ins::Same(x, y) => {
                    if self.same(w, x, y) == Some(false) {
                        return Some(Ended::Left);
                    }
                    continue;
                }
                Ins::Nat(x, at_zero, before) => {
                    let x = now!(x);
                    match number_in(x) {
                        Some(0) => self.pc = at_zero as usize,
                        Some(n) => self.set(before, small(n - 1)),
                        None => {
                            let Some(n) = self.natural(x) else {
                                return Some(Ended::Left);
                            };
                            let Some(n) = self.number(&(&n - &Natural::ONE)) else {
                                return Some(Ended::Left);
                            };
                            self.set(before, n);
                        }
                    }
                    continue;
                }
                Ins::Case(x, ways, fields) => {
                    let x = now!(x);
                    let (k, its) = match is_small(x) {
                        true if (CON..IDLE).contains(&(x >> 1)) => ((x >> 1) as u32, 0..0),
                        true => return Some(Ended::Left),
                        false => match self.object(x) {
                            (Kind::Con, k, at, n) => (k, at..at + n),
                            _ => return Some(Ended::Left),
                        },
                    };
                    let k = &self.cons[k as usize];
                    if k.index >= ways.n {
                        return Some(Ended::Left);
                    }
                    let way = self.ways[(ways.at + k.index) as usize];
                    if way.of != k.name || way.fields as usize != its.len() {
                        return Some(Ended::Left);
                    }
                    let first = self.base + fields as usize;
                    self.steps += (its.len() / WORDS) as u64;
                    self.stack[first..first + its.len()].copy_from_slice(&self.heap[its]);
                    self.pc = way.to as usize;
                    continue;
                }
                Ins::Leave => return Some(Ended::Left),
                Ins::Ret(x) => {
                    let x = self.get(x);
                    self.stack.truncate(self.base);
                    match self.value_of(x) {
                        Some(x) => x,
                        None => match self.force(w, x) {
                            Some(x) => x,
                            None => continue,
                        },
                    }
                }
                Ins::Goes(f, xs) => {
                    let from = self.stack.len();
                    self.push(xs);
                    self.stack.drain(self.base..from);
                    self.enter(w, f);
                    continue;
                }
                Ins::Gives(f, xs) => {
                    let f = now!(f);
                    let from = self.stack.len();
                    self.push(xs);
                    self.stack.drain(self.base..from);
                    match self.apply(w, f, self.base) {
                        Called::Runs => continue,
                        Called::Is(is) => is,
                        Called::No => return Some(Ended::Left),
                    }
                }
            };
            // whoever waits for it gets it
            loop {
                match self.waits.pop() {
                    None => {
                        return Some(match self.bools {
                            [_, yes] if gives == yes && yes != HOLE => Ended::True,
                            [no, _] if gives == no && no != HOLE => Ended::False,
                            _ => Ended::Left,
                        });
                    }
                    Some(Waits::Later(x)) => {
                        let (kind, f, at, n) = self.object(x);
                        if kind == Kind::Later
                            && self.heap[place(x)] & CLOSED != 0
                            && self.asks(f, n, |m, i| m.heap[at + i])
                        {
                            self.is_closed(gives);
                            self.calls.keep(gives);
                        }
                        self.has_become(x, gives);
                    }
                    Some(Waits::Kept(f, xs, base)) => {
                        let at = |m: &Self, i: usize| {
                            m.stack[base as usize + m.xs[xs.at as usize + i] as usize]
                        };
                        if self.asks(f, xs.n as usize, at) {
                            self.is_closed(gives);
                            self.calls.keep(gives);
                        }
                    }
                    Some(Waits::Term(k)) => {
                        let e = self.terms[k as usize].0;
                        if let slean_term::Shape::Str(_) = w.st().expr(e).shape() {
                            gives = match self.text_of(gives) {
                                Some(is) => is,
                                None => return Some(Ended::Left),
                            };
                        }
                        self.looked[k as usize] = gives;
                        self.is_closed(gives);
                    }
                    Some(Waits::Call(at, base, x)) => {
                        (self.pc, self.base) = (at as usize, base as usize);
                        self.set(x, gives);
                        break;
                    }
                    Some(Waits::Again(at, base)) => {
                        (self.pc, self.base) = (at as usize, base as usize);
                        break;
                    }
                    Some(Waits::More(from)) => match self.apply(w, gives, from as usize) {
                        Called::Runs => break,
                        Called::Is(is) => gives = is,
                        Called::No => return Some(Ended::Left),
                    },
                }
            }
        }
        None
    }
}
