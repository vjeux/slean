//! Rows where they lie in an unpacked piece ([`super::layout`]).
//!
//! A piece is gone through once, when somebody has unpacked it: that it's whole, and what a row of it needs that isn't in the row. That's what is worked out
//! of it: words of 4 or 8 bytes, which stay beside the piece. One that this has let pass has every byte that a row of it asks for; whether the numbers in a row
//! are right is checked where it's read.
//!
//! Of expressions and values it's the far numbers, and what has to be known to read on at every [`EVERY`]th row: they're many, and most of them nobody asks for.
//! All other tables are worked out as a whole.

use super::layout::{class, expr, far, name, number, unfolded, value, value::ShapeRow};
use crate::format::Ref;
use slean_term::{
    BinderInfo, ExprId, ExprView, FVarId, LevelId, LevelsId, MDataId, NameId, NameNumber, NameView,
    NatId, NatValue, RowCheck, StrId,
};

/// How many rows are gone through at most to find one's numbers.
const EVERY: usize = 8;
/// How many bytes there are behind a piece's own, whatever they say: so a number is read with the word that it begins.
pub(super) const SPARE: usize = 16;

/// The `i`-th word of 4 bytes in `b`.
#[inline(always)]
pub(super) fn u32_at(b: &[u8], i: usize) -> u32 {
    u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().expect("4 bytes"))
}

/// The `i`-th word of 8 bytes in `b`.
#[inline(always)]
pub(super) fn u64_at(b: &[u8], i: usize) -> u64 {
    word_at(b, 8 * i)
}

/// The word of 8 bytes that begins at byte `at` of `b`.
#[inline(always)]
fn word_at(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().expect("8 bytes"))
}

fn set32(to: &mut [u8], i: usize, v: u32) {
    to[4 * i..4 * i + 4].copy_from_slice(&v.to_le_bytes());
}

fn set64(to: &mut [u8], i: usize, v: u64) {
    to[8 * i..8 * i + 8].copy_from_slice(&v.to_le_bytes());
}

/// The numbers of a piece one after the other ([`super::layout::put_number`]). Where the piece ends is asked once, behind the last of them: whoever reads on past it
/// reads what's behind the piece.
#[derive(Clone, Copy)]
struct Read<'a> {
    b: &'a [u8],
    at: usize,
}

impl<'a> Read<'a> {
    /// The piece of which `b` are the bytes, with those behind it.
    fn new(b: &'a [u8]) -> Read<'a> {
        Read { b, at: 0 }
    }

    /// The next number. `None` where it's past 64 bits, or long past the end.
    #[inline(always)]
    fn number(&mut self) -> Option<u64> {
        // (nearly all have a byte or two or three, in no order that anybody could foresee: so all of them are read alike)
        let word = u64::from_le_bytes(self.b.get(self.at..self.at + 8)?.try_into().ok()?);
        let last = !word & 0x8080_8080_8080_8080;
        if last == 0 {
            return number(self.b, &mut self.at);
        }
        let bits = last.trailing_zeros();
        self.at += (bits as usize + 1) / 8;
        let v = word & (u64::MAX >> (63 - bits));
        let v = v & 0x007F_007F_007F_007F | v >> 1 & 0x3F80_3F80_3F80_3F80;
        let v = v & 0x0000_3FFF_0000_3FFF | v >> 2 & 0x0FFF_C000_0FFF_C000;
        Some(v & 0x0FFF_FFFF | v >> 4 & 0x00FF_FFFF_F000_0000)
    }

    /// The next number, which is how many of something the piece has: no more than it has bytes.
    fn count(&mut self) -> Option<usize> {
        let n = usize::try_from(self.number()?).ok()?;
        (n <= self.b.len()).then_some(n)
    }

    /// The next `n` numbers as far ones ([`super::layout::far`]), of no more than 32 bits each: words of 4 bytes, in `to`.
    ///
    /// (Four at a time: how long each is stands before all of them, so where it begins needs no look at the ones before it, and the processor nothing to foresee.)
    #[inline(always)]
    fn far32(&mut self, n: usize, to: &mut [u8]) -> Option<()> {
        let says = self.bytes(n.div_ceil(4))?;
        let mut at = self.at;
        // (one less than the first: each says how much it's above the one before, less one)
        let mut last = u64::MAX;
        let mut all = 0u64;
        for (words, &says) in to[..4 * n].chunks_mut(16).zip(says) {
            // (four of them have no more than 16 bytes: those behind the piece are there, too)
            let its: &[u8; 16] = self.b.get(at..at + 16).and_then(|b| b.try_into().ok())?;
            let mut from = 0;
            for (i, word) in words.chunks_exact_mut(4).enumerate() {
                let how = usize::from(says >> (2 * i) & 3);
                let more =
                    u32::from_le_bytes([its[from], its[from + 1], its[from + 2], its[from + 3]]);
                let more = more & (u32::MAX >> (24 - 8 * how));
                from += how + 1;
                last = last.wrapping_add(u64::from(more) + 1);
                all |= last;
                word.copy_from_slice(&(last as u32).to_le_bytes());
            }
            at += from;
        }
        self.at = at;
        // (they only go up: one that has more than 32 bits shows it, and none comes round)
        (all >> 32 == 0).then_some(())
    }

    /// The next `n` numbers as far ones, of 64 bits: words of 8 bytes, in `to`.
    fn far64(&mut self, n: usize, to: &mut [u8]) -> Option<()> {
        let says = self.bytes(n.div_ceil(4))?;
        let mut last = u64::MAX;
        for (i, word) in to[..8 * n].chunks_exact_mut(8).enumerate() {
            let long = far::LONG[usize::from(says[i / 4] >> (2 * (i % 4)) & 3)];
            let more = word_at(self.b.get(self.at..)?.get(..8)?, 0)
                & (u64::MAX >> (64 - 8 * u32::from(long)));
            self.at += usize::from(long);
            let next = last.wrapping_add(more).wrapping_add(1);
            // (past 64 bits it would come round)
            if i > 0 && next <= last {
                return None;
            }
            last = next;
            word.copy_from_slice(&next.to_le_bytes());
        }
        Some(())
    }

    /// The next `n` bytes, which are the piece's own.
    fn bytes(&mut self, n: usize) -> Option<&'a [u8]> {
        let own = &self.b[..self.b.len().checked_sub(SPARE)?];
        let its = own.get(self.at..self.at.checked_add(n)?)?;
        self.at += n;
        Some(its)
    }

    /// Whether the piece ends here.
    fn is_done(&self) -> bool {
        self.at + SPARE == self.b.len()
    }
}

/// The next numbers of a row, as many as have no more than 8 bytes together: they're in one word, and the far ones among the words `far`, `EACH` bytes each.
struct Numbers<'a, const EACH: usize> {
    word: u64,
    /// How many bytes a far number's place has.
    width: usize,
    far: &'a [u8],
}

/// Of a word's bytes the first ones, by how many.
const LOWEST: [u64; 4] = [0, 0xFF, 0xFFFF, 0xFF_FFFF];

impl<const EACH: usize> Numbers<'_, EACH> {
    #[inline(always)]
    fn bytes(&mut self, n: usize) -> u64 {
        let v = self.word & LOWEST[n & 3];
        self.word >>= 8 * n;
        v
    }

    /// The far number whose place is next. `None` where they aren't so many.
    #[inline(always)]
    fn far(&mut self) -> Option<u64> {
        let k = self.bytes(self.width) as usize;
        let word = self.far.get(EACH * k..EACH * k + EACH)?;
        Some(match EACH {
            4 => u64::from(u32_at(word, 0)),
            _ => u64_at(word, 0),
        })
    }

    /// The next number, said as `how` ([`class`]).
    #[inline(always)]
    fn next(&mut self, how: u8) -> Option<u64> {
        match how {
            class::FAR => self.far(),
            // (so many bytes as its number)
            how => Some(self.bytes(how.into())),
        }
    }
}

impl Numbers<'_, 4> {
    /// The next number, a part of the row `id`: where it's a near one, how many rows it's before that, less one. (One that's before the first row comes out behind `id`: whoever asks
    /// compares them. And there's a word before the far ones: so either is found without a branch, which nobody could foresee.)
    #[inline(always)]
    fn before(&mut self, how: u8, id: u32) -> Option<u32> {
        let is_far = how == class::FAR;
        let v = self.bytes([0, 1, 2, self.width][usize::from(how & 3)]) as u32;
        let k = if is_far { v as usize + 1 } else { 0 };
        let word = self.far.get(4 * k..4 * k + 4)?;
        let far = u32_at(word, 0);
        Some(if is_far { far } else { id.wrapping_sub(v + 1) })
    }

    #[inline(always)]
    fn far32(&mut self) -> Option<u32> {
        let k = self.bytes(self.width) as usize + 1;
        self.far.get(4 * k..4 * k + 4).map(|word| u32_at(word, 0))
    }

    /// The next number, said as `how`.
    #[inline(always)]
    fn next32(&mut self, how: u8) -> Option<u32> {
        match how {
            class::FAR => self.far32(),
            how => Some(self.bytes(how.into()) as u32),
        }
    }
}

// ----- Expressions -----

/// How many bytes an expression's numbers have, by its control byte, where a far number's place has `width`.
const fn expr_lengths(width: u8) -> [u8; 256] {
    let mut all = [0; 256];
    let each = [0, 1, 2, width];
    let mut c = 0;
    while c < 256 {
        let more = match c as u8 >> 4 {
            expr::LAM..expr::LET | expr::PROJ => width,
            expr::LET | expr::HAVE => 2 * width,
            expr::OTHER => 1,
            _ => 0,
        };
        all[c] = each[c >> 2 & 3] + each[c & 3] + more;
        c += 1;
    }
    all
}

static EXPR_LENGTHS: [[u8; 256]; 3] = [expr_lengths(1), expr_lengths(2), expr_lengths(3)];

/// A piece of expressions. Worked out are four words of 4 bytes, where its control bytes and its numbers begin, how many bytes a far number's place has, and the word
/// from which on the far numbers are; how many bytes of numbers each row has before its own, in 2 bytes; and the far numbers.
#[derive(Clone, Copy)]
pub(super) struct Exprs<'a> {
    pub b: &'a [u8],
    pub worked: &'a [u8],
}

const EXPR_HEAD: usize = 4;

impl Exprs<'_> {
    fn far_at(rows: usize) -> usize {
        EXPR_HEAD + rows.div_ceil(2)
    }

    /// The most bytes that [`Exprs::work`] writes.
    pub fn size(b: &[u8], rows: usize) -> Option<usize> {
        Some(4 * (Self::far_at(rows) + 1 + Read::new(b).count()?))
    }

    /// Goes through the piece `b` of `rows` rows. How many bytes it wrote to `to`; `None`: there's no such piece.
    pub fn work(b: &[u8], rows: usize, to: &mut [u8]) -> Option<usize> {
        let mut its = Read::new(b);
        let n = its.count()?;
        let far_at = Self::far_at(rows);
        let (places, far) = to.split_at_mut(4 * far_at);
        its.far32(n, &mut far[4..])?;
        let width = far::width(n);
        let words = [its.at, its.at + rows, width, far_at];
        (0..)
            .zip(words)
            .for_each(|(k, v)| set32(places, k, v as u32));
        let lengths = &EXPR_LENGTHS[width - 1];
        let mut before = 0;
        let places = places[4 * EXPR_HEAD..].chunks_exact_mut(2);
        for (&c, place) in its.bytes(rows)?.iter().zip(places) {
            place.copy_from_slice(&(before as u16).to_le_bytes());
            before += usize::from(lengths[usize::from(c)]);
        }
        // (a piece of many rows is no longer than 2 bytes say)
        its.bytes(before)?;
        its.is_done().then_some(4 * (far_at + 1 + n))
    }

    /// Row `i` of the piece, which is the table's row `id`, each number in it checked by `c`.
    #[inline(always)]
    pub fn row<C: RowCheck>(&self, id: u32, i: usize, c: &C) -> Result<ExprView, C::Error> {
        let bad = || c.malformed();
        let (b, w) = (self.b, self.worked);
        let (control, width) = (u32_at(w, 0) as usize, u32_at(w, 2) as usize);
        let place = 4 * EXPR_HEAD + 2 * i;
        let at = u32_at(w, 1) as usize + usize::from(u16::from_le_bytes([w[place], w[place + 1]]));
        let far = &w[4 * u32_at(w, 3) as usize..];
        let numbers = |at: usize| Numbers::<4> {
            word: word_at(b, at),
            width,
            far,
        };
        let of = b[control + i];
        let (what, first, second) = (of >> 4, of >> 2 & 3, of & 3);
        let mut its = numbers(at);
        // (the places behind the first and the second number: they may go past the first word)
        let more = || numbers(at + usize::from(EXPR_LENGTHS[width - 1][usize::from(of & 15)]));
        let part = |x: Option<u32>| {
            let x = x.ok_or_else(bad)?;
            c.expr(x)?;
            Ok(ExprId(x))
        };
        let plain = |x: Option<u32>| x.ok_or_else(bad);
        let named = |x: Option<u32>| {
            let x = plain(x)?;
            if x & expr::NAME == 0 {
                return Err(bad());
            }
            c.name(x & !expr::NAME)?;
            Ok(NameId(x & !expr::NAME))
        };
        Ok(match what {
            expr::APP => {
                let (f, a) = (its.before(first, id), its.before(second, id));
                ExprView::App(part(f)?, part(a)?)
            }
            expr::LAM..expr::LET => {
                let (ty, body) = (its.before(first, id), its.before(second, id));
                let (n, ty, body) = (named(more().far32())?, part(ty)?, part(body)?);
                match what < expr::PI {
                    true => ExprView::Lam(n, ty, body, BinderInfo::from_bits(what - expr::LAM)),
                    false => ExprView::Pi(n, ty, body, BinderInfo::from_bits(what - expr::PI)),
                }
            }
            expr::LET | expr::HAVE => {
                let (ty, value) = (its.before(first, id), its.before(second, id));
                let mut more = more();
                let (n, body) = (named(more.far32())?, more.far32());
                let have = what == expr::HAVE;
                ExprView::Let(n, part(ty)?, part(value)?, part(body)?, have)
            }
            expr::CONST => {
                let (n, levels) = (named(its.next32(first))?, plain(its.next32(second))?);
                c.levels(levels)?;
                ExprView::Const(n, LevelsId(levels))
            }
            expr::PROJ => {
                let (field, of) = (plain(its.next32(first))?, its.before(second, id));
                ExprView::Proj(named(more().far32())?, field, part(of)?)
            }
            expr::MDATA => {
                let (data, of) = (plain(its.next32(first))?, its.before(second, id));
                c.mdata(data)?;
                ExprView::MData(MDataId(data), part(of)?)
            }
            expr::OTHER => {
                let which = its.bytes(1) as u8;
                let (x, y) = (plain(its.next32(first))?, plain(its.next32(second))?);
                match which {
                    expr::NAT => ExprView::Nat(NatValue::Small(u64::from(x) | u64::from(y) << 32)),
                    _ if y != 0 => return Err(bad()),
                    expr::BVAR => ExprView::BVar(x),
                    expr::SORT => {
                        c.level(x)?;
                        ExprView::Sort(LevelId(x))
                    }
                    expr::BIG_NAT => {
                        c.nat(x)?;
                        ExprView::Nat(NatValue::Big(NatId(x)))
                    }
                    expr::STR => {
                        c.str(x)?;
                        ExprView::Str(StrId(x))
                    }
                    expr::FVAR => {
                        c.name(x)?;
                        ExprView::FVar(FVarId(x))
                    }
                    expr::MVAR => {
                        c.name(x)?;
                        ExprView::MVar(NameId(x))
                    }
                    _ => return Err(bad()),
                }
            }
            _ => return Err(bad()),
        })
    }
}

// ----- Values -----

/// At how many references it's kept where their numbers begin.
const REFS: usize = 16;

/// A piece of values. Worked out are, words of 4 bytes: where its parts begin ([`Parts`]); five for every [`EVERY`]th row ([`Counted`]); the far numbers by kind,
/// those of the scalars two words each; and where the numbers of every [`REFS`]th reference begin.
#[derive(Clone, Copy)]
pub(super) struct Values<'a> {
    pub b: &'a [u8],
    pub worked: &'a [u8],
    pub shapes: &'a [ShapeRow],
}

/// Where the parts of a piece of values begin, and how many bytes stand behind the control byte of a far number. As words: these, then where the far numbers
/// of each kind begin among the words, and where they end.
struct Parts {
    shapes: usize,
    kinds: usize,
    controls: usize,
    scalars: usize,
    width: usize,
    /// The word from which on the references' places are.
    places: usize,
}

const PARTS: usize = 6 + 9;

/// How much the rows before one have: where their counts end, how many references, how many of those with a kind of their own, how many bytes of scalars, and how many
/// words their objects ([`value::object_words`]).
#[derive(Clone, Copy, Default)]
struct Counted {
    counts: usize,
    refs: usize,
    mixed: usize,
    scalars: usize,
    objects: usize,
}

const COUNTED: usize = 5;

/// How a reference's number is said whose control byte is `control`: the number's highest four bits are in there, too.
#[inline(always)]
fn how(control: u8) -> u8 {
    control >> 4 & 3
}

/// How many bytes the numbers have whose control bytes are the first `n` of `b`, no more than [`REFS`], where a far number's place has `width`.
#[inline(always)]
fn long(b: &[u8], n: usize, width: usize) -> usize {
    const ONES: u64 = u64::MAX / 0xFF;
    let half = |k: usize| {
        let n = n.saturating_sub(8 * k).min(8);
        // (so many of the word's bytes: the first ones)
        let its = u64::MAX.checked_shr(64 - 8 * n as u32).unwrap_or(0);
        let how = word_at(b, 8 * k) >> 4 & 3 * ONES & its;
        // (each says its length, but a far one's is 3 there)
        let far = (how & how >> 1 & ONES).count_ones() as usize;
        (how.wrapping_mul(ONES) >> 56) as usize - (3 - width) * far
    };
    half(0) + half(1)
}

impl Counted {
    /// The next one of the counts, which stand in the piece one after the other.
    #[inline(always)]
    fn count(&mut self, b: &[u8]) -> Option<usize> {
        let mut its = Read { b, at: self.counts };
        let n = its.count();
        self.counts = its.at;
        n
    }

    /// Goes on over a row that says `said` as its shape: that shape, how many references and how many bytes of scalars it has.
    #[inline(always)]
    fn read<'s>(
        &mut self,
        b: &[u8],
        said: u8,
        shapes: &'s [ShapeRow],
    ) -> Option<(&'s ShapeRow, usize, usize)> {
        let shape = shapes.get(match said {
            // (a shape's number, not how many of something: a short piece can say a large one)
            value::RARE => {
                let mut its = Read { b, at: self.counts };
                let n = its.number()?;
                self.counts = its.at;
                usize::try_from(n).ok()?
            }
            said => usize::from(said),
        })?;
        let mut said = |n: u16| match n {
            value::GIVEN => self.count(b),
            n => Some(usize::from(n)),
        };
        let (refs, scalars) = (said(shape.refs)?, said(shape.scalars)?);
        self.refs = self.refs.checked_add(refs)?;
        self.scalars = self.scalars.checked_add(scalars)?;
        if shape.how == value::MIXED {
            self.mixed += refs;
        }
        let object = value::object_words(shape.kind, refs, scalars);
        // (no error past what a number can say, where it stays: no front says so much, and who asks for a row alone has nothing to do for it)
        self.objects = self.objects.saturating_add(object);
        Some((shape, refs, scalars))
    }
}

/// How many words a far number of the kind `kind` has.
fn words(kind: usize) -> usize {
    1 + usize::from(kind == usize::from(value::SCALAR))
}

impl<'a> Values<'a> {
    /// How many far numbers of each kind the piece says that it has, and the word behind the last of them.
    fn far(its: &mut Read<'_>, rows: usize) -> Option<([usize; 8], usize)> {
        let (mut n, mut end) = ([0; 8], PARTS + COUNTED * rows.div_ceil(EVERY));
        for (kind, n) in n.iter_mut().enumerate() {
            *n = its.count()?;
            end += words(kind) * *n;
        }
        // (where they are is said in words of 4 bytes)
        u32::try_from(end).ok()?;
        Some((n, end))
    }

    /// The most bytes that [`Values::work`] writes.
    pub fn size(b: &[u8], rows: usize) -> Option<usize> {
        // (a reference has a byte at least)
        let (_, end) = Self::far(&mut Read::new(b), rows)?;
        Some(4 * (end + b.len().div_ceil(REFS)))
    }

    /// Goes through the piece `b` of `rows` rows, whose objects have `objects` words of 8 bytes. How many bytes it wrote to `to`; `None`: there's no such piece.
    pub fn work(
        b: &[u8],
        rows: usize,
        shapes: &[ShapeRow],
        objects: usize,
        to: &mut [u8],
    ) -> Option<usize> {
        let mut its = Read::new(b);
        let (n, places) = Self::far(&mut its, rows)?;
        let mut next = PARTS + COUNTED * rows.div_ceil(EVERY);
        for (kind, &n) in n.iter().enumerate() {
            set32(to, PARTS - 9 + kind, next as u32);
            let end = next + words(kind) * n;
            let far = &mut to[4 * next..4 * end];
            match words(kind) {
                1 => its.far32(n, far)?,
                _ => its.far64(n, far)?,
            }
            next = end;
        }
        set32(to, PARTS - 1, next as u32);
        let mut all = Counted::default();
        let its_shapes = its.at;
        let says = its.bytes(rows)?;
        all.counts = its.at;
        for (i, &shape) in says.iter().enumerate() {
            if i % EVERY == 0 {
                let words = [all.counts, all.refs, all.mixed, all.scalars, all.objects];
                (0..)
                    .zip(words)
                    .for_each(|(k, v)| set32(to, PARTS + COUNTED * (i / EVERY) + k, v as u32));
            }
            all.read(b, shape, shapes)?;
        }
        if all.objects != objects {
            return None;
        }
        its.at = all.counts;
        its.bytes(all.mixed)?;
        let controls = its.at;
        its.bytes(all.refs)?;
        let width = value::width(n.iter().copied().max().unwrap_or(0));
        for i in 0..all.refs.div_ceil(REFS) {
            set32(to, places + i, its.at as u32);
            let n = (all.refs - i * REFS).min(REFS);
            its.at += long(b.get(controls + i * REFS..)?, n, width);
        }
        let parts = Parts {
            shapes: its_shapes,
            kinds: all.counts,
            controls,
            scalars: its.at,
            width,
            places,
        };
        its.bytes(all.scalars)?;
        let words = [
            parts.shapes,
            parts.kinds,
            parts.controls,
            parts.scalars,
            parts.width,
            parts.places,
        ];
        (0..).zip(words).for_each(|(k, v)| set32(to, k, v as u32));
        its.is_done()
            .then_some(4 * (places + all.refs.div_ceil(REFS)))
    }

    /// How much the rows before row `i` of the piece have.
    #[inline(always)]
    fn before(&self, i: usize) -> Option<Counted> {
        let (b, w) = (self.b, self.worked);
        let word = |k: usize| u32_at(w, k) as usize;
        let known = PARTS + COUNTED * (i / EVERY);
        let mut all = Counted {
            counts: word(known),
            refs: word(known + 1),
            mixed: word(known + 2),
            scalars: word(known + 3),
            objects: word(known + 4),
        };
        let shapes = word(0);
        for k in i / EVERY * EVERY..i {
            all.read(b, b[shapes + k], self.shapes)?;
        }
        Some(all)
    }

    /// How many words of 8 bytes the objects of the rows before row `i` have.
    #[inline(always)]
    pub fn begins(&self, i: usize) -> Option<usize> {
        self.before(i).map(|all| all.objects)
    }

    /// Which of the piece's `rows` rows has the object that has word `word` of them all, and how many words those before it have.
    pub fn holding(&self, word: usize, rows: usize) -> Option<(usize, usize)> {
        let begins = |k: usize| u32_at(self.worked, PARTS + COUNTED * k + 4) as usize;
        // (the first one begins with the word 0)
        let from = super::read::partition(rows.div_ceil(EVERY), |k| begins(k) <= word) - 1;
        let mut all = self.before(from * EVERY)?;
        let shapes = u32_at(self.worked, 0) as usize;
        for k in from * EVERY..rows.min((from + 1) * EVERY) {
            let begins = all.objects;
            all.read(self.b, self.b[shapes + k], self.shapes)?;
            if all.objects > word {
                return Some((k, begins));
            }
        }
        None
    }

    /// Row `i` of the piece, which is the table's row `id`: its kind and its tag, its references, and its scalars. `None` where it's none.
    #[inline(always)]
    pub fn row(&self, id: u32, i: usize) -> Option<([u8; 2], References<'a>, &'a [u8])> {
        let (b, w) = (self.b, self.worked);
        let word = |k: usize| u32_at(w, k) as usize;
        let mut all = self.before(i)?;
        let shapes = word(0);
        let before = all;
        let (shape, n, scalars) = all.read(b, b[shapes + i], self.shapes)?;
        let from = word(3) + before.scalars;
        let places = word(5);
        let (controls, block) = (word(2), before.refs / REFS * REFS);
        let numbers = match n {
            0 => 0,
            _ => {
                let its = long(&b[controls + block..], before.refs - block, word(4));
                word(places + before.refs / REFS) + its
            }
        };
        let refs = References {
            b,
            worked: w,
            shape,
            id,
            n,
            first: before.refs,
            numbers,
            kinds: word(1) + before.mixed,
            places,
        };
        Some(([shape.kind, shape.tag], refs, &b[from..from + scalars]))
    }
}

/// A value's references, where they lie in its piece.
#[derive(Clone, Copy)]
pub(crate) struct References<'a> {
    b: &'a [u8],
    worked: &'a [u8],
    shape: &'a ShapeRow,
    /// The value's row.
    id: u32,
    n: usize,
    /// How many references the piece has before them, where their numbers begin, and where their kinds would, if each has its own there.
    first: usize,
    numbers: usize,
    kinds: usize,
    /// The word from which on the places of the piece's references are.
    places: usize,
}

impl<'a> References<'a> {
    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.n
    }

    #[inline]
    fn word(&self, k: usize) -> usize {
        u32_at(self.worked, k) as usize
    }

    /// Whether one of them can be of the kind `kind`, by what the row's shape says.
    pub(crate) fn may_be(&self, kind: u8) -> bool {
        let of = |i: usize| self.shape.kinds[i / 2] >> (4 * (i % 2)) & 15;
        match self.shape.how {
            value::EACH => (0..self.n.min(value::KINDS)).any(|i| of(i) == kind),
            value::ALL => self.n > 0 && of(0) == kind,
            _ => true,
        }
    }

    /// Reference `i`. `None` where there's none, or nothing that a value refers to.
    #[inline(always)]
    pub(crate) fn get(&self, i: usize) -> Option<Ref> {
        if i >= self.n {
            return None;
        }
        let (controls, width) = (self.word(2), self.word(4));
        let mut at = self.number_at(i);
        self.read(i, self.b[controls + self.first + i], &mut at, width)
    }

    /// Those from number `from` on, in their order; `from` is no more than there are.
    #[inline(always)]
    pub(crate) fn one_by_one_from(self, from: usize) -> impl Iterator<Item = Option<Ref>> + 'a {
        let (controls, width) = (self.word(2) + self.first, self.word(4));
        let mut at = match from {
            from if from > 0 && from < self.n => self.number_at(from),
            // (behind the last one nobody reads a number, and nothing need say where one would be)
            _ => self.numbers,
        };
        let its = self.b[controls..controls + self.n].iter().enumerate();
        let its = its.skip(from);
        its.map(move |(i, &control)| self.read(i, control, &mut at, width))
    }

    /// Where the number of reference `i` begins, one that there is.
    #[inline(always)]
    fn number_at(&self, i: usize) -> usize {
        let (controls, width) = (self.word(2), self.word(4));
        let k = self.first + i;
        match i < REFS {
            true => self.numbers + long(&self.b[controls + self.first..], i, width),
            false => {
                let its = long(&self.b[controls + k / REFS * REFS..], k % REFS, width);
                self.word(self.places + k / REFS) + its
            }
        }
    }

    /// Reference `i`, whose control byte is `control`, and its number at `*at`, which is moved behind it.
    #[inline(always)]
    fn read(&self, i: usize, control: u8, at: &mut usize, width: usize) -> Option<Ref> {
        let kind = match self.shape.how {
            value::EACH => self.shape.kinds.get(i / 2)? >> (4 * (i % 2)) & 15,
            value::ALL => self.shape.kinds[0] & 15,
            _ => self.b[self.kinds + i],
        };
        let how = how(control);
        let more = [0, 1, 2, width][usize::from(how)];
        let mut v = word_at(self.b, *at) & LOWEST[more & 3];
        *at += more;
        v |= u64::from(control & 15) << (8 * more);
        let is_part = matches!(kind, value::VALUE | value::NAT);
        if how == class::FAR {
            let (from, to) = (
                self.word(6 + usize::from(kind & 7)),
                self.word(7 + usize::from(kind & 7)),
            );
            let words = if kind == value::SCALAR { 2 } else { 1 };
            let word = from + words * v as usize;
            if word >= to {
                return None;
            }
            v = u64::from(u32_at(self.worked, word));
            if words == 2 {
                v |= u64::from(u32_at(self.worked, word + 1)) << 32;
            }
        } else if is_part {
            v = u64::from(self.id).checked_sub(v + 1)?;
        }
        let row = u32::try_from(v);
        Some(match kind {
            value::SCALAR => Ref::scalar(v)?,
            value::VALUE => Ref::Value(row.ok()?),
            value::NAME => Ref::Name(row.ok()?),
            value::LEVEL => Ref::Level(row.ok()?),
            value::EXPR => Ref::Expr(row.ok()?),
            value::STR => Ref::Str(row.ok()?),
            value::NAT => Ref::Nat(row.ok()?),
            _ => return None,
        })
    }
}

// ----- Names -----

/// Names: of each its prefix and its string or its number, words of 4 bytes; then a byte for each that says what it is; then, words of 8 bytes, the numbers that have
/// more than 32 bits.
pub(super) mod names {
    use super::*;

    /// What the byte says of a name whose number is one of the last.
    const LARGE: u8 = 4;

    /// The word of 8 bytes from which on the large numbers are.
    fn large(rows: usize) -> usize {
        rows + rows.div_ceil(8)
    }

    /// The most bytes that [`work`] writes: any row can have a large number, whether another one has the same or not. Behind that the far ones are put meanwhile.
    pub fn size(b: &[u8], rows: usize) -> Option<usize> {
        Some(8 * (large(rows) + rows + Read::new(b).count()?))
    }

    /// Goes through the piece `b` of `rows` rows, of which the table's row `first` is the first one. How many bytes it wrote to `to`; `None`: there's no such
    /// piece.
    pub fn work(b: &[u8], first: u32, rows: usize, to: &mut [u8]) -> Option<usize> {
        let mut its = Read::new(b);
        let n = its.count()?;
        let (known, far) = to.split_at_mut(8 * (large(rows) + rows));
        its.far64(n, far)?;
        let (control, width) = (its.bytes(rows)?, far::width(n));
        let mut at = its.at;
        // (what a row leaves to the ones before it: the last one's prefix, and the string after the last one's)
        let (mut prefix, mut string, mut n_large) = (0, 0u32, 0);
        for (i, &of) in control.iter().enumerate() {
            let (what, how, last) = (of & 3, of >> 2 & 3, of >> 4);
            if last > 3 {
                return None;
            }
            let word = b.get(at..at + 8)?;
            let mut its = Numbers::<8> {
                word: word_at(word, 0),
                width,
                far,
            };
            let long = |how: u8| [0, 1, 2, width][usize::from(how & 3)];
            at += long(how) + long(last);
            let (p, component, what) = match what {
                name::ANONYMOUS if of == 0 => (0, 0, what),
                name::ANONYMOUS => return None,
                what => {
                    prefix = match how {
                        class::ZERO => prefix,
                        class::FAR => u32::try_from(its.far()?).ok()?,
                        how => (first + i as u32).checked_sub(its.next(how)? as u32)?,
                    };
                    if what == name::NUM {
                        let n = its.next(last)?;
                        match u32::try_from(n) {
                            Ok(n) => (prefix, n, what),
                            Err(_) => {
                                set64(known, large(rows) + n_large as usize, n);
                                n_large += 1;
                                (prefix, n_large - 1, LARGE)
                            }
                        }
                    } else {
                        let its = match last {
                            class::ZERO => string,
                            how => u32::try_from(its.next(how)?).ok()?,
                        };
                        string = its.wrapping_add(1);
                        (prefix, its, what)
                    }
                }
            };
            set32(known, 2 * i, p);
            set32(known, 2 * i + 1, component);
            known[8 * rows + i] = what;
        }
        its.at = at;
        its.is_done()
            .then_some(8 * (large(rows) + n_large as usize))
    }

    /// Row `i` of the `rows`.
    #[inline(always)]
    pub fn row(worked: &[u8], rows: usize, i: usize) -> NameView {
        let word = u64_at(worked, i);
        let (p, component) = (NameId(word as u32), (word >> 32) as u32);
        match worked[8 * rows + i] {
            name::STR => NameView::Str(p, StrId(component)),
            name::NUM => NameView::Num(p, NameNumber::Small(component.into())),
            name::BIG_NUM => NameView::Num(p, NameNumber::Big(StrId(component))),
            LARGE => {
                let n = u64_at(worked, large(rows) + component as usize);
                NameView::Num(p, NameNumber::Small(n))
            }
            _ => NameView::Anonymous,
        }
    }
}

// ----- What's worked out as a whole -----

/// Rows of bytes: a word says where the bytes begin in the piece, then one for each row how many there are before its own, and one more for all of them.
pub(super) mod texts {
    use super::*;

    pub fn size(rows: usize) -> usize {
        4 * (rows + 2)
    }

    /// `long`: how many bytes the front says that the rows have.
    pub fn work(b: &[u8], rows: usize, long: Option<usize>, to: &mut [u8]) -> Option<usize> {
        let (mut its, mut all) = (Read::new(b), 0usize);
        for i in 0..rows {
            set32(to, 1 + i, all as u32);
            all = all.checked_add(its.count()?)?;
        }
        set32(to, 0, its.at as u32);
        set32(to, 1 + rows, all as u32);
        its.bytes(all)?;
        (its.is_done() && long.is_none_or(|long| long == all)).then_some(size(rows))
    }

    /// Where the bytes of row `i` are among those of all rows of the piece.
    pub fn begins(worked: &[u8], i: usize) -> usize {
        u32_at(worked, 1 + i) as usize
    }

    pub fn row<'a>(b: &'a [u8], worked: &[u8], i: usize) -> &'a [u8] {
        let from = u32_at(worked, 0) as usize;
        &b[from + begins(worked, i)..from + begins(worked, i + 1)]
    }
}

/// Columns: each row's numbers one after the other, words of `EACH` bytes.
pub(super) mod columns {
    use super::*;

    pub fn size<const EACH: usize>(rows: usize, columns: usize) -> usize {
        EACH * rows * columns
    }

    pub fn work<const EACH: usize>(
        b: &[u8],
        rows: usize,
        columns: usize,
        to: &mut [u8],
    ) -> Option<usize> {
        let mut its = Read::new(b);
        for column in 0..columns {
            let mut v = 0u64;
            for i in 0..rows {
                v = v.wrapping_add(unfolded(its.number()?) as u64);
                match EACH {
                    4 => set32(to, i * columns + column, u32::try_from(v).ok()?),
                    _ => set64(to, i * columns + column, v),
                }
            }
        }
        its.is_done().then_some(size::<EACH>(rows, columns))
    }
}

/// Lists of numbers: for each list how many there are before its own, and one more for all of them; then all. Words of 4 bytes.
pub(super) mod lists {
    use super::*;

    pub fn size(b: &[u8], rows: usize) -> usize {
        // (each number has a byte at least)
        4 * (rows + 1 + b.len())
    }

    /// `many`: how many numbers the front says that the lists have.
    pub fn work(b: &[u8], rows: usize, many: Option<usize>, to: &mut [u8]) -> Option<usize> {
        let (mut its, mut all) = (Read::new(b), 0usize);
        for i in 0..rows {
            set32(to, i, all as u32);
            all = all
                .checked_add(its.count()?)
                .filter(|&all| all <= b.len())?;
        }
        set32(to, rows, all as u32);
        let mut v = 0i64;
        for i in 0..all {
            v = v.wrapping_add(unfolded(its.number()?));
            set32(to, rows + 1 + i, u32::try_from(v).ok()?);
        }
        (its.is_done() && many.is_none_or(|many| many == all)).then_some(4 * (rows + 1 + all))
    }

    /// The numbers of the lists `from` to `to` of the `rows`, words of 4 bytes.
    pub fn numbers(worked: &[u8], rows: usize, from: usize, to: usize) -> &[u8] {
        let at = |i: usize| 4 * (rows + 1 + begins(worked, i));
        &worked[at(from)..at(to)]
    }

    /// How many numbers there are before list `i`.
    pub fn begins(worked: &[u8], i: usize) -> usize {
        u32_at(worked, i) as usize
    }
}

/// An index: of each row its hash and its number, words of 4 bytes; behind all of them, where they have one, of each row its name's number.
pub(super) mod index {
    use super::super::read::Found;
    use super::*;

    pub fn size(rows: usize, are_named: bool) -> usize {
        8 * rows + if are_named { 4 * rows } else { 0 }
    }

    /// `first`: the first row's hash, as the front says it.
    pub fn work(
        b: &[u8],
        first: u32,
        rows: usize,
        are_named: bool,
        to: &mut [u8],
    ) -> Option<usize> {
        let (mut its, mut hash) = (Read::new(b), u64::from(first));
        for i in 0..rows {
            hash = hash.checked_add(its.number()?)?;
            set32(to, 2 * i, u32::try_from(hash).ok()?);
        }
        let mut last = 0u64;
        for i in 0..rows {
            let v = its.number()?;
            let same = i > 0 && u32_at(to, 2 * i) == u32_at(to, 2 * i - 2);
            last = if same { last.checked_add(v)? } else { v };
            set32(to, 2 * i + 1, u32::try_from(last).ok()?);
        }
        if are_named {
            for i in 0..rows {
                set32(to, 2 * rows + i, u32::try_from(its.number()?).ok()?);
            }
        }
        its.is_done().then_some(size(rows, are_named))
    }

    /// The rows of a piece of an index, worked out.
    #[derive(Clone, Copy, Default)]
    pub struct Rows<'a> {
        pairs: &'a [u8],
        /// None for constants.
        names: &'a [u8],
    }

    impl<'a> Rows<'a> {
        pub fn of(worked: &'a [u8], rows: usize) -> Rows<'a> {
            let (pairs, names) = worked.split_at(8 * rows);
            Rows { pairs, names }
        }

        pub fn len(&self) -> usize {
            self.pairs.len() / 8
        }

        #[inline]
        pub fn get(&self, i: usize) -> Found {
            Found {
                hash: u32_at(self.pairs, 2 * i),
                row: u32_at(self.pairs, 2 * i + 1),
                name: match self.names.is_empty() {
                    true => 0,
                    false => u32_at(self.names, i),
                },
            }
        }

        /// The first row whose hash isn't below `hash`.
        #[inline]
        pub fn first(&self, hash: u32) -> usize {
            let n = self.len();
            let Some(last) = n.checked_sub(1) else {
                return 0;
            };
            let (from, to) = (u32_at(self.pairs, 0), u32_at(self.pairs, 2 * last));
            let near = near(hash, from, u64::from(to) + 1, n);
            super::super::read::partition_near(n, near, |i| u32_at(self.pairs, 2 * i) < hash)
        }
    }

    impl<'a> Rows<'a> {
        /// The rows with the hash `hash`.
        #[inline]
        pub fn with(self, hash: u32) -> impl Iterator<Item = Found> + 'a {
            let its = (self.first(hash)..self.len()).map(move |i| self.get(i));
            its.take_while(move |its| its.hash == hash)
        }
    }

    /// Where among `n` hashes from `from` to below `to`, spread evenly as hashes are, `hash` would be.
    #[inline]
    pub fn near(hash: u32, from: u32, to: u64, n: usize) -> usize {
        let all = (to - u64::from(from)).max(1);
        (u64::from(hash.saturating_sub(from)) * n as u64 / all) as usize
    }
}
