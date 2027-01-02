//! The bytes of a page: a function of the pack's rows, of where the region lies, and of where the few objects lie that were made
//! before anybody had an address in it. Nothing else goes in: not who asks, nor when, nor what was made before (spec 017 FR83).
//!
//! **The mirror.** A number from 2^63 to 2^64 is no scalar: it needs an object, and hardly any name or literal has one. It lies as far into the region's mirror
//! ([`crate::memory::Memory`]) as its name or its expression lies into the region.

#![forbid(unsafe_code)]

use crate::known::{Word, Worked};
use crate::plan::{CELL, EXPR, LEVEL, NAME, NUMBER, Plan, SEGS, STR, Seg};
use slean_base::names::ANONYMOUS_HASH;
use slean_base::term_data::{LEVEL_ZERO, Levels, TooBig};
use slean_base::term_objects::{self as ctors, Ctor};
use slean_olean::layout::words as c;
use slean_pack::format::{Ref, value_kind};
use slean_pack::raw::{Error, ValueView};
use slean_term::objects::{self, MakesExprs, MakesLevels, MakesNames, Number};
use slean_term::{
    ExprId, ExprView, LevelId, LevelView, LevelsId, MDataId, NameId, NameNumber, NameView, NatId,
    NatValue, StrId,
};

/// What a page's bytes are made from.
pub(crate) struct Rows<'p> {
    pub(crate) plan: Plan<'p>,
    /// Where the region begins, and where its mirror does.
    pub(crate) base: usize,
    pub(crate) mirror: usize,
    /// An address of the region's that nobody can ever read: where a name would be that no name is.
    pub(crate) never: usize,
    /// Where the numbers from 2^64 on and the maps of metadata are, by their rows: objects of their own, which refer to
    /// nothing in the region.
    pub(crate) nats: Box<[usize]>,
    pub(crate) mdatas: Box<[usize]>,
}

/// What's wrong with a page that can't be made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Fault {
    /// A row of the pack is damaged.
    Damaged,
    /// Words were asked for of too many rows at once: no term is that deep.
    Deep,
}

impl From<Error> for Fault {
    fn from(_: Error) -> Fault {
        Fault::Damaged
    }
}

type Result<T> = std::result::Result<T, Fault>;

/// The part of the region that's being made: whole pages, zeros at first.
struct Out<'a> {
    bytes: &'a mut [u8],
    /// Where they begin in the region.
    at: usize,
}

impl Out<'_> {
    /// `word` at `off` in the region, if that's in this part. (Words lie at multiples of 8, and a page ends at one.)
    #[inline]
    fn put(&mut self, off: usize, word: u64) {
        let o = off.wrapping_sub(self.at);
        if let Some(to) = o.checked_add(8).and_then(|end| self.bytes.get_mut(o..end)) {
            to.copy_from_slice(&word.to_le_bytes());
        }
    }

    /// Those of the words from `off` on that are in this part.
    fn words(&mut self, off: usize, words: &[u64]) {
        for (i, &word) in words.iter().enumerate() {
            self.put(off + 8 * i, word);
        }
    }

    /// The object that `made` is, at `off`: what's in this part of it.
    fn object<const N: usize>(&mut self, off: usize, made: Ctor<u64, N>) {
        // (behind the fields the word, and behind that the byte with seven zeros)
        let scalars = usize::from(made.word.is_some()) + usize::from(made.byte.is_some());
        self.put(off, c::ctor_head(made.tag, N, 8 * scalars));
        self.words(off + 8, &made.fields);
        let behind = off + 8 + 8 * N;
        if let Some(word) = made.word {
            self.put(behind, word);
        }
        if let Some(byte) = made.byte {
            self.put(behind + 8, byte.into());
        }
    }

    /// What of `text`, which begins at `off`, is in this part.
    fn text(&mut self, off: usize, text: &[u8]) {
        let from = off.max(self.at);
        let to = (off + text.len()).min(self.at + self.bytes.len());
        if from < to {
            self.bytes[from - self.at..to - self.at].copy_from_slice(&text[from - off..to - off]);
        }
    }
}

/// The rows, of `n` that have `each` bytes, with bytes in `from..to`.
fn rows(from: usize, to: usize, each: usize, n: u32) -> std::ops::Range<u32> {
    // fits: at most `n`
    let end = to.div_ceil(each).min(n as usize) as u32;
    (from / each).min(end as usize) as u32..end
}

impl Rows<'_> {
    /// The object at `off` of the region, as another one refers to it.
    fn at(&self, off: usize) -> u64 {
        (self.base + off) as u64
    }

    fn name(&self, id: u32) -> Result<u64> {
        let off = self.plan.name(id)?;
        Ok(off.map_or(c::boxed(0), |off| self.at(off)))
    }

    fn level(&self, id: u32) -> Result<u64> {
        let off = self.plan.level(id)?;
        Ok(off.map_or(c::boxed(0), |off| self.at(off)))
    }

    fn level_list(&self, id: u32) -> Result<u64> {
        let off = self.plan.level_list(id)?;
        Ok(off.map_or(c::boxed(0), |off| self.at(off)))
    }

    fn expr(&self, id: ExprId) -> Result<u64> {
        Ok(self.at(self.plan.expr(id.0)?))
    }

    /// What a value refers to.
    #[inline]
    fn reference(&self, r: Ref) -> Result<u64> {
        Ok(match r {
            Ref::Scalar(v) => c::boxed(v),
            Ref::Value(v) | Ref::Nat(v) => self.at(self.plan.value(v)?),
            Ref::Name(n) => self.name(n)?,
            Ref::Level(l) => self.level(l)?,
            Ref::Expr(e) => self.expr(ExprId(e))?,
            Ref::Str(s) => self.at(self.plan.string(s)?),
        })
    }

    /// The values whose objects have bytes in the `len` from `off` on, one after the other: `f` is told each, and where it lies in the region.
    fn values_at(
        &self,
        off: usize,
        len: usize,
        mut f: impl FnMut(&ValueView<'_>, usize) -> Result<()>,
    ) -> Result<()> {
        let its = self.plan.stretch(Seg::Values);
        let (from, to) = (off.max(its.start), (off + len).min(its.end));
        let Some(values) = self.plan.values.filter(|_| from < to) else {
            return Ok(());
        };
        let Some((first, mut at)) = values.at(from - its.start)? else {
            return Ok(());
        };
        for id in first..values.len() {
            if its.start + at >= to {
                break;
            }
            let value = values.get(id)?;
            f(&value, its.start + at)?;
            at += value.object_length();
        }
        Ok(())
    }

    /// The rows of `seg`, of `n` that have `each` bytes, with bytes in the `len` from `off` on.
    fn rows_at(
        &self,
        seg: Seg,
        each: usize,
        n: u32,
        off: usize,
        len: usize,
    ) -> std::ops::Range<u32> {
        let its = self.plan.stretch(seg);
        let (from, to) = (
            off.clamp(its.start, its.end),
            (off + len).clamp(its.start, its.end),
        );
        match from < to {
            true => rows(from - its.start, to - its.start, each, n),
            false => 0..0,
        }
    }

    /// The pages of the texts, and of the numbers in the mirror, that what's made of the region from `off` on, `len` bytes, refers to: of each the first and the last one, into `to`,
    /// counted from the region's own first one. How many numbers these are.
    pub(crate) fn beside(
        &self,
        off: usize,
        len: usize,
        page: usize,
        to: &mut [u32],
    ) -> Result<usize> {
        let mut n = 0;
        let mut each = |from: usize, last: usize| {
            // fits: the memory has at most 2^28 pages
            let pages = [from / page, last / page].map(|page| page as u32);
            to.get_mut(n..n + 2)
                .ok_or(Fault::Deep)?
                .copy_from_slice(&pages);
            n += 2;
            Ok::<_, Fault>(())
        };
        // (up to the NUL behind it)
        let text = |id: u32| {
            let at = self.plan.string(id)?;
            Ok::<_, Fault>((at, at + STR + self.plan.terms.str(id)?.len()))
        };
        let far = self.mirror - self.base;
        let number =
            |n: u64, at: usize| (n > c::MOST_BOXED).then_some((far + at, far + at + NUMBER - 1));
        let terms = &self.plan.terms;
        for id in self.rows_at(Seg::Names, NAME, terms.n_names, off, len) {
            let its = match terms.name(id)? {
                NameView::Str(_, s) => Some(text(s.0)?),
                NameView::Num(_, NameNumber::Small(n)) => {
                    number(n, self.plan.start(Seg::Names) + NAME * id as usize)
                }
                _ => None,
            };
            its.map_or(Ok(()), |(from, last)| each(from, last))?;
        }
        for id in self.rows_at(Seg::Exprs, EXPR, terms.n_exprs, off, len) {
            let its = match terms.expr(id)? {
                ExprView::Str(s) => Some(text(s.0)?),
                ExprView::Nat(NatValue::Small(n)) => {
                    number(n, self.plan.start(Seg::Exprs) + EXPR * id as usize)
                }
                _ => None,
            };
            its.map_or(Ok(()), |(from, last)| each(from, last))?;
        }
        self.values_at(off, len, |value, at| {
            if !value.may_have_strings() {
                return Ok(());
            }
            for r in references_in(value, at, off, len) {
                if let (_, Ref::Str(s)) = r? {
                    let (from, last) = text(s)?;
                    each(from, last)?;
                }
            }
            Ok(())
        })?;
        Ok(n)
    }

    /// The numbers that lie in the mirror from `off` on, `len` bytes: `f` is told each, and how far into the mirror it lies.
    fn numbers(&self, off: usize, len: usize, mut f: impl FnMut(u64, usize)) -> Result<()> {
        let terms = &self.plan.terms;
        let mut each = |n: u64, at: usize| {
            if n > c::MOST_BOXED {
                f(n, at);
            }
        };
        for id in self.rows_at(Seg::Names, NAME, terms.n_names, off, len) {
            if let NameView::Num(_, NameNumber::Small(n)) = terms.name(id)? {
                each(n, self.plan.start(Seg::Names) + NAME * id as usize);
            }
        }
        for id in self.rows_at(Seg::Exprs, EXPR, terms.n_exprs, off, len) {
            if let ExprView::Nat(NatValue::Small(n)) = terms.expr(id)? {
                each(n, self.plan.start(Seg::Exprs) + EXPR * id as usize);
            }
        }
        Ok(())
    }

    /// The bytes of the mirror from `off` on into `bytes`, which are zeros.
    pub(crate) fn make_numbers(&self, off: usize, bytes: &mut [u8]) -> Result<()> {
        const { assert!(NUMBER <= NAME && NUMBER <= EXPR) };
        let len = bytes.len();
        let out = &mut Out { bytes, at: off };
        self.numbers(off, len, |n, at| {
            out.words(at, &c::one_digit((self.mirror + at + 24) as u64, n));
        })
    }

    /// `n` as the object that lies at `at` refers to it: the scalar, or the object in the mirror.
    fn number(&self, n: u64, at: usize) -> u64 {
        match n > c::MOST_BOXED {
            true => (self.mirror + at) as u64,
            false => c::boxed(n),
        }
    }

    fn text_hash(&self, s: StrId) -> Result<u64> {
        Ok(self.plan.terms.str_hash(s.0)?)
    }

    fn literal_hash(&self, n: NatId) -> Result<u64> {
        Ok(self.plan.terms.literal_hash(n.0)?)
    }
}

/// Where the first reference of a value lies, whose object lies at `at`.
fn first_reference(value: &ValueView<'_>, at: usize) -> usize {
    at + match value.kind {
        value_kind::CTOR => 8,
        _ => 24,
    }
}

/// The references of `value`, which lies at `at` in the region, that lie in the `len` bytes from `off` on, each with where that is.
fn references_in<'v>(
    value: &'v ValueView<'_>,
    at: usize,
    off: usize,
    len: usize,
) -> impl Iterator<Item = Result<(usize, Ref)>> + 'v {
    let first = first_reference(value, at);
    let from = (off.saturating_sub(first) / 8).min(value.len());
    let places = (from..value.len()).map(move |k| first + 8 * k);
    let its = places.zip(value.fields_from(from));
    its.take_while(move |(at, _)| *at < off + len)
        .map(|(at, r)| Ok((at, r?)))
}

/// The rows, and what was worked out from them ([`Worked`]).
pub(crate) struct Making<'a, 'p> {
    pub(crate) rows: &'a Rows<'p>,
    pub(crate) worked: &'a Worked,
}

impl Making<'_, '_> {
    /// The bytes of the region from `off` on into `bytes`, which are zeros: all that lies there.
    pub(crate) fn make(&self, off: usize, bytes: &mut [u8], stack: &mut [u32]) -> Result<()> {
        let len = bytes.len();
        let out = &mut Out { bytes, at: off };
        SEGS.into_iter()
            .try_for_each(|seg| self.make_of(seg, (off, len), out, stack))
    }

    /// What of `seg` lies there.
    fn make_of(
        &self,
        seg: Seg,
        (off, len): (usize, usize),
        out: &mut Out<'_>,
        stack: &mut [u32],
    ) -> Result<()> {
        let its = self.rows.plan.stretch(seg);
        let (from, to) = (off.max(its.start), (off + len).min(its.end));
        if from >= to {
            return Ok(());
        }
        let (start, from, to) = (its.start, from - its.start, to - its.start);
        let terms = &self.rows.plan.terms;
        match seg {
            Seg::Names => {
                for id in rows(from, to, NAME, terms.n_names) {
                    let row = terms.name(id)?;
                    let mut at = self.places(start + NAME * id as usize, out, stack);
                    objects::name(&mut at, row)?;
                }
            }
            Seg::Levels => {
                for id in rows(from, to, LEVEL, terms.n_levels) {
                    let row = terms.level(id)?;
                    let mut at = self.places(start + LEVEL * id as usize, out, stack);
                    objects::level(&mut at, row)?;
                }
            }
            Seg::Cells => {
                let (_, listed) = terms.level_lists()?;
                for k in from / CELL..to.div_ceil(CELL).min(listed) {
                    let at = start + CELL * k;
                    let tail = match self.rows.plan.ends_list(k)? {
                        true => c::boxed(0),
                        false => self.rows.at(at + CELL),
                    };
                    let head = self.rows.level(terms.listed_level(k)?.0)?;
                    out.object(at, ctors::cons(head, tail));
                }
            }
            Seg::Exprs => {
                for id in rows(from, to, EXPR, terms.n_exprs) {
                    self.put_expr(id, start + EXPR * id as usize, out, stack)?;
                }
            }
            Seg::Values => {
                self.rows
                    .values_at(off, len, |value, at| self.put_value(value, at, out))?;
            }
            Seg::Strs => {
                for id in self.rows.plan.strings_in(from, to)? {
                    let text = terms.str(id)?;
                    let at = self.rows.plan.string(id)?;
                    out.words(at, &c::string_head(text));
                    out.text(at + STR, text.as_bytes());
                }
            }
        }
        Ok(())
    }

    /// What of the value `value`, which lies at `at`, is in this part.
    fn put_value(&self, value: &ValueView<'_>, at: usize, out: &mut Out<'_>) -> Result<()> {
        let scalars = value.scalars;
        match value.kind {
            value_kind::CTOR => {
                // (Lean's own sizes are whole words)
                let scalars = scalars.len().next_multiple_of(8);
                out.put(at, c::ctor_head(value.tag, value.len(), scalars));
            }
            value_kind::ARRAY => out.words(at, &c::array_head(value.len())),
            value_kind::NAT => {
                // (the number that an import makes of the row, whatever that has: a zero above all others is no digit, and 0 has no sign)
                let all = scalars.as_chunks::<8>().0;
                let last = all.iter().rposition(|digit| *digit != [0; 8]);
                let n = last.map_or(0, |last| last + 1);
                let digits = self.rows.at(at + 24);
                out.words(at, &c::digits_head(digits, n, value.tag != 0 && n > 0));
            }
            // (no file with others has its values in a region)
            _ => return Err(Fault::Damaged),
        }
        for r in references_in(value, at, out.at, out.bytes.len()) {
            let (at, r) = r?;
            out.put(at, self.rows.reference(r)?);
        }
        out.text(first_reference(value, at) + 8 * value.len(), scalars);
        Ok(())
    }

    fn places<'m, 'o>(
        &'m self,
        at: usize,
        out: &'m mut Out<'o>,
        stack: &'m mut [u32],
    ) -> Places<'m, 'o> {
        Places {
            making: self,
            at,
            out,
            stack,
        }
    }

    /// A name's hash, worked out from its parts: the pack's own word for it isn't believed.
    pub(crate) fn name_hash(&self, id: u32, stack: &mut [u32]) -> Result<u64> {
        let (mut n, mut at) = (0, id);
        let mut so_far = loop {
            if let Word::Is(hash) = self.worked.names.get(at) {
                break hash;
            }
            let prefix = match self.rows.plan.terms.name(at)? {
                NameView::Anonymous => break ANONYMOUS_HASH,
                NameView::Str(p, _) | NameView::Num(p, _) => p.0,
            };
            *stack.get_mut(n).ok_or(Fault::Deep)? = at;
            (n, at) = (n + 1, prefix);
        };
        let (below, stack) = stack.split_at_mut(n);
        for &id in below.iter().rev() {
            let row = self.rows.plan.terms.name(id)?;
            // (its prefix's hash is known by now)
            let made = objects::name(
                &mut Words {
                    making: self,
                    stack,
                },
                row,
            )?;
            so_far = made.flatten().ok_or(Fault::Damaged)?;
            self.worked.names.put(id, Some(so_far));
        }
        Ok(so_far)
    }

    fn put_expr(&self, id: u32, at: usize, out: &mut Out<'_>, stack: &mut [u32]) -> Result<()> {
        let row = self.rows.plan.terms.expr(id)?;
        match objects::expr(&mut self.places(at, out, stack), row) {
            Ok(()) => Ok(()),
            Err(Not::Made(fault)) => Err(fault),
            Err(Not::AnObject) => {
                // Nobody has its address but rows of that kind: the builder refuses a constant that has one. Whoever is here all the same finds
                // a metavariable, and the process ends where its name is asked for.
                out.object(at, ctors::expr_mvar(self.rows.never as u64, 0));
                Ok(())
            }
        }
    }

    /// The word of level `id`, those of what it's made of worked out first. `None`: it's too deep for Lean, and there's no object of it.
    fn level_word(&self, id: u32, stack: &mut [u32]) -> Result<Option<u64>> {
        let ready = |id: u32| match self.worked.levels.get(id) {
            Word::Unknown => None,
            Word::None => Some(None),
            Word::Is(word) => Some(Some(word)),
        };
        if let Some(word) = ready(id) {
            return Ok(word);
        }
        *stack.first_mut().ok_or(Fault::Deep)? = id;
        let (mut n, mut last) = (1, None);
        while n > 0 {
            let id = stack[n - 1];
            let view = self.rows.plan.terms.level(id)?;
            let below = n;
            let parts = match view {
                LevelView::Succ(a) => [Some(a), None],
                LevelView::Max(a, b) | LevelView::IMax(a, b) => [Some(a), Some(b)],
                LevelView::Zero | LevelView::Param(_) | LevelView::MVar(_) => [None; 2],
            };
            for part in parts.into_iter().flatten() {
                if ready(part.0).is_none() {
                    *stack.get_mut(n).ok_or(Fault::Deep)? = part.0;
                    n += 1;
                }
            }
            if n > below {
                continue;
            }
            let stack = &mut stack[n..];
            let made = objects::level(
                &mut Words {
                    making: self,
                    stack,
                },
                view,
            );
            last = match made {
                Ok(word) => Some(word.flatten().unwrap_or(LEVEL_ZERO)),
                Err(Not::AnObject) => None,
                Err(Not::Made(fault)) => return Err(fault),
            };
            self.worked.levels.put(id, last);
            n -= 1;
        }
        Ok(last)
    }

    /// What the levels of the list `ls` bring into a constant's word.
    fn levels_words(&self, ls: LevelsId, stack: &mut [u32]) -> Part<Levels> {
        self.rows
            .plan
            .listed(ls.0)?
            .try_fold(Levels::NONE, |all, k| {
                let level = self.rows.plan.terms.listed_level(k)?;
                let word = self.level_word(level.0, stack)?;
                Ok(all.and(word.ok_or(Not::AnObject)?))
            })
    }

    /// The word of expression `id`, those of what it's made of worked out first. `None`: no object can be made of it.
    pub(crate) fn word(&self, id: u32, stack: &mut [u32]) -> Result<Option<u64>> {
        let ready = |id: u32| match self.worked.exprs.get(id) {
            Word::Unknown => None,
            Word::None => Some(None),
            Word::Is(word) => Some(Some(word)),
        };
        if let Some(word) = ready(id) {
            return Ok(word);
        }
        *stack.first_mut().ok_or(Fault::Deep)? = id;
        let (mut n, mut last) = (1, None);
        while n > 0 {
            let id = stack[n - 1];
            let view = self.rows.plan.terms.expr(id)?;
            let below = n;
            for part in parts(&view).into_iter().flatten() {
                if ready(part.0).is_none() {
                    *stack.get_mut(n).ok_or(Fault::Deep)? = part.0;
                    n += 1;
                }
            }
            if n > below {
                continue;
            }
            let stack = &mut stack[n..];
            last = match objects::expr(
                &mut Words {
                    making: self,
                    stack,
                },
                view,
            ) {
                Ok(word) => word,
                Err(Not::AnObject) => None,
                Err(Not::Made(fault)) => return Err(fault),
            };
            self.worked.exprs.put(id, last);
            n -= 1;
        }
        Ok(last)
    }
}

/// Why a row's object isn't made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Not {
    Made(Fault),
    /// There can be none: of a bound variable past Lean's range, nor of anything with one in it.
    AnObject,
}

impl From<Fault> for Not {
    fn from(fault: Fault) -> Not {
        Not::Made(fault)
    }
}

impl From<Error> for Not {
    fn from(_: Error) -> Not {
        Not::Made(Fault::Damaged)
    }
}

impl From<Not> for Fault {
    fn from(not: Not) -> Fault {
        match not {
            Not::Made(fault) => fault,
            Not::AnObject => Fault::Damaged,
        }
    }
}

type Part<T> = std::result::Result<T, Not>;

/// A row's word alone, from what's known of its parts.
struct Words<'m, 'p> {
    making: &'m Making<'m, 'p>,
    stack: &'m mut [u32],
}

impl MakesLevels for Words<'_, '_> {
    type Field = ();
    type Made = Option<u64>;
    type Error = Not;

    fn hashed_name(&mut self, n: NameId) -> Part<((), u64)> {
        Ok(((), self.making.name_hash(n.0, self.stack)?))
    }
    fn level(&mut self, l: LevelId) -> Part<((), u64)> {
        let word = self.making.level_word(l.0, self.stack)?;
        Ok(((), word.ok_or(Not::AnObject)?))
    }
    fn make<const N: usize>(&mut self, made: Ctor<(), N>) -> Option<u64> {
        made.word
    }
    fn too_big(&mut self, _: TooBig) -> Not {
        Not::AnObject
    }
}

impl MakesNames for Words<'_, '_> {
    fn text(&mut self, s: StrId) -> Part<((), u64)> {
        Ok(((), self.making.rows.text_hash(s)?))
    }
    fn number(&mut self, _: Number) -> Part<()> {
        Ok(())
    }
}

impl MakesExprs for Words<'_, '_> {
    fn name(&mut self, _: NameId) -> Part<()> {
        Ok(())
    }
    fn levels(&mut self, ls: LevelsId) -> Part<((), Levels)> {
        Ok(((), self.making.levels_words(ls, self.stack)?))
    }
    fn expr(&mut self, e: ExprId) -> Part<((), u64)> {
        match self.making.worked.exprs.get(e.0) {
            Word::Is(word) => Ok(((), word)),
            // (whoever asks has worked it out before)
            Word::Unknown | Word::None => Err(Not::AnObject),
        }
    }
    fn literal_hash(&mut self, n: NatId) -> Part<u64> {
        Ok(self.making.rows.literal_hash(n)?)
    }
    fn mdata(&mut self, _: MDataId) -> Part<()> {
        Ok(())
    }
    fn literal(&mut self, _: Ctor<(), 1>) {}
}

/// The bytes of the row's object that lies at `at`: a field is the address of an object, or a scalar.
struct Places<'m, 'o> {
    making: &'m Making<'m, 'm>,
    at: usize,
    out: &'m mut Out<'o>,
    stack: &'m mut [u32],
}

impl MakesLevels for Places<'_, '_> {
    type Field = u64;
    type Made = ();
    type Error = Not;

    fn hashed_name(&mut self, n: NameId) -> Part<(u64, u64)> {
        let hash = self.making.name_hash(n.0, self.stack)?;
        Ok((self.making.rows.name(n.0)?, hash))
    }
    fn level(&mut self, l: LevelId) -> Part<(u64, u64)> {
        let word = self.making.level_word(l.0, self.stack)?;
        Ok((self.making.rows.level(l.0)?, word.ok_or(Not::AnObject)?))
    }
    fn make<const N: usize>(&mut self, made: Ctor<u64, N>) {
        self.out.object(self.at, made);
    }
    fn too_big(&mut self, _: TooBig) -> Not {
        Not::AnObject
    }
}

impl MakesNames for Places<'_, '_> {
    fn text(&mut self, s: StrId) -> Part<(u64, u64)> {
        let rows = self.making.rows;
        Ok((rows.at(rows.plan.string(s.0)?), rows.text_hash(s)?))
    }
    fn number(&mut self, n: Number) -> Part<u64> {
        let rows = self.making.rows;
        Ok(match n {
            Number::Index(i) => c::boxed(i.into()),
            Number::Name(NameNumber::Small(n)) => rows.number(n, self.at),
            // (the digits of a big one have no room here: no pack with one has a region, [`crate::Region::open`])
            Number::Name(NameNumber::Big(_)) => return Err(Fault::Damaged.into()),
            Number::Nat(NatValue::Small(n)) => rows.number(n, self.at),
            Number::Nat(NatValue::Big(n)) => kept(&rows.nats, n.0)?,
        })
    }
}

impl MakesExprs for Places<'_, '_> {
    fn name(&mut self, n: NameId) -> Part<u64> {
        Ok(self.making.rows.name(n.0)?)
    }
    fn levels(&mut self, ls: LevelsId) -> Part<(u64, Levels)> {
        let words = self.making.levels_words(ls, self.stack)?;
        Ok((self.making.rows.level_list(ls.0)?, words))
    }
    fn expr(&mut self, e: ExprId) -> Part<(u64, u64)> {
        let word = self.making.word(e.0, self.stack)?;
        Ok((self.making.rows.expr(e)?, word.ok_or(Not::AnObject)?))
    }
    fn literal_hash(&mut self, n: NatId) -> Part<u64> {
        Ok(self.making.rows.literal_hash(n)?)
    }
    fn mdata(&mut self, m: MDataId) -> Part<u64> {
        Ok(kept(&self.making.rows.mdatas, m.0)?)
    }
    fn literal(&mut self, made: Ctor<u64, 1>) -> u64 {
        // (right behind the expression: its head, its field and its word)
        let at = self.at + 24;
        self.out.object(at, made);
        self.making.rows.at(at)
    }
}

/// The expressions that `view` is made of.
fn parts(view: &ExprView) -> [Option<ExprId>; 3] {
    match *view {
        ExprView::App(a, b) | ExprView::Lam(_, a, b, _) | ExprView::Pi(_, a, b, _) => {
            [Some(a), Some(b), None]
        }
        ExprView::Let(_, a, b, c, _) => [Some(a), Some(b), Some(c)],
        ExprView::MData(_, a) | ExprView::Proj(_, _, a) => [Some(a), None, None],
        _ => [None; 3],
    }
}

fn kept(of: &[usize], id: u32) -> Result<u64> {
    Ok(*of.get(id as usize).ok_or(Fault::Damaged)? as u64)
}
